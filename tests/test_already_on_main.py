"""verdict_one.sh: "Not merged ... merged first" is never posted on a pull request that has itself merged.

When the writer refuses an accepted pull request because its file is on main (tools/git_merge.sh exit 2, or the merge
API refused while the file is on main), that file can be the pull request's own: another green row of the same head
may have merged it a moment earlier. Merged meanwhile, the pull request is told nothing more and gets no rejection
reason. Not merged (open, or closed without merging), or when its state cannot be read, it is told as before that
someone else's proof, or a proof at least as short, was merged first."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
STATEMENT, PROOF = "statements/mo-405828.lean", "proofs/mo-405828.lean"
SHORTER = "Not merged: a proof of `mo-405828` at least as short was merged on main meanwhile"
GH = """#!/bin/sh
printf '%s\\n' "$*" >> "$GH_LOG"
case "$*" in
  "api repos/example/test/pulls/7") cat "$PR_JSON" ;;
  "api repos/example/test/pulls/7 --jq "*) [ -s "$PR_NOW" ] || exit 1; jq -r "$4" "$PR_NOW" ;;
  "api -X PUT repos/example/test/pulls/7/merge "*) echo "gh: Method Not Allowed (HTTP 405)" >&2; exit 1 ;; # not retried
  "api repos/example/test/contents/"*"?ref=main") echo '{"type": "file"}' ;;
  *"/comments -f body="*) ;;
  *) exit 1 ;;
esac
"""
# what tools/git_merge.sh prints when a rule refuses the merge (exit 2)
REFUSALS = {"on_main": "already on main", "shorter": "not shorter than the proof on main"}
OPEN = {"state": "open", "merged": False}
# GitHub's answer when the state is read again just before the comment; None: the read fails
NOW = {"merged": {"state": "closed", "merged": True, "merged_at": "2026-11-30T03:31:14Z"}, "open": OPEN,
       "closed": {"state": "closed", "merged": False}, "unreadable": {}, "error": None}


def on_main(path):
    return f"Not merged: `{path}` is already on main (someone else's proof was merged first)."


class AlreadyOnMainTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source, self.slot, self.bin = self.root / "origin", self.root / "work_1", self.root / "bin"
        self.bin.mkdir()
        (self.bin / "gh").write_text(GH)
        (self.bin / "gh").chmod(0o755)

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.source), *args], text=True).strip()

    def fixture(self, path):
        """origin: main, then pr-7 adding a statement or shortening the proof on main; refs/pull/7/merge"""
        shutil.rmtree(self.source, ignore_errors=True)
        (self.source / "statements").mkdir(parents=True)
        (self.source / "proofs").mkdir()
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.email", "t@example.com")
        self.git("config", "user.name", "t")
        (self.source / "README").write_text("main\n")
        if path == PROOF:   # a longer proof is on main: the pull request replaces it
            (self.source / PROOF).write_text("theorem t : 2 + 2 = 4 := by\n  norm_num [Nat.add_comm, Nat.add_assoc,"
                                             " Nat.succ_eq_add_one, Nat.one_add, Nat.add_zero]\n")
        self.git("add", ".")
        self.git("commit", "-qm", "main")
        main = self.git("rev-parse", "main")
        self.git("checkout", "-q", "-b", "pr-7")
        (self.source / path).write_text("statement\n" if path == STATEMENT else "theorem t : 2 + 2 = 4 := by\n  rfl\n")
        self.git("add", ".")
        self.git("commit", "-qm", "pull request")
        self.head = self.git("rev-parse", "HEAD")
        self.git("update-ref", "refs/pull/7/merge",
                 self.git("commit-tree", "HEAD^{tree}", "-p", main, "-p", self.head, "-m", "merge"))
        self.git("checkout", "-q", "main")

    def run_verdict(self, path, refusal, now):
        """refusal: a key of REFUSALS (merge by git, refused with exit 2), or None (merge API refused, file on main)"""
        self.fixture(path)
        shutil.rmtree(self.slot, ignore_errors=True)
        (self.slot / "artifact").mkdir(parents=True)
        subprocess.run(["git", "clone", "-q", self.source.as_uri(), "base"], cwd=self.slot, check=True)
        (self.slot / "base/data").mkdir()
        (self.slot / "base/data/catalog.json").write_text('{"problems": []}')
        tools = self.slot / "base/tools"
        tools.mkdir()
        kind = "statement" if path == STATEMENT else "proof"
        (tools / "lint.py").write_text('import json\nprint(json.dumps({"ok": True, "errors": [], "polarity": "proof", '
                                       f'"type": "{kind}", "kind": "{kind}"}}))\n')
        shutil.copy(REPO / "tools/prooflen.py", tools / "prooflen.py")   # the shortest-proof rule of a replacement
        if refusal:
            (tools / "merge_by_git").touch()
            (tools / "git_merge.sh").write_text(f'echo "{REFUSALS[refusal]}" >&2\nexit 2\n')
        (self.slot / "artifact/pr.txt").write_text("7\n")
        (self.slot / "artifact/verdict.json").write_text('{"verdict": "accepted", "reason": ""}')
        pr = {"number": 7, **OPEN, "base": {"ref": "main"}, "head": {"sha": self.head}, "draft": False, "labels": [],
              "title": "mo-405828", "created_at": "2026-11-30T03:00:00Z"}
        (self.root / "pr.json").write_text(json.dumps(pr))
        (self.root / "pr-now.json").write_text("" if NOW[now] is None else json.dumps(dict(pr, **NOW[now])))
        log = self.root / "gh.log"
        log.write_text("")
        env = {**os.environ, "REPO": "example/test", "HEAD_SHA": self.head, "RUN_URL": "https://example.invalid/run",
               "RUN_ID": "1", "RUN_ATTEMPT": "1", "RELINT": str(self.slot / "relint.json"), "GH_LOG": str(log),
               "PR_JSON": str(self.root / "pr.json"), "PR_NOW": str(self.root / "pr-now.json"),
               "PATH": str(self.bin) + os.pathsep + os.environ["PATH"],
               "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
        env.pop("GITHUB_WORKSPACE", None)
        result = subprocess.run(["bash", REPO / "tools/verdict_one.sh"], cwd=self.slot, env=env, text=True,
                                capture_output=True, timeout=300)
        # exit 0 without remerge.flag or rerun.flag: the merger marks the head given
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse((self.slot / "remerge.flag").exists() or (self.slot / "rerun.flag").exists())
        calls = log.read_text().splitlines()
        if refusal:
            self.assertFalse(any(c.startswith("api -X PUT") for c in calls))
        else:
            self.assertEqual(sum(c.startswith("api repos/example/test/contents/") for c in calls), 1)
        told = [c for c in calls if c.startswith("api repos/example/test/issues/7/comments ") and "Not merged" in c]
        reason = self.slot / "reason.txt"
        reads = [c.split(" --jq ")[0] for c in calls].count("api repos/example/test/pulls/7")
        return result.stdout, told, reason.read_text() if reason.exists() else None, reads

    def test_own_merge_is_not_reported(self):
        for path, refusal in ((STATEMENT, "on_main"), (PROOF, "shorter"), (STATEMENT, None)):
            with self.subTest(path=path, refusal=refusal):
                out, told, reason, reads = self.run_verdict(path, refusal, "merged")
                self.assertEqual(told, [])
                self.assertIsNone(reason)
                self.assertIn("merged meanwhile: nothing to report", out)
                self.assertEqual(reads, 2)   # at the start, and once more on this path

    def test_other_proof_is_reported(self):
        on_main_reason = "already on main: another proof of this problem was merged first\n"
        cases = [(STATEMENT, "on_main", now, on_main(STATEMENT), on_main_reason)
                 for now in ("open", "closed", "unreadable", "error")]
        cases += [(PROOF, "shorter", "open", SHORTER, "a shorter proof was merged first\n"),
                  (STATEMENT, None, "open", on_main(STATEMENT), on_main_reason)]
        for path, refusal, now, text, why in cases:
            with self.subTest(path=path, refusal=refusal, now=now):
                out, told, reason, reads = self.run_verdict(path, refusal, now)
                self.assertEqual(len(told), 1)
                self.assertIn(text, told[0])
                self.assertEqual(reason, why)
                self.assertEqual(reads, 2)


if __name__ == "__main__":
    unittest.main()
