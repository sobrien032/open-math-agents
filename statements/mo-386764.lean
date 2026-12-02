import Mathlib

/-!
# Commutators and brackets in nilpotent Lie algebras

Source: https://mathoverflow.net/questions/386764 (57Jimmy, 17 March 2021)
Credit: @sobrien032

Question (MathOverflow 386764). Let g be a finite-dimensional nilpotent Lie algebra over an
algebraically closed field k of characteristic zero. The Baker-Campbell-Hausdorff series H is
finite, the product is x ★ y := H(x, y), and the inverse of x is -x. The group commutator is
⟨x, y⟩ := H(H(x, y), H(-x, -y)). Are the following three conditions equivalent?

1. [x, [y, z]] = 0 for all x, y, z
2. [x, y] = ⟨x, y⟩ for all x, y
3. ⟨x, ⟨y, z⟩⟩ = 0 for all x, y, z

`main` states the affirmative answer: the three conditions are equivalent.

Conventions:
* H is Dynkin's Lie series for the Baker-Campbell-Hausdorff product. A word is a finite list of
  pairs (r, s), read as a block of r factors of ad_x and s factors of ad_y, nested from the right
  as in Dynkin's formula. The coefficient of a nonempty word w with n pairs and total degree m > 0
  is (-1)^(n - 1) / (n * m * ∏ (r! s!)), taken in k. `wordsExact d` enumerates the words of
  degree d, and `bch` sums degrees 1 through `LieModule.nilpotencyLength`. A Dynkin word of
  degree d lies in the (d - 1)-st term of the lower central series, so the tail past the
  nilpotency length vanishes.
* The group commutator `grpComm` is exactly H(H(x, y), H(-x, -y)), the formula written in the
  question. The inverse is -x by that definition. Associativity of ★ is not stated, and the
  unipotent group law is not constructed.
* Equivalence of the three conditions is the conjunction of (1) ↔ (2) and (2) ↔ (3).
* Algebraic closure and finite dimensionality are kept, as in the question. The argument uses
  only nilpotence over a field of characteristic zero.
* Not stated: the request for a compact description of H, the motivational comparison with
  unipotent algebraic groups, and the separate remark that the bracket is trivial for all pairs
  if and only if the commutator is. Those are not part of the equivalence that was asked.
-/

namespace OMA.S_mo_386764

section Defs

variable {k : Type*} [Field k] [CharZero k]
variable {L : Type*} [LieRing L] [LieAlgebra k L]

def applyAd (z : L) : ℕ → L → L
  | 0, v => v
  | n + 1, v => ⁅z, applyAd z n v⁆

def dynkinBracket (x y : L) : List (ℕ × ℕ) → L
  | [] => 0
  | w =>
    match w.reverse with
    | [] => 0
    | (r, s) :: rest =>
      let start := if 0 < s then applyAd x r (applyAd y (s - 1) y) else applyAd x (r - 1) x
      rest.foldl (fun v (p : ℕ × ℕ) => applyAd x p.1 (applyAd y p.2 v)) start

def wordTotal (w : List (ℕ × ℕ)) : ℕ :=
  (w.map fun p => p.1 + p.2).sum

def wordFact (w : List (ℕ × ℕ)) : ℕ :=
  (w.map fun p => Nat.factorial p.1 * Nat.factorial p.2).prod

def dynkinCoeffQ (w : List (ℕ × ℕ)) : ℚ :=
  if w = [] ∨ wordTotal w = 0 then 0
  else ((-1 : ℚ) ^ (w.length - 1) / (w.length : ℚ)) / ((wordTotal w : ℚ) * (wordFact w : ℚ))

def coeff (w : List (ℕ × ℕ)) : k :=
  (dynkinCoeffQ w : k)

def contrib (x y : L) (w : List (ℕ × ℕ)) : L :=
  coeff (k := k) w • dynkinBracket x y w

def wordsExact : ℕ → List (List (ℕ × ℕ))
  | 0 => []
  | d + 1 =>
    (List.finRange (d + 1)).flatMap fun j =>
      (if d - j.val = 0 then [[]] else wordsExact (d - j.val)).flatMap fun pref =>
        (List.range (j.val + 2)).map fun r =>
          pref ++ [(r, j.val + 1 - r)]
termination_by d => d
decreasing_by
  simp_wf

def bchAux (N : ℕ) (x y : L) : L :=
  ((List.range N).map fun i => ((wordsExact (i + 1)).map (contrib (k := k) x y)).sum).sum

noncomputable def bch (x y : L) : L :=
  bchAux (k := k) (LieModule.nilpotencyLength L L) x y

noncomputable def grpComm (x y : L) : L :=
  bch (k := k) (bch (k := k) x y) (bch (k := k) (-x) (-y))

end Defs

/-- The three bracket and group-commutator conditions are equivalent. -/
theorem main :
    ∀ (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
      (L : Type*) [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] [LieRing.IsNilpotent L],
      ((∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) ↔ (∀ x y : L, ⁅x, y⁆ = grpComm (k := k) x y)) ∧
        ((∀ x y : L, ⁅x, y⁆ = grpComm (k := k) x y) ↔
          (∀ x y z : L, grpComm (k := k) x (grpComm (k := k) y z) = 0)) := by
  sorry

end OMA.S_mo_386764
