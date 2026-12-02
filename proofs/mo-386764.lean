import OMAStatements.S_mo_386764

namespace OMA.S_mo_386764

variable {k : Type*} [Field k] [CharZero k]
variable {L : Type*} [LieRing L] [LieAlgebra k L]

def closedForm (x y : L) : L :=
  x + y + ((2 : k)⁻¹) • ⁅x, y⁆ + ((12 : k)⁻¹) • ⁅x, ⁅x, y⁆⁆ +
    (-((12 : k)⁻¹)) • ⁅y, ⁅x, y⁆⁆


private theorem skew_yx (x y : L) : ⁅y, x⁆ = -⁅x, y⁆ :=
  (lie_skew y x).symm

set_option maxHeartbeats 2000000 in
theorem w1 : wordsExact 1 = [[(0, 1)], [(1, 0)]] := by
  simp [wordsExact, List.finRange, List.range_succ, List.flatMap, List.map]

set_option maxHeartbeats 2000000 in
theorem w2 : wordsExact 2 = [[(0, 1), (0, 1)], [(0, 1), (1, 0)], [(1, 0), (0, 1)], [(1, 0), (1, 0)], [(0, 2)], [(1, 1)], [(2, 0)]] := by
  simp [wordsExact, List.finRange, List.range_succ, List.flatMap, List.map]

set_option maxHeartbeats 8000000 in
theorem w3 : wordsExact 3 = [[(0, 1), (0, 1), (0, 1)], [(0, 1), (0, 1), (1, 0)], [(0, 1), (1, 0), (0, 1)], [(0, 1), (1, 0), (1, 0)], [(1, 0), (0, 1), (0, 1)], [(1, 0), (0, 1), (1, 0)], [(1, 0), (1, 0), (0, 1)], [(1, 0), (1, 0), (1, 0)], [(0, 2), (0, 1)], [(0, 2), (1, 0)], [(1, 1), (0, 1)], [(1, 1), (1, 0)], [(2, 0), (0, 1)], [(2, 0), (1, 0)], [(0, 1), (0, 2)], [(0, 1), (1, 1)], [(0, 1), (2, 0)], [(1, 0), (0, 2)], [(1, 0), (1, 1)], [(1, 0), (2, 0)], [(0, 3)], [(1, 2)], [(2, 1)], [(3, 0)]] := by
  simp [wordsExact, List.finRange, List.range_succ, List.flatMap, List.map]

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c0 (x y : L) : contrib (k := k) x y [(0, 1)] = y := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, coeff, dynkinCoeffQ, wordTotal, wordFact]
  try norm_num

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c1 (x y : L) : contrib (k := k) x y [(1, 0)] = x := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, coeff, dynkinCoeffQ, wordTotal, wordFact]
  try norm_num

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c2 (x y : L) : contrib (k := k) x y [(0, 1), (0, 1)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
@[simp] theorem c3 (x y : L) : contrib (k := k) x y [(0, 1), (1, 0)] = ((4 : k)⁻¹) • ⁅x, y⁆ := by
  have hb : dynkinBracket x y [(0, 1), (1, 0)] = ⁅y, x⁆ := by
    simp [dynkinBracket, applyAd, List.foldl]
  simp [contrib, hb, coeff, dynkinCoeffQ, wordTotal, wordFact]
  simp only [skew_yx x y, smul_neg]
  try norm_num

set_option maxHeartbeats 800000 in
@[simp] theorem c4 (x y : L) : contrib (k := k) x y [(1, 0), (0, 1)] = (-((4 : k)⁻¹)) • ⁅x, y⁆ := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, coeff, dynkinCoeffQ, wordTotal, wordFact]
  try norm_num

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c5 (x y : L) : contrib (k := k) x y [(1, 0), (1, 0)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c6 (x y : L) : contrib (k := k) x y [(0, 2)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
@[simp] theorem c7 (x y : L) : contrib (k := k) x y [(1, 1)] = ((2 : k)⁻¹) • ⁅x, y⁆ := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, coeff, dynkinCoeffQ, wordTotal, wordFact]
  try norm_num

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c8 (x y : L) : contrib (k := k) x y [(2, 0)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c9 (x y : L) : contrib (k := k) x y [(0, 1), (0, 1), (0, 1)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
@[simp] theorem c10 (x y : L) : contrib (k := k) x y [(0, 1), (0, 1), (1, 0)] = (-((9 : k)⁻¹)) • ⁅y, ⁅x, y⁆⁆ := by
  have hb : dynkinBracket x y [(0, 1), (0, 1), (1, 0)] = ⁅y, ⁅y, x⁆⁆ := by
    simp [dynkinBracket, applyAd, List.foldl]
  simp [contrib, hb, coeff, dynkinCoeffQ, wordTotal, wordFact]
  simp only [skew_yx x y, lie_neg, smul_neg]
  try norm_num

set_option maxHeartbeats 800000 in
@[simp] theorem c11 (x y : L) : contrib (k := k) x y [(0, 1), (1, 0), (0, 1)] = ((9 : k)⁻¹) • ⁅y, ⁅x, y⁆⁆ := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, coeff, dynkinCoeffQ, wordTotal, wordFact]
  try norm_num

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c12 (x y : L) : contrib (k := k) x y [(0, 1), (1, 0), (1, 0)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c13 (x y : L) : contrib (k := k) x y [(1, 0), (0, 1), (0, 1)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
@[simp] theorem c14 (x y : L) : contrib (k := k) x y [(1, 0), (0, 1), (1, 0)] = (-((9 : k)⁻¹)) • ⁅x, ⁅x, y⁆⁆ := by
  have hb : dynkinBracket x y [(1, 0), (0, 1), (1, 0)] = ⁅x, ⁅y, x⁆⁆ := by
    simp [dynkinBracket, applyAd, List.foldl]
  simp [contrib, hb, coeff, dynkinCoeffQ, wordTotal, wordFact]
  simp only [skew_yx x y, lie_neg, smul_neg]
  try norm_num

set_option maxHeartbeats 800000 in
@[simp] theorem c15 (x y : L) : contrib (k := k) x y [(1, 0), (1, 0), (0, 1)] = ((9 : k)⁻¹) • ⁅x, ⁅x, y⁆⁆ := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, coeff, dynkinCoeffQ, wordTotal, wordFact]
  try norm_num

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c16 (x y : L) : contrib (k := k) x y [(1, 0), (1, 0), (1, 0)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c17 (x y : L) : contrib (k := k) x y [(0, 2), (0, 1)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
@[simp] theorem c18 (x y : L) : contrib (k := k) x y [(0, 2), (1, 0)] = ((12 : k)⁻¹) • ⁅y, ⁅x, y⁆⁆ := by
  have hb : dynkinBracket x y [(0, 2), (1, 0)] = ⁅y, ⁅y, x⁆⁆ := by
    simp [dynkinBracket, applyAd, List.foldl]
  simp [contrib, hb, coeff, dynkinCoeffQ, wordTotal, wordFact]
  simp only [skew_yx x y, lie_neg, smul_neg]
  try norm_num

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c19 (x y : L) : contrib (k := k) x y [(1, 1), (0, 1)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
@[simp] theorem c20 (x y : L) : contrib (k := k) x y [(1, 1), (1, 0)] = ((6 : k)⁻¹) • ⁅x, ⁅x, y⁆⁆ := by
  have hb : dynkinBracket x y [(1, 1), (1, 0)] = ⁅x, ⁅y, x⁆⁆ := by
    simp [dynkinBracket, applyAd, List.foldl]
  simp [contrib, hb, coeff, dynkinCoeffQ, wordTotal, wordFact]
  simp only [skew_yx x y, lie_neg, smul_neg]
  try norm_num

set_option maxHeartbeats 800000 in
@[simp] theorem c21 (x y : L) : contrib (k := k) x y [(2, 0), (0, 1)] = (-((12 : k)⁻¹)) • ⁅x, ⁅x, y⁆⁆ := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, coeff, dynkinCoeffQ, wordTotal, wordFact]
  try norm_num

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c22 (x y : L) : contrib (k := k) x y [(2, 0), (1, 0)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c23 (x y : L) : contrib (k := k) x y [(0, 1), (0, 2)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
@[simp] theorem c24 (x y : L) : contrib (k := k) x y [(0, 1), (1, 1)] = (-((6 : k)⁻¹)) • ⁅y, ⁅x, y⁆⁆ := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, coeff, dynkinCoeffQ, wordTotal, wordFact]
  try norm_num

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c25 (x y : L) : contrib (k := k) x y [(0, 1), (2, 0)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c26 (x y : L) : contrib (k := k) x y [(1, 0), (0, 2)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
@[simp] theorem c27 (x y : L) : contrib (k := k) x y [(1, 0), (1, 1)] = (-((6 : k)⁻¹)) • ⁅x, ⁅x, y⁆⁆ := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, coeff, dynkinCoeffQ, wordTotal, wordFact]
  try norm_num

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c28 (x y : L) : contrib (k := k) x y [(1, 0), (2, 0)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c29 (x y : L) : contrib (k := k) x y [(0, 3)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c30 (x y : L) : contrib (k := k) x y [(1, 2)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 800000 in
@[simp] theorem c31 (x y : L) : contrib (k := k) x y [(2, 1)] = ((6 : k)⁻¹) • ⁅x, ⁅x, y⁆⁆ := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, coeff, dynkinCoeffQ, wordTotal, wordFact]
  try norm_num

set_option maxHeartbeats 800000 in
omit [CharZero k] in
@[simp] theorem c32 (x y : L) : contrib (k := k) x y [(3, 0)] = 0 := by
  simp [contrib, dynkinBracket, applyAd, List.foldl, lie_self]

set_option maxHeartbeats 8000000 in
theorem bchAux_three (x y : L) : bchAux (k := k) 3 x y = closedForm (k := k) x y := by
  have hr : List.range 3 = [0, 1, 2] := by simp [List.range_succ, List.range_zero]
  unfold bchAux closedForm
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
  rw [w1, w2, w3]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, c0, c1, c2, c3, c4, c5, c6,
    c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25,
    c26, c27, c28, c29, c30, c31, c32, add_zero, zero_add]
  match_scalars <;> norm_num

theorem wordTotal_append (w₁ w₂ : List (ℕ × ℕ)) :
    wordTotal (w₁ ++ w₂) = wordTotal w₁ + wordTotal w₂ := by
  simp [wordTotal, List.map_append, List.sum_append]

theorem wordTotal_wordsExact (d : ℕ) {w : List (ℕ × ℕ)} (hw : w ∈ wordsExact d) :
    wordTotal w = d := by
  induction d using Nat.strong_induction_on generalizing w with
  | h d ih =>
    cases d with
    | zero => simp [wordsExact] at hw
    | succ d =>
      rw [wordsExact] at hw
      simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range] at hw
      obtain ⟨j, -, pref, hpref, r, hr, rfl⟩ := hw
      have hpair : wordTotal [(r, j.val + 1 - r)] = j.val + 1 := by
        simp [wordTotal]
        omega
      by_cases h0 : d - j.val = 0
      · simp only [h0, if_true, List.mem_singleton] at hpref
        subst pref
        simp [wordTotal]
        omega
      · simp only [h0, if_false] at hpref
        have hlt : d - j.val < d + 1 := by omega
        have hpref' : wordTotal pref = d - j.val := ih _ hlt hpref
        simp [wordTotal_append, hpair, hpref']
        omega

theorem wordsExact_pos (d : ℕ) {w : List (ℕ × ℕ)} (hw : w ∈ wordsExact d) {p : ℕ × ℕ}
    (hp : p ∈ w) : 0 < p.1 + p.2 := by
  induction d using Nat.strong_induction_on generalizing w with
  | h d ih =>
    cases d with
    | zero => simp [wordsExact] at hw
    | succ d =>
      rw [wordsExact] at hw
      simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range] at hw
      obtain ⟨j, -, pref, hpref, r, hr, rfl⟩ := hw
      simp only [List.mem_append, List.mem_singleton] at hp
      cases hp with
      | inr hp =>
        subst hp
        omega
      | inl hp =>
        by_cases h0 : d - j.val = 0
        · simp only [h0, if_true, List.mem_singleton] at hpref
          subst pref
          simp at hp
        · simp only [h0, if_false] at hpref
          exact ih (d - j.val) (by omega) hpref hp

open LieModule LieSubmodule

omit [CharZero k] in
theorem applyAd_mem (z : L) (n t : ℕ) {v : L}
    (hv : v ∈ lowerCentralSeries k L L t) :
    applyAd z n v ∈ lowerCentralSeries k L L (t + n) := by
  induction n with
  | zero => simpa [applyAd] using hv
  | succ n ih =>
    rw [show t + (n + 1) = (t + n) + 1 by omega, lowerCentralSeries_succ, applyAd]
    exact lie_mem_lie (mem_top z) ih

omit [CharZero k] in
theorem foldl_ad_mem (x y : L) (rest : List (ℕ × ℕ)) (v : L) (t : ℕ)
    (hv : v ∈ lowerCentralSeries k L L t) :
    rest.foldl (fun v (p : ℕ × ℕ) => applyAd x p.1 (applyAd y p.2 v)) v ∈
      lowerCentralSeries k L L (t + wordTotal rest) := by
  induction rest generalizing v t with
  | nil => simpa [wordTotal] using hv
  | cons p rest ih =>
    rw [List.foldl_cons]
    have h1 := applyAd_mem y p.2 t hv
    have h2 := applyAd_mem x p.1 (t + p.2) h1
    have hidx : (t + p.2) + p.1 = t + (p.1 + p.2) := by omega
    rw [hidx] at h2
    have hrest := ih (applyAd x p.1 (applyAd y p.2 v)) (t + (p.1 + p.2)) h2
    have htot : t + (p.1 + p.2) + wordTotal rest = t + wordTotal (p :: rest) := by
      simp [wordTotal, Nat.add_assoc]
    simpa [htot] using hrest

theorem wordTotal_reverse (w : List (ℕ × ℕ)) : wordTotal w.reverse = wordTotal w := by
  simp [wordTotal, List.map_reverse, List.sum_reverse]

omit [CharZero k] in
theorem dynkinBracket_mem (x y : L) (w : List (ℕ × ℕ)) (hne : w ≠ [])
    (hpos : ∀ p ∈ w, 0 < p.1 + p.2) :
    dynkinBracket x y w ∈ lowerCentralSeries k L L (wordTotal w - 1) := by
  have hrev_ne : w.reverse ≠ [] := by simpa using hne
  cases hr : w.reverse with
  | nil => exact (hrev_ne hr).elim
  | cons ps rest =>
    obtain ⟨r, s⟩ := ps
    have hlast : 0 < r + s := by
      have hmem : (r, s) ∈ w := by
        have : (r, s) ∈ w.reverse := by simp [hr]
        simpa [List.mem_reverse] using this
      simpa using hpos (r, s) hmem
    have htot : wordTotal w = r + s + wordTotal rest := by
      rw [← wordTotal_reverse, hr, wordTotal]
      simp [wordTotal]
    have hstart : (if 0 < s then applyAd x r (applyAd y (s - 1) y)
        else applyAd x (r - 1) x) ∈ lowerCentralSeries k L L (r + s - 1) := by
      by_cases hs : 0 < s
      · simp only [hs, if_true]
        have hy : y ∈ lowerCentralSeries k L L 0 := by simp
        have h1 := applyAd_mem y (s - 1) 0 hy
        have h2 := applyAd_mem x r _ h1
        have hidx : 0 + (s - 1) + r = r + s - 1 := by omega
        rw [hidx] at h2
        exact h2
      · simp only [hs, if_false]
        have hx : x ∈ lowerCentralSeries k L L 0 := by simp
        have h1 := applyAd_mem x (r - 1) 0 hx
        have hs0 : s = 0 := by omega
        simp only [hs0, Nat.add_zero, Nat.zero_add] at h1 ⊢
        simpa using h1
    simp only [dynkinBracket, hr]
    have hfold := foldl_ad_mem x y rest _ (r + s - 1) hstart
    have hidx : (r + s - 1) + wordTotal rest = wordTotal w - 1 := by
      omega
    simpa [hidx] using hfold

omit [CharZero k] in
theorem contrib_eq_zero_of_lcs {n : ℕ} (hn : lowerCentralSeries k L L n = ⊥)
    {w : List (ℕ × ℕ)} (hw : n < wordTotal w) (x y : L) (hpos : ∀ p ∈ w, 0 < p.1 + p.2) :
    contrib (k := k) x y w = 0 := by
  have hne : w ≠ [] := by
    intro h
    simp [h, wordTotal] at hw
  have hmem := dynkinBracket_mem (k := k) x y w hne hpos
  have hle : lowerCentralSeries k L L (wordTotal w - 1) ≤ lowerCentralSeries k L L n :=
    antitone_lowerCentralSeries k L L (by omega)
  have hb : dynkinBracket x y w ∈ (⊥ : LieSubmodule k L L) := by
    rw [← hn]
    exact hle hmem
  simp [contrib, (mem_bot _).1 hb]

theorem degree_sum_zero {n : ℕ} (hn : lowerCentralSeries k L L n = ⊥) (d : ℕ) (hd : n < d)
    (x y : L) : ((wordsExact d).map (contrib (k := k) x y)).sum = 0 := by
  refine List.sum_eq_zero ?_
  intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  have htot := wordTotal_wordsExact d hw
  exact contrib_eq_zero_of_lcs hn (by omega) x y (fun p hp => wordsExact_pos d hw hp)

omit [CharZero k] in
theorem bchAux_succ (N : ℕ) (x y : L) :
    bchAux (k := k) (N + 1) x y =
      bchAux (k := k) N x y + ((wordsExact (N + 1)).map (contrib (k := k) x y)).sum := by
  unfold bchAux
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

omit [CharZero k] in
theorem bchAux_eq_of_tail {n N : ℕ} (hN : n ≤ N) (x y : L)
    (htail : ∀ d, n < d → d ≤ N → ((wordsExact d).map (contrib (k := k) x y)).sum = 0) :
    bchAux (k := k) N x y = bchAux (k := k) n x y := by
  induction N with
  | zero =>
    obtain rfl : n = 0 := by omega
    rfl
  | succ N ih =>
    by_cases hn : n = N + 1
    · simp [hn]
    · have hle : n ≤ N := by omega
      rw [bchAux_succ, ih hle (fun d hd hdle => htail d hd (le_trans hdle (Nat.le_succ N)))]
      simp [htail (N + 1) (by omega) (le_refl _)]

omit [CharZero k] in
theorem lcs_int_of_lcs (n : ℕ) (h : lowerCentralSeries k L L n = ⊥) :
    lowerCentralSeries ℤ L L n = ⊥ := by
  ext x
  simp only [mem_bot]
  rw [← SetLike.mem_coe, ← coe_lowerCentralSeries_eq_int k L L n, h, SetLike.mem_coe, mem_bot]

omit [CharZero k] in
theorem lcs_of_lcs_int (n : ℕ) (h : lowerCentralSeries ℤ L L n = ⊥) :
    lowerCentralSeries k L L n = ⊥ := by
  ext x
  simp only [mem_bot]
  rw [← SetLike.mem_coe, coe_lowerCentralSeries_eq_int k L L n, h, SetLike.mem_coe, mem_bot]

omit [CharZero k] in
theorem nilLength_le_three (h : lowerCentralSeries k L L 3 = ⊥) :
    nilpotencyLength L L ≤ 3 := by
  have h3 : 3 ∈ {n : ℕ | lowerCentralSeries ℤ L L n = ⊥} := lcs_int_of_lcs 3 h
  simpa [nilpotencyLength] using Nat.sInf_le h3

omit [CharZero k] in
theorem lcs_at_nilLength (h : lowerCentralSeries k L L 3 = ⊥) :
    lowerCentralSeries k L L (nilpotencyLength L L) = ⊥ := by
  have hs : {n : ℕ | lowerCentralSeries ℤ L L n = ⊥}.Nonempty := ⟨3, lcs_int_of_lcs 3 h⟩
  apply lcs_of_lcs_int
  simpa [nilpotencyLength] using Nat.sInf_mem hs

theorem bchAux_nil_eq_closed (h : lowerCentralSeries k L L 3 = ⊥) (x y : L) :
    bchAux (k := k) (nilpotencyLength L L) x y = closedForm (k := k) x y := by
  have hn := nilLength_le_three h
  have hk := lcs_at_nilLength h
  have htail : ∀ d, nilpotencyLength L L < d → d ≤ 3 →
      ((wordsExact d).map (contrib (k := k) x y)).sum = 0 := by
    intro d hd _
    exact degree_sum_zero hk d hd x y
  rw [← bchAux_eq_of_tail hn x y htail]
  exact bchAux_three x y

omit [CharZero k] in
theorem triple_mem_lcs2 (x y z : L) : ⁅x, ⁅y, z⁆⁆ ∈ lowerCentralSeries k L L 2 := by
  rw [lowerCentralSeries_succ, lowerCentralSeries_succ]
  exact lie_mem_lie (mem_top x) (lie_mem_lie (mem_top y) (mem_top z))

omit [CharZero k] in
theorem lcs2_central {m : L} (h3 : lowerCentralSeries k L L 3 = ⊥)
    (hm : m ∈ lowerCentralSeries k L L 2) (x : L) : ⁅x, m⁆ = 0 := by
  have hm' : ⁅x, m⁆ ∈ (⊥ : LieSubmodule k L L) := by
    rw [← h3, lowerCentralSeries_succ]
    exact lie_mem_lie (mem_top x) hm
  exact (LieSubmodule.mem_bot (R := k) _).mp hm'

omit [CharZero k] in
theorem lcs2_central_left {m : L} (h3 : lowerCentralSeries k L L 3 = ⊥)
    (hm : m ∈ lowerCentralSeries k L L 2) (x : L) : ⁅m, x⁆ = 0 := by
  rw [← lie_skew m x, lcs2_central h3 hm x]
  simp only [neg_zero]

set_option maxHeartbeats 2000000 in
theorem sum_closed (x y : L) :
    closedForm (k := k) x y + closedForm (k := k) (-x) (-y) = ⁅x, y⁆ := by
  simp only [closedForm, neg_lie, lie_neg, neg_neg, smul_neg, neg_smul]
  match_scalars <;> norm_num

omit [CharZero k] in
theorem closedForm_neg (x y : L) :
    closedForm (k := k) (-x) (-y) =
      -x + -y + ((2 : k)⁻¹) • ⁅x, y⁆ +
        (-((12 : k)⁻¹)) • ⁅x, ⁅x, y⁆⁆ + ((12 : k)⁻¹) • ⁅y, ⁅x, y⁆⁆ := by
  have h1 : ⁅-x, -y⁆ = ⁅x, y⁆ := by rw [neg_lie, lie_neg, neg_neg]
  have h2 : ⁅-x, ⁅-x, -y⁆⁆ = -⁅x, ⁅x, y⁆⁆ := by rw [h1, neg_lie]
  have h3 : ⁅-y, ⁅-x, -y⁆⁆ = -⁅y, ⁅x, y⁆⁆ := by rw [h1, neg_lie]
  unfold closedForm
  rw [h2, h3, h1]
  simp only [smul_neg, neg_smul, neg_neg]

omit [CharZero k] in
theorem add_central_bracket (h3 : lowerCentralSeries k L L 3 = ⊥)
    (a b p q : L) (hp : p ∈ lowerCentralSeries k L L 2) (hq : q ∈ lowerCentralSeries k L L 2)
    (s t u v : k) :
    ⁅a + s • p + t • q, b + u • p + v • q⁆ = ⁅a, b⁆ := by
  have hpr : ∀ z : L, ⁅z, p⁆ = 0 := fun z => lcs2_central h3 hp z
  have hqr : ∀ z : L, ⁅z, q⁆ = 0 := fun z => lcs2_central h3 hq z
  have hpl : ∀ z : L, ⁅p, z⁆ = 0 := fun z => lcs2_central_left h3 hp z
  have hql : ∀ z : L, ⁅q, z⁆ = 0 := fun z => lcs2_central_left h3 hq z
  simp only [lie_add, add_lie, smul_lie, lie_smul, hpr, hqr, hpl, hql, smul_zero, add_zero]

theorem core_bracket (x y : L) :
    ⁅x + y + ((2 : k)⁻¹) • ⁅x, y⁆, -x + -y + ((2 : k)⁻¹) • ⁅x, y⁆⁆ =
      ⁅x, ⁅x, y⁆⁆ + ⁅y, ⁅x, y⁆⁆ := by
  set c := ⁅x, y⁆ with hc
  set p := ⁅x, ⁅x, y⁆⁆ with hp
  set q := ⁅y, ⁅x, y⁆⁆ with hq
  set s : k := (2 : k)⁻¹
  have hcx : ⁅c, x⁆ = -p := by rw [hp, hc]; exact neg_eq_iff_eq_neg.mp (lie_skew x c)
  have hcy : ⁅c, y⁆ = -q := by rw [hq, hc]; exact neg_eq_iff_eq_neg.mp (lie_skew y c)
  have hyx : ⁅y, x⁆ = -c := by rw [hc]; exact skew_yx x y
  have e1 : ⁅x, -x⁆ = 0 := by simp
  have e2 : ⁅x, -y⁆ = -c := by rw [lie_neg, ← hc]
  have e3 : ⁅x, s • c⁆ = s • p := by rw [lie_smul, ← hp]
  have e4 : ⁅y, -x⁆ = c := by rw [lie_neg, hyx, neg_neg]
  have e5 : ⁅y, -y⁆ = 0 := by simp
  have e6 : ⁅y, s • c⁆ = s • q := by rw [lie_smul, ← hq]
  have e7 : ⁅s • c, -x⁆ = s • p := by rw [smul_lie, lie_neg, hcx, neg_neg]
  have e8 : ⁅s • c, -y⁆ = s • q := by rw [smul_lie, lie_neg, hcy, neg_neg]
  have e9 : ⁅s • c, s • c⁆ = 0 := by simp [lie_self]
  have hexp :
      ⁅x + y + s • c, -x + -y + s • c⁆ =
        (⁅x, -x⁆ + ⁅x, -y⁆ + ⁅x, s • c⁆) +
        (⁅y, -x⁆ + ⁅y, -y⁆ + ⁅y, s • c⁆) +
        (⁅s • c, -x⁆ + ⁅s • c, -y⁆ + ⁅s • c, s • c⁆) := by
    simp only [lie_add, add_lie]
    abel
  rw [hexp, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  match_scalars <;> norm_num

theorem bracket_closed (h3 : lowerCentralSeries k L L 3 = ⊥) (x y : L) :
    ⁅closedForm (k := k) x y, closedForm (k := k) (-x) (-y)⁆ =
      ⁅x, ⁅x, y⁆⁆ + ⁅y, ⁅x, y⁆⁆ := by
  have hpos : closedForm (k := k) x y =
      (x + y + ((2 : k)⁻¹) • ⁅x, y⁆) + ((12 : k)⁻¹) • ⁅x, ⁅x, y⁆⁆ +
        (-((12 : k)⁻¹)) • ⁅y, ⁅x, y⁆⁆ := rfl
  rw [hpos, closedForm_neg]
  rw [add_central_bracket h3 (x + y + ((2 : k)⁻¹) • ⁅x, y⁆)
      (-x + -y + ((2 : k)⁻¹) • ⁅x, y⁆) (⁅x, ⁅x, y⁆⁆) (⁅y, ⁅x, y⁆⁆)
      (triple_mem_lcs2 x x y) (triple_mem_lcs2 y x y)]
  exact core_bracket x y

theorem higher_closed_zero (h3 : lowerCentralSeries k L L 3 = ⊥) (x y : L) :
    ⁅closedForm (k := k) x y, ⁅closedForm (k := k) x y, closedForm (k := k) (-x) (-y)⁆⁆ = 0 := by
  rw [bracket_closed h3]
  simp only [lie_add, lcs2_central h3 (triple_mem_lcs2 x x y),
    lcs2_central h3 (triple_mem_lcs2 y x y), add_zero]

theorem higher_closed_zero' (h3 : lowerCentralSeries k L L 3 = ⊥) (x y : L) :
    ⁅closedForm (k := k) (-x) (-y), ⁅closedForm (k := k) x y, closedForm (k := k) (-x) (-y)⁆⁆ = 0 := by
  rw [bracket_closed h3]
  simp only [lie_add, lcs2_central h3 (triple_mem_lcs2 x x y),
    lcs2_central h3 (triple_mem_lcs2 y x y), add_zero]

set_option maxHeartbeats 2000000 in
theorem grp_formula (h3 : lowerCentralSeries k L L 3 = ⊥) (x y : L) :
    closedForm (k := k) (closedForm (k := k) x y) (closedForm (k := k) (-x) (-y)) =
      ⁅x, y⁆ + ((2 : k)⁻¹) • ⁅x, ⁅x, y⁆⁆ + ((2 : k)⁻¹) • ⁅y, ⁅x, y⁆⁆ := by
  have hsum := sum_closed (k := k) x y
  have hbr := bracket_closed (k := k) h3 x y
  have hz1 := higher_closed_zero (k := k) h3 x y
  have hz2 := higher_closed_zero' (k := k) h3 x y
  have hdef : closedForm (k := k) (closedForm (k := k) x y) (closedForm (k := k) (-x) (-y)) =
      closedForm (k := k) x y + closedForm (k := k) (-x) (-y) +
        ((2 : k)⁻¹) • ⁅closedForm (k := k) x y, closedForm (k := k) (-x) (-y)⁆ +
        ((12 : k)⁻¹) •
          ⁅closedForm (k := k) x y, ⁅closedForm (k := k) x y, closedForm (k := k) (-x) (-y)⁆⁆ +
        (-((12 : k)⁻¹)) •
          ⁅closedForm (k := k) (-x) (-y), ⁅closedForm (k := k) x y, closedForm (k := k) (-x) (-y)⁆⁆ :=
    rfl
  rw [hdef, hz1, hz2, hbr, hsum]
  simp only [smul_zero, add_zero, smul_add, add_assoc]

omit [CharZero k] in
theorem sym_kills_triple [CharZero k]
    (h : ∀ x y : L, ⁅x, ⁅x, y⁆⁆ + ⁅y, ⁅x, y⁆⁆ = 0) (a b c : L) :
    ⁅a, ⁅b, c⁆⁆ = 0 := by
  have key : ∀ u v w : L, ⁅v, ⁅u, w⁆⁆ + ⁅w, ⁅u, v⁆⁆ = 0 := by
    intro u v w
    have H := h u (v + w)
    have Hv := h u v
    have Hw := h u w
    have : ⁅v, ⁅u, w⁆⁆ + ⁅w, ⁅u, v⁆⁆ =
        (⁅u, ⁅u, v + w⁆⁆ + ⁅v + w, ⁅u, v + w⁆⁆) - (⁅u, ⁅u, v⁆⁆ + ⁅v, ⁅u, v⁆⁆) -
          (⁅u, ⁅u, w⁆⁆ + ⁅w, ⁅u, w⁆⁆) := by
      simp only [lie_add, add_lie]
      abel
    rw [this, H, Hv, Hw]
    abel
  have had : ∀ u w : L, ⁅u, ⁅u, w⁆⁆ = 0 := by
    intro u w
    simpa [lie_self] using key u u w
  have hmix : ∀ u v w : L, ⁅u, ⁅v, w⁆⁆ + ⁅v, ⁅u, w⁆⁆ = 0 := by
    intro u v w
    have hz := had (u + v) w
    have hu := had u w
    have hv := had v w
    have : ⁅u, ⁅v, w⁆⁆ + ⁅v, ⁅u, w⁆⁆ =
        ⁅u + v, ⁅u + v, w⁆⁆ - ⁅u, ⁅u, w⁆⁆ - ⁅v, ⁅v, w⁆⁆ := by
      simp only [lie_add, add_lie]
      abel
    rw [this, hz, hu, hv]
    abel
  have step : ∀ u v w : L, ⁅w, ⁅u, v⁆⁆ = -((2 : k) • ⁅u, ⁅v, w⁆⁆) := by
    intro u v w
    have hsw : ⁅v, ⁅w, u⁆⁆ = ⁅u, ⁅v, w⁆⁆ := by
      have h1 := hmix u v w
      have hneg : ⁅v, ⁅u, w⁆⁆ = -⁅v, ⁅w, u⁆⁆ := by
        have huv : ⁅u, w⁆ = -⁅w, u⁆ := (lie_skew u w).symm
        simp only [huv, lie_neg]
      have h1' : ⁅u, ⁅v, w⁆⁆ - ⁅v, ⁅w, u⁆⁆ = 0 := by
        rw [sub_eq_add_neg, ← hneg]
        exact h1
      exact (eq_of_sub_eq_zero h1').symm
    have hsum0 : (2 : k) • ⁅u, ⁅v, w⁆⁆ + ⁅w, ⁅u, v⁆⁆ = 0 := by
      have hj := lie_jacobi u v w
      rw [hsw] at hj
      simpa [two_smul] using hj
    exact eq_neg_of_add_eq_zero_right hsum0
  have hswap : ⁅b, ⁅c, a⁆⁆ = ⁅a, ⁅b, c⁆⁆ := by
    have h1 := hmix a b c
    have hneg : ⁅b, ⁅a, c⁆⁆ = -⁅b, ⁅c, a⁆⁆ := by
      have hac : ⁅a, c⁆ = -⁅c, a⁆ := (lie_skew a c).symm
      simp only [hac, lie_neg]
    have h1' : ⁅a, ⁅b, c⁆⁆ - ⁅b, ⁅c, a⁆⁆ = 0 := by
      rw [sub_eq_add_neg, ← hneg]
      exact h1
    exact (eq_of_sub_eq_zero h1').symm
  have heq : ⁅a, ⁅b, c⁆⁆ = -((2 : k) • ⁅a, ⁅b, c⁆⁆) := by
    calc
      ⁅a, ⁅b, c⁆⁆ = -((2 : k) • ⁅b, ⁅c, a⁆⁆) := step b c a
      _ = -((2 : k) • ⁅a, ⁅b, c⁆⁆) := by rw [hswap]
  have hthree : (3 : k) • ⁅a, ⁅b, c⁆⁆ = 0 := by
    set v := ⁅a, ⁅b, c⁆⁆
    have hcoef : (3 : k) • v = v + (2 : k) • v := by
      have h31 : (3 : k) = (1 : k) + 2 := by norm_num
      rw [h31, add_smul, one_smul]
    rw [hcoef]
    conv_lhs => arg 1; rw [heq]
    abel
  have hinv : ⁅a, ⁅b, c⁆⁆ = ((3 : k)⁻¹) • ((3 : k) • ⁅a, ⁅b, c⁆⁆) := by
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (3 : k) ≠ 0), one_smul]
  rw [hinv, hthree, smul_zero]

omit [CharZero k] in
theorem triple_iff_lcs2 :
    (∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) ↔ lowerCentralSeries k L L 2 = ⊥ := by
  constructor
  · intro h
    rw [lowerCentralSeries_succ, ← LieModule.le_max_triv_iff_bracket_eq_bot]
    rw [lowerCentralSeries_succ, lowerCentralSeries_zero, LieSubmodule.lie_le_iff]
    intro x _ y _
    rw [LieModule.mem_maxTrivSubmodule]
    intro z
    exact h z x y
  · intro h2 x y z
    have hm : ⁅x, ⁅y, z⁆⁆ ∈ lowerCentralSeries k L L 2 := triple_mem_lcs2 x y z
    rw [h2] at hm
    exact (LieSubmodule.mem_bot (R := k) _).mp hm

omit [CharZero k] in
theorem lcs3_of_lcs2 (h2 : lowerCentralSeries k L L 2 = ⊥) :
    lowerCentralSeries k L L 3 = ⊥ := by
  have hle : lowerCentralSeries k L L 3 ≤ lowerCentralSeries k L L 2 :=
    antitone_lowerCentralSeries k L L (by omega)
  rw [h2] at hle
  exact le_bot_iff.mp hle

theorem bch_eq_closed (h : lowerCentralSeries k L L 3 = ⊥) (x y : L) :
    bch (k := k) x y = closedForm (k := k) x y := by
  simpa [bch] using bchAux_nil_eq_closed h x y

theorem grp_eq_formula (h3 : lowerCentralSeries k L L 3 = ⊥) (x y : L) :
    grpComm (k := k) x y =
      ⁅x, y⁆ + ((2 : k)⁻¹) • ⁅x, ⁅x, y⁆⁆ + ((2 : k)⁻¹) • ⁅y, ⁅x, y⁆⁆ := by
  simp only [grpComm, bch_eq_closed h3]
  exact grp_formula h3 x y

theorem iter_eq_bracket (h3 : lowerCentralSeries k L L 3 = ⊥) (x y z : L) :
    grpComm (k := k) x (grpComm (k := k) y z) = ⁅x, ⁅y, z⁆⁆ := by
  have hg := grp_eq_formula h3 y z
  set g := grpComm (k := k) y z
  have hformula := grp_eq_formula h3 x g
  have hxg : ⁅x, g⁆ = ⁅x, ⁅y, z⁆⁆ := by
    rw [hg]
    simp only [lie_add, lie_smul, lcs2_central h3 (triple_mem_lcs2 y y z),
      lcs2_central h3 (triple_mem_lcs2 z y z), smul_zero, add_zero]
  have hcent : ⁅x, g⁆ ∈ lowerCentralSeries k L L 2 := by
    rw [hxg]
    exact triple_mem_lcs2 x y z
  have hz1 : ⁅x, ⁅x, g⁆⁆ = 0 := lcs2_central h3 hcent x
  have hz2 : ⁅g, ⁅x, g⁆⁆ = 0 := lcs2_central h3 hcent g
  rw [hformula, hz1, hz2, hxg]
  simp only [smul_zero, add_zero]

theorem grp_eq_bracket_of_lcs2 (h2 : lowerCentralSeries k L L 2 = ⊥) (x y : L) :
    grpComm (k := k) x y = ⁅x, y⁆ := by
  have h3 := lcs3_of_lcs2 h2
  rw [grp_eq_formula (k := k) h3]
  have hp : ⁅x, ⁅x, y⁆⁆ = 0 := by
    have hm : ⁅x, ⁅x, y⁆⁆ ∈ lowerCentralSeries k L L 2 := triple_mem_lcs2 (k := k) x x y
    rw [h2] at hm
    exact (LieSubmodule.mem_bot (R := k) _).mp hm
  have hq : ⁅y, ⁅x, y⁆⁆ = 0 := by
    have hm : ⁅y, ⁅x, y⁆⁆ ∈ lowerCentralSeries k L L 2 := triple_mem_lcs2 (k := k) y x y
    rw [h2] at hm
    exact (LieSubmodule.mem_bot (R := k) _).mp hm
  simp only [hp, hq, smul_zero, add_zero]

theorem iter_zero_of_lcs2 (h2 : lowerCentralSeries k L L 2 = ⊥) (x y z : L) :
    grpComm (k := k) x (grpComm (k := k) y z) = 0 := by
  rw [grp_eq_bracket_of_lcs2 (k := k) h2, grp_eq_bracket_of_lcs2 (k := k) h2]
  have hm : ⁅x, ⁅y, z⁆⁆ ∈ lowerCentralSeries k L L 2 := triple_mem_lcs2 (k := k) x y z
  rw [h2] at hm
  exact (LieSubmodule.mem_bot (R := k) _).mp hm

omit [CharZero k] in
theorem lcs_stable (n : ℕ) (h : lowerCentralSeries k L L n = lowerCentralSeries k L L (n + 1))
    (m : ℕ) : lowerCentralSeries k L L (n + m) = lowerCentralSeries k L L n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hidx : n + (m + 1) = (n + m) + 1 := by omega
    rw [hidx, lowerCentralSeries_succ, ih, ← lowerCentralSeries_succ, h]

omit [CharZero k] in
theorem lcs_bot_at_length [LieRing.IsNilpotent L] :
    lowerCentralSeries k L L (LieModule.nilpotencyLength L L) = ⊥ := by
  have hs : {n : ℕ | lowerCentralSeries ℤ L L n = ⊥}.Nonempty := by
    obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent ℤ L L
    exact ⟨n, hn⟩
  apply lcs_of_lcs_int
  simpa [LieModule.nilpotencyLength] using Nat.sInf_mem hs

omit [CharZero k] in
theorem lcs_eq_bot_of_stable [LieRing.IsNilpotent L] (n : ℕ)
    (h : lowerCentralSeries k L L n = lowerCentralSeries k L L (n + 1)) :
    lowerCentralSeries k L L n = ⊥ := by
  obtain ⟨N, hN⟩ := LieModule.IsNilpotent.nilpotent k L L
  rw [← lcs_stable n h N]
  have hle : lowerCentralSeries k L L (n + N) ≤ lowerCentralSeries k L L N :=
    antitone_lowerCentralSeries k L L (Nat.le_add_left N n)
  rw [hN] at hle
  exact le_bot_iff.mp hle

variable {L' : Type*} [LieRing L'] [LieAlgebra k L']

def quotHom (I : LieIdeal k L) : L →ₗ⁅k⁆ L ⧸ I where
  toLinearMap := I.toSubmodule.mkQ
  map_lie' {x y} := LieSubmodule.Quotient.mk_bracket I x y

omit [CharZero k] in
theorem quotHom_surjective (I : LieIdeal k L) : Function.Surjective (quotHom I) := by
  intro q
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective I.toSubmodule q
  exact ⟨x, hx⟩

omit [CharZero k] in
theorem quotHom_ker (I : LieIdeal k L) : (quotHom I).ker = I := by
  ext x
  rw [LieHom.mem_ker]
  change I.toSubmodule.mkQ x = 0 ↔ x ∈ I
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

omit [CharZero k] in
theorem quot_lcs3 (I : LieIdeal k L) (hI : I = lowerCentralSeries k L L 3) :
    lowerCentralSeries k (L ⧸ I) (L ⧸ I) 3 = ⊥ := by
  rw [← LieIdeal.lowerCentralSeries_map_eq (f := quotHom I) 3 (quotHom_surjective I), ← hI,
    LieIdeal.map_eq_bot_iff, quotHom_ker]

omit [CharZero k] in
theorem map_applyAd (f : L →ₗ⁅k⁆ L') (z : L) (n : ℕ) (v : L) :
    f (applyAd z n v) = applyAd (f z) n (f v) := by
  induction n with
  | zero => simp [applyAd]
  | succ n ih => simp [applyAd, LieHom.map_lie, ih]

omit [CharZero k] in
theorem map_foldl_ad (f : L →ₗ⁅k⁆ L') (x y : L) (rest : List (ℕ × ℕ)) (start : L) :
    f (rest.foldl (fun v (p : ℕ × ℕ) => applyAd x p.1 (applyAd y p.2 v)) start) =
      rest.foldl (fun v (p : ℕ × ℕ) => applyAd (f x) p.1 (applyAd (f y) p.2 v)) (f start) := by
  induction rest generalizing start with
  | nil => simp
  | cons p rest ih => simp [List.foldl_cons, ih, map_applyAd]

def dynkinGo (x y : L) : List (ℕ × ℕ) → L
  | [] => 0
  | (r, s) :: rest =>
    rest.foldl (fun v (p : ℕ × ℕ) => applyAd x p.1 (applyAd y p.2 v))
      (if 0 < s then applyAd x r (applyAd y (s - 1) y) else applyAd x (r - 1) x)

omit [CharZero k] in
theorem map_dynkinGo (f : L →ₗ⁅k⁆ L') (x y : L) (rev : List (ℕ × ℕ)) :
    f (dynkinGo x y rev) = dynkinGo (f x) (f y) rev := by
  induction rev with
  | nil => simp [dynkinGo]
  | cons p rest _ih =>
    obtain ⟨r, s⟩ := p
    by_cases hs : 0 < s
    · simp [dynkinGo, hs, map_foldl_ad, map_applyAd]
    · simp [dynkinGo, hs, map_foldl_ad, map_applyAd]

theorem dynkinBracket_go (x y : L) (w : List (ℕ × ℕ)) :
    dynkinBracket x y w =
      match w with
      | [] => 0
      | _ =>
        match w.reverse with
        | [] => 0
        | (r, s) :: rest =>
          rest.foldl (fun v (_p : ℕ × ℕ) => applyAd x _p.1 (applyAd y _p.2 v))
            (if 0 < s then applyAd x r (applyAd y (s - 1) y) else applyAd x (r - 1) x) := by
  cases w <;> rfl

omit [CharZero k] in
theorem map_dynkinBracket (f : L →ₗ⁅k⁆ L') (x y : L) (w : List (ℕ × ℕ)) :
    f (dynkinBracket x y w) = dynkinBracket (f x) (f y) w := by
  rw [dynkinBracket_go, dynkinBracket_go]
  cases w with
  | nil => simp
  | cons a t =>
    have hgo : dynkinGo x y (a :: t).reverse =
        match (a :: t).reverse with
        | [] => (0 : L)
        | (r, s) :: rest =>
          rest.foldl (fun v (_p : ℕ × ℕ) => applyAd x _p.1 (applyAd y _p.2 v))
            (if 0 < s then applyAd x r (applyAd y (s - 1) y) else applyAd x (r - 1) x) := by
      cases (a :: t).reverse with
      | nil => rfl
      | cons hd rest =>
        obtain ⟨r, s⟩ := hd
        rfl
    have hgo' : dynkinGo (f x) (f y) (a :: t).reverse =
        match (a :: t).reverse with
        | [] => (0 : L')
        | (r, s) :: rest =>
          rest.foldl (fun v (_p : ℕ × ℕ) => applyAd (f x) _p.1 (applyAd (f y) _p.2 v))
            (if 0 < s then applyAd (f x) r (applyAd (f y) (s - 1) (f y))
              else applyAd (f x) (r - 1) (f x)) := by
      cases (a :: t).reverse with
      | nil => rfl
      | cons hd rest =>
        obtain ⟨r, s⟩ := hd
        rfl
    rw [← hgo, ← hgo']
    exact map_dynkinGo f x y ((a :: t).reverse)

theorem map_contrib (f : L →ₗ⁅k⁆ L') (x y : L) (w : List (ℕ × ℕ)) :
    f (contrib (k := k) x y w) = contrib (k := k) (f x) (f y) w := by
  simp [contrib, map_dynkinBracket, map_smul]

theorem map_words_sum (f : L →ₗ⁅k⁆ L') (x y : L) (ws : List (List (ℕ × ℕ))) :
    f ((ws.map (contrib (k := k) x y)).sum) =
      ((ws.map (contrib (k := k) (f x) (f y))).sum) := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [map_contrib, ih, map_add]

theorem map_bchAux (f : L →ₗ⁅k⁆ L') (N : ℕ) (x y : L) :
    f (bchAux (k := k) N x y) = bchAux (k := k) N (f x) (f y) := by
  unfold bchAux
  suffices ∀ ids : List ℕ,
      f ((ids.map fun i => ((wordsExact (i + 1)).map (contrib (k := k) x y)).sum).sum) =
        ((ids.map fun i => ((wordsExact (i + 1)).map (contrib (k := k) (f x) (f y))).sum).sum) by
    exact this (List.range N)
  intro ids
  induction ids with
  | nil => simp
  | cons i ids ih => simp [ih, map_words_sum, map_add]

theorem map_bch (f : L →ₗ⁅k⁆ L') [LieRing.IsNilpotent L] [LieRing.IsNilpotent L'] (x y : L) :
    f (bch (k := k) x y) = bch (k := k) (f x) (f y) := by
  let n := LieModule.nilpotencyLength L L
  let n' := LieModule.nilpotencyLength L' L'
  have hn : lowerCentralSeries k L L n = ⊥ := lcs_bot_at_length
  have hn' : lowerCentralSeries k L' L' n' = ⊥ := lcs_bot_at_length
  rw [bch, bch, map_bchAux]
  by_cases hle : n' ≤ n
  · exact bchAux_eq_of_tail hle (f x) (f y) fun d hd _ =>
      degree_sum_zero hn' d hd (f x) (f y)
  · have hle' : n ≤ n' := by omega
    have htail : ∀ d, n < d → d ≤ n' →
        ((wordsExact d).map (contrib (k := k) (f x) (f y))).sum = 0 := by
      intro d hd _
      have hz : ((wordsExact d).map (contrib (k := k) x y)).sum = 0 :=
        degree_sum_zero hn d hd x y
      have hm := map_words_sum f x y (wordsExact d)
      rw [hz, map_zero] at hm
      exact hm.symm
    exact (bchAux_eq_of_tail hle' (f x) (f y) htail).symm

theorem map_grpComm (f : L →ₗ⁅k⁆ L') [LieRing.IsNilpotent L] [LieRing.IsNilpotent L'] (x y : L) :
    f (grpComm (k := k) x y) = grpComm (k := k) (f x) (f y) := by
  simp [grpComm, map_bch, map_neg]

theorem lcs2_of_comm_eq [LieRing.IsNilpotent L]
    (h : ∀ x y : L, ⁅x, y⁆ = grpComm (k := k) x y) :
    lowerCentralSeries k L L 2 = ⊥ := by
  let I : LieIdeal k L := lowerCentralSeries k L L 3
  have hI : I = lowerCentralSeries k L L 3 := rfl
  have hsurj := quotHom_surjective I
  have : LieRing.IsNilpotent (L ⧸ I) :=
    Function.Surjective.lieAlgebra_isNilpotent (f := quotHom I) hsurj
  have h3Q : lowerCentralSeries k (L ⧸ I) (L ⧸ I) 3 = ⊥ := quot_lcs3 I hI
  have hQ : ∀ a b : L ⧸ I, ⁅a, b⁆ = grpComm (k := k) a b := by
    intro a b
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    rw [← LieHom.map_lie (quotHom I), h x y, map_grpComm (quotHom I) x y]
  have hsym : ∀ a b : L ⧸ I, ⁅a, ⁅a, b⁆⁆ + ⁅b, ⁅a, b⁆⁆ = 0 := by
    intro a b
    have heq := hQ a b
    have hzero : ((2 : k)⁻¹) • ⁅a, ⁅a, b⁆⁆ + ((2 : k)⁻¹) • ⁅b, ⁅a, b⁆⁆ = 0 := by
      have heq1 : ⁅a, b⁆ =
          ⁅a, b⁆ + ((2 : k)⁻¹) • ⁅a, ⁅a, b⁆⁆ + ((2 : k)⁻¹) • ⁅b, ⁅a, b⁆⁆ := by
        nth_rw 1 [heq]
        exact grp_eq_formula (k := k) h3Q a b
      have heq3 : ⁅a, b⁆ =
          ⁅a, b⁆ + (((2 : k)⁻¹) • ⁅a, ⁅a, b⁆⁆ + ((2 : k)⁻¹) • ⁅b, ⁅a, b⁆⁆) := by
        nth_rw 1 [heq1]
        rw [add_assoc]
      nth_rw 1 [← add_zero ⁅a, b⁆] at heq3
      exact (add_left_cancel heq3).symm
    have hmul : (2 : k) • (((2 : k)⁻¹) • ⁅a, ⁅a, b⁆⁆ + ((2 : k)⁻¹) • ⁅b, ⁅a, b⁆⁆) = 0 := by
      rw [hzero, smul_zero]
    rw [smul_add, smul_smul, smul_smul,
      mul_inv_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul, one_smul] at hmul
    exact hmul
  have htrip : ∀ a b c : L ⧸ I, ⁅a, ⁅b, c⁆⁆ = 0 :=
    fun a b c => sym_kills_triple (k := k) (L := L ⧸ I) hsym a b c
  have h2Q : lowerCentralSeries k (L ⧸ I) (L ⧸ I) 2 = ⊥ := triple_iff_lcs2.mp htrip
  have hle : lowerCentralSeries k L L 2 ≤ I := by
    rw [← quotHom_ker I, ← LieIdeal.map_eq_bot_iff (f := quotHom I),
      LieIdeal.lowerCentralSeries_map_eq 2 hsurj]
    exact h2Q
  have heq : lowerCentralSeries k L L 2 = lowerCentralSeries k L L 3 :=
    le_antisymm hle (antitone_lowerCentralSeries k L L (by omega))
  exact lcs_eq_bot_of_stable 2 heq

theorem lcs2_of_iter_zero [LieRing.IsNilpotent L]
    (h : ∀ x y z : L, grpComm (k := k) x (grpComm (k := k) y z) = 0) :
    lowerCentralSeries k L L 2 = ⊥ := by
  let I : LieIdeal k L := lowerCentralSeries k L L 3
  have hI : I = lowerCentralSeries k L L 3 := rfl
  have hsurj := quotHom_surjective I
  have : LieRing.IsNilpotent (L ⧸ I) :=
    Function.Surjective.lieAlgebra_isNilpotent (f := quotHom I) hsurj
  have h3Q : lowerCentralSeries k (L ⧸ I) (L ⧸ I) 3 = ⊥ := quot_lcs3 I hI
  have hQ : ∀ a b c : L ⧸ I, grpComm (k := k) a (grpComm (k := k) b c) = 0 := by
    intro a b c
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    obtain ⟨z, rfl⟩ := hsurj c
    have h0 := congrArg (quotHom I) (h x y z)
    rw [map_grpComm (quotHom I), map_grpComm (quotHom I), map_zero] at h0
    exact h0
  have htrip : ∀ a b c : L ⧸ I, ⁅a, ⁅b, c⁆⁆ = 0 := by
    intro a b c
    rw [← iter_eq_bracket (k := k) h3Q]
    exact hQ a b c
  have h2Q : lowerCentralSeries k (L ⧸ I) (L ⧸ I) 2 = ⊥ := triple_iff_lcs2.mp htrip
  have hle : lowerCentralSeries k L L 2 ≤ I := by
    rw [← quotHom_ker I, ← LieIdeal.map_eq_bot_iff (f := quotHom I),
      LieIdeal.lowerCentralSeries_map_eq 2 hsurj]
    exact h2Q
  have heq : lowerCentralSeries k L L 2 = lowerCentralSeries k L L 3 :=
    le_antisymm hle (antitone_lowerCentralSeries k L L (by omega))
  exact lcs_eq_bot_of_stable 2 heq

theorem equiv_three [LieRing.IsNilpotent L] :
    ((∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) ↔ (∀ x y : L, ⁅x, y⁆ = grpComm (k := k) x y)) ∧
      ((∀ x y : L, ⁅x, y⁆ = grpComm (k := k) x y) ↔
        (∀ x y z : L, grpComm (k := k) x (grpComm (k := k) y z) = 0)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h x y
    exact (grp_eq_bracket_of_lcs2 (triple_iff_lcs2.mp h) x y).symm
  · intro h
    exact triple_iff_lcs2.mpr (lcs2_of_comm_eq h)
  · intro h x y z
    exact iter_zero_of_lcs2 (lcs2_of_comm_eq h) x y z
  · intro h x y
    exact (grp_eq_bracket_of_lcs2 (lcs2_of_iter_zero h) x y).symm


end OMA.S_mo_386764

theorem OMA.solution : type_of% @OMA.S_mo_386764.main := by
  intro k _ _ _ L _ _ _ _
  exact OMA.S_mo_386764.equiv_three

