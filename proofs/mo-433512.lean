import OMAStatements.S_mo_433512

/-!
Proof of the affirmative answer to MathOverflow 433512, following the reduction in the comments of Steven Clark:
`ζ(s) → 1`, so `1/(2ζ(s) - 1) → 1`; the terms `π(n/i)/i^s` (`i ≥ 2`) tend to `0`; and
`e_s(i)/i^s = ∑_{q ∣ i} ((1/i)^{s/2} - (q/i)^{s/2})^2`, where only the pair `q = i` (that is, `i` prime) survives,
with limit `1`. So the sum tends to the number of primes in `[2, n]`, which is `π(n)`.
-/

open Filter Topology

namespace OMA.P_mo_433512

open OMA.S_mo_433512

/-- `ζ(s) → 1` as the real number `s` tends to `+∞` (the L-series of `1` tends to its first coefficient). -/
lemma zeta_tendsto_one : Tendsto (fun s : ℝ => riemannZeta (s : ℂ)) atTop (𝓝 1) := by
  have ha : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < ⊤ := by
    rw [LSeries.abscissaOfAbsConv_one]; exact EReal.coe_lt_top 1
  have h := LSeries.tendsto_atTop ha
  simp only [Pi.one_apply] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact LSeries_one_eq_riemannZeta (by simpa using hx)

lemma zeta_re_tendsto_one : Tendsto (fun s : ℝ => (riemannZeta (s : ℂ)).re) atTop (𝓝 1) := by
  have := (Complex.continuous_re.tendsto 1).comp zeta_tendsto_one
  rw [Complex.one_re] at this
  exact this

/-- `1/(2ζ(s) - 1) → 1`. -/
lemma denom_tendsto :
    Tendsto (fun s : ℝ => 1 / (2 * (riemannZeta (s : ℂ)).re - 1)) atTop (𝓝 1) := by
  have h := ((zeta_re_tendsto_one.const_mul 2).sub_const 1).inv₀ (by norm_num : (2:ℝ) * 1 - 1 ≠ 0)
  have e1 : ((2:ℝ) * 1 - 1)⁻¹ = 1 := by norm_num
  rw [e1] at h
  simpa only [one_div] using h

lemma half_tendsto : Tendsto (fun s : ℝ => s / 2) atTop atTop :=
  tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)

/-- The contribution of one prime divisor `q` of `i` to `e_s(i)/i^s`. -/
lemma term_eq (i q : ℕ) (hi : 2 ≤ i) (s : ℝ) :
    1 / (i : ℝ) ^ s * (1 - (q : ℝ) ^ (s / 2)) ^ 2
      = ((1 / (i : ℝ)) ^ (s / 2) - ((q : ℝ) / i) ^ (s / 2)) ^ 2 := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hsq : (i : ℝ) ^ s = ((i : ℝ) ^ (s / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hi0.le]
    congr 1; push_cast; ring
  have ha : 0 < (i : ℝ) ^ (s / 2) := Real.rpow_pos_of_pos hi0 _
  rw [hsq, Real.div_rpow zero_le_one hi0.le, Real.one_rpow, Real.div_rpow hq0 hi0.le]
  field_simp

/-- That contribution tends to `1` if `q = i` and to `0` if `q < i`. -/
lemma term_tendsto (i q : ℕ) (hi : 2 ≤ i) (hq : q ∈ i.primeFactors) :
    Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * (1 - (q : ℝ) ^ (s / 2)) ^ 2) atTop
      (𝓝 (if q = i then 1 else 0)) := by
  have hi1 : (1 : ℝ) < i := by exact_mod_cast (by omega : 1 < i)
  have hi0 : (0 : ℝ) < i := by linarith
  have hqle : q ≤ i := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
  simp_rw [term_eq i q hi]
  have h1 : Tendsto (fun s : ℝ => (1 / (i : ℝ)) ^ (s / 2)) atTop (𝓝 0) := by
    refine (tendsto_rpow_atTop_of_base_lt_one (1 / (i : ℝ)) ?_ ?_).comp half_tendsto
    · have : (0 : ℝ) < 1 / i := by positivity
      linarith
    · rw [div_lt_one hi0]; exact hi1
  by_cases hqi : q = i
  · subst hqi
    rw [if_pos rfl]
    simp_rw [div_self hi0.ne', Real.one_rpow]
    have := (h1.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
    convert this using 2
    norm_num
  · have hlt : q < i := lt_of_le_of_ne hqle hqi
    have h2 : Tendsto (fun s : ℝ => ((q : ℝ) / i) ^ (s / 2)) atTop (𝓝 0) := by
      refine (tendsto_rpow_atTop_of_base_lt_one ((q : ℝ) / i) ?_ ?_).comp half_tendsto
      · have : (0 : ℝ) ≤ (q : ℝ) / i := by positivity
        linarith
      · rw [div_lt_one hi0]; exact_mod_cast hlt
    rw [if_neg hqi]
    have := (h1.sub h2).pow 2
    simpa using this

/-- `1/i^s → 0` for `i ≥ 2`. -/
lemma inv_pow_tendsto (i : ℕ) (hi : 2 ≤ i) :
    Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s) atTop (𝓝 0) := by
  have hi1 : (1 : ℝ) < i := by exact_mod_cast (by omega : 1 < i)
  have := (tendsto_rpow_atTop_of_base_gt_one (i : ℝ) hi1).inv_tendsto_atTop
  simp only [one_div]
  exact this

/-- The `i`-th summand tends to `1` if `i` is prime and to `0` otherwise. -/
lemma summand_tendsto (n i : ℕ) (hi : 2 ≤ i) :
    Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * ((Nat.primeCounting (n / i) : ℝ) + e s i)) atTop
      (𝓝 (if i.Prime then 1 else 0)) := by
  have hsplit : (fun s : ℝ => 1 / (i : ℝ) ^ s * ((Nat.primeCounting (n / i) : ℝ) + e s i))
      = fun s : ℝ => 1 / (i : ℝ) ^ s * (Nat.primeCounting (n / i) : ℝ)
          + ∑ q ∈ i.primeFactors, 1 / (i : ℝ) ^ s * (1 - (q : ℝ) ^ (s / 2)) ^ 2 := by
    funext s; rw [mul_add, e, Finset.mul_sum]
  rw [hsplit]
  have hA : Tendsto (fun s : ℝ => 1 / (i : ℝ) ^ s * (Nat.primeCounting (n / i) : ℝ)) atTop (𝓝 0) := by
    simpa using (inv_pow_tendsto i hi).mul_const (Nat.primeCounting (n / i) : ℝ)
  have hB := tendsto_finsetSum i.primeFactors (fun q hq => term_tendsto i q hi hq)
  have hval : (∑ q ∈ i.primeFactors, (if q = i then (1 : ℝ) else 0)) = if i.Prime then 1 else 0 := by
    rw [Finset.sum_ite_eq']
    have hi0 : i ≠ 0 := by omega
    simp [Nat.mem_primeFactors, hi0]
  rw [hval] at hB
  simpa using hA.add hB

end OMA.P_mo_433512

theorem OMA.solution : type_of% @OMA.S_mo_433512.main := by
  intro n _
  have hsum := tendsto_finsetSum (Finset.Icc 2 n)
    (fun i hi => OMA.P_mo_433512.summand_tendsto n i (Finset.mem_Icc.mp hi).1)
  have hval : (∑ i ∈ Finset.Icc 2 n, (if i.Prime then (1 : ℝ) else 0)) = (Nat.primeCounting n : ℝ) := by
    rw [Finset.sum_boole, ← Nat.primesLE_eq_filter_Icc_two, Nat.primesLE_card_eq_primeCounting]
  rw [hval] at hsum
  simpa using OMA.P_mo_433512.denom_tendsto.mul hsum
