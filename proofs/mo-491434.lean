import OMAStatements.S_mo_491434

open UpperHalfPlane MatrixGroups EisensteinSeries ModularForm

namespace OMA.S_mo_491434

private noncomputable def coeff (f : M24) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n

private lemma coeff_add (f g : M24) (n : ℕ) :
    coeff (f + g) n = coeff f n + coeff g n := by
  simp only [coeff, FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, map_add]

private lemma coeff_sub (f g : M24) (n : ℕ) :
    coeff (f - g) n = coeff f n - coeff g n := by
  simp only [coeff, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub]

private lemma coeff_smul (c : ℂ) (f : M24) (n : ℕ) :
    coeff (c • f) n = c * coeff f n := by
  simp only [coeff, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_smul, smul_eq_mul]

private noncomputable def basisC : M24 :=
  (1 / 2016 : ℂ) • ModularForm.mcast (by decide) (R.pow 4)

private lemma basisS_eq :
    basisS = (1 / 65 : ℂ) • ((309 : ℂ) • basisA + basisB + basisC) := by
  rfl

private noncomputable def G24 : M24 :=
  (236364091 / 131040 : ℂ) • E (k := 24) (by decide)

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by decide +kernel

private lemma bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel

private def bernoulliTable : ℕ → ℚ
  | 1 => 1 / 2
  | 2 => 1 / 6
  | 4 => -1 / 30
  | 6 => 1 / 42
  | 8 => -1 / 30
  | 10 => 5 / 66
  | 12 => -691 / 2730
  | 14 => 7 / 6
  | 16 => -3617 / 510
  | 18 => 43867 / 798
  | 20 => -174611 / 330
  | 22 => 854513 / 138
  | 24 => -236364091 / 2730
  | 0 => 1
  | _ => 0

private lemma bernoulliTable_rec (n : ℕ) (hn : n ≤ 24) :
    bernoulliTable n = 1 - ∑ k : Fin n,
      n.choose k / (n - k + 1) * bernoulliTable k := by
  interval_cases n <;> decide +kernel

private lemma bernoulliTable_eq (n : ℕ) (hn : n ≤ 24) :
    bernoulli' n = bernoulliTable n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [bernoulli'_def', bernoulliTable_rec n hn]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [ih k k.isLt (by omega)]

private lemma bernoulli_twentyFour : bernoulli 24 = -236364091 / 2730 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulliTable_eq 24 (by decide)]
  rfl

private lemma qcoeff_Q (n : ℕ) :
    (qExpansion 1 Q).coeff n = if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℂ) := by
  rw [E_qExpansion_coeff (k := 4) _ ⟨2, rfl⟩, bernoulli_four]
  norm_num

private lemma qcoeff_R (n : ℕ) :
    (qExpansion 1 R).coeff n = if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℂ) := by
  rw [E_qExpansion_coeff (k := 6) _ ⟨3, rfl⟩, bernoulli_six]
  norm_num

private lemma coeff_G24 (n : ℕ) :
    coeff G24 n = if n = 0 then 236364091 / 131040 else (ArithmeticFunction.sigma 23 n : ℂ) := by
  rw [G24, coeff_smul, coeff, E_qExpansion_coeff (k := 24) _ ⟨12, rfl⟩,
    bernoulli_twentyFour]
  split_ifs
  · norm_num
  · norm_num
    ring

private lemma q_D :
    qExpansion 1 D = (1 / 1728 : ℂ) • ((qExpansion 1 Q) ^ 3 - (qExpansion 1 R) ^ 2) := by
  let f : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (Q.pow 3)
  let g : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (R.pow 2)
  change qExpansion 1 (((1 / 1728 : ℂ) • (f - g)) : ModularForm 𝒮ℒ 12) = _
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL _ (f - g),
    FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f g]
  simp only [f, g, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private lemma q_A : qExpansion 1 basisA = (qExpansion 1 D) ^ 2 := by
  simp only [basisA, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private lemma q_B :
    qExpansion 1 basisB = qExpansion 1 D * (qExpansion 1 R) ^ 2 := by
  simp only [basisB, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private lemma q_C :
    qExpansion 1 basisC = (1 / 2016 : ℂ) • (qExpansion 1 R) ^ 4 := by
  simp only [basisC, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

/- The two series of divisor sums have integral coefficients, including a zero constant term. -/
private def sigmaSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma k n : ℤ)

private def intSeries : PowerSeries ℤ →+* PowerSeries ℂ :=
  PowerSeries.map (Int.castRingHom ℂ)

private lemma q_Q_series :
    qExpansion 1 Q = 1 + PowerSeries.C 240 * intSeries (sigmaSeries 3) := by
  apply PowerSeries.ext
  intro n
  simp only [qcoeff_Q, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    intSeries, PowerSeries.coeff_map, sigmaSeries, PowerSeries.coeff_mk,
    Int.coe_castRingHom, Int.cast_natCast]
  split_ifs with hn
  · subst n
    simp
  · rw [zero_add]

private lemma q_R_series :
    qExpansion 1 R = 1 - PowerSeries.C 504 * intSeries (sigmaSeries 5) := by
  apply PowerSeries.ext
  intro n
  simp only [qcoeff_R, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    intSeries, PowerSeries.coeff_map, sigmaSeries, PowerSeries.coeff_mk,
    Int.coe_castRingHom, Int.cast_natCast]
  split_ifs with hn
  · subst n
    simp
  · rw [zero_sub, neg_mul]

private lemma divisor_congruence (d : ℕ) :
    (12 : ℤ) ∣ 5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
  push_cast
  generalize (d : ZMod 12) = x
  fin_cases x <;> decide +kernel

private def linearSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    ∑ d ∈ n.divisors, (5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5) / 12

private lemma q_D_linear :
    intSeries linearSeries = (1 / 12 : ℂ) •
      (PowerSeries.C 5 * intSeries (sigmaSeries 3) +
        PowerSeries.C 7 * intSeries (sigmaSeries 5)) := by
  apply PowerSeries.ext
  intro n
  have hs : (∑ d ∈ n.divisors, (5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5) / 12) * 12 =
      5 * (ArithmeticFunction.sigma 3 n : ℤ) + 7 * (ArithmeticFunction.sigma 5 n : ℤ) := by
    simp only [Finset.sum_mul, Int.ediv_mul_cancel (divisor_congruence _),
      ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum,
      Finset.sum_add_distrib]
  have hc := congrArg (fun z : ℤ => (z : ℂ)) hs
  push_cast at hc
  simp only [intSeries, PowerSeries.coeff_map, linearSeries, PowerSeries.coeff_mk,
    Int.coe_castRingHom, PowerSeries.coeff_smul, smul_eq_mul, map_add,
    PowerSeries.coeff_C_mul, sigmaSeries, Int.cast_natCast]
  push_cast
  linear_combination hc / 12

private lemma q_D_series :
    qExpansion 1 D = intSeries (linearSeries +
      PowerSeries.C 100 * sigmaSeries 3 ^ 2 +
      PowerSeries.C 8000 * sigmaSeries 3 ^ 3 -
      PowerSeries.C 147 * sigmaSeries 5 ^ 2) := by
  rw [q_D, q_Q_series, q_R_series]
  simp only [map_add, map_sub, map_mul, map_pow]
  have hC (z : ℤ) :
      intSeries (PowerSeries.C z) = PowerSeries.C (z : ℂ) :=
    PowerSeries.map_C _ _
  simp only [hC, Int.cast_ofNat, q_D_linear]
  apply smul_right_injective (M := PowerSeries ℂ) (show (1728 : ℂ) ≠ 0 by norm_num)
  simp only [smul_add, smul_sub, smul_smul]
  norm_num [PowerSeries.smul_eq_C_mul, map_ofNat]
  ring

private lemma coeff_intSeries (s : PowerSeries ℤ) (n : ℕ) :
    (intSeries s).coeff n = (s.coeff n : ℂ) := by
  simp only [intSeries, PowerSeries.coeff_map, Int.coe_castRingHom]

private lemma int_A (n : ℕ) : ∃ a : ℤ, coeff basisA n = (a : ℂ) := by
  rw [coeff, q_A, q_D_series, ← map_pow, coeff_intSeries]
  exact ⟨_, rfl⟩

private lemma int_B (n : ℕ) : ∃ b : ℤ, coeff basisB n = (b : ℂ) := by
  have hR : qExpansion 1 R =
      intSeries (1 - PowerSeries.C 504 * sigmaSeries 5) := by
    simp only [q_R_series, map_sub, map_one, map_mul, intSeries, PowerSeries.map_C,
      Int.coe_castRingHom, Int.cast_ofNat]
  rw [coeff, q_B, q_D_series, hR, ← map_pow, ← map_mul, coeff_intSeries]
  exact ⟨_, rfl⟩

private lemma q_C_series :
    qExpansion 1 basisC = PowerSeries.C (1 / 2016 : ℂ) +
      intSeries (-(sigmaSeries 5) + PowerSeries.C 756 * sigmaSeries 5 ^ 2 -
        PowerSeries.C 254016 * sigmaSeries 5 ^ 3 +
        PowerSeries.C 32006016 * sigmaSeries 5 ^ 4) := by
  rw [q_C, q_R_series]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg]
  have hC (z : ℤ) :
      intSeries (PowerSeries.C z) = PowerSeries.C (z : ℂ) :=
    PowerSeries.map_C _ _
  simp only [hC, Int.cast_ofNat]
  apply smul_right_injective (M := PowerSeries ℂ) (show (2016 : ℂ) ≠ 0 by norm_num)
  simp only [smul_add, smul_sub, smul_smul]
  simp only [PowerSeries.smul_eq_C_mul]
  rw [← map_mul (PowerSeries.C (R := ℂ)) 2016 (1 / 2016)]
  norm_num [map_ofNat]
  ring

private lemma int_C (n : ℕ) (hn : 1 ≤ n) : ∃ c : ℤ, coeff basisC n = (c : ℂ) := by
  rw [coeff, q_C_series, map_add, PowerSeries.coeff_C, if_neg (by omega), zero_add,
    coeff_intSeries]
  exact ⟨_, rfl⟩

private lemma divisors_two : (2 : ℕ).divisors = {1, 2} := by decide +kernel

private lemma divisors_three : (3 : ℕ).divisors = {1, 3} := by decide +kernel

private lemma divisors_four : (4 : ℕ).divisors = {1, 2, 4} := by decide +kernel

private lemma divisors_five : (5 : ℕ).divisors = {1, 5} := by decide +kernel

private def discriminantCoefficients : ℕ → ℂ
  | 1 => 1
  | 2 => -24
  | 3 => 252
  | 4 => -1472
  | 5 => 4830
  | _ => 0

private lemma small_D (n : ℕ) (hn : n ≤ 5) :
    (qExpansion 1 D).coeff n = discriminantCoefficients n := by
  interval_cases n <;>
    norm_num [q_D, discriminantCoefficients, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
      map_sub, smul_eq_mul, pow_succ, PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      qcoeff_Q, qcoeff_R, ArithmeticFunction.sigma_apply, Nat.divisors_one,
      divisors_two, divisors_three, divisors_four, divisors_five]

private def basisACoefficients : ℕ → ℂ
  | 2 => 1
  | 3 => -48
  | 4 => 1080
  | 5 => -15040
  | _ => 0

private lemma small_A (n : ℕ) (hn : n ≤ 5) :
    coeff basisA n = basisACoefficients n := by
  interval_cases n <;>
    norm_num [coeff, q_A, basisACoefficients, pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      small_D, discriminantCoefficients]

private def basisBCoefficients : ℕ → ℂ
  | 1 => 1
  | 2 => -1032
  | 3 => 245196
  | 4 => 10965568
  | 5 => 60177390
  | _ => 0

private lemma small_B (n : ℕ) (hn : n ≤ 5) :
    coeff basisB n = basisBCoefficients n := by
  interval_cases n <;>
    norm_num [coeff, q_B, basisBCoefficients, pow_two, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      small_D, discriminantCoefficients, qcoeff_R, ArithmeticFunction.sigma_apply,
      Nat.divisors_one, divisors_two, divisors_three, divisors_four, divisors_five]

private noncomputable def basisCCoefficients : ℕ → ℂ
  | 0 => 1 / 2016
  | 1 => -1
  | 2 => 723
  | 3 => -204364
  | 4 => 8049587
  | 5 => 3222753810
  | _ => 0

set_option maxHeartbeats 1000000 in
private lemma small_C (n : ℕ) (hn : n ≤ 5) :
    coeff basisC n = basisCCoefficients n := by
  interval_cases n <;>
    norm_num [coeff, q_C, basisCCoefficients, PowerSeries.coeff_smul, smul_eq_mul, pow_succ,
      PowerSeries.coeff_mul, PowerSeries.coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, qcoeff_R, ArithmeticFunction.sigma_apply,
      Nat.divisors_one, divisors_two, divisors_three, divisors_four, divisors_five]

private noncomputable def basisSCoefficients : ℕ → ℂ
  | 0 => 1 / 131040
  | 3 => 400
  | 4 => 297675
  | 5 => 50435136
  | _ => 0

private lemma small_S (n : ℕ) (hn : n ≤ 5) :
    coeff basisS n = basisSCoefficients n := by
  rw [basisS_eq, coeff_smul, coeff_add, coeff_add, coeff_smul, small_A n hn, small_B n hn,
    small_C n hn]
  interval_cases n <;>
    norm_num [basisACoefficients, basisBCoefficients, basisCCoefficients, basisSCoefficients]

private noncomputable def spanForm (a b s : ℂ) : M24 :=
  a • basisA + b • basisB + s • basisS

private lemma coeff_span (a b s : ℂ) (n : ℕ) :
    coeff (spanForm a b s) n = a * coeff basisA n + b * coeff basisB n + s * coeff basisS n := by
  simp only [spanForm, coeff_add, coeff_smul]

private lemma eq_of_first_three (f g : M24) (h0 : coeff f 0 = coeff g 0)
    (h1 : coeff f 1 = coeff g 1) (h2 : coeff f 2 = coeff g 2) : f = g := by
  apply sub_eq_zero.mp
  apply ModularForm.sturm_bound_levelOne
  change (2 : ℕ∞) < (qExpansion 1 (f - g)).order
  refine lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) (PowerSeries.le_order _ _ ?_)
  intro n hn
  have hn' : n < 3 := by exact_mod_cast hn
  change coeff (f - g) n = 0
  rw [coeff_sub, sub_eq_zero]
  interval_cases n <;> assumption

private lemma G24_eq : G24 = spanForm 8389641 1 236364091 := by
  apply eq_of_first_three <;>
    norm_num [coeff_G24, coeff_span, small_A, small_B, small_S, basisACoefficients,
      basisBCoefficients, basisSCoefficients, ArithmeticFunction.sigma_apply,
      Nat.divisors_one, divisors_two]

private lemma int_S (n : ℕ) (hn : 1 ≤ n) : ∃ s : ℤ, coeff basisS n = (s : ℂ) := by
  obtain ⟨a, ha⟩ := int_A n
  obtain ⟨b, hb⟩ := int_B n
  obtain ⟨c, hc⟩ := int_C n hn
  have hG := congrArg (fun f => coeff f n) G24_eq
  rw [coeff_G24, if_neg (by omega), coeff_span, ha, hb] at hG
  have hS := congrArg (fun f => coeff f n) basisS_eq
  rw [coeff_smul, coeff_add, coeff_add, coeff_smul, ha, hb, hc] at hS
  refine ⟨46 * ((ArithmeticFunction.sigma 23 n : ℤ) - 8389641 * a - b) - 167273049 * (309 * a + b + c), ?_⟩
  push_cast
  linear_combination -46 * hG - 167273049 * 65 * hS

private lemma reconstruct (f : M24) :
    f = spanForm (coeff f 2 + 1032 * coeff f 1) (coeff f 1) (131040 * coeff f 0) := by
  apply eq_of_first_three <;>
    norm_num [coeff_span, small_A, small_B, small_S, basisACoefficients,
      basisBCoefficients, basisSCoefficients] <;> ring

private lemma coeff_combination (z : ℤ × ℤ × ℤ) (n : ℕ) :
    coeff (combination z) n =
      (z.1 : ℂ) * coeff basisA n + (z.2.1 : ℂ) * coeff basisB n +
        (z.2.2 : ℂ) * coeff basisS n :=
  coeff_span _ _ _ _

private lemma combination_injective : Function.Injective combination := by
  intro x y h
  have h0 := congrArg (fun f => coeff f 0) h
  have h1 := congrArg (fun f => coeff f 1) h
  have h2 := congrArg (fun f => coeff f 2) h
  simp only [coeff_combination] at h0 h1 h2
  norm_num [small_A, small_B, small_S, basisACoefficients, basisBCoefficients,
    basisSCoefficients] at h0 h1 h2
  have hb : (x.2.1 : ℂ) = (y.2.1 : ℂ) := by exact_mod_cast h1
  have ha : (x.1 : ℂ) = (y.1 : ℂ) := by linear_combination h2 + 1032 * hb
  exact Prod.ext (by exact_mod_cast ha)
    (Prod.ext (by exact_mod_cast hb) (by exact_mod_cast h0))

private lemma lattice_coordinates (f : M24)
    (h : ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, coeff f n = (z : ℂ)) :
    ∃ z : ℤ × ℤ × ℤ, f = combination z := by
  obtain ⟨z1, hz1⟩ := h 1 (by decide)
  obtain ⟨z2, hz2⟩ := h 2 (by decide)
  let a : ℤ := z2 + 1032 * z1
  let s : ℂ := 131040 * coeff f 0
  have hf : f = spanForm (a : ℂ) (z1 : ℂ) s := by
    simpa only [a, s, hz1, hz2, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using reconstruct f
  have hsInt (n : ℕ) (hn : 1 ≤ n) :
      ∃ z : ℤ, s * coeff basisS n = (z : ℂ) := by
    obtain ⟨u, hu⟩ := h n hn
    obtain ⟨v, hv⟩ := int_A n
    obtain ⟨w, hw⟩ := int_B n
    have hk := congrArg (fun g => coeff g n) hf
    change coeff f n = coeff (spanForm (a : ℂ) (z1 : ℂ) s) n at hk
    rw [coeff_span, hu, hv, hw] at hk
    refine ⟨u - a * v - z1 * w, ?_⟩
    push_cast
    linear_combination -hk
  obtain ⟨u, hu⟩ := hsInt 3 (by decide)
  obtain ⟨v, hv⟩ := hsInt 4 (by decide)
  obtain ⟨w, hw⟩ := hsInt 5 (by decide)
  norm_num [small_S, basisSCoefficients] at hu hv hw
  let z : ℤ := 846790 * u + 387 * v - 9 * w
  have hz : s = (z : ℂ) := by
    dsimp only [z]
    push_cast
    linear_combination 846790 * hu + 387 * hv - 9 * hw
  refine ⟨(a, z1, z), ?_⟩
  change f = spanForm (a : ℂ) (z1 : ℂ) (z : ℂ)
  rwa [← hz]

private lemma combination_integral (z : ℤ × ℤ × ℤ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ w : ℤ, coeff (combination z) n = (w : ℂ) := by
  obtain ⟨a, ha⟩ := int_A n
  obtain ⟨b, hb⟩ := int_B n
  obtain ⟨s, hs⟩ := int_S n hn
  exact ⟨z.1 * a + z.2.1 * b + z.2.2 * s, by
    rw [coeff_combination, ha, hb, hs]
    push_cast
    rfl⟩

end OMA.S_mo_491434

open OMA.S_mo_491434

theorem OMA.solution : type_of% @OMA.S_mo_491434.main := by
  intro f
  constructor
  · intro h
    obtain ⟨z, hz⟩ := lattice_coordinates f h
    exact ⟨z, hz, fun w hw => combination_injective (hw.symm.trans hz)⟩
  · rintro ⟨z, rfl, _⟩
    exact combination_integral z
