import OMAStatements.S_mo_449763

/-!
Proof for MathOverflow 449763: there are a `1`-periodic `g ∈ L_1([0,1]) \ L_∞([0,1])` and an
`f ∈ L_1(ℝ)` with every `t ↦ f(t) g(λ t)` (`λ > 0`) integrable, such that
`∫_0^∞ f(t) g(λ t) dt` has no finite limit as `λ → ∞`.

* `g x = (fract x - 1/2)^(-1/2)` if `fract x > 1/2`, and `0` otherwise.
* `f = ∑ₙ q_n^4 · 1_{J n}` with `q_n = 2^(n+1)` and `J n = (1/(2 q_n), 1/(2 q_n) + 1/q_n^5)`;
  the mass of spike `n` is `1/q_n`, so `∫ f = 1`.
* For a fixed `λ > 0`, `g(λ t) = 0` for `0 < t ≤ 1/(2λ)`, and `f` is bounded on `[1/(2λ), ∞)`,
  so `|f(t) g(λ t)| ≤ C |g(λ t)|` on `(0, 1]` and the product is integrable.
* At `λ = q_k`, `λ t ∈ (1/2, 1/2 + 1/q_k^4)` on `J k`, so `g(λ t) ≥ q_k^2`, `f ≥ q_k^4` there, and
  the integral is at least `q_k^6 · |J k| = q_k → ∞`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace OMA.W_mo_449763

/-- The periodic witness `g`: a one-sided singularity `(x - 1/2)^(-1/2)` just right of `1/2`. -/
noncomputable def gW (x : ℝ) : ℝ :=
  if 1 / 2 < Int.fract x then (Int.fract x - 1 / 2) ^ (-(1 / 2 : ℝ)) else 0

lemma gW_periodic : Function.Periodic gW 1 := by
  intro x
  simp only [gW, Int.fract_add_one]

lemma gW_nonneg (x : ℝ) : 0 ≤ gW x := by
  unfold gW
  split_ifs with h
  · exact Real.rpow_nonneg (by linarith) _
  · exact le_rfl

lemma gW_measurable : Measurable gW := by
  unfold gW
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_const measurable_fract
  · exact (measurable_fract.sub_const _).pow_const _

lemma gW_eq_zero {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : gW x = 0 := by
  have hx : Int.fract x = x := Int.fract_eq_self.mpr ⟨h0, by linarith⟩
  rw [gW, hx, if_neg (not_lt.mpr h1)]

/-- For `0 < y ≤ 1 / Q ^ 4` (with `Q > 0`), `Q ^ 2 ≤ y ^ (-1/2)`. -/
lemma le_rpow_neg_half {Q y : ℝ} (hQ : 0 < Q) (hy : 0 < y) (hyQ : y ≤ 1 / Q ^ 4) :
    Q ^ 2 ≤ y ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 : Real.sqrt y ≤ 1 / Q ^ 2 := by
    have : 1 / Q ^ 4 = (1 / Q ^ 2) ^ 2 := by ring
    rw [this] at hyQ
    calc Real.sqrt y ≤ Real.sqrt ((1 / Q ^ 2) ^ 2) := Real.sqrt_le_sqrt hyQ
      _ = 1 / Q ^ 2 := Real.sqrt_sq (by positivity)
  rw [le_inv_comm₀ (by positivity) hs]
  simpa [one_div] using h1

lemma gW_lower {Q x : ℝ} (hQ : 2 ≤ Q) (hx1 : 1 / 2 < x) (hx2 : x < 1 / 2 + 1 / Q ^ 4) :
    Q ^ 2 ≤ gW x := by
  have hQ0 : 0 < Q := by linarith
  have hQ4 : 1 / Q ^ 4 ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hQ 4]
  have hfx : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  simp only [gW, hfx, if_pos hx1]
  exact le_rpow_neg_half hQ0 (by linarith) (by linarith)

lemma gW_intervalIntegrable_01 : IntervalIntegrable gW volume 0 1 := by
  have h1 : IntervalIntegrable gW volume 0 (1 / 2) := by
    have h0 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 (1 / 2) :=
      intervalIntegrable_const
    refine (intervalIntegrable_congr ?_).mp h0
    rw [uIoc_of_le (by norm_num)]
    intro x hx
    exact (gW_eq_zero hx.1.le hx.2).symm
  have h2 : IntervalIntegrable gW volume (1 / 2) 1 := by
    have hr : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hs : IntervalIntegrable (fun x : ℝ => (x - 1 / 2) ^ (-(1 / 2 : ℝ))) volume
        (0 + 1 / 2) (1 / 2 + 1 / 2) := hr.comp_sub_right (1 / 2)
    norm_num at hs
    refine hs.mono_fun' gW_measurable.aestronglyMeasurable ?_
    rw [uIoc_of_le (by norm_num)]
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (gW_nonneg x)]
    rcases eq_or_lt_of_le hx.2 with h | h
    · subst h
      simp only [gW, Int.fract_one]
      norm_num
      exact Real.rpow_nonneg (by norm_num) _
    · have hfx : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith [hx.1], h⟩
      simp only [gW, hfx, if_pos hx.1]
      exact le_rfl
  exact h1.trans h2

lemma gW_intervalIntegrable (a b : ℝ) : IntervalIntegrable gW volume a b :=
  gW_periodic.intervalIntegrable₀ one_ne_zero gW_intervalIntegrable_01 a b

lemma gW_integrableOn : IntegrableOn gW (Icc 0 1) volume :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp gW_intervalIntegrable_01

lemma gW_not_memLp : ¬ MemLp gW ⊤ (volume.restrict (Icc 0 1)) := by
  intro h
  have hlt : eLpNormEssSup gW (volume.restrict (Icc 0 1)) < ⊤ := by
    have := h.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top] at this
  obtain ⟨C, hC⟩ := (eLpNormEssSup_lt_top_iff_isBoundedUnder).mp hlt
  -- hC : ∀ᶠ x in ae _, ‖gW x‖₊ ≤ C
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C : ℝ) (by norm_num : (1 : ℝ) < 2)
  set Q : ℝ := 2 ^ (n + 1) with hQdef
  have hQ2 : 2 ≤ Q := by
    rw [hQdef, pow_succ]
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hCQ : (C : ℝ) < Q := by
    rw [hQdef, pow_succ]
    have : (0 : ℝ) < 2 ^ n := by positivity
    linarith
  have hQ4 : 1 / Q ^ 4 ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hQ2 4]
  set S : Set ℝ := Ioo (1 / 2) (1 / 2 + 1 / Q ^ 4) with hS
  have hSsub : S ⊆ Icc 0 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbad : ∀ x ∈ S, ¬ (‖gW x‖₊ ≤ C) := by
    intro x hx hle
    have h1 : Q ^ 2 ≤ gW x := gW_lower hQ2 hx.1 hx.2
    have h2 : (‖gW x‖₊ : ℝ) ≤ C := by exact_mod_cast hle
    rw [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (gW_nonneg x)] at h2
    nlinarith
  have hC' : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖gW x‖₊ ≤ C := Filter.eventually_map.mp hC
  have hzero : volume.restrict (Icc 0 1) S = 0 := by
    rw [ae_iff] at hC'
    exact measure_mono_null (fun x hx => hbad x hx) hC'
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hSsub, hS, Real.volume_Ioo]
    at hzero
  have : (0 : ℝ) < 1 / 2 + 1 / Q ^ 4 - 1 / 2 := by
    have : 0 < 1 / Q ^ 4 := by positivity
    linarith
  rw [ENNReal.ofReal_eq_zero] at hzero
  linarith

/-- `q n = 2^(n+1)`: spike `n` of `f` resonates with the singularity of `g` at the dilation
`λ = q n`. -/
noncomputable def q (n : ℕ) : ℝ := 2 ^ (n + 1)

lemma q_pos (n : ℕ) : 0 < q n := by unfold q; positivity

lemma q_two_le (n : ℕ) : 2 ≤ q n := by
  unfold q
  rw [pow_succ]
  have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  linarith

/-- Spike `n` of `f`: the interval `(1/(2 q), 1/(2 q) + 1/q^5)` with `q = q n`. -/
def J (n : ℕ) : Set ℝ := Ioo (1 / (2 * q n)) (1 / (2 * q n) + 1 / q n ^ 5)

lemma J_measurableSet (n : ℕ) : MeasurableSet (J n) := measurableSet_Ioo

lemma J_subset (n : ℕ) : J n ⊆ Ioo 0 (1 / q n) := by
  intro t ht
  have hq := q_two_le n
  have hq0 := q_pos n
  have hpos : (0 : ℝ) < 1 / (2 * q n) := by positivity
  refine ⟨lt_trans hpos ht.1, lt_of_lt_of_le ht.2 ?_⟩
  have h4 : (2 : ℝ) ≤ q n ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq 4
    norm_num at this
    linarith
  have h5 : 1 / q n ^ 5 ≤ 1 / (2 * q n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : q n ^ 5 = q n * q n ^ 4 := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h4 hq0.le]
  have : 1 / (2 * q n) + 1 / (2 * q n) = 1 / q n := by field_simp; ring
  linarith

/-- The spike sum `∑ₙ q_n^4 · 1_{J n}` in `ℝ≥0∞` (spikes may overlap; nothing below needs
disjointness). -/
noncomputable def FW (t : ℝ) : ℝ≥0∞ :=
  ∑' n, (J n).indicator (fun _ => ENNReal.ofReal (q n ^ 4)) t

/-- The witness `f`. -/
noncomputable def fW (t : ℝ) : ℝ := (FW t).toReal

lemma FW_measurable : Measurable FW :=
  Measurable.tsum (fun n => measurable_const.indicator (J_measurableSet n))

lemma fW_measurable : Measurable fW := FW_measurable.ennreal_toReal

lemma fW_nonneg (t : ℝ) : 0 ≤ fW t := ENNReal.toReal_nonneg

lemma term_eq_zero {n : ℕ} {t : ℝ} (h : t ≤ 0 ∨ 1 / q n ≤ t) :
    (J n).indicator (fun _ => ENNReal.ofReal (q n ^ 4)) t = 0 := by
  apply indicator_of_notMem
  intro ht
  have := J_subset n ht
  rcases h with h | h
  · linarith [this.1]
  · linarith [this.2]

lemma FW_le_sum {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ t, ε ≤ t →
    FW t ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (q n ^ 4) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, fun t ht => ?_⟩
  have hzero : ∀ n ∉ Finset.range N,
      (J n).indicator (fun _ => ENNReal.ofReal (q n ^ 4)) t = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    apply term_eq_zero
    right
    have h1 : (2 : ℝ) ^ N ≤ q n := by
      unfold q
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : 1 / q n ≤ 1 / (2 : ℝ) ^ N := one_div_le_one_div_of_le (by positivity) h1
    have h3 : 1 / (2 : ℝ) ^ N < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hN
      linarith
    linarith
  rw [FW, tsum_eq_sum hzero]
  exact Finset.sum_le_sum (fun n _ => indicator_le_self _ _ t)

lemma FW_ne_top (t : ℝ) : FW t ≠ ⊤ := by
  rcases le_or_gt t 0 with ht | ht
  · have : FW t = 0 := by
      rw [FW]
      exact (tsum_congr (fun n => term_eq_zero (Or.inl ht))).trans tsum_zero
    rw [this]
    exact ENNReal.zero_ne_top
  · obtain ⟨N, hN⟩ := FW_le_sum ht
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr (fun n _ => ENNReal.ofReal_ne_top))
      (hN t le_rfl)

lemma fW_bdd {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ t, ε ≤ t → fW t ≤ C := by
  obtain ⟨N, hN⟩ := FW_le_sum hε
  refine ⟨(∑ n ∈ Finset.range N, ENNReal.ofReal (q n ^ 4)).toReal, fun t ht => ?_⟩
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun n _ => ENNReal.ofReal_ne_top)) (hN t ht)

lemma fW_lower {k : ℕ} {t : ℝ} (ht : t ∈ J k) : q k ^ 4 ≤ fW t := by
  have h1 : ENNReal.ofReal (q k ^ 4) ≤ FW t := by
    have := ENNReal.le_tsum (f := fun n => (J n).indicator (fun _ => ENNReal.ofReal (q n ^ 4)) t) k
    rw [indicator_of_mem ht] at this
    exact this
  have h2 := ENNReal.toReal_mono (FW_ne_top t) h1
  rwa [ENNReal.toReal_ofReal (by positivity)] at h2

lemma fW_eq_zero {t : ℝ} (ht : t ∉ Ioo 0 1) : fW t = 0 := by
  have : FW t = 0 := by
    rw [FW]
    refine (tsum_congr (fun n => ?_)).trans tsum_zero
    apply indicator_of_notMem
    intro hJ
    have h := J_subset n hJ
    have hq : 1 / q n ≤ 1 := by
      rw [div_le_one (q_pos n)]
      linarith [q_two_le n]
    exact ht ⟨h.1, lt_of_lt_of_le h.2 hq⟩
  rw [fW, this]
  rfl

lemma FW_lintegral : ∫⁻ t, FW t ≠ ⊤ := by
  unfold FW
  rw [lintegral_tsum (fun n => (measurable_const.indicator (J_measurableSet n)).aemeasurable)]
  have h : ∀ n, ∫⁻ t, (J n).indicator (fun _ => ENNReal.ofReal (q n ^ 4)) t =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
    intro n
    rw [lintegral_indicator_const (J_measurableSet n), J, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hq0 := q_pos n
    have e0 : 1 / (2 * q n) + 1 / q n ^ 5 - 1 / (2 * q n) = 1 / q n ^ 5 := by ring
    have e1 : q n ^ 4 * (1 / q n ^ 5) = 1 / q n := by field_simp
    rw [e0, e1, q, one_div_pow]
  simp_rw [h]
  have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr summable_geometric_two
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  exact ENNReal.ofReal_ne_top

lemma fW_integrable : Integrable fW volume :=
  integrable_toReal_of_lintegral_ne_top FW_measurable.aemeasurable FW_lintegral

lemma gW_dil_integrableOn {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t => gW (lam * t)) (Ioc 0 1) volume := by
  have h := (gW_intervalIntegrable 0 lam).comp_mul_left (c := lam)
  rw [zero_div, div_self hlam.ne'] at h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h

lemma prod_integrable {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun t => fW t * gW (lam * t)) volume := by
  obtain ⟨C, hC⟩ := fW_bdd (ε := 1 / (2 * lam)) (by positivity)
  have hmeas : Measurable (fun t => fW t * gW (lam * t)) :=
    fW_measurable.mul (gW_measurable.comp (measurable_const_mul lam))
  have hon : IntegrableOn (fun t => fW t * gW (lam * t)) (Ioc 0 1) volume := by
    refine Integrable.mono' ((gW_dil_integrableOn hlam).const_mul C)
      hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fW_nonneg t) (gW_nonneg _))]
    rcases lt_or_ge t (1 / (2 * lam)) with h | h
    · have hlt : lam * t ≤ 1 / 2 := by
        rw [lt_div_iff₀ (by positivity)] at h
        nlinarith
      rw [gW_eq_zero (mul_pos hlam ht.1).le hlt]
      simp
    · exact mul_le_mul_of_nonneg_right (hC t h) (gW_nonneg _)
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hon
  intro t ht
  by_contra hcon
  apply ht
  have : t ∉ Ioo 0 1 := fun h => hcon ⟨h.1, h.2.le⟩
  simp [fW_eq_zero this]

/-- Along the dilations `λ = q k`, the half-line integral is at least `q k`. -/
lemma A_lower (k : ℕ) :
    q k ≤ ∫ t in Ioi (0 : ℝ), fW t * gW (q k * t) := by
  have hq0 := q_pos k
  have hq2 := q_two_le k
  have hint := prod_integrable hq0
  have hJmeas : MeasurableSet (J k) := J_measurableSet k
  have hJsub : J k ⊆ Ioi 0 := fun t ht => (J_subset k ht).1
  have step1 : ∫ t in J k, fW t * gW (q k * t) ≤ ∫ t in Ioi (0 : ℝ), fW t * gW (q k * t) :=
    setIntegral_mono_set hint.integrableOn
      (ae_of_all _ (fun t => mul_nonneg (fW_nonneg t) (gW_nonneg _))) hJsub.eventuallyLE
  have hvol : volume (J k) ≠ ⊤ := by
    rw [J, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have step2 : ∫ _ in J k, (q k ^ 6 : ℝ) ≤ ∫ t in J k, fW t * gW (q k * t) := by
    refine setIntegral_mono_on (integrableOn_const hvol) hint.integrableOn hJmeas
      (fun t ht => ?_)
    have h1 := fW_lower ht
    have hx1 : 1 / 2 < q k * t := by
      have := ht.1
      rw [div_lt_iff₀ (by positivity)] at this
      nlinarith
    have hx2 : q k * t < 1 / 2 + 1 / q k ^ 4 := by
      have := ht.2
      have e : q k * (1 / (2 * q k) + 1 / q k ^ 5) = 1 / 2 + 1 / q k ^ 4 := by
        field_simp
      rw [← e]
      exact mul_lt_mul_of_pos_left this hq0
    have h2 := gW_lower hq2 hx1 hx2
    calc (q k ^ 6 : ℝ) = q k ^ 4 * q k ^ 2 := by ring
      _ ≤ fW t * gW (q k * t) := mul_le_mul h1 h2 (by positivity) (fW_nonneg t)
  have step3 : ∫ _ in J k, (q k ^ 6 : ℝ) = q k := by
    rw [setIntegral_const, J, Real.volume_real_Ioo, smul_eq_mul]
    have e0 : 1 / (2 * q k) + 1 / q k ^ 5 - 1 / (2 * q k) = 1 / q k ^ 5 := by ring
    rw [e0, max_eq_left (by positivity)]
    field_simp
  linarith

lemma q_tendsto : Tendsto q atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)

end OMA.W_mo_449763

open OMA.W_mo_449763 in
theorem OMA.solution : type_of% @OMA.S_mo_449763.main := by
  refine ⟨gW, fW, gW_measurable.nullMeasurable, fW_measurable.nullMeasurable, gW_periodic,
    gW_integrableOn, gW_not_memLp, fW_integrable, fun lam hlam => prod_integrable hlam,
    Or.inl ?_⟩
  rintro ⟨L, hL⟩
  have h1 := hL.comp q_tendsto
  have h2 : Tendsto (OMA.S_mo_449763.halfLineDilationIntegral fW gW ∘ q) atTop atTop :=
    tendsto_atTop_mono (fun k => A_lower k) q_tendsto
  exact not_tendsto_atTop_of_tendsto_nhds h1 h2
