import OMAStatements.S_mo_488192

open Filter MeasureTheory Set Complex
open scoped Topology Real ComplexConjugate
open OMA.S_mo_488192

namespace MO488192

noncomputable section

private instance : IsClosed (HOneZero : Set L1T) := Submodule.isClosed_topologicalClosure _

private def z (t : T) : ℂ := fourier 1 t

private lemma z_norm (t : T) : ‖z t‖ = 1 := by
  exact Circle.norm_coe _

private lemma z_cont : Continuous z := (fourier 1).continuous

private lemma z_coe (t : ℝ) : z (t : T) = circleMap 0 1 t := by
  rw [z, fourier_coe_apply, circleMap_zero, ofReal_one, one_mul]
  congr 1
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private lemma mean (f : ℂ → ℂ) :
    (∫ t : T, f (z t) ∂haar) = Real.circleAverage f 0 1 := by
  rw [show haar = AddCircle.haarAddCircle from rfl, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun t => f (z t)),
    Real.circleAverage_def, zero_add]
  simp only [z_coe]

private lemma Fourier_pow (n : ℕ) (t : T) : fourier (n : ℤ) t = z t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ, z]

private def s (w : ℂ) : ℂ := Complex.sqrt (1 - w)

/-- The bounded kernel on the product of two closed unit disks. -/
private def kernel (v w : ℂ) : ℂ := s v / (s v + s w)

private lemma z_eq_one (t : T) : z t = 1 ↔ t = 0 := by
  change fourier 1 t = 1 ↔ _
  rw [fourier_one]
  constructor
  · intro ht
    apply AddCircle.injective_toCircle (by positivity : 2 * Real.pi ≠ 0)
    apply Subtype.ext
    simpa using ht
  · rintro rfl
    simp

private lemma one_sub_re_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ (1 - w).re := by
  simp only [sub_re, one_re]
  linarith [Complex.re_le_norm w]

private lemma s_cont {w : ℂ} (hw : ‖w‖ ≤ 1) : ContinuousAt s w :=
  (Complex.continuousAt_sqrt (Or.inl (one_sub_re_nonneg hw))).comp
    (continuousAt_const.sub continuousAt_id)

private lemma s_diff {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ s w := by
  have hre : 0 < (1 - w).re := by
    simp only [sub_re, one_re]
    linarith [Complex.re_le_norm w]
  exact (Complex.differentiableAt_sqrt (Or.inl hre)).comp w
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)

private lemma s_re_nonneg (w : ℂ) : 0 ≤ (s w).re := by
  rw [s, Complex.sqrt, Complex.cpow_inv_two_re]
  positivity

private lemma s_re_pos {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) : 0 < (s w).re := by
  rw [s, Complex.sqrt, Complex.cpow_inv_two_re]
  have hp : 0 < ‖(1 : ℂ) - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  exact Real.sqrt_pos_of_pos (by linarith [one_sub_re_nonneg hw])

private lemma s_add_ne {v w : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hne : v ≠ 1 ∨ w ≠ 1) : s v + s w ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  rw [Complex.add_re, Complex.zero_re] at hr
  rcases hne with hne | hne
  · linarith [s_re_pos hv hne, s_re_nonneg w]
  · linarith [s_re_nonneg v, s_re_pos hw hne]

private lemma s_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖s w‖ ≤ 2 * (s w).re := by
  have h₁ : ‖s w‖ ^ 2 = ‖(1 : ℂ) - w‖ := by
    change ‖(1 - w) ^ (2⁻¹ : ℂ)‖ ^ 2 = _
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, Complex.norm_cpow_real,
      ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _)]
  have h₂ : (s w).re ^ 2 = (‖(1 : ℂ) - w‖ + (1 - w).re) / 2 := by
    rw [s, Complex.sqrt, Complex.cpow_inv_two_re, Real.sq_sqrt]
    positivity [one_sub_re_nonneg hw]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity [s_re_nonneg w])).mp
  nlinarith [one_sub_re_nonneg hw, norm_nonneg ((1 : ℂ) - w)]

private lemma kernel_bound {v w : ℂ} (hv : ‖v‖ ≤ 1) : ‖kernel v w‖ ≤ 2 := by
  by_cases h : s v + s w = 0
  · simp [kernel, h]
  rw [kernel, norm_div, div_le_iff₀ (norm_pos_iff.mpr h)]
  have hr := Complex.re_le_norm (s v + s w)
  rw [Complex.add_re] at hr
  linarith [s_norm_le hv, s_re_nonneg w]

private abbrev D := ↥(Metric.closedBall (0 : ℂ) 1)

private lemma disk_norm (w : D) : ‖(w : ℂ)‖ ≤ 1 := by
  simpa only [sub_zero] using mem_closedBall_iff_norm.1 w.property

private def onCircle (t : T) : D := ⟨z t, by simp [Metric.mem_closedBall, z_norm]⟩

private def circ : C(T, D) := ⟨onCircle, z_cont.subtype_mk _⟩

private def vec (t : T) : C(D, ℂ) := by
  classical
  by_cases h : t = 0
  · exact 0
  exact ⟨fun w => kernel (z t) w, continuous_iff_continuousAt.mpr fun w =>
    continuousAt_const.div
      (continuousAt_const.add ((s_cont (disk_norm w)).comp continuous_subtype_val.continuousAt))
      (s_add_ne (z_norm t).le (disk_norm w) (Or.inl (mt (z_eq_one t).mp h)))⟩

private lemma vec_zero : vec 0 = 0 := by simp [vec]

private lemma vec_eval {t : T} (h : t ≠ 0) (w : D) : vec t w = kernel (z t) w := by
  simp [vec, h]

private lemma vec_norm (t : T) : ‖vec t‖ ≤ 2 := by
  refine (ContinuousMap.norm_le _ (by norm_num : (0 : ℝ) ≤ 2)).mpr fun w => ?_
  by_cases h : t = 0
  · simp [h, vec_zero]
  · rw [vec_eval h]
    exact kernel_bound (z_norm _).le

private lemma vec_meas : AEStronglyMeasurable vec haar := by
  apply StronglyMeasurable.aestronglyMeasurable
  apply ContinuousOn.stronglyMeasurable_of_countable_compl
      (s := ({0} : Set T)ᶜ) _ (by simp)
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  refine ContinuousOn.congr (f := fun p : T × D => kernel (z p.1) p.2) ?_ ?_
  · intro p hp
    have hp' : p.1 ≠ 0 := by simpa using hp.1
    have hv : ContinuousAt (fun q : T × D => s (z q.1)) p :=
      ((s_cont (z_norm p.1).le).comp z_cont.continuousAt).comp continuous_fst.continuousAt
    have hw : ContinuousAt (fun q : T × D => s (q.2 : ℂ)) p :=
      ((s_cont (disk_norm p.2)).comp continuous_subtype_val.continuousAt).comp
        continuous_snd.continuousAt
    exact (hv.div (hv.add hw)
        (s_add_ne (z_norm p.1).le (disk_norm p.2) (Or.inl (mt (z_eq_one p.1).mp hp')))).continuousWithinAt
  · intro p hp
    exact vec_eval (by simpa using hp.1) p.2

private lemma vec_integrable (f : L1T) :
    Integrable (fun t => f t • vec t) haar :=
  (L1.integrable_coeFn f).smul_bdd 2 vec_meas (Filter.Eventually.of_forall vec_norm)

/-- Integrate the family of continuous functions on the disk against an L¹ input. -/
private def integrateKernel : L1T →L[ℂ] C(D, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, f t • vec t ∂haar
      map_add' := by
        intro f g
        calc
          (∫ t, (f + g) t • vec t ∂haar) = ∫ t, (f t • vec t + g t • vec t) ∂haar := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add f g] with t ht
            simp only [ht, Pi.add_apply, add_smul]
          _ = _ := integral_add (vec_integrable f) (vec_integrable g)
      map_smul' := by
        intro c f
        calc
          (∫ t, (c • f) t • vec t ∂haar) = ∫ t, c • (f t • vec t) ∂haar := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_smul c f] with t ht
            simp only [ht, Pi.smul_apply, smul_smul, smul_eq_mul]
          _ = _ := by simp [integral_smul] }
    2 (by
      intro f
      change ‖∫ t, f t • vec t ∂haar‖ ≤ 2 * ‖f‖
      rw [L1.norm_eq_integral_norm, ← integral_const_mul]
      apply norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.const_mul 2)
      exact Filter.Eventually.of_forall fun t =>
        (norm_smul_le _ _).trans (by nlinarith [vec_norm t, norm_nonneg (f t)]))

private lemma integrateKernel_eval (f : L1T) (w : D) :
    integrateKernel f w = ∫ t, f t * vec t w ∂haar := by
  simpa [integrateKernel, smul_eq_mul] using
    ((ContinuousMap.evalCLM ℂ w).integral_comp_comm (vec_integrable f)).symm

private lemma kernel_left_diff {w : ℂ} (hw : ‖w‖ ≤ 1) (h : w ≠ 1) :
    DiffContOnCl ℂ (fun v => kernel v w) (Metric.ball 0 1) := by
  constructor
  · intro v hv
    have hv' : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    exact ((s_diff hv').div ((s_diff hv').add (differentiableAt_const _))
      (s_add_ne hv'.le hw (Or.inr h))).differentiableWithinAt
  · rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    intro v hv
    have hv' : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    exact ((s_cont hv').div ((s_cont hv').add continuousAt_const)
      (s_add_ne hv' hw (Or.inr h))).continuousWithinAt

private lemma kernel_right_diff {v : ℂ} (hv : ‖v‖ ≤ 1) (h : v ≠ 1) :
    DiffContOnCl ℂ (kernel v) (Metric.ball 0 1) := by
  constructor
  · intro w hw
    have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact ((differentiableAt_const _).div ((differentiableAt_const _).add (s_diff hw'))
      (s_add_ne hv hw'.le (Or.inl h))).differentiableWithinAt
  · rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    intro w hw
    have hw' : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact (continuousAt_const.div (continuousAt_const.add (s_cont hw'))
      (s_add_ne hv hw' (Or.inl h))).continuousWithinAt

private lemma s_one : s 1 = 0 := by simp [s]

private lemma vec_apply (t : T) (w : D) :
    vec t w = kernel (z t) w := by
  by_cases h : t = 0
  · simp [h, vec_zero, (z_eq_one 0).mpr rfl, kernel, s_one]
  · exact vec_eval h w


/-- Analytic boundary values annihilate the positive monomials under the bilinear integral. -/
private lemma power_mean {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball 0 1)) (n : ℕ) :
    (∫ t, (z t) ^ (n + 1) * f (z t) ∂haar) = 0 := by
  rw [mean (fun w => w ^ (n + 1) * f w)]
  have hpow : DiffContOnCl ℂ (fun w : ℂ => w ^ (n + 1)) (Metric.ball 0 1) :=
    (differentiable_id.pow _).diffContOnCl
  have hh : DiffContOnCl ℂ (fun w => w ^ (n + 1) * f w) (Metric.ball 0 1) :=
    ⟨hpow.differentiableOn.mul hf.differentiableOn, hpow.continuousOn.mul hf.continuousOn⟩
  have hh' : DiffContOnCl ℂ (fun w => w ^ (n + 1) * f w)
      (Metric.ball 0 |(1 : ℝ)|) := by simpa only [abs_one] using hh
  simpa using hh'.circleAverage

private lemma integrateKernel_monomial (n : ℕ) : integrateKernel (positiveMonomial n) = 0 := by
  have hz : IsClosed {w : D | integrateKernel (positiveMonomial n) w = 0} :=
    isClosed_eq (integrateKernel (positiveMonomial n)).continuous continuous_const
  have him := Metric.isClosed_closedBall.isClosedMap_subtype_val _ hz
  have hsub : Metric.ball (0 : ℂ) 1 ⊆
      Subtype.val '' {w : D | integrateKernel (positiveMonomial n) w = 0} := by
    intro w hw
    let wd : D := ⟨w, Metric.ball_subset_closedBall hw⟩
    have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hwne : w ≠ 1 := by rintro rfl; simp at hw'
    refine ⟨wd, ?_, rfl⟩
    rw [mem_ofPred_eq, integrateKernel_eval]
    calc
      _ = ∫ t, z t ^ (n + 1) * kernel (z t) w ∂haar := by
        apply integral_congr_ae
        filter_upwards [ContinuousMap.coeFn_toLp haar (p := 1)
          (𝕜 := ℂ) (fourier (n + 1 : ℤ))] with t ht
        change positiveMonomial n t = _ at ht
        rw [ht, vec_apply t wd]
        exact congrArg (· * kernel (z t) w) (Fourier_pow (n + 1) t)
      _ = 0 := power_mean (kernel_left_diff hw'.le hwne) n
  have hcl := closure_minimal hsub him
  rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)] at hcl
  ext w
  obtain ⟨w', hw', hw'eq⟩ := hcl w.property
  have hww' : w' = w := Subtype.ext hw'eq
  simpa only [hww', mem_ofPred_eq, ContinuousMap.zero_apply] using hw'

private lemma closedSpan_in_kernel : HOneZero ≤ integrateKernel.toLinearMap.ker := by
  refine Submodule.topologicalClosure_minimal _ ?_ integrateKernel.isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  exact integrateKernel_monomial n

private def boundaryLp : C(D, ℂ) →L[ℂ] LInfT :=
  (ContinuousMap.toLp ⊤ haar ℂ).comp (ContinuousMap.compCLM ℂ ℂ circ)

private lemma boundaryLp_ae (f : C(D, ℂ)) :
    boundaryLp f =ᵐ[haar] fun t => f (onCircle t) :=
  ContinuousMap.coeFn_toLp haar (p := ⊤) (𝕜 := ℂ) (f.comp circ)

set_option maxHeartbeats 1000000 in
private lemma pair_integrable (g : C(T, ℂ)) (f : LInfT) :
    Integrable (fun t => g t * f t) haar := by
  have hi : Integrable (⇑f) haar :=
    MemLp.integrable (le_top : (1 : ENNReal) ≤ ⊤) (Lp.memLp f)
  have hj : Integrable ((⇑g) • (⇑f)) haar :=
    hi.bdd_smul ‖g‖ g.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ContinuousMap.norm_coe_le_norm g t)
  exact hj

private def pair (g : C(T, ℂ)) : LInfT →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, g t * f t ∂haar
      map_add' := by
        intro f h
        calc
          (∫ t, g t * (f + h) t ∂haar) = ∫ t, (g t * f t + g t * h t) ∂haar := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add f h] with t ht
            simp only [ht, Pi.add_apply, mul_add]
          _ = _ := integral_add (pair_integrable g f) (pair_integrable g h)
      map_smul' := by
        intro c f
        calc
          (∫ t, g t * (c • f) t ∂haar) = ∫ t, c * (g t * f t) ∂haar := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_smul c f] with t ht
            simp only [ht, Pi.smul_apply, smul_eq_mul]
            ring
          _ = _ := by simp [integral_const_mul, smul_eq_mul] }
    (∫ t, ‖g t‖ ∂haar) (by
      intro f
      change ‖∫ t, g t * f t ∂haar‖ ≤ (∫ t, ‖g t‖ ∂haar) * ‖f‖
      rw [← integral_mul_const]
      apply norm_integral_le_of_norm_le
        ((g.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _)
      filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp f)] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (by
        simpa [lpNorm, Lp.norm_def, (Lp.memLp f).aestronglyMeasurable] using ht) (norm_nonneg _))

private lemma pair_apply (g : C(T, ℂ)) (f : LInfT) :
    pair g f = ∫ t, g t * f t ∂haar := rfl

private lemma pair_bound (g : C(T, ℂ)) :
    ‖pair g‖ ≤ ∫ t, ‖g t‖ ∂haar :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _

private lemma pair_boundary (g : C(T, ℂ)) (f : C(D, ℂ)) :
    pair g (boundaryLp f) = ∫ t, g t * f (onCircle t) ∂haar := by
  rw [pair_apply]
  apply integral_congr_ae
  filter_upwards [boundaryLp_ae f] with t ht using congrArg (g t * ·) ht

private lemma pair_kernel (g : C(T, ℂ)) (f : L1T) :
    pair g (boundaryLp (integrateKernel f)) =
      ∫ t, f t * pair g (boundaryLp (vec t)) ∂haar := by
  change pair g (boundaryLp (∫ t, f t • vec t ∂haar)) = _
  simpa only [ContinuousLinearMap.comp_apply,
    map_smul, smul_eq_mul] using
    (((pair g).comp boundaryLp).integral_comp_comm (vec_integrable f)).symm

private lemma pair_vec_moment (n : ℕ) (t : T) :
    pair (fourier ((n : ℤ) + 1)) (boundaryLp (vec t)) = 0 := by
  by_cases ht : t = 0
  · simp [ht, vec_zero]
  rw [pair_boundary]
  simp_rw [vec_eval ht, ← Nat.cast_succ, Fourier_pow, onCircle]
  exact power_mean (kernel_right_diff (z_norm t).le (mt (z_eq_one t).mp ht)) n

private def toHardy : L1T →L[ℂ] HardyInfinity :=
  (boundaryLp.comp integrateKernel).codRestrict HardyInfinity (by
    intro f
    change ∀ n : ℤ, n < 0 → fourierCoeff (boundaryLp (integrateKernel f)) n = 0
    intro n hn
    obtain ⟨m, hm⟩ : ∃ m : ℕ, -n = (m : ℤ) + 1 := ⟨(-n-1).toNat, by omega⟩
    change pair (fourier (-n)) (boundaryLp (integrateKernel f)) = 0
    rw [hm, pair_kernel]
    simp_rw [pair_vec_moment, mul_zero, integral_zero])

/-- The integral operator descends to the quotient and has boundary Hardy values. -/
private def counterexample : (L1T ⧸ HOneZero) →L[ℂ] HardyInfinity :=
  HOneZero.liftQL toHardy (fun f hf => by
    have he := closedSpan_in_kernel hf
    apply Subtype.ext
    change boundaryLp (integrateKernel f) = 0
    change integrateKernel f = 0 at he
    rw [he, map_zero])

private lemma counterexample_mk (f : L1T) :
    (counterexample (Submodule.Quotient.mk f) : LInfT) = boundaryLp (integrateKernel f) := rfl

private def poisson (r : ℂ) (hr : ‖r‖ < 1) : C(T, ℂ) := by
  refine ⟨fun t => (poissonKernel 0 r (z t) : ℂ), ?_⟩
  have hne (t : T) : z t - r ≠ 0 := by
    intro h
    have hz := z_norm t
    rw [sub_eq_zero.mp h] at hz
    linarith
  simp only [poissonKernel_def, sub_zero]
  refine Complex.continuous_ofReal.comp ((z_cont.norm.pow 2 |>.sub continuous_const).div₀
    ((z_cont.sub continuous_const).norm.pow 2) (fun t => ?_))
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hne t))

private lemma poisson_nonneg (r : ℂ) (hr : ‖r‖ < 1) (t : T) :
    0 ≤ poissonKernel 0 r (z t) := by
  simp only [poissonKernel_def, sub_zero, z_norm]
  exact div_nonneg (by nlinarith [norm_nonneg r]) (sq_nonneg _)

private lemma poisson_formula {r : ℂ} (hr : ‖r‖ < 1) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 1)) :
    (∫ t, poisson r hr t * f (z t) ∂haar) = f r := by
  change (∫ t, (poissonKernel 0 r (z t) : ℂ) * f (z t) ∂haar) = f r
  rw [mean (fun w => (poissonKernel 0 r w : ℂ) * f w)]
  have hsmul : (fun w => (poissonKernel 0 r w : ℂ) * f w) = poissonKernel 0 r • f := by
    funext w
    rfl
  rw [hsmul]
  exact hf.circleAverage_poissonKernel_smul
    (w := r) (by simpa [Metric.mem_ball, dist_zero_right] using hr)

private lemma poisson_mass (r : ℂ) (hr : ‖r‖ < 1) :
    (∫ t, ‖poisson r hr t‖ ∂haar) = 1 := by
  have he := poisson_formula hr (f := fun _ => 1) diffContOnCl_const
  simp only [mul_one] at he
  change (∫ t, (poissonKernel 0 r (z t) : ℂ) ∂haar) = 1 at he
  rw [integral_complex_ofReal] at he
  calc
    _ = ∫ t, poissonKernel 0 r (z t) ∂haar := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by
        change ‖(poissonKernel 0 r (z t) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_of_nonneg (poisson_nonneg r hr t)]
    _ = 1 := by exact_mod_cast he

private def input (r : ℂ) (hr : ‖r‖ < 1) : L1T :=
  ContinuousMap.toLp 1 haar ℂ (poisson r hr)

private lemma input_norm (r : ℂ) (hr : ‖r‖ < 1) : ‖input r hr‖ = 1 := by
  rw [L1.norm_eq_integral_norm, ← poisson_mass r hr]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp haar (p := 1) (𝕜 := ℂ) (poisson r hr)]
    with t ht using congrArg norm ht

private lemma pair_vec_poisson (r : ℂ) (hr : ‖r‖ < 1) (t : T) :
    pair (poisson r hr) (boundaryLp (vec t)) = kernel (z t) r := by
  by_cases ht : t = 0
  · simp [ht, vec_zero, (z_eq_one 0).mpr rfl, kernel, s_one]
  rw [pair_boundary]
  simp_rw [vec_eval ht, onCircle]
  exact poisson_formula hr (kernel_right_diff (z_norm t).le (mt (z_eq_one t).mp ht))

/-- Poisson integration in each variable recovers the original kernel at interior points. -/
private lemma witness_values {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    pair (poisson w hw) (counterexample (Submodule.Quotient.mk (input v hv)) : LInfT)
       = kernel v w := by
  rw [counterexample_mk, pair_kernel]
  simp_rw [pair_vec_poisson]
  calc
    _ = ∫ t, poisson v hv t * kernel (z t) w ∂haar := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp haar (p := 1) (𝕜 := ℂ) (poisson v hv)]
        with t ht using congrArg (· * kernel (z t) w) ht
    _ = kernel v w := poisson_formula hv
      (kernel_left_diff hw.le (by rintro rfl; simp at hw))

private def radii (n : ℕ) : ℂ :=
  ((1 - (1 / 4 : ℝ) ^ (n + 1) : ℝ) : ℂ)

private lemma radii_inside (n : ℕ) : ‖radii n‖ < 1 := by
  have h₀ : 0 < (1 / 4 : ℝ) ^ (n + 1) := by positivity
  have h₁ : (1 / 4 : ℝ) ^ (n + 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  simpa only [radii, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h₁)] using
    (show 1 - (1 / 4 : ℝ) ^ (n + 1) < 1 by linarith)

private lemma radii_tendsto : Tendsto radii atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
      (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n => ((1 - (1 / 4 : ℝ) ^ (n + 1) : ℝ) : ℂ)) atTop (𝓝 1)
  simpa only [Function.comp_def, sub_zero, ofReal_one] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub h :
      Tendsto (fun n => 1 - (1 / 4 : ℝ) ^ (n + 1)) atTop (𝓝 (1 - 0))))

private lemma s_radii_ne (n : ℕ) : s (radii n) ≠ 0 := by
  have hr := radii_inside n
  have hn : radii n ≠ 1 := by intro h; rw [h, norm_one] at hr; exact (lt_irrefl 1) hr
  exact fun hz => by
    have hh := s_re_pos hr.le hn
    simp [hz] at hh

private lemma s_radii_tendsto : Tendsto (fun n => s (radii n)) atTop (𝓝 0) := by
  simpa only [s_one, Function.comp_def] using (s_cont (by simp : ‖(1 : ℂ)‖ ≤ 1)).tendsto.comp radii_tendsto

private lemma kernel_left_lim (n : ℕ) :
    Tendsto (fun m => kernel (radii m) (radii n)) atTop (𝓝 0) := by
  simpa only [kernel, zero_add, zero_div] using!
    s_radii_tendsto.div (s_radii_tendsto.add tendsto_const_nhds)
      (show 0 + s (radii n) ≠ 0 by simpa using s_radii_ne n)

private lemma kernel_right_lim (m : ℕ) :
    Tendsto (fun n => kernel (radii m) (radii n)) atTop (𝓝 1) := by
  simpa only [kernel, add_zero, div_self (s_radii_ne m)] using!
    (tendsto_const_nhds (x := s (radii m))).div
      (tendsto_const_nhds.add s_radii_tendsto)
      (show s (radii m) + 0 ≠ 0 by simpa using s_radii_ne m)

private lemma weakDual_limit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : Ultrafilter ℕ) (f : ℕ → StrongDual ℂ H) (C : ℝ) (hf : ∀ n, ‖f n‖ ≤ C) :
    ∃ g : WeakDual ℂ H, Tendsto (fun n => StrongDual.toWeakDual (f n)) (U : Filter ℕ) (𝓝 g) := by
  obtain ⟨g, -, hg⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℂ H) C).ultrafilter_le_nhds
    (U.map fun n => StrongDual.toWeakDual (f n)) (by
      rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
      exact Filter.Eventually.of_forall fun n => by
        simpa only [mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
          dist_zero_right] using hf n)
  exact ⟨g, hg⟩

/-- Bounded Hilbert vectors and bounded functionals cannot have these distinct iterated limits. -/
private lemma hilbert_iterated_limits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (x : ℕ → H) (f : ℕ → StrongDual ℂ H) (C₁ C₂ : ℝ)
    (hx : ∀ n, ‖x n‖ ≤ C₁) (hf : ∀ n, ‖f n‖ ≤ C₂)
    (hleft : ∀ n, Tendsto (fun m => f n (x m)) atTop (𝓝 0))
    (hright : ∀ m, Tendsto (fun n => f n (x m)) atTop (𝓝 1)) : False := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨g, hg⟩ := weakDual_limit U f C₂ hf
  obtain ⟨h, hh⟩ := weakDual_limit U (fun n => InnerProductSpace.toDual ℂ H (x n)) C₁
    (fun n => by simpa only [LinearIsometryEquiv.norm_map] using hx n)
  let v : H := (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual h)
  have hv (l : StrongDual ℂ H) :
      Tendsto (fun n => l (x n)) (U : Filter ℕ) (𝓝 (l v)) := by
    let w : H := (InnerProductSpace.toDual ℂ H).symm l
    have hww : InnerProductSpace.toDual ℂ H w = l := LinearIsometryEquiv.apply_symm_apply _ _
    have hvv : InnerProductSpace.toDual ℂ H v = WeakDual.toStrongDual h :=
      LinearIsometryEquiv.apply_symm_apply _ _
    have ht := Complex.continuous_conj.continuousAt.tendsto.comp
      ((WeakDual.eval_continuous w).continuousAt.tendsto.comp hh)
    have eq₁ (n : ℕ) :
        conj ((StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (x n))) w) = l (x n) := by
      rw [StrongDual.toWeakDual_apply, InnerProductSpace.toDual_apply_apply, ← hww,
        InnerProductSpace.toDual_apply_apply, inner_conj_symm]
    have eq₂ : conj (h w) = l v := by
      rw [← WeakDual.toStrongDual_apply, ← hvv, InnerProductSpace.toDual_apply_apply, ← hww,
        InnerProductSpace.toDual_apply_apply, inner_conj_symm]
    simpa only [Function.comp_def, eq₁, eq₂] using ht
  have hfv (n : ℕ) : f n v = 0 :=
    tendsto_nhds_unique (hv (f n)) ((hleft n).mono_left hU)
  have hgx (m : ℕ) : g (x m) = 1 := by
    exact tendsto_nhds_unique
      ((WeakDual.eval_continuous (x m)).continuousAt.tendsto.comp hg) ((hright m).mono_left hU)
  have hg₀ : g v = 0 := by
    apply tendsto_nhds_unique
      ((WeakDual.eval_continuous v).continuousAt.tendsto.comp hg)
    simpa only [Function.comp_def, StrongDual.toWeakDual_apply, hfv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) (U : Filter ℕ) (𝓝 0))
  have hg₁ : g v = 1 := by
    apply tendsto_nhds_unique (hv (WeakDual.toStrongDual g))
    simpa only [WeakDual.toStrongDual_apply, hgx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) (U : Filter ℕ) (𝓝 1))
  exact zero_ne_one (hg₀.symm.trans hg₁)

end

end MO488192

open MO488192

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488192.main) := by
  intro h
  obtain ⟨H, hH, hInner, hComplete, A, B, hAB⟩ := h counterexample
  let X := L1T ⧸ HOneZero
  let x : ℕ → X := fun n => Submodule.Quotient.mk (input (radii n) (radii_inside n))
  let g : ℕ → StrongDual ℂ HardyInfinity :=
    fun n => (pair (poisson (radii n) (radii_inside n))).comp HardyInfinity.subtypeL
  have hx (n : ℕ) : ‖x n‖ ≤ 1 :=
    (Submodule.Quotient.norm_mk_le HOneZero _).trans_eq (input_norm _ _)
  have hg (n : ℕ) : ‖g n‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    change ‖pair (poisson (radii n) (radii_inside n)) (y : LInfT)‖ ≤ 1 * ‖y‖
    have hb := (pair_bound (poisson (radii n) (radii_inside n))).trans_eq (poisson_mass _ _)
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have eq (m n : ℕ) : ((g n).comp B) (A (x m)) = kernel (radii m) (radii n) := by
    have h' := DFunLike.congr_fun hAB (x m)
    change B (A (x m)) = counterexample (x m) at h'
    rw [ContinuousLinearMap.comp_apply, h']
    exact witness_values (radii_inside m) (radii_inside n)
  refine hilbert_iterated_limits (fun n => A (x n)) (fun n => (g n).comp B) ‖A‖ ‖B‖
    (fun n => (A.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left (hx n) (norm_nonneg A)))
    (fun n => ((g n).opNorm_comp_le B).trans
      (by simpa using mul_le_mul_of_nonneg_right (hg n) (norm_nonneg B))) ?_ ?_
  · intro n
    simp_rw [eq]
    exact kernel_left_lim n
  · intro m
    simp_rw [eq]
    exact kernel_right_lim m
