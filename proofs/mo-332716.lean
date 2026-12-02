import OMAStatements.S_mo_332716

open MeasureTheory Laplacian
open scoped ContDiff Manifold ENNReal NNReal InnerProductSpace

namespace OMA.S_mo_332716

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem smoothPartial {u : Space → V} (hu : ContDiff ℝ ∞ u) (i : Fin 4) :
    ContDiff ℝ ∞ (partialDeriv i u) := by
  exact (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem compactPartial {u : Space → V} (hu : HasCompactSupport u) (i : Fin 4) :
    HasCompactSupport (partialDeriv i u) :=
  hu.fderiv_apply ℝ _

private theorem laplacianEq {u : Space → V} (hu : ContDiff ℝ ∞ u) (x : Space) :
    (Δ u) x = ∑ i, partialDeriv i (partialDeriv i u) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 4) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  have hdf : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by
    change (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  unfold partialDeriv
  rw [fderiv_clm_apply (hdf.differentiable (by simp) x) (differentiableAt_const _)]
  simp

private theorem compactBilinear {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : E →L[ℝ] F →L[ℝ] W) {f : Space → E} (g : Space → F) (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ B (f x) (g x)) := by
  apply HasCompactSupport.of_support_subset_isCompact hf
  apply Set.Subset.trans _ subset_closure
  intro x hx
  contrapose! hx
  simp_all [Function.mem_support]

private theorem continuousBilinear {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : E →L[ℝ] F →L[ℝ] W) {f : Space → E} {g : Space → F}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ B (f x) (g x)) :=
  (B.continuous.comp hf).clm_apply hg

private theorem integralInner {u v : Space → V} (hu : Continuous u) (hv : Continuous v)
    (hcu : HasCompactSupport u) : Integrable (fun x ↦ ⟪u x, v x⟫_ℝ) volume :=
  (hu.inner hv).integrable_of_hasCompactSupport (compactBilinear (innerSL ℝ) v hcu)

/-- Integration by parts for one coordinate of the kinetic term. -/
private theorem integralKinetic {u : Space → V} (hu : ContDiff ℝ ∞ u)
    (hcu : HasCompactSupport u) (i : Fin 4) :
    (∫ x, ⟪u x, -partialDeriv i (partialDeriv i u) x⟫_ℝ) =
      ∫ x, ‖partialDeriv i u x‖ ^ 2 := by
  let v := partialDeriv i u
  have hv : ContDiff ℝ ∞ v := smoothPartial hu i
  have hcv : HasCompactSupport v := compactPartial hcu i
  have h2v : Continuous (partialDeriv i v) := (smoothPartial hv i).continuous
  have hibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Space)) (B := innerSL ℝ)
    (v := EuclideanSpace.basisFun (Fin 4) ℝ i)
    (integralInner hv.continuous hv.continuous hcv)
    (integralInner hu.continuous h2v hcu)
    (integralInner hu.continuous hv.continuous hcu)
    (fun x _ ↦ hu.differentiable (by simp) x)
    (fun x _ ↦ hv.differentiable (by simp) x)
  change (∫ x, ⟪u x, partialDeriv i v x⟫_ℝ) = -(∫ x, ⟪v x, v x⟫_ℝ) at hibp
  change (∫ x, ⟪u x, -partialDeriv i v x⟫_ℝ) = ∫ x, ‖v x‖ ^ 2
  simp_rw [inner_neg_right]
  rw [integral_neg, hibp, neg_neg]
  simp_rw [real_inner_self_eq_norm_sq]

private theorem lpNormSq {E : Type*} [NormedAddCommGroup E] {f : Space → E}
    (hf : AEStronglyMeasurable f volume) :
    lpNorm f 2 volume ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
  norm_num [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

private theorem opNormPartialSum (T : Space →L[ℝ] V) :
    ‖T‖ ≤ ∑ i, ‖T (EuclideanSpace.basisFun (Fin 4) ℝ i)‖ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  apply T.opNorm_le_bound (Finset.sum_nonneg fun i _ ↦ norm_nonneg (T (b i)))
  intro x
  calc
    ‖T x‖ = ‖∑ i, ⟪b i, x⟫_ℝ • T (b i)‖ := by
      conv_lhs => rw [← b.sum_repr' x]
      simp
    _ ≤ ∑ i, ‖⟪b i, x⟫_ℝ • T (b i)‖ := norm_sum_le _ _
    _ ≤ (∑ i, ‖T (b i)‖) * ‖x‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have h := abs_real_inner_le_norm (b i) x
      have hb : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
      rw [hb, one_mul] at h
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      gcongr

private theorem integrableNormSq {E : Type*} [NormedAddCommGroup E] {f : Space → E}
    (hf : Continuous f) (hcf : HasCompactSupport f) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) volume := by
  have hc' := hcf.norm.comp_left (g := fun r : ℝ ↦ r ^ 2) (zero_pow (by decide : (2 : ℕ) ≠ 0))
  exact (hf.norm.pow 2).integrable_of_hasCompactSupport hc'

set_option maxHeartbeats 800000 in
/-- The four coordinate derivatives control the operator norm of the derivative. -/
private theorem derivativeEnergy {u : Space → V} (hu : ContDiff ℝ ∞ u)
    (hcu : HasCompactSupport u) :
    lpNorm (fderiv ℝ u) 2 volume ^ 2 ≤
      4 * ∑ i, ∫ x, ‖partialDeriv i u x‖ ^ 2 := by
  have hd := hu.continuous_fderiv (by simp)
  have hpart : ∀ i : Fin 4, Integrable (fun x ↦ ‖partialDeriv i u x‖ ^ 2) volume := fun i ↦ integrableNormSq (smoothPartial hu i).continuous (compactPartial hcu i)
  rw [lpNormSq hd.aestronglyMeasurable, ← integral_finsetSum _ (fun i _ ↦ hpart i),
    ← integral_const_mul]
  apply integral_mono
  · exact integrableNormSq hd (hcu.fderiv ℝ)
  · exact (integrable_finsetSum _ (fun i _ ↦ hpart i)).const_mul 4
  · intro x
    calc
      ‖fderiv ℝ u x‖ ^ 2 ≤ (∑ i, ‖partialDeriv i u x‖) ^ 2 := by
        gcongr
        exact opNormPartialSum _
      _ ≤ 4 * ∑ i, ‖partialDeriv i u x‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ ‖partialDeriv i u x‖)

private theorem holderBound {E F W : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup W] {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] {u : Space → E} {v : Space → F}
    (hu : MemLp u p volume) (hv : MemLp v q volume) (B : E → F → W) (C : ℝ≥0)
    (hm : AEStronglyMeasurable (fun x ↦ B (u x) (v x)) volume)
    (hB : ∀ a b, ‖B a b‖ ≤ C * ‖a‖ * ‖b‖) :
    lpNorm (fun x ↦ B (u x) (v x)) r volume ≤ C * lpNorm u p volume * lpNorm v q volume := by
  have hh := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := p) (q := q) (r := r)
    hu.aestronglyMeasurable hv.aestronglyMeasurable B C
    (Filter.Eventually.of_forall fun x ↦ hB (u x) (v x))
  rw [← toReal_eLpNorm hm, ← toReal_eLpNorm hu.aestronglyMeasurable,
    ← toReal_eLpNorm hv.aestronglyMeasurable]
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hu.eLpNorm_ne_top) hv.eLpNorm_ne_top) hh

private theorem sobolevBound [FiniteDimensional ℝ V] {u : Space → V}
    (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u) :
    lpNorm u 4 volume ≤ SNormLESNormFDerivOfEqConst V (volume : Measure Space) 2 * lpNorm (fderiv ℝ u) 2 volume := by
  have h1 : ContDiff ℝ 1 u := hu.of_le (WithTop.coe_le_coe.mpr le_top)
  have hD := hu.continuous_fderiv (by simp)
  have hm : MemLp (fderiv ℝ u) 2 volume :=
    hD.memLp_of_hasCompactSupport (hcu.fderiv ℝ)
  have hs := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure Space) h1 hcu
    (p := 2) (p' := 4) (by norm_num) (by simp [Space]) (by norm_num [Space])
  rw [← toReal_eLpNorm hu.continuous.aestronglyMeasurable, ← toReal_eLpNorm hD.aestronglyMeasurable]
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_ofNat, NNReal.coe_ofNat] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hm.eLpNorm_ne_top) hs

end OMA.S_mo_332716

namespace OMA.S_mo_332716

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Bracket V V]

variable (B : V →L[ℝ] V →L[ℝ] V) (hB : ∀ a b, B a b = ⁅a, b⁆)
include B hB

private theorem firstOrderContinuous {a u : Space → V} (ha : Continuous a) (hu : ContDiff ℝ ∞ u)
    (i : Fin 4) : Continuous (fun x ↦ ⁅a x, partialDeriv i u x⁆) := by
  simpa only [hB] using
    continuousBilinear B ha (smoothPartial hu i).continuous

variable [FiniteDimensional ℝ V]

set_option maxHeartbeats 1200000 in
/-- Apply Hölder first at exponents 4 and 4, then at exponents 2 and 2. -/
private theorem firstOrderBound {a u : Space → V} (ha : Continuous a) (hca : HasCompactSupport a)
    (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u) (i : Fin 4) :
    |∫ x, ⟪u x, ⁅a x, partialDeriv i u x⁆⟫_ℝ| ≤
      ‖B‖ *
        (lpNorm a 4 volume * lpNorm u 4 volume * lpNorm (fderiv ℝ u) 2 volume) := by
  let d := partialDeriv i u
  let m := fun x ↦ ‖a x‖ * ‖u x‖
  let C := ‖B‖
  have hd := (smoothPartial hu i).continuous
  have hcd := compactPartial hcu i
  have hm : Continuous m := ha.norm.mul hu.continuous.norm
  have hcm : HasCompactSupport m := hca.norm.mul_right
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by
      apply NNReal.eq
      norm_num
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, ENNReal.coe_inv_two] using
      congrArg (fun y : ℝ≥0 ↦ (y : ℝ≥0∞)) h⟩
  have hma : lpNorm m 2 volume ≤ lpNorm a 4 volume * lpNorm u 4 volume := by
    simpa [m, mul_assoc] using
      holderBound (p := 4) (q := 4) (r := 2) (ha.memLp_of_hasCompactSupport hca)
        (hu.continuous.memLp_of_hasCompactSupport hcu) (fun a u ↦ ‖a‖ * ‖u‖) 1
        hm.aestronglyMeasurable (fun a u ↦ by simp)
  let product := fun x ↦ m x * ‖d x‖
  have hproduct : Continuous product := hm.mul hd.norm
  have hcproduct : HasCompactSupport product := hcm.mul_right
  have hpr : lpNorm product 1 volume ≤ lpNorm m 2 volume * lpNorm d 2 volume := by
    simpa [product, lpNorm_norm hd.aestronglyMeasurable] using
      holderBound (p := 2) (q := 2) (r := 1) (hm.memLp_of_hasCompactSupport hcm)
        (hd.memLp_of_hasCompactSupport hcd) (fun m d ↦ m * ‖d‖) 1
        hproduct.aestronglyMeasurable (fun m d ↦ by simp)
  have hfd := hu.continuous_fderiv (by simp)
  have hdm : MemLp (fderiv ℝ u) 2 volume := hfd.memLp_of_hasCompactSupport (hcu.fderiv ℝ)
  have hdD : lpNorm d 2 volume ≤ lpNorm (fderiv ℝ u) 2 volume := by
    rw [← lpNorm_norm hfd.aestronglyMeasurable]
    apply lpNorm_mono_real hdm.norm
    intro x
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    change ‖fderiv ℝ u x (b i)‖ ≤ ‖fderiv ℝ u x‖
    simpa only [b.orthonormal.norm_eq_one, mul_one] using (fderiv ℝ u x).le_opNorm (b i)
  have hprod_nonneg : ∀ x, 0 ≤ product x := fun x ↦ by dsimp [product, m]; positivity
  calc
    |∫ x, ⟪u x, ⁅a x, d x⁆⟫_ℝ| ≤ ∫ x, ‖⟪u x, ⁅a x, d x⁆⟫_ℝ‖ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x ↦ ⟪u x, ⁅a x, d x⁆⟫_ℝ)
    _ ≤ ∫ x, C * product x := by
      apply integral_mono
      · exact (integralInner hu.continuous (firstOrderContinuous B hB ha hu i) hcu).norm
      · exact (hproduct.integrable_of_hasCompactSupport hcproduct).const_mul C
      · intro x
        calc
          ‖⟪u x, ⁅a x, d x⁆⟫_ℝ‖ ≤ ‖u x‖ * ‖⁅a x, d x⁆‖ := by
            simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u x) ⁅a x, d x⁆
          _ ≤ ‖u x‖ * (C * ‖a x‖ * ‖d x‖) := by
            gcongr
            simpa only [hB] using
              B.le_opNorm₂ (a x) (d x)
          _ = C * product x := by dsimp [product, m]; ring
    _ = C * lpNorm product 1 volume := by
      rw [integral_const_mul, lpNorm_one_eq_integral_norm hproduct.aestronglyMeasurable]
      simp_rw [Real.norm_of_nonneg (hprod_nonneg _)]
    _ ≤ C * (lpNorm a 4 volume * lpNorm u 4 volume * lpNorm (fderiv ℝ u) 2 volume) := by
      exact mul_le_mul_of_nonneg_left
        (hpr.trans (mul_le_mul hma hdD lpNorm_nonneg (mul_nonneg lpNorm_nonneg lpNorm_nonneg)))
        (norm_nonneg B)

set_option maxHeartbeats 1200000 in
private theorem coreNonnegative (A : Field V) (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hcA : ∀ i, HasCompactSupport (A i))
    (hsmall : 4 * (‖B‖ *
      SNormLESNormFDerivOfEqConst V (volume : Measure Space) 2) * coefficientSize A ≤ 1)
    {u : Space → V} (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u) :
    0 ≤ ∫ x, ⟪u x, differential A u x⟫_ℝ := by
  let C := ‖B‖
  let S := (SNormLESNormFDerivOfEqConst V (volume : Measure Space) 2 : ℝ)
  let D := lpNorm (fderiv ℝ u) 2 volume
  let T := ∑ i, ∫ x, ‖partialDeriv i u x‖ ^ 2
  let P := fun (i : Fin 4) (x : Space) ↦ ⟪u x, ⁅A i x, partialDeriv i u x⁆⟫_ℝ
  have hp : ∀ i, Integrable (P i) volume := fun i ↦
    integralInner hu.continuous (firstOrderContinuous B hB (hA i).continuous hu i) hcu
  let K := fun (i : Fin 4) (x : Space) ↦ ⟪u x, -partialDeriv i (partialDeriv i u) x⟫_ℝ
  have hk : ∀ i, Integrable (K i) volume := fun i ↦ integralInner hu.continuous
    (smoothPartial (smoothPartial hu i) i).continuous.neg hcu
  have hform : (∫ x, ⟪u x, differential A u x⟫_ℝ) = T + ∑ i, ∫ x, P i x := by
    have hfun : (fun x ↦ ⟪u x, differential A u x⟫_ℝ) = fun x ↦ (∑ i, K i x) + ∑ i, P i x := by
      funext x
      simp only [differential, laplacianEq hu, inner_add_right, inner_neg_right,
        inner_sum, K, P, Finset.sum_neg_distrib]
    rw [hfun, integral_add (integrable_finsetSum _ (fun i _ ↦ hk i))
      (integrable_finsetSum _ (fun i _ ↦ hp i)), integral_finsetSum _ (fun i _ ↦ hk i),
      integral_finsetSum _ (fun i _ ↦ hp i)]
    simp only [K, T, integralKinetic hu hcu]
  have hS : lpNorm u 4 volume ≤ S * D := sobolevBound hu hcu
  have hT : D ^ 2 ≤ 4 * T := derivativeEnergy hu hcu
  have hTpos : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsize : 0 ≤ coefficientSize A := Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg
  have hPi (i : Fin 4) : -(C * S * D ^ 2 * lpNorm (A i) 4 volume) ≤ ∫ x, P i x := by
    apply neg_le_of_abs_le
    calc
      |∫ x, P i x| ≤ C * (lpNorm (A i) 4 volume * lpNorm u 4 volume * D) :=
        firstOrderBound B hB (hA i).continuous (hcA i) hu hcu i
      _ ≤ C * (lpNorm (A i) 4 volume * (S * D) * D) := by
        have hC : 0 ≤ C := norm_nonneg B
        have hD : 0 ≤ D := lpNorm_nonneg
        have hAi : 0 ≤ lpNorm (A i) 4 volume := lpNorm_nonneg
        gcongr
      _ = C * S * D ^ 2 * lpNorm (A i) 4 volume := by ring
  have hP : -(C * S * D ^ 2 * coefficientSize A) ≤ ∑ i, ∫ x, P i x := by
    simpa only [coefficientSize, Finset.mul_sum, ← Finset.sum_neg_distrib] using
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hPi i)
  have hCT : C * S * D ^ 2 * coefficientSize A ≤ T := by
    calc
      C * S * D ^ 2 * coefficientSize A ≤ C * S * (4 * T) * coefficientSize A := by
        have hC : 0 ≤ C := norm_nonneg B
        have hSpos : 0 ≤ S := NNReal.coe_nonneg _
        gcongr
      _ = (4 * (C * S) * coefficientSize A) * T := by ring
      _ ≤ 1 * T := mul_le_mul_of_nonneg_right hsmall hTpos
      _ = T := one_mul _
  rw [hform]
  linarith

set_option maxHeartbeats 1000000 in
private theorem noNegativeDiscrete :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ A : Field V, (∀ i, ContDiff ℝ ∞ (A i)) → (∀ i, HasCompactSupport (A i)) →
        coefficientSize A < ε →
        ∀ lam : ℝ, lam < 0 → lam ∉ discreteSpectrum (operatorGraph A) := by
  let M := 4 * (‖B‖ *
    (SNormLESNormFDerivOfEqConst V (volume : Measure Space) 2 : ℝ))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMp : 0 < 1 + M := by linarith
  refine ⟨1 / (1 + M), div_pos one_pos hMp, ?_⟩
  intro A hA hcA hsmall lam hlam hdisc
  have hsize : 0 ≤ coefficientSize A := Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg
  have hsmall' : M * coefficientSize A ≤ 1 := by
    have h := (lt_div_iff₀ hMp).mp hsmall
    rw [mul_add, mul_one, mul_comm (coefficientSize A)] at h
    linarith
  have hcore : coreGraph A ⊆ {p : Hilbert V × Hilbert V | 0 ≤ ⟪p.1, p.2⟫_ℝ} := by
    rintro p ⟨u, hu, hcu, h2u, h2Lu, rfl⟩
    change 0 ≤ ⟪h2u.toLp u, h2Lu.toLp (differential A u)⟫_ℝ
    rw [L2.inner_def]
    have heq : (fun x ↦ ⟪(h2u.toLp u) x, (h2Lu.toLp (differential A u)) x⟫_ℝ)
        =ᵐ[volume] fun x ↦ ⟪u x, differential A u x⟫_ℝ := by
      filter_upwards [h2u.coeFn_toLp, h2Lu.coeFn_toLp] with x hu' hLu'
      rw [hu', hLu']
    rw [integral_congr_ae heq]
    exact coreNonnegative B hB A hA hcA hsmall' hu hcu
  -- Nonnegativity of the inner product persists under graph closure.
  have hgraph : operatorGraph A ⊆ {p : Hilbert V × Hilbert V | 0 ≤ ⟪p.1, p.2⟫_ℝ} :=
    closure_minimal hcore (isClosed_le continuous_const (continuous_fst.inner continuous_snd))
  obtain ⟨u, hne, hu⟩ := hdisc.1
  have h := hgraph hu
  change 0 ≤ ⟪u, lam • u⟫_ℝ at h
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hne)))

end OMA.S_mo_332716

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_mo_332716.main := by
  intro V _ _ _ G _ _ _ _ _ _
  let : LieGroup (modelWithCornersSelf ℝ V) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (show minSmoothness ℝ 3 ≤ (∞ : ℕ∞ω) by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top)
  let 𝔤 := GroupLieAlgebra (modelWithCornersSelf ℝ V) G
  let : Bracket V V := (inferInstance : Bracket 𝔤 𝔤)
  let : LieRing (Module.End ℝ 𝔤) := LieRing.ofAssociativeRing
  let F : V →ₗ[ℝ] V →ₗ[ℝ] V := (LieAlgebra.ad ℝ 𝔤).toLinearMap
  let lift : (V →ₗ[ℝ] V) ≃ₗ[ℝ] (V →L[ℝ] V) := LinearMap.toContinuousLinearMap
  let B : V →L[ℝ] V →L[ℝ] V := LinearMap.toContinuousLinearMap (lift.toLinearMap.comp F)
  have hB : ∀ a b, B a b = ⁅a, b⁆ := fun _ _ ↦ rfl
  obtain ⟨ε, hε, h⟩ := OMA.S_mo_332716.noNegativeDiscrete B hB
  intro _
  refine ⟨ε, hε, ?_⟩
  intro A hA hcA _
  exact h A hA hcA
