import OMAStatements.S_mo_314092

open Bornology Manifold MeasureTheory Set Filter
open Bundle (RiemannianBundle contMDiffAt_section)
open scoped Manifold ContDiff ENNReal

namespace OMA.S_mo_314092

universe u

private abbrev Plane : Type u := Model.{u} 2

private abbrev component (z : Plane.{u}) (i : Fin 2) : ℝ := z (ULift.up i)

private noncomputable def coord (i : Fin 2) : Plane.{u} →L[ℝ] ℝ :=
  EuclideanSpace.proj (ULift.up i)

private noncomputable def warp (z : Plane.{u}) : ℝ :=
  Real.exp (component z 0 ^ 4 * (4 : ℝ)⁻¹)

private theorem warp_pos (z : Plane.{u}) : 0 < warp z :=
  Real.exp_pos _

private theorem one_le_warp (z : Plane.{u}) : 1 ≤ warp z :=
  Real.one_le_exp (by positivity)

private noncomputable def weightedInner (z : Plane.{u}) : Plane.{u} →L[ℝ] Plane.{u} →L[ℝ] ℝ :=
  (coord 0).smulRight (coord 0) + warp z ^ 2 • (coord 1).smulRight (coord 1)

private theorem weightedInner_apply (z v w : Plane.{u}) :
    weightedInner z v w = (component v 0) * (component w 0) + warp z ^ 2 * ((component v 1) * (component w 1)) := by
  simp [weightedInner, coord, component, ContinuousLinearMap.smulRight_apply]

private theorem norm_sq_le_weightedInner (z v : Plane.{u}) : ‖v‖ ^ 2 ≤ weightedInner z v v := by
  have hSum := Fintype.sum_equiv (Equiv.ulift : ULift.{u} (Fin 2) ≃ Fin 2)
    (fun i ↦ v i ^ 2) (fun i ↦ component v i ^ 2) (fun i ↦ by cases i; rfl)
  rw [weightedInner_apply, EuclideanSpace.real_norm_sq_eq, hSum, Fin.sum_univ_two]
  have h : 1 ≤ warp z ^ 2 := by nlinarith [one_le_warp z, sq_nonneg (warp z - 1)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg ((component v 1)))]

private theorem warp_smooth : ContDiff ℝ ∞ warp := by
  exact (((coord 0).contDiff.pow 4).mul (contDiff_const (c := (4 : ℝ)⁻¹))).exp

set_option synthInstance.maxHeartbeats 150000 in
private noncomputable def warpedMetric : MetricData (n := 2) (M := Plane.{u}) where
  inner z := weightedInner z
  symm z v w := by
    have h (v w : Plane.{u}) : weightedInner z v w = weightedInner z w v := by
      rw [weightedInner_apply, weightedInner_apply]
      ring
    exact h v w
  pos z v hv := by
    have hv' : (v : Plane.{u}) ≠ 0 := hv
    have hNorm : 0 < ‖(show Plane.{u} from v)‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv')
    exact hNorm.trans_le
      (norm_sq_le_weightedInner z v)
  isVonNBounded z := by
    change IsVonNBounded ℝ {v : Plane.{u} | weightedInner z v v < 1}
    refine Bornology.IsVonNBounded.subset ?_ (NormedSpace.isVonNBounded_ball ℝ Plane.{u} 1)
    intro v hv
    have h : ‖(v : Plane.{u})‖ ^ 2 < 1 := (norm_sq_le_weightedInner z v).trans_lt hv
    simpa using (show ‖(v : Plane.{u})‖ < 1 by nlinarith [norm_nonneg (v : Plane.{u})])
  contMDiff := by
    intro x
    refine (contMDiffAt_section (s := fun z : Plane.{u} ↦
      (show TangentSpace 𝓘(ℝ, Plane.{u}) z →L[ℝ] TangentSpace 𝓘(ℝ, Plane.{u}) z →L[ℝ] ℝ
        from weightedInner z)) x).mpr ?_
    let scale : ℝ →L[ℝ] (Plane.{u} →L[ℝ] Plane.{u} →L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight ((coord 1).smulRight (coord 1))
    have hScale : ContDiff ℝ ∞ (scale : ℝ → Plane.{u} →L[ℝ] Plane.{u} →L[ℝ] ℝ) := by
      exact @ContinuousLinearMap.contDiff ℝ ℝ (Plane.{u} →L[ℝ] Plane.{u} →L[ℝ] ℝ)
        inferInstance inferInstance inferInstance inferInstance inferInstance ∞ scale
    have h : ContDiff ℝ ∞ weightedInner :=
      (contDiff_const (c := (coord 0).smulRight (coord 0))).add
        (hScale.comp (warp_smooth.pow 2))
    convert! h.contDiffAt.contMDiffAt using 1
    funext z
    ext v w
    let T (b : Plane.{u}) := TangentSpace 𝓘(ℝ, Plane.{u}) b
    let τ := trivializationAt Plane.{u} T x
    let dualTriv := trivializationAt (Plane.{u} →L[ℝ] ℝ) (fun b : Plane.{u} ↦ T b →L[ℝ] ℝ) x
    let scalarTriv := trivializationAt ℝ (Bundle.Trivial Plane.{u} ℝ) x
    have hScalar : z ∈ scalarTriv.baseSet := Set.mem_univ z
    have hDual : z ∈ dualTriv.baseSet := by
      change z ∈ (trivializationAt (Plane.{u} →L[ℝ] ℝ) (fun b : Plane.{u} ↦ T b →L[ℝ] ℝ) x).baseSet
      rw [hom_trivializationAt, Bundle.Trivialization.baseSet_continuousLinearMap]
      exact ⟨by simp [T, chartAt_self_eq], hScalar⟩
    let metricAt : T z →L[ℝ] T z →L[ℝ] ℝ := weightedInner z
    let α : T z →L[ℝ] ℝ := metricAt ((τ.symmL ℝ z) v)
    have hτ : (show Plane.{u} →L[ℝ] Plane.{u} from τ.symmL ℝ z) = 1 :=
      TangentBundle.symmL_model_space x z
    have hv (a : Plane.{u}) : (show Plane.{u} from (τ.symmL ℝ z) a) = a :=
      (congrArg (fun f : Plane.{u} →L[ℝ] Plane.{u} ↦ f a) hτ).trans rfl
    change (dualTriv.continuousLinearMapAt ℝ z α) w = weightedInner z v w
    calc
      _ = (dualTriv ⟨z, α⟩).2 w :=
        congrArg (fun f : Plane.{u} →L[ℝ] ℝ ↦ f w)
          (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ dualTriv hDual α)
      _ = scalarTriv.continuousLinearMapAt ℝ z (α ((τ.symmL ℝ z) w)) := rfl
      _ = (scalarTriv ⟨z, α ((τ.symmL ℝ z) w)⟩).2 :=
        Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ scalarTriv hScalar _
      _ = _ := congrArg₂ (fun a b : Plane.{u} ↦ weightedInner z a b) (hv v) (hv w)

open scoped Bundle in
private theorem weighted_enorm_ge
    (z : Plane.{u}) (v : TangentSpace 𝓘(ℝ, Plane.{u}) z) :
    let : RiemannianBundle (fun x : Plane.{u} ↦ TangentSpace 𝓘(ℝ, Plane.{u}) x) :=
      ⟨warpedMetric.toRiemannianMetric⟩
    let w : Plane.{u} := v
    ‖w‖ₑ ≤ ‖v‖ₑ := by
  let : RiemannianBundle (fun x : Plane.{u} ↦ TangentSpace 𝓘(ℝ, Plane.{u}) x) :=
    ⟨warpedMetric.toRiemannianMetric⟩
  let w : Plane.{u} := v
  change ‖w‖ₑ ≤ ‖v‖ₑ
  have h : ‖w‖ ≤ ‖v‖ := by
    rw [norm_eq_sqrt_real_inner (F := TangentSpace 𝓘(ℝ, Plane.{u}) z) v]
    change ‖w‖ ≤ Real.sqrt (weightedInner z w w)
    rw [← Real.sqrt_sq (norm_nonneg w)]
    exact Real.sqrt_le_sqrt (norm_sq_le_weightedInner z v)
  exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp h)

open scoped Bundle in
private theorem edist_le_warped (x y : Plane.{u}) :
    let : RiemannianBundle (fun x : Plane.{u} ↦ TangentSpace 𝓘(ℝ, Plane.{u}) x) :=
      ⟨warpedMetric.toRiemannianMetric⟩
    edist x y ≤ riemannianEDist 𝓘(ℝ, Plane.{u}) x y := by
  let : RiemannianBundle (fun x : Plane.{u} ↦ TangentSpace 𝓘(ℝ, Plane.{u}) x) :=
    ⟨warpedMetric.toRiemannianMetric⟩
  change edist x y ≤ riemannianEDist 𝓘(ℝ, Plane.{u}) x y
  simp only [riemannianEDist, le_iInf_iff]
  intro γ hγ
  let path : ℝ → Plane.{u} := γ ∘ (projIcc 0 1 zero_le_one)
  have hPath : ContDiffOn ℝ 1 path (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (hγ.comp_contMDiffOn contMDiffOn_projIcc)
  rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc,
    pathELength_eq_lintegral_mfderivWithin_Icc]
  have hEndpoints : edist x y = ‖path 1 - path 0‖ₑ := by
    rw [edist_comm, edist_eq_enorm_sub]
    simp [path]
  rw [hEndpoints]
  refine (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hPath zero_le_one).trans ?_
  apply lintegral_mono
  intro t
  simp only [mfderivWithin_eq_fderivWithin, ← fderivWithin_derivWithin]
  exact weighted_enorm_ge (path t) _

private theorem plane_t2 : T2Space Plane.{u} :=
  (PiLp.homeomorph 2 (fun _ : ULift.{u} (Fin 2) ↦ ℝ)).symm.t2Space

open scoped Bundle in
set_option synthInstance.maxHeartbeats 150000 in
private theorem warped_complete :
    letI : T2Space Plane.{u} := plane_t2
    IsComplete (n := 2) (M := Plane.{u}) warpedMetric.{u} := by
  let : T2Space Plane.{u} := plane_t2
  let flat : EMetricSpace Plane.{u} := inferInstance
  unfold IsComplete
  let : RiemannianBundle (fun x : Plane.{u} ↦ TangentSpace 𝓘(ℝ, Plane.{u}) x) :=
    ⟨warpedMetric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle Plane.{u}
      (fun x : Plane.{u} ↦ TangentSpace 𝓘(ℝ, Plane.{u}) x) :=
    ⟨warpedMetric.inner, warpedMetric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let warped : EMetricSpace Plane.{u} := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Plane.{u}) Plane.{u}
  change @CompleteSpace Plane.{u} warped.toUniformSpace
  apply @EMetric.complete_of_cauchySeq_tendsto Plane.{u} warped.toPseudoEMetricSpace
  intro s hs
  have hFlat : @CauchySeq Plane.{u} ℕ flat.toUniformSpace _ s := by
    apply (@EMetric.cauchySeq_iff Plane.{u} ℕ flat.toPseudoEMetricSpace _ _ s).2
    intro ε hε
    obtain ⟨N, hN⟩ := (@EMetric.cauchySeq_iff Plane.{u} ℕ warped.toPseudoEMetricSpace _ _ s).mp hs ε hε
    exact ⟨N, fun m hm k hk ↦ (edist_le_warped (s m) (s k)).trans_lt (hN m hm k hk)⟩
  let : EMetricSpace Plane.{u} := flat
  exact cauchySeq_tendsto_of_complete hFlat

end OMA.S_mo_314092

namespace OMA.S_mo_314092

universe u

private noncomputable def exampleU (z : Plane.{u}) : ℝ :=
  (component z 0) ^ 2

private noncomputable def weights (z : Plane.{u}) (i : Fin 2) : ℝ :=
  if i = 0 then 1 else warp z ^ 2

private theorem chartMetric_warped (x z : Plane.{u}) :
    chartMetric warpedMetric x z = Matrix.diagonal (weights z) := by
  ext i j
  let e := extChartAt 𝓘(ℝ, Plane.{u}) x
  have hSymm : (e.symm : Plane.{u} → Plane.{u}) = id := by
    simp [e, chartAt_self_eq]
  have hTarget : e.target = Set.univ := by simp [e, chartAt_self_eq]
  let D := mfderivWithin 𝓘(ℝ, Plane.{u}) 𝓘(ℝ, Plane.{u}) e.symm e.target z
  have hD (v : Plane.{u}) : (show Plane.{u} from D v) = v := by
    have h : (show Plane.{u} →L[ℝ] Plane.{u} from D) =
        fderivWithin ℝ (e.symm : Plane.{u} → Plane.{u}) e.target z :=
      mfderivWithin_eq_fderivWithin
    have hApplied := congrArg (fun L : Plane.{u} →L[ℝ] Plane.{u} ↦ L v) h
    refine hApplied.trans ?_
    rw [hSymm, hTarget, fderivWithin_univ, fderiv_id, ContinuousLinearMap.id_apply]
  have hCoord (v w : Plane.{u}) :
      weightedInner (e.symm z) (D v) (D w) = weightedInner z v w := by
    calc
      _ = weightedInner (e.symm z) v w :=
        congrArg₂ (fun v w : Plane.{u} ↦ weightedInner (e.symm z) v w) (hD v) (hD w)
      _ = _ := congrArg (fun f : Plane.{u} → Plane.{u} ↦ weightedInner (f z) v w) hSymm
  change weightedInner (e.symm z) (D (EuclideanSpace.single (ULift.up i) 1))
    (D (EuclideanSpace.single (ULift.up j) 1)) = _
  refine (hCoord _ _).trans ?_
  fin_cases i <;> fin_cases j <;>
    norm_num [weightedInner_apply, Matrix.diagonal, PiLp.single_apply, component, weights]

private theorem volumeFactor_warped (x z : Plane.{u}) :
    volumeFactor warpedMetric x z = warp z := by
  rw [volumeFactor, chartMetric_warped, Matrix.det_diagonal, Fin.prod_univ_two]
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [weights, h, Real.sqrt_sq (warp_pos z).le]

private theorem partial_exampleU (z : Plane.{u}) (i : Fin 2) :
    fderiv ℝ exampleU z (EuclideanSpace.single (ULift.up i) 1) = if i = 0 then 2 * (component z 0) else 0 := by
  have h : HasFDerivAt exampleU ((2 * (component z 0)) • coord 0) z := by
    simpa [Nat.cast_ofNat, two_nsmul, two_mul, pow_one, exampleU, coord, component] using!
      ((coord 0).hasFDerivAt (x := z)).pow 2
  rw [h.fderiv]
  by_cases hi : i = 0
  · subst i
    simp [coord, component]
  · simp [coord, component, hi, Ne.symm hi]

private theorem warp_hasFDerivAt (z : Plane.{u}) :
    HasFDerivAt warp ((warp z * (component z 0) ^ 3) • coord 0) z := by
  have h := (((coord 0).hasFDerivAt (x := z)).pow 4 |>.mul_const (4 : ℝ)⁻¹).exp
  convert! h using 1
  ext v
  simp [warp, coord, component]
  ring

private theorem partial_flux (z : Plane.{u}) :
    fderiv ℝ (fun p : Plane.{u} ↦ warp p * (2 * (component p 0))) z (EuclideanSpace.single (ULift.up (0 : Fin 2)) 1) =
      warp z * (2 + 2 * (component z 0) ^ 4) := by
  have h : HasFDerivAt (fun p : Plane.{u} ↦ 2 * (component p 0)) ((2 : ℝ) • coord 0) z :=
    (coord 0).hasFDerivAt.const_mul (2 : ℝ)
  have hMul := (warp_hasFDerivAt z).mul h
  change (fderiv ℝ (warp * (fun p : Plane.{u} ↦ 2 * (component p 0))) z) (EuclideanSpace.single (ULift.up (0 : Fin 2)) 1) = _
  rw [hMul.fderiv]
  simp [coord, component]
  ring

private theorem laplacian_example (z : Plane.{u}) :
    laplacian warpedMetric exampleU z = 2 + 2 * (component z 0) ^ 4 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hInv (p : Plane.{u}) : (Ring.inverse (weights p)) 0 = 1 := by
    have hUnit : IsUnit (weights p) := Pi.isUnit_iff.mpr fun i ↦ by
      by_cases hi : i = 0
      · simp [weights, hi]
      · simp [weights, hi, (warp_pos p).ne']
    have h := congrFun (Ring.inverse_mul_cancel (weights p) hUnit) (0 : Fin 2)
    change (Ring.inverse (weights p)) 0 * weights p 0 = (1 : ℝ) at h
    rw [show weights p 0 = 1 by simp [weights], mul_one] at h
    exact h
  simp only [laplacian, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id_eq, volumeFactor_warped, chartMetric_warped,
    Matrix.inv_diagonal, Fin.sum_univ_two, partial_exampleU, Matrix.diagonal_apply,
    h10, if_false, if_true, zero_mul, mul_zero, add_zero, fderiv_const_apply, zero_apply]
  have flux_eq :
      (fun p : Plane.{u} ↦ warp p * ((Ring.inverse (weights p)) 0 * (2 * component p 0))) =
        fun p : Plane.{u} ↦ warp p * (2 * component p 0) := by
    funext p
    exact congrArg (fun a : ℝ ↦ warp p * (a * (2 * component p 0))) (hInv p) |>.trans (by simp)
  rw [flux_eq, partial_flux]
  exact mul_div_cancel_left₀ _ (warp_pos z).ne'

end OMA.S_mo_314092

open OMA.S_mo_314092 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314092.main) := by
  intro h
  have hs : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) 2 exampleU :=
    ((coord 0).contDiff.pow 2).contMDiff
  have hPlane := @h 2 Plane inferInstance plane_t2 inferInstance inferInstance inferInstance
  have hzero := hPlane warpedMetric warped_complete exampleU hs
    (fun z ↦ sq_nonneg ((component z 0)))
    (fun z ↦ by rw [laplacian_example]; unfold exampleU; nlinarith [sq_nonneg ((component z 0) ^ 2)])
    (EuclideanSpace.single (ULift.up (0 : Fin 2)) (1 : ℝ))
  norm_num [exampleU, component] at hzero
