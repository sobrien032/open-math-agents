import OMAStatements.S_mo_461639

open Set Metric Complex MeasureTheory
open scoped ContDiff ComplexConjugate Interval

namespace OMA.S_mo_461639

noncomputable section

private def height (x : ℝ) : ℝ := (x + 3)^2 + 1

private theorem height_pos (x : ℝ) : 0 < height x := by
  unfold height
  positivity

private theorem one_le_height (x : ℝ) : 1 ≤ height x := by
  unfold height
  linarith [sq_nonneg (x + 3)]

private def stretch (z : ℂ) : ℂ := ⟨z.re, height z.re * z.im⟩

private def compress (z : ℂ) : ℂ := ⟨z.re, z.im / height z.re⟩

private theorem compress_stretch (z : ℂ) : compress (stretch z) = z := by
  apply Complex.ext
  · rfl
  · change height z.re * z.im / height z.re = z.im
    rw [mul_comm, mul_div_cancel_right₀ _ (height_pos _).ne']

private theorem stretch_compress (z : ℂ) : stretch (compress z) = z := by
  apply Complex.ext
  · rfl
  · change height z.re * (z.im / height z.re) = z.im
    rw [mul_comm, div_mul_cancel₀ _ (height_pos _).ne']

private theorem smooth_stretch : ContDiff ℝ ∞ stretch := by
  rw [show stretch = (fun z : ℂ => ofReal z.re + ofReal (height z.re * z.im) * I) by
    funext z
    apply Complex.ext <;> simp [stretch] ]
  have hb : ContDiff ℝ ∞ (fun z : ℂ => height z.re) :=
    ((reCLM.contDiff.add contDiff_const).pow 2).add contDiff_const
  have h := hb.mul imCLM.contDiff
  exact (ofRealCLM.contDiff.comp reCLM.contDiff).add
    ((ofRealCLM.contDiff.comp h).mul contDiff_const)

private theorem smooth_compress : ContDiff ℝ ∞ compress := by
  rw [show compress = (fun z : ℂ => ofReal z.re + ofReal (z.im / height z.re) * I) by
    funext z
    apply Complex.ext <;> simp [compress] ]
  have hb : ContDiff ℝ ∞ (fun z : ℂ => height z.re) :=
    ((reCLM.contDiff.add contDiff_const).pow 2).add contDiff_const
  have h := imCLM.contDiff.div hb (fun z => (height_pos z.re).ne')
  exact (ofRealCLM.contDiff.comp reCLM.contDiff).add
    ((ofRealCLM.contDiff.comp h).mul contDiff_const)

private def flatten : ℂ ≃ₜ ℂ where
  toFun := compress
  invFun := stretch
  left_inv := stretch_compress
  right_inv := compress_stretch
  continuous_toFun := smooth_compress.continuous
  continuous_invFun := smooth_stretch.continuous

private def domain : Set ℂ := flatten ⁻¹' ball 0 1

private def region : Set ℂ := ball 0 1

private theorem domain_frontier :
    frontier domain = flatten ⁻¹' sphere 0 1 := by
  rw [domain, ← flatten.preimage_frontier, frontier_ball 0 one_ne_zero]

private def potential (z : ℂ) : ℝ :=
  z.re^2 + 3 * z.re - z.re^3 - (1/4) * z.re^4 +
    (1/2) * z.im^2 * (height z.re)⁻¹

private def exteriorField (z : ℂ) : ℂ :=
  ⟨2 * z.re + 3 - 3 * z.re^2 - z.re^3 -
      (z.re + 3) * z.im^2 * ((height z.re)^2)⁻¹,
    z.im / height z.re⟩

private theorem potential_gradient (z : ℂ) : HasGradientAt potential (exteriorField z) z := by
  have hr := reCLM.hasFDerivAt (x := z)
  have hi := imCLM.hasFDerivAt (x := z)
  have hscale : HasFDerivAt (fun w : ℂ => height w.re) _ z :=
    ((hr.add_const (3 : ℝ)).pow 2).add_const (1 : ℝ)
  have hinv := (hasFDerivAt_inv (height_pos z.re).ne').comp z hscale
  have hpoly := (((hr.pow 2).add (hr.const_mul 3)).sub
    (hr.pow 3)).sub ((hr.pow 4).const_mul (1/4))
  have hquad := ((hi.pow 2).const_mul (1/2)).mul hinv
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hpoly.add hquad).congr_fderiv ?_
  ext w
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, reCLM_apply, imCLM_apply,
    nsmul_eq_mul, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, exteriorField]
  change _ = w.re * (2 * z.re + 3 - 3 * z.re^2 - z.re^3 -
      (z.re + 3) * z.im^2 * ((height z.re)^2)⁻¹) - w.im * -(z.im / height z.re)
  simp only [show (2 : ℕ) - 1 = 1 by decide, show (3 : ℕ) - 1 = 2 by decide,
    show (4 : ℕ) - 1 = 3 by decide, pow_one, div_eq_mul_inv]
  ring

private theorem exteriorField_continuous : Continuous exteriorField := by
  rw [show exteriorField = (fun z : ℂ =>
      ofReal (2 * z.re + 3 - 3 * z.re^2 - z.re^3 -
        (z.re + 3) * z.im^2 * ((height z.re)^2)⁻¹) +
      ofReal (z.im / height z.re) * I) by
    funext z
    apply Complex.ext <;> simp only [exteriorField, ofReal_re, ofReal_im, add_re, add_im,
      mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] ]
  have hb : Continuous (fun z : ℂ => height z.re) := by unfold height; fun_prop
  have hpoly : Continuous (fun z : ℂ => 2 * z.re + 3 - 3 * z.re^2 - z.re^3) := by fun_prop
  have hcoef : Continuous (fun z : ℂ => (z.re + 3) * z.im^2) := by fun_prop
  have hinv := (hb.pow 2).inv₀ (fun z => pow_ne_zero _ (height_pos z.re).ne')
  exact (continuous_ofReal.comp (hpoly.sub (hcoef.mul hinv))).add
    ((continuous_ofReal.comp (continuous_im.div hb (fun z => (height_pos z.re).ne'))).mul
      continuous_const)

private theorem field_stretch {z : ℂ} (hz : ‖z‖ = 1) : exteriorField (stretch z) = z := by
  have hunit : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hn := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply, ← sq, ← sq] at hn
    exact hn
  have hb := (height_pos z.re).ne'
  apply Complex.ext
  · change 2 * z.re + 3 - 3 * z.re^2 - z.re^3 -
       (z.re + 3) * (height z.re * z.im)^2 * ((height z.re)^2)⁻¹ = z.re
    have hcancel : (height z.re * z.im)^2 * ((height z.re)^2)⁻¹ = z.im ^ 2 := by
      field_simp
    rw [mul_assoc, hcancel]
    rw [show z.im ^ 2 = 1 - z.re ^ 2 by linarith]
    ring
  · change height z.re * z.im / height z.re = z.im
    rw [mul_comm, mul_div_cancel_right₀ _ hb]

private def unitWalk : ℝ → ℂ := circleMap 0 1

private def boundaryWalk : ℝ → ℂ := stretch ∘ unitWalk

private theorem unitWalk_norm (t : ℝ) : ‖unitWalk t‖ = 1 := by
  simp [unitWalk]

private theorem unitWalk_image : unitWalk '' Icc 0 (2 * Real.pi) = sphere 0 1 := by
  calc
    unitWalk '' Icc 0 (2 * Real.pi) = range (circleMap 0 1) := by
      simpa only [unitWalk, zero_add] using (periodic_circleMap 0 1).image_Icc Real.two_pi_pos 0
    _ = sphere 0 1 := by rw [range_circleMap, abs_one]

private theorem unitWalk_zero : unitWalk 0 = 1 := by simp [unitWalk, circleMap]

private theorem unitWalk_end : unitWalk (2 * Real.pi) = 1 := by
  rw [← unitWalk_zero]
  simpa only [unitWalk, zero_add] using periodic_circleMap 0 1 0

private theorem boundaryWalk_smooth : ContDiff ℝ ∞ boundaryWalk :=
  smooth_stretch.comp (contDiff_circleMap 0 1)

private theorem boundaryWalk_regular (t : ℝ) : deriv boundaryWalk t ≠ 0 := by
  intro hz
  have h := (smooth_compress.differentiable (by simp) (boundaryWalk t)).hasFDerivAt
  have hc := h.comp_hasDerivAt t
    ((boundaryWalk_smooth.differentiable (by simp) t).hasDerivAt)
  have heq : compress ∘ boundaryWalk = unitWalk := funext fun s => compress_stretch _
  rw [heq, hz, map_zero] at hc
  exact deriv_circleMap_ne_zero (c := 0) (θ := t) one_ne_zero hc.deriv

private theorem boundaryWalk_circuit : PiecewiseSmoothCircuit boundaryWalk := by
  refine ⟨boundaryWalk_smooth.continuous.continuousOn, ?_, 1,
    fun i => (i.val : ℝ) * (2 * Real.pi), by decide, ?_, ?_, ?_, ?_⟩
  · simp [boundaryWalk, unitWalk_zero, unitWalk_end]
  · intro i j hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show i.val < j.val from hij))
      Real.two_pi_pos
  · simp
  · simp
  · intro i
    exact ⟨boundaryWalk_smooth.contDiffOn, fun t _ => boundaryWalk_regular t⟩

private theorem boundaryWalk_image :
    boundaryWalk '' Icc 0 (2 * Real.pi) = frontier domain := by
  rw [domain_frontier, boundaryWalk, image_comp, unitWalk_image]
  exact (congrFun flatten.symm.preimage_symm (sphere 0 1)).symm

private theorem field_walk : exteriorField ∘ boundaryWalk = unitWalk :=
  funext fun t => field_stretch (unitWalk_norm t)

private theorem unitWalk_turn : OneTurnAround unitWalk 0 := by
  refine ⟨id, continuous_id.continuousOn, ?_, fun t _ => ⟨?_, ?_⟩⟩
  · simp [abs_of_pos Real.two_pi_pos]
  · exact circleMap_ne_center one_ne_zero
  · simp [unitWalk]

/-- Removing the standard circular motion keeps the stretched walk in the right half-plane. -/
private def angleCorrection (t : ℝ) : ℂ := boundaryWalk t * conj (unitWalk t)

private theorem correction_pos (t : ℝ) : 0 < (angleCorrection t).re := by
  change 0 < (stretch (unitWalk t) * conj (unitWalk t)).re
  change 0 < (unitWalk t).re * (unitWalk t).re -
    (height (unitWalk t).re * (unitWalk t).im) * -(unitWalk t).im
  have hnorm := Complex.normSq_eq_norm_sq (unitWalk t)
  rw [unitWalk_norm, one_pow, Complex.normSq_apply, ← sq, ← sq] at hnorm
  have hb := one_le_height (unitWalk t).re
  have hmul := mul_le_mul_of_nonneg_right hb (sq_nonneg (unitWalk t).im)
  nlinarith

private theorem boundaryWalk_turn : OneTurnAround boundaryWalk 0 := by
  refine ⟨fun t => t + (angleCorrection t).arg, ?_, ?_, fun t _ => ⟨?_, ?_⟩⟩
  · have hcont : Continuous angleCorrection :=
      boundaryWalk_smooth.continuous.mul (continuous_conj.comp (continuous_circleMap 0 1))
    have ha : Continuous (fun t => (angleCorrection t).arg) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (continuousAt_arg (mem_slitPlane_iff.mpr (Or.inl (correction_pos t)))).comp
        hcont.continuousAt
    exact (continuous_id.add ha).continuousOn
  · have stretch_one : stretch 1 = 1 := by apply Complex.ext <;> simp [stretch]
    simp only [angleCorrection, boundaryWalk, Function.comp_apply, unitWalk_end, unitWalk_zero,
      stretch_one, map_one, mul_one, arg_one, add_zero, sub_zero, abs_of_pos Real.two_pi_pos]
  · intro h
    have hp := correction_pos t
    simp [angleCorrection, h] at hp
  · have hnorm : ‖angleCorrection t‖ = ‖boundaryWalk t‖ := by
      simp [angleCorrection, unitWalk_norm]
    have hp : circleMap 0 ‖boundaryWalk t‖ ((angleCorrection t).arg) =
        angleCorrection t := by
      rw [← hnorm, circleMap_zero]
      exact norm_mul_exp_arg_mul_I _
    have hunit : conj (unitWalk t) * unitWalk t = 1 := by
      rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, unitWalk_norm, one_pow, ofReal_one]
    calc
      circleMap 0 ‖boundaryWalk t - 0‖ (t + (angleCorrection t).arg) =
          circleMap 0 ‖boundaryWalk t‖ (angleCorrection t).arg * unitWalk t := by
        rw [unitWalk, circleMap_zero_mul, mul_one, sub_zero, add_comm]
      _ = boundaryWalk t := by rw [hp, angleCorrection, mul_assoc, hunit, mul_one]

private theorem real_mem_domain (x : ℝ) : (x : ℂ) ∈ domain ↔ |x| < 1 := by
  have hfix : compress (x : ℂ) = (x : ℂ) := by
    apply Complex.ext <;> simp [compress]
  change compress (x : ℂ) ∈ ball 0 1 ↔ _
  rw [hfix, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]

/-- Coordinate order is height first, so Fubini produces horizontal slices. -/
private def coordinates : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm

private def horizontal (y x : ℝ) : ℂ := ofReal x + ofReal y * I

private theorem coordinates_apply (y x : ℝ) : coordinates (y, x) = horizontal y x := by
  simp [coordinates, horizontal, equivRealProdCLM_symm_apply]

private theorem horizontal_mem_domain {y x : ℝ} (h : |x| + |y| < 1) :
    horizontal y x ∈ domain := by
  change compress (horizontal y x) ∈ ball 0 1
  rw [mem_ball, dist_zero_right]
  apply lt_of_le_of_lt (norm_le_abs_re_add_abs_im _)
  have hb : |y / height x| ≤ |y| := by
    rw [abs_div, abs_of_pos (height_pos x)]
    exact div_le_self (abs_nonneg _) (one_le_height x)
  have hre : (horizontal y x).re = x := by simp [horizontal]
  have him : (horizontal y x).im = y := by simp [horizontal]
  change |(horizontal y x).re| + |(horizontal y x).im / height (horizontal y x).re| < 1
  rw [hre, him]
  linarith

private theorem chord_bound
    (f : ℂ → ℝ) (hcont : Continuous f) (hlip : LocallyLipschitzOn domain f)
    (hgrad : ∀ᵐ z : ℂ, z ∈ domain → ∀ p, HasGradientAt f p z → p ∈ closure region)
    (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
    f (ofReal a) - f (ofReal (-a)) ≤ 2 * a := by
  let r := (1 + a) / 2
  let δ := (1 - r) / 2
  have har : a < r := by dsimp [r]; linarith [ha.2]
  have hδ : 0 < δ := by dsimp [δ, r]; linarith [ha.2]
  have hrδ : r + δ < 1 := by dsimp [δ, r]; linarith [ha.2]
  have haa : -a ≤ a := by linarith [ha.1]
  let rect := Icc (-δ) δ ×ˢ Icc (-r) r
  have hrect : coordinates '' rect ⊆ domain := by
    rintro _ ⟨⟨y, x⟩, ⟨hy, hx⟩, rfl⟩
    rw [coordinates_apply]
    exact horizontal_mem_domain (lt_of_le_of_lt
      (add_le_add (abs_le.mpr hx) (abs_le.mpr hy)) hrδ)
  have hcompact : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hcompact.image coordinates.continuous) (hlip.mono hrect)
  have hF := hK.comp coordinates.lipschitz.lipschitzOnWith (mapsTo_image _ _)
  have hcoords : Measure.QuasiMeasurePreserving coordinates volume volume :=
    ⟨coordinates.continuous.measurable, Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
  have hgradCoords := hcoords.tendsto_ae.eventually hgrad
  let boundedDerivative (q : ℝ × ℝ) : Prop :=
    q ∈ interior rect → DifferentiableAt ℝ (f ∘ coordinates) q ∧
      ∀ p, HasGradientAt f p (coordinates q) → p ∈ closure region
  have hdiff : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), boundedDerivative q := by
    filter_upwards [hF.ae_differentiableWithinAt_of_mem_of_real (μ := volume), hgradCoords]
      with q hq hbound hqi
    have hqr := interior_subset hqi
    exact ⟨(hq hqr).differentiableAt (mem_interior_iff_mem_nhds.mp hqi),
      hbound (hrect (mem_image_of_mem _ hqr))⟩
  let good : Set ℝ := {y | ∀ᵐ x : ℝ, boundedDerivative (y, x)}
  have hgood : Dense good := (volume : Measure ℝ).dense_of_ae (Measure.ae_ae_of_ae_prod hdiff)
  have hzero : (0 : ℝ) ∈ closure (Ioo (-δ) δ ∩ good) :=
    isOpen_Ioo.inter_closure ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hgood 0⟩
  have hslice (y : ℝ) (hy : y ∈ Ioo (-δ) δ ∩ good) :
      (f ∘ horizontal y) a - (f ∘ horizontal y) (-a) ≤ 2 * a := by
    have hin (x : ℝ) (hx : x ∈ Icc (-a) a) : (y, x) ∈ interior rect := by
      change (y, x) ∈ interior (Icc (-δ) δ ×ˢ Icc (-r) r)
      rw [interior_prod_eq, interior_Icc, interior_Icc]
      exact ⟨hy.1, ⟨(neg_lt_neg har).trans_le hx.1, hx.2.trans_lt har⟩⟩
    have hmap : MapsTo (horizontal y) (Icc (-a) a) (coordinates '' rect) := by
      intro x hx
      exact ⟨(y, x), interior_subset (hin x hx), coordinates_apply y x⟩
    have hisometry : Isometry (horizontal y) := Isometry.of_dist_eq fun x x' => by
      simp only [horizontal, dist_add_right, isometry_ofReal.dist_eq]
    have hline := hisometry.lipschitz
    have hL := hK.comp hline.lipschitzOnWith hmap
    have hac : AbsolutelyContinuousOnInterval (f ∘ horizontal y) (-a) a := by
      apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K * 1)
      simpa only [uIcc_of_le haa] using hL
    have hle : deriv (f ∘ horizontal y) ≤ᵐ[volume.restrict (Icc (-a) a)] fun _ => (1 : ℝ) := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ x : ℝ, boundedDerivative (y, x) from hy.2] with x hdx hx
      obtain ⟨hd, hbound⟩ := hdx (hin x hx)
      have hf : DifferentiableAt ℝ f (horizontal y x) := by
        rw [← coordinates_apply]
        have hd' : DifferentiableAt ℝ (f ∘ coordinates)
            (coordinates.symm (coordinates (y, x))) := by
          simpa only [ContinuousLinearEquiv.symm_apply_apply] using hd
        have hh := hd'.comp (coordinates (y, x)) coordinates.symm.differentiableAt
        simpa only [Function.comp_assoc, ContinuousLinearEquiv.self_comp_symm, Function.comp_id]
          using hh
      have hp := hbound (gradient f (horizontal y x))
        (by rw [coordinates_apply]; exact hf.hasGradientAt)
      have hpn : ‖gradient f (horizontal y x)‖ ≤ 1 := by
        simpa [region, closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right] using hp
      have hlineDeriv := (ofRealCLM.hasDerivAt (x := x)).add_const (ofReal y * I)
      have hpRe : fderiv ℝ f (horizontal y x) 1 = (gradient f (horizontal y x)).re := by
        rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, Complex.inner,
          one_mul, Complex.conj_re]
      have hdline := hf.hasFDerivAt.comp_hasDerivAt x hlineDeriv
      have hd' : HasDerivAt (f ∘ horizontal y) (gradient f (horizontal y x)).re x := by
        rw [← hpRe]
        simpa [horizontal] using hdline
      exact hd'.deriv.trans_le ((re_le_norm _).trans hpn)
    calc
      (f ∘ horizontal y) a - (f ∘ horizontal y) (-a) =
          ∫ x in -a..a, deriv (f ∘ horizontal y) x := hac.integral_deriv_eq_sub.symm
      _ ≤ ∫ _ in -a..a, (1 : ℝ) :=
        intervalIntegral.integral_mono_ae_restrict haa hac.intervalIntegrable_deriv
          intervalIntegrable_const hle
      _ = 2 * a := by rw [intervalIntegral.integral_const]; simp [two_mul, sub_neg_eq_add]
  have hleft : Continuous (fun y => (f ∘ horizontal y) a - (f ∘ horizontal y) (-a)) := by
    unfold horizontal
    change Continuous (fun y : ℝ => f (ofReal a + ofReal y * I) -
      f (ofReal (-a) + ofReal y * I))
    fun_prop
  simpa [horizontal] using
    le_on_closure hslice hleft.continuousOn continuous_const.continuousOn hzero

private theorem no_extension
    (f : ℂ → ℝ) (hagree : EqOn f potential (domainᶜ)) (hcont : Continuous f)
    (hlip : LocallyLipschitzOn domain f)
    (hgrad : ∀ᵐ z : ℂ, z ∈ domain → ∀ p, HasGradientAt f p z → p ∈ closure region) : False := by
  have hEnds : f (ofReal 1) - f (ofReal (-1)) = 4 := by
    have hplus : ofReal 1 ∈ domainᶜ := by
      change ¬ ofReal 1 ∈ domain
      rw [real_mem_domain]
      norm_num
    have hminus : ofReal (-1) ∈ domainᶜ := by
      change ¬ ofReal (-1) ∈ domain
      rw [real_mem_domain]
      norm_num
    rw [hagree hplus, hagree hminus]
    norm_num [potential]
  have hlimit : (1 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  have hleft : Continuous (fun a : ℝ => f (ofReal a) - f (ofReal (-a))) :=
    (hcont.comp continuous_ofReal).sub (hcont.comp (continuous_ofReal.comp continuous_neg))
  have hle := le_on_closure (chord_bound f hcont hlip hgrad) hleft.continuousOn
    (continuous_id.const_mul 2).continuousOn hlimit
  change f (ofReal 1) - f (ofReal (-1)) ≤ 2 * 1 at hle
  linarith

end

end OMA.S_mo_461639

open OMA.S_mo_461639 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461639.main) := by
  intro affirmative
  have hopen : IsOpen domain := isOpen_ball.preimage flatten.continuous
  have hsimple : IsSimplyConnected domain := by
    rw [domain, flatten.isSimplyConnected_preimage]
    let := contractibleSpace_ball (x := (0 : ℂ)) (by norm_num : (0 : ℝ) < 1)
    exact SimplyConnectedSpace.ofContractible _
  have hcenter : (0 : ℂ) ∈ domain := by
    simpa using (real_mem_domain 0).2 (by norm_num)
  have hinner : (0 : ℂ) ∈ interior region := by
    rw [region, isOpen_ball.interior_eq]
    exact mem_ball_self zero_lt_one
  have hfieldImage : (exteriorField ∘ boundaryWalk) '' Icc 0 (2 * Real.pi) =
      frontier region := by
    rw [field_walk, unitWalk_image, region, frontier_ball 0 one_ne_zero]
  have htrace (z : ℂ) (_ : z ∈ frontier domain) :
      ContinuousWithinAt potential domainᶜ z ∧ ContinuousWithinAt exteriorField domainᶜ z :=
    ⟨(potential_gradient z).continuousAt.continuousWithinAt,
      exteriorField_continuous.continuousAt.continuousWithinAt⟩
  obtain ⟨f, hagree, hcont, hlip, hgrad⟩ := affirmative domain region potential exteriorField
    hopen hsimple (convex_ball 0 1) (fun z _ => potential_gradient z) htrace
    ⟨boundaryWalk, boundaryWalk_circuit, boundaryWalk_image, ⟨0, hcenter, boundaryWalk_turn⟩,
      hfieldImage, ⟨0, hinner, field_walk ▸ unitWalk_turn⟩⟩
  exact no_extension f hagree hcont hlip (Filter.Eventually.of_forall hgrad)
