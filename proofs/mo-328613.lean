import OMAStatements.S_mo_328613

open Set Filter Metric Complex
open scoped Manifold ContDiff ENNReal Topology Real

namespace OMA.S_mo_328613

private def firstChart : Set (ℂ × ℂ) := {p | p.1 ≠ 0}

private def secondChart : Set (ℂ × ℂ) := {p | p.2 ≠ 0}

private lemma firstChart_open : IsOpen firstChart :=
  isOpen_ne.preimage continuous_fst

private lemma secondChart_open : IsOpen secondChart :=
  isOpen_ne.preimage continuous_snd

private def domainOf (i : ℕ) : Set (ℂ × ℂ) :=
  if i = 0 then firstChart else secondChart

private def weight (i : ℕ) : ℂ := if i = 0 then 1 else 0

private noncomputable def transitionOf (i j : ℕ) (p : ℂ × ℂ) : ℂ :=
  Complex.exp ((weight i - weight j) * (p.1⁻¹ * p.2⁻¹))

private noncomputable def puncturedBundle :
    HolomorphicLineBundle (ℂ × ℂ) ({0}ᶜ : Set (ℂ × ℂ)) where
  domain := domainOf
  open_domain i := by
    by_cases hi : i = 0 <;> simp [domainOf, hi, firstChart_open, secondChart_open]
  covers := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩ hp
      have hp0 : p = 0 := hp
      subst p
      by_cases h : i = 0 <;> simp [domainOf, h, firstChart, secondChart] at hi
    · intro hp
      by_cases h : p.1 = 0
      · refine ⟨1, ?_⟩
        simpa [domainOf, secondChart] using (show p.2 ≠ 0 from fun h' =>
          hp (by ext <;> assumption))
      · exact ⟨0, by simpa [domainOf, firstChart] using h⟩
  transition := transitionOf
  holomorphic i j := by
    apply ContDiffOn.contMDiffOn
    apply AnalyticOnNhd.contDiffOn_of_completeSpace
    intro p hp
    by_cases h : weight i = weight j
    · have heq : transitionOf i j = fun _ => 1 := by
        funext q
        simp [transitionOf, h]
      rw [heq]
      exact analyticAt_const
    · have hcoords : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · exact False.elim (h (by simp [weight, hi, hj]))
        · exact ⟨by simpa [domainOf, hi, firstChart] using hp.1,
            by simpa [domainOf, hj, secondChart] using hp.2⟩
        · exact ⟨by simpa [domainOf, hj, firstChart] using hp.2,
            by simpa [domainOf, hi, secondChart] using hp.1⟩
        · exact False.elim (h (by simp [weight, hi, hj]))
      have a : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1⁻¹) p :=
        analyticAt_fst.inv hcoords.1
      have b : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2⁻¹) p :=
        analyticAt_snd.inv hcoords.2
      exact (analyticAt_const.mul (a.mul b)).cexp'
  nonvanishing _ _ _ _ _ := Complex.exp_ne_zero _
  cocycle i j k p _ _ _ := by
    simp only [transitionOf, ← Complex.exp_add]
    congr 1
    ring

private lemma origin_analytic :
    IsComplexAnalyticSet (ℂ × ℂ) ({0} : Set (ℂ × ℂ)) := by
  refine ⟨isClosed_singleton, ?_⟩
  intro p _
  let f (i : Fin 2) (q : ℂ × ℂ) := if i = 0 then q.1 else q.2
  refine ⟨univ, 2, f, isOpen_univ, mem_univ _, ?_, ?_⟩
  · intro i
    apply ContDiffOn.contMDiffOn
    by_cases hi : i = 0
    · simpa [f, hi] using
        (show ContDiffOn ℂ ω (fun q : ℂ × ℂ => q.1) univ by fun_prop)
    · simpa [f, hi] using
        (show ContDiffOn ℂ ω (fun q : ℂ × ℂ => q.2) univ by fun_prop)
  · intro q _
    change q = 0 ↔ ∀ i, f i q = 0
    constructor
    · rintro rfl i
      simp [f]
    · intro h
      exact Prod.ext (by simpa [f] using h 0) (by simpa [f] using h 1)

private lemma origin_codimension :
    HasComplexCodimensionAtLeastTwo (ℂ × ℂ) ({0} : Set (ℂ × ℂ)) := by
  intro p _
  refine ⟨univ, isOpen_univ, mem_univ _, ?_, ?_⟩
  · simp [chartAt_self_eq]
  · simp [inter_univ, dimH_singleton, Module.finrank_prod]
    norm_num

/-- A logarithmic derivative in the first coordinate, multiplied by that coordinate. -/
private noncomputable def logDerivative (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  p.1 * fderiv ℂ f p (1, 0) / f p

private lemma logDerivative_differentiable {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hf : AnalyticAt ℂ f p) (hn : f p ≠ 0) :
    DifferentiableAt ℂ (logDerivative f) p := by
  have hnum : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.1 * fderiv ℂ f q (1, 0)) p :=
    differentiableAt_fst.mul
      (hf.fderiv.differentiableAt.clm_apply (differentiableAt_const (1, 0)))
  unfold logDerivative
  simp only [div_eq_mul_inv]
  exact hnum.mul (hf.differentiableAt.inv hn)

private lemma first_derivative {f : ℂ × ℂ → ℂ} {z w : ℂ}
    (hf : AnalyticAt ℂ f (z, w)) :
    HasDerivAt (fun u => f (u, w)) (fderiv ℂ f (z, w) (1, 0)) z :=
  hf.differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_id z).prodMk (hasDerivAt_const z w))

private lemma logDerivative_glue {a b : ℂ × ℂ → ℂ} {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (ha : AnalyticAt ℂ a (z, w))
    (hb : AnalyticAt ℂ b (z, w)) (hbn : b (z, w) ≠ 0)
    (h : (fun u => a (u, w)) =ᶠ[𝓝 z]
      (fun u => Complex.exp (u⁻¹ * w⁻¹) * b (u, w))) :
    logDerivative a (z, w) = logDerivative b (z, w) + (-w⁻¹) * z⁻¹ := by
  have hex := (Complex.hasDerivAt_exp (z⁻¹ * w⁻¹)).comp z
    ((hasDerivAt_id z).inv hz |>.mul_const w⁻¹)
  have hd := ((hex.mul (first_derivative hb)).congr_of_eventuallyEq h).unique
    (first_derivative ha)
  have hv := h.eq_of_nhds
  have he := Complex.exp_ne_zero (z⁻¹ * w⁻¹)
  simp only [Function.comp_apply, id_eq, Pi.inv_apply] at hd
  change a (z, w) = _ at hv
  change z * fderiv ℂ a (z, w) (1, 0) / a (z, w) = _
  unfold logDerivative
  rw [← hd, hv]
  field_simp [hz, hw, hbn, he]
  ring

private lemma ball_pair {z w : ℂ} {R : ℝ} (hz : z ∈ ball 0 R) (hw : w ∈ ball 0 R) :
    (z, w) ∈ ball (0 : ℂ × ℂ) R := by
  change max (dist z 0) (dist w 0) < R
  exact max_lt_iff.mpr ⟨hz, hw⟩

private lemma sphere_ne_zero {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ sphere 0 r) :
    z ≠ 0 := by
  rintro rfl
  have h : (0 : ℝ) = r := by simpa using hz
  exact hr.ne' h.symm

private lemma cannot_glue {W : Set (ℂ × ℂ)} (hW : IsOpen W) (h0 : (0 : ℂ × ℂ) ∈ W)
    {a b : ℂ × ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a (firstChart ∩ W))
    (hb : AnalyticOnNhd ℂ b (secondChart ∩ W))
    (han : ∀ p ∈ firstChart ∩ W, a p ≠ 0)
    (hbn : ∀ p ∈ secondChart ∩ W, b p ≠ 0)
    (hglue : ∀ p ∈ W, p.1 ≠ 0 → p.2 ≠ 0 →
      a p = Complex.exp (p.1⁻¹ * p.2⁻¹) * b p) : False := by
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hW 0 h0
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hsmall : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hcircle : sphere (0 : ℂ) r ⊆ closedBall 0 r := sphere_subset_closedBall
  have inW {z w : ℂ} (hz : z ∈ closedBall 0 r) (hw : w ∈ closedBall 0 r) :
      (z, w) ∈ W := hRW (ball_pair (hsmall hz) (hsmall hw))
  have hka : sphere (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r ⊆ firstChart ∩ W :=
    fun p hp => ⟨sphere_ne_zero hr hp.1, inW (hcircle hp.1) hp.2⟩
  have hca : ContinuousOn (logDerivative a) (sphere (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r) := by
    intro p hp
    exact (logDerivative_differentiable (ha p (hka hp)) (han p (hka hp))).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : ℂ) r).prod
    (isCompact_closedBall (0 : ℂ) r)).exists_bound_of_continuousOn hca
  let C := 2 * Real.pi * r * M
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr (by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  obtain ⟨t, ht, htr⟩ := exists_between
    (show 0 < min r (‖c‖ / (|C| + 1)) from lt_min hr (div_pos hc (by positivity)))
  have htr' := lt_of_lt_of_le htr (min_le_left _ _)
  have htC := lt_of_lt_of_le htr (min_le_right _ _)
  let w : ℂ := t
  have hwn : w ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hnw : ‖w‖ = t := by simp [w, abs_of_pos ht]
  have hwr : w ∈ closedBall 0 r := by simpa [Metric.mem_closedBall, hnw] using htr'.le
  have hdb : DifferentiableOn ℂ (fun z => logDerivative b (z, w)) (ball (0 : ℂ) R) := by
    intro z hz
    have hp : (z, w) ∈ secondChart ∩ W :=
      ⟨hwn, hRW (ball_pair hz (hsmall hwr))⟩
    exact ((logDerivative_differentiable (hb _ hp) (hbn _ hp)).comp z
      (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => (u, w)) z)).differentiableWithinAt
  have hbZero : (∮ z in C(0, r), logDerivative b (z, w)) = 0 :=
    (hdb.diffContOnCl_ball hsmall).circleIntegral_eq_zero hr.le
  have hInv : (∮ z in C(0, r), z⁻¹) = c := by
    simpa only [sub_zero, c] using
      circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hr : (0 : ℂ) ∈ ball 0 r)
  have hA : (∮ z in C(0, r), logDerivative a (z, w)) = (-w⁻¹) * c := by
    rw [circleIntegral.integral_congr hr.le (g := fun z =>
      logDerivative b (z, w) + (-w⁻¹) * z⁻¹)]
    · have hbi : CircleIntegrable (fun z => logDerivative b (z, w)) 0 r :=
        (hdb.continuousOn.mono (hcircle.trans hsmall)).circleIntegrable hr.le
      have hii : CircleIntegrable (fun z : ℂ => (-w⁻¹) * z⁻¹) 0 r := by
        apply ContinuousOn.circleIntegrable hr.le
        intro z hz
        exact (continuousAt_const.mul (continuousAt_inv₀ (sphere_ne_zero hr hz))).continuousWithinAt
      rw [circleIntegral.integral_add hbi hii, hbZero, zero_add,
        circleIntegral.integral_const_mul, hInv]
    · intro z hz
      have hza : (z, w) ∈ firstChart ∩ W := hka ⟨hz, hwr⟩
      have hzb : (z, w) ∈ secondChart ∩ W := ⟨hwn, hza.2⟩
      apply logDerivative_glue hza.1 hwn (ha _ hza) (hb _ hzb) (hbn _ hzb)
      have hpre : IsOpen ((fun u : ℂ => (u, w)) ⁻¹' (firstChart ∩ W)) :=
        (firstChart_open.inter hW).preimage (continuous_id.prodMk continuous_const)
      filter_upwards [hpre.mem_nhds hza] with u hu
      exact hglue (u, w) hu.2 hu.1 hwn
  have hbound : ‖(∮ z in C(0, r), logDerivative a (z, w))‖ ≤ C :=
    circleIntegral.norm_integral_le_of_norm_le_const hr.le
      (fun z hz => hM (z, w) ⟨hz, hwr⟩)
  rw [hA, norm_mul, norm_neg, norm_inv, hnw, ← div_eq_inv_mul] at hbound
  have hlarge := (div_le_iff₀ ht).1 hbound
  have hsmallC := (lt_div_iff₀ (by positivity : 0 < |C| + 1)).1 htC
  exact (not_lt_of_ge hlarge) (calc
    C * t ≤ (|C| + 1) * t := by
      gcongr
      linarith [le_abs_self C]
    _ < ‖c‖ := by simpa [mul_comm] using hsmallC)

end OMA.S_mo_328613

open OMA.S_mo_328613 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328613.main) := by
  intro h
  obtain ⟨B, ⟨e⟩⟩ := h (ℂ × ℂ) (ℂ × ℂ) {0} origin_analytic origin_codimension puncturedBundle
  have hcover : (0 : ℂ × ℂ) ∈ ⋃ j, B.domain j := B.covers.symm ▸ mem_univ _
  obtain ⟨j, hj⟩ := mem_iUnion.1 hcover
  apply cannot_glue (B.open_domain j) hj (a := e.scalar 0 j) (b := e.scalar 1 j)
  · exact (firstChart_open.inter (B.open_domain j)).analyticOn_iff_analyticOnNhd.1
      (e.holomorphic 0 j).contDiffOn.analyticOn
  · exact (secondChart_open.inter (B.open_domain j)).analyticOn_iff_analyticOnNhd.1
      (e.holomorphic 1 j).contDiffOn.analyticOn
  · intro p hp
    exact e.nonvanishing 0 j p hp.1 hp.2
  · intro p hp
    exact e.nonvanishing 1 j p hp.1 hp.2
  · intro p hp hp₁ hp₂
    simpa [puncturedBundle, transitionOf, weight] using
      (e.compat_left 0 1 j p hp₁ hp₂ hp).symm
