import OMAStatements.S_mo_222571

open scoped MatrixGroups UpperHalfPlane unitInterval
open Set Function Filter Topology UpperHalfPlane ModularGroup

noncomputable section

namespace OMA.Mo222571Proof

open OMA.S_mo_222571
open Matrix.SpecialLinearGroup

private abbrev R₂ := MulAction.orbitRel SL(2, ℤ) UpperHalfPlane
private abbrev Q₂ := Quotient R₂

private abbrev q : UpperHalfPlane → Q₂ := Quotient.mk R₂

private theorem modularContinuous : ContinuousConstSMul SL(2, ℤ) UpperHalfPlane :=
  ⟨fun g => continuous_const_smul (g : SL(2, ℝ))⟩

private theorem q_open : IsOpenQuotientMap q := by
  let := modularContinuous
  exact MulAction.isOpenQuotientMap_quotientMk

private theorem disc : ProperlyDiscontinuousSMul SL(2, ℤ) UpperHalfPlane := by
  let f := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)
  have hf : Injective f := by
    intro a b hab
    ext i j
    exact Int.cast_injective (α := ℝ) (congrArg (fun g : SL(2, ℝ) => g i j) hab)
  let G := f.range
  have hG : ProperlyDiscontinuousSMul G UpperHalfPlane := inferInstance
  rw [Subgroup.properlyDiscontinuousSMul_iff] at hG
  refine ⟨fun hK hL => ((hG hK hL).preimage hf.injOn).subset ?_⟩
  intro g hg
  exact ⟨⟨g, rfl⟩, hg⟩

private theorem heightBound (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    (g • z).im ≤ max z.im z.im⁻¹ := by
  by_cases hc : g 1 0 = 0
  · obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
    rw [hn, ModularGroup.im_T_zpow_smul]
    exact le_max_left _ _
  · have hc1 : 1 ≤ (g 1 0)^2 := by
      rcases lt_or_gt_of_ne hc with h | h <;> nlinarith
    have hc2 : (1 : ℝ) ≤ (g 1 0 : ℝ)^2 := by exact_mod_cast hc1
    have hbound := z.c_mul_im_sq_le_normSq_denom (↑g : SL(2, ℝ))
    change ((g 1 0 : ℝ) * z.im)^2 ≤ Complex.normSq (denom (↑g : SL(2, ℝ)) z) at hbound
    have hsq : z.im ^ 2 ≤ Complex.normSq (denom (↑g : SL(2, ℝ)) z) := by
      calc
        z.im ^ 2 ≤ (g 1 0 : ℝ)^2 * z.im ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hc2
        _ = ((g 1 0 : ℝ) * z.im)^2 := (mul_pow ..).symm
        _ ≤ _ := hbound
    refine le_trans ?_ (le_max_right _ _)
    rw [ModularGroup.im_smul_eq_div_normSq]
    exact (div_le_iff₀ (normSq_denom_pos _ z.im_ne_zero)).mpr
      (by
        rw [mul_comm, ← div_eq_mul_inv]
        exact (le_div_iff₀ z.im_pos).mpr (by simpa only [pow_two] using hsq))

private abbrev Domain := ↥ModularGroup.fd

private abbrev qF (z : Domain) : Q₂ := q z.1

private theorem qF_surj : Surjective qF := by
  intro a
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective a
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  exact ⟨⟨g • z, hg⟩, Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)⟩

private theorem cont_qF : Continuous qF := continuous_quot_mk.comp continuous_subtype_val

private theorem compactTrunc (M : ℝ) : IsCompact {v : Domain | v.1.im ≤ M} := by
  have hs : {v : Domain | v.1.im ≤ M} =
      Subtype.val ⁻¹' ModularGroup.truncatedFundamentalDomain M := by
    ext v
    exact ⟨fun h => ⟨v.2, h⟩, fun h => h.2⟩
  rw [hs]
  exact ModularGroup.isClosed_fd.isClosedEmbedding_subtypeVal.isCompact_preimage
    (ModularGroup.isCompact_truncatedFundamentalDomain M)

-- An open quotient neighborhood of each orbit has representatives in a compact truncation.
private theorem qF_closed : IsClosedMap qF := by
  let := disc
  let := modularContinuous
  intro A hA
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  let M : ℝ := max z.im z.im⁻¹ + 1
  let U : Set UpperHalfPlane := {w | max w.im w.im⁻¹ < M}
  have hU : IsOpen U := isOpen_lt
    (continuous_im.max (continuous_im.inv₀ fun w => w.im_ne_zero)) continuous_const
  have hzU : z ∈ U := by change max z.im z.im⁻¹ < M; dsimp [M]; linarith
  have hcut : IsClosed (qF '' ({v : Domain | v.1.im ≤ M} ∩ A)) :=
    (((compactTrunc M).inter_right hA).image cont_qF).isClosed
  refine Filter.mem_of_superset
    (inter_mem ((q_open.isOpenMap _ hU).mem_nhds ⟨z, hzU, rfl⟩)
      (hcut.isOpen_compl.mem_nhds (fun h => hx (image_mono inter_subset_right h)))) ?_
  rintro x ⟨⟨w, hw, rfl⟩, hx'⟩ ⟨v, hv, he⟩
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he)
  exact hx' ⟨v, ⟨by change v.1.im ≤ M; rw [← hg]; exact (heightBound g w).trans hw.le, hv⟩, he⟩

private theorem qF_proper : IsProperMap qF := by
  let := disc
  let := modularContinuous
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨cont_qF, qF_closed, ?_⟩
  intro x
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  refine (compactTrunc (max z.im z.im⁻¹)).of_isClosed_subset
    (isClosed_singleton.preimage cont_qF) ?_
  intro v hv
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (mem_singleton_iff.mp hv))
  change v.1.im ≤ _
  rw [← hg]
  exact heightBound g z

private theorem qF_param {X : Type*} [TopologicalSpace X] :
    IsQuotientMap (Prod.map (id : X → X) qF) :=
  (isProperMap_id.prodMap qF_proper).isClosedMap.isQuotientMap
    (continuous_id.prodMap cont_qF) (surjective_id.prodMap qF_surj)

private abbrev R₃ : Setoid HyperbolicThree :=
  letI := projectiveAction
  MulAction.orbitRel PSL(2, ℤ) HyperbolicThree

private abbrev q₃ : HyperbolicThree → ModularQuotient := Quotient.mk R₃

private def splitMap : ModularQuotient → Q₂ × ℝ :=
  Quotient.lift (s := R₃) (Prod.map q id) (by
    intro p p' h
    obtain ⟨g, hg⟩ := h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
    change (a • p'.1, p'.2) = p at hg
    exact Prod.ext (Quotient.sound ⟨a, congrArg Prod.fst hg⟩) (congrArg Prod.snd hg).symm)

-- The normal coordinate is unchanged by the action, and the planar quotient map is open.
private def splitHomeo : ModularQuotient ≃ₜ Q₂ × ℝ := by
  have hprod := q_open.prodMap (IsOpenQuotientMap.id (X := ℝ))
  have hinj : Injective splitMap := by
    intro x y
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨p', rfl⟩ := Quotient.mk_surjective y
    intro h
    have hf : q p.1 = q p'.1 := congrArg Prod.fst h
    have hs : p.2 = p'.2 := congrArg (fun v : Q₂ × ℝ => v.2) h
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hf)
    apply Quotient.sound
    refine ⟨(g : PSL(2, ℤ)), ?_⟩
    change (g • p'.1, p'.2) = p
    exact Prod.ext hg hs.symm
  have hsurj : Surjective splitMap := by
    intro y
    obtain ⟨p, hp⟩ := hprod.surjective y
    exact ⟨q₃ p, hp⟩
  refine (Equiv.ofBijective splitMap ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    (isQuotientMap_quotient_mk'.continuous_iff.mpr hprod.continuous) ?_
  intro u hu
  convert hprod.isOpenMap (q₃ ⁻¹' u) (hu.preimage continuous_quot_mk) using 1
  ext y
  exact ⟨fun ⟨x, hx, he⟩ => by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
    exact ⟨p, hx, he⟩, fun ⟨p, hp, he⟩ => ⟨q₃ p, hp, he⟩⟩

private theorem upperExt {z w : UpperHalfPlane} (hr : z.re = w.re) (hi : z.im = w.im) :
    z = w := UpperHalfPlane.ext (Complex.ext hr hi)

private theorem arcS (z : UpperHalfPlane) (h : Complex.normSq (z : ℂ) = 1) :
    (S • z).re = -z.re ∧ (S • z).im = z.im := by
  have hn : Complex.normSq (-(z : ℂ)) = 1 := by simpa using h
  constructor
  · simp only [← UpperHalfPlane.coe_re, modular_S_smul,
      Complex.inv_re, Complex.neg_re, hn, div_one]
  · simp only [← UpperHalfPlane.coe_im, modular_S_smul,
      Complex.inv_im, Complex.neg_im, hn, div_one, neg_neg]

private abbrev corner : UpperHalfPlane := (1 : ℝ) +ᵥ UpperHalfPlane.ρ

private theorem cornerLeftRe : UpperHalfPlane.ρ.re = -1 / 2 := by
  norm_num [UpperHalfPlane.ρ]

private theorem cornerRightRe : corner.re = 1 / 2 := by
  norm_num [corner, ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd, UpperHalfPlane.ρ]

private theorem cornerT : T • UpperHalfPlane.ρ = corner := modular_T_smul _

private theorem cornerTinv : T⁻¹ • corner = UpperHalfPlane.ρ := by
  rw [← cornerT, inv_smul_smul]

private theorem cornerSLeft : S • UpperHalfPlane.ρ = corner := by
  have h := arcS UpperHalfPlane.ρ (by simp [Complex.normSq_eq_norm_sq, UpperHalfPlane.norm_ρ])
  rw [← cornerT]
  exact upperExt (by rw [h.1, re_T_smul, cornerLeftRe]; norm_num)
    (h.2.trans (im_T_smul _).symm)

private theorem cornerSRight : S • corner = UpperHalfPlane.ρ := by
  calc
    S • corner = S⁻¹ • corner := by rw [S_inv, SL_neg_smul]
    _ = UpperHalfPlane.ρ := by rw [← cornerSLeft, inv_smul_smul]

set_option maxHeartbeats 1000000 in
private theorem fdCases {v w : Domain} (he : qF v = qF w) :
    w.1 = v.1 ∨ (w.1 = T • v.1 ∧ v.1.re = -1 / 2) ∨
      (w.1 = T⁻¹ • v.1 ∧ v.1.re = 1 / 2) ∨
      (w.1 = S • v.1 ∧ Complex.normSq (v.1 : ℂ) = 1) := by
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact he.symm)
  change g • v.1 = w.1 at hg
  have hw : g • v.1 ∈ ModularGroup.fd := by rw [hg]; exact w.2
  rcases cases_of_mem_fd_smul_mem_fd v.2 hw with
    (rfl | rfl) | ⟨(rfl | rfl), hv⟩ | ⟨(rfl | rfl), hv⟩ | ⟨(rfl | rfl), hv⟩ |
    ⟨(rfl | rfl), hv⟩ | ⟨(rfl | rfl), hv⟩ | ⟨(rfl | rfl), hv⟩ |
    ⟨(rfl | rfl), hv⟩ | ⟨(rfl | rfl), hv⟩ | ⟨(rfl | rfl), hv⟩
  all_goals rw [← hg]
  all_goals try rw [SL_neg_smul]
  all_goals try exact Or.inl (one_smul _ _)
  all_goals try exact Or.inr (Or.inl ⟨rfl, hv⟩)
  all_goals try exact Or.inr (Or.inr (Or.inl ⟨rfl, hv⟩))
  all_goals try exact Or.inr (Or.inr (Or.inr ⟨rfl, by simp [Complex.normSq_eq_norm_sq, hv]⟩))
  all_goals
    rw [hv]
    first
    | left; solve | simp only [mul_smul, cornerT, cornerTinv, cornerSLeft, cornerSRight]
    | right; left
      exact ⟨by simp only [mul_smul, cornerT, cornerSRight], cornerLeftRe⟩
    | right; right; left
      exact ⟨by simp only [mul_smul, cornerTinv, cornerSLeft], cornerRightRe⟩

private theorem q_smul (g : SL(2, ℤ)) (z : UpperHalfPlane) : q (g • z) = q z :=
  Quotient.sound ⟨g, rfl⟩

private theorem coord_square_le {x : ℝ} (hx : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  have h := (sq_le_sq).2 (hx.trans_eq (by norm_num : (1 : ℝ) / 2 = |(1 : ℝ) / 2|))
  norm_num at h
  exact h

private def fdPoint (x h : ℝ) (hx : |x| ≤ 1/2) (hh : 0 ≤ h) : Domain :=
  have hpos : 0 < 1 - x^2 + h := by linarith [coord_square_le hx]
  ⟨⟨⟨x, Real.sqrt (1 - x^2 + h)⟩, Real.sqrt_pos.2 hpos⟩,
    by
      refine ⟨?_, hx⟩
      change 1 ≤ Complex.normSq ⟨x, Real.sqrt (1 - x^2 + h)⟩
      rw [Complex.normSq_apply, ← sq, ← sq, Real.sq_sqrt hpos.le]
      linarith⟩

private theorem fdPoint_re (x h : ℝ) (hx : |x| ≤ 1/2) (hh : 0 ≤ h) :
    (fdPoint x h hx hh).1.re = x := rfl

private theorem fdPoint_im (x h : ℝ) (hx : |x| ≤ 1/2) (hh : 0 ≤ h) :
    (fdPoint x h hx hh).1.im = Real.sqrt (1 - x^2 + h) := rfl

private theorem fdPoint_normSq (x h : ℝ) (hx : |x| ≤ 1/2) (hh : 0 ≤ h) :
    Complex.normSq ((fdPoint x h hx hh).1 : ℂ) = 1 + h := by
  change Complex.normSq ⟨x, Real.sqrt (1 - x^2 + h)⟩ = _
  rw [Complex.normSq_apply, ← sq, ← sq, Real.sq_sqrt (by linarith [coord_square_le hx])]
  ring

private def excess (z : Domain) : ℝ := Complex.normSq (z.1 : ℂ) - 1

private theorem excess_nonneg (z : Domain) : 0 ≤ excess z := sub_nonneg.mpr z.2.1

private theorem fdPoint_excess (z : Domain) :
    fdPoint z.1.re (excess z) z.2.2 (excess_nonneg z) = z := by
  apply Subtype.ext
  refine upperExt rfl ?_
  rw [fdPoint_im, excess, Complex.normSq_apply]
  change Real.sqrt (1 - z.1.re^2 + (z.1.re*z.1.re+z.1.im*z.1.im-1)) = z.1.im
  rw [show 1 - z.1.re^2 + (z.1.re*z.1.re+z.1.im*z.1.im-1) = z.1.im^2 by ring,
    Real.sqrt_sq z.1.im_pos.le]

private theorem continuous_fdPoint {X : Type*} [TopologicalSpace X] {x h : X → ℝ}
    (hx : Continuous x) (hh : Continuous h) (hxb : ∀ v, |x v| ≤ 1/2)
    (hhb : ∀ v, 0 ≤ h v) :
    Continuous (fun v => fdPoint (x v) (h v) (hxb v) (hhb v)) := by
  apply Continuous.subtype_mk
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun v => (⟨x v, Real.sqrt (1 - (x v)^2 + h v)⟩ : ℂ))
  have hs : Continuous (fun v => Real.sqrt (1 - (x v)^2 + h v)) := by fun_prop
  have hc : Continuous (fun v => (x v : ℂ) + (Real.sqrt (1 - (x v)^2 + h v) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hx).add
      ((Complex.continuous_ofReal.comp hs).mul continuous_const)
  convert hc using 1
  funext v
  apply Complex.ext <;> simp

-- Lower the representatives to the circular arc while preserving the side pairings.
private def lower (p : I × Domain) : Domain :=
  fdPoint p.2.1.re ((1 - (p.1 : ℝ)) * excess p.2) p.2.2.2
    (mul_nonneg (sub_nonneg.mpr p.1.2.2) (excess_nonneg p.2))

private theorem lower_zero (v : Domain) : lower (0, v) = v := by
  simpa [lower] using fdPoint_excess v

private theorem lower_one (v : Domain) :
    lower (1, v) = fdPoint v.1.re 0 v.2.2 le_rfl := by simp [lower]

private theorem lower_congr (t : I) {v w : Domain} (he : qF v = qF w) :
    qF (lower (t, v)) = qF (lower (t, w)) := by
  rcases fdCases he with h | ⟨h, hx⟩ | ⟨h, hx⟩ | ⟨h, hn⟩
  · rw [Subtype.ext h]
  · have hre : w.1.re = 1/2 := by rw [h, re_T_smul, hx]; norm_num
    have him : w.1.im = v.1.im := by rw [h, im_T_smul]
    have hex : excess w = excess v := by
      simp only [excess, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre, hx, him]
      ring
    have hmove : (lower (t, w)).1 = T • (lower (t, v)).1 := by
      apply upperExt
      · rw [re_T_smul]; simp [lower, fdPoint_re, hre, hx]; norm_num
      · rw [im_T_smul]
        simp only [lower, fdPoint_im, hre, hx, hex]
        congr 1
        ring
    exact ((congrArg q hmove).trans (q_smul T _)).symm
  · have hre : w.1.re = -(1/2) := by rw [h, re_T_inv_smul, hx]; norm_num
    have him : w.1.im = v.1.im := by rw [h, im_T_inv_smul]
    have hex : excess w = excess v := by
      simp only [excess, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre, hx, him]
      ring
    have hmove : (lower (t, w)).1 = T⁻¹ • (lower (t, v)).1 := by
      apply upperExt
      · rw [re_T_inv_smul]; simp [lower, fdPoint_re, hre, hx]; norm_num
      · rw [im_T_inv_smul]; simp only [lower, fdPoint_im, hre, hx, hex, neg_sq]
    exact ((congrArg q hmove).trans (q_smul T⁻¹ _)).symm
  · have hw : Complex.normSq (w.1 : ℂ) = 1 := by
      have hs := arcS v.1 hn
      rw [h]
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hs.1, hs.2]
      simpa [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] using hn
    have hfixed (u : Domain) (hu : Complex.normSq (u.1 : ℂ) = 1) :
        lower (t, u) = u := by
      simpa [lower, excess, hu] using fdPoint_excess u
    rwa [hfixed v hn, hfixed w hw]

private theorem fd_abs_re {v w : Domain} (he : qF v = qF w) : |v.1.re| = |w.1.re| := by
  rcases fdCases he with h | ⟨h, hx⟩ | ⟨h, hx⟩ | ⟨h, hn⟩
  · rw [h]
  · rw [h, re_T_smul, hx]; norm_num
  · rw [h, re_T_inv_smul, hx]; norm_num
  · rw [h, (arcS v.1 hn).1, abs_neg]

-- The two halves of the circular arc have the same orbit at opposite real coordinates.
private def shrink (p : I × Domain) : Domain :=
  fdPoint ((1 - (p.1 : ℝ)) * |p.2.1.re|) 0
    (by
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) (abs_nonneg _))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [p.1.2.1])).trans p.2.2.2)
    le_rfl

private theorem shrink_glue (v : Domain) : qF (shrink (0, v)) = qF (lower (1, v)) := by
  rw [lower_one]
  by_cases hx : 0 ≤ v.1.re
  · simp [shrink, abs_of_nonneg hx]
  · have hn : Complex.normSq ((fdPoint v.1.re 0 v.2.2 le_rfl).1 : ℂ) = 1 := by
      rw [fdPoint_normSq, add_zero]
    have hs := arcS _ hn
    have he : (shrink (0, v)).1 = S • (fdPoint v.1.re 0 v.2.2 le_rfl).1 := by
      apply upperExt
      · rw [hs.1]; simp [shrink, fdPoint_re, abs_of_neg (lt_of_not_ge hx)]
      · rw [hs.2]; simp [shrink, fdPoint_im, sq_abs]
    exact (congrArg q he).trans (q_smul S _)

private def descendFD (f : I × Domain → Q₂) (hc : Continuous f)
    (hf : ∀ t v w, qF v = qF w → f (t, v) = f (t, w)) : C(I × Q₂, Q₂) where
  toFun p := f (p.1, (qF_surj p.2).choose)
  continuous_toFun := qF_param.continuous_iff.mpr (by
    convert hc using 1
    funext p
    exact hf _ _ _ (qF_surj (qF p.2)).choose_spec)

private theorem descendFD_apply (f : I × Domain → Q₂) (hc : Continuous f)
    (hf : ∀ t v w, qF v = qF w → f (t, v) = f (t, w)) (t : I) (v : Domain) :
    descendFD f hc hf (t, qF v) = f (t, v) :=
  hf _ _ _ (qF_surj (qF v)).choose_spec

private def lowerMap : C(I × Q₂, Q₂) :=
  descendFD (qF ∘ lower)
    (cont_qF.comp (continuous_fdPoint (by fun_prop) (by unfold excess; fun_prop) _ _))
    (fun t _ _ => lower_congr t)

private def shrinkMap : C(I × Q₂, Q₂) :=
  descendFD (qF ∘ shrink)
    (cont_qF.comp (continuous_fdPoint (by fun_prop) continuous_const _ _))
    (by
      intro t v w h
      change qF (shrink (t, v)) = qF (shrink (t, w))
      unfold shrink
      congr 2
      exact congrArg (fun a : ℝ => (1 - (t : ℝ)) * a) (fd_abs_re h))

private theorem quotient₂_contractible : ContractibleSpace Q₂ := by
  let c := qF (fdPoint 0 0 (by norm_num) le_rfl)
  let r : C(Q₂, Q₂) := ⟨fun x => lowerMap (1, x), lowerMap.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  let A : (ContinuousMap.id Q₂).Homotopy r := {
    toContinuousMap := lowerMap
    map_zero_left := by
      intro x
      obtain ⟨v, rfl⟩ := qF_surj x
      change lowerMap (0, qF v) = qF v
      unfold lowerMap
      rw [descendFD_apply]
      exact congrArg qF (lower_zero v)
    map_one_left := fun _ => rfl }
  let B : r.Homotopy (ContinuousMap.const Q₂ c) := {
    toContinuousMap := shrinkMap
    map_zero_left := by
      intro x
      obtain ⟨v, rfl⟩ := qF_surj x
      change shrinkMap (0, qF v) = lowerMap (1, qF v)
      unfold shrinkMap lowerMap
      rw [descendFD_apply, descendFD_apply]
      exact shrink_glue v
    map_one_left := by
      intro x
      obtain ⟨v, rfl⟩ := qF_surj x
      change shrinkMap (1, qF v) = c
      unfold shrinkMap
      rw [descendFD_apply]
      simp [shrink, c] }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨c, ⟨A.trans B⟩⟩

private theorem quotient₃_contractible : ContractibleSpace ModularQuotient := by
  let := quotient₂_contractible
  exact splitHomeo.contractibleSpace

-- Pad a generalized loop with a collar where it is constant. The contraction time
-- vanishes on the boundary and is already one everywhere outside that collar.
private abbrev clamp := projIcc (0 : ℝ) 1 zero_le_one

private def pad {N : Type*} (p : I × (I^N)) : I^N :=
  fun i => clamp ((1 + (p.1 : ℝ)) * (p.2 i : ℝ) - (p.1 : ℝ) / 2)

private theorem continuous_pad {N : Type*} : Continuous (pad (N := N)) := by
  apply continuous_pi
  intro i
  exact continuous_projIcc.comp (by fun_prop)

private theorem pad_zero {N : Type*} (u : I^N) : pad (0, u) = u := by
  funext i
  simp [pad]

private theorem pad_boundary {N : Type*} {u : I^N} (hu : u ∈ Cube.boundary N) (t : I) :
    pad (t, u) ∈ Cube.boundary N := by
  obtain ⟨i, hi | hi⟩ := hu
  · refine ⟨i, Or.inl ?_⟩
    apply projIcc_eq_zero.mpr
    change (1 + (t : ℝ)) * (u i : ℝ) - (t : ℝ) / 2 ≤ 0
    rw [hi]
    simp [div_nonneg t.2.1 (by norm_num : (0 : ℝ) ≤ 2)]
  · refine ⟨i, Or.inr ?_⟩
    apply projIcc_eq_one.mpr
    change 1 ≤ (1 + (t : ℝ)) * (u i : ℝ) - (t : ℝ) / 2
    rw [hi]
    change 1 ≤ (1 + (t : ℝ)) * 1 - (t : ℝ) / 2
    linarith [t.2.1]

private def factor (u : I) : I :=
  clamp (2 - |4 * (u : ℝ) - 2|)

private theorem continuous_factor : Continuous factor :=
  continuous_projIcc.comp (by fun_prop)

private def delay {N : Type*} [Fintype N] (u : I^N) : I :=
  ⟨∏ i, (factor (u i) : ℝ),
    Finset.prod_nonneg (fun i _ => (factor (u i)).2.1),
    Finset.prod_le_one (fun i _ => (factor (u i)).2.1) (fun i _ => (factor (u i)).2.2)⟩

private theorem continuous_delay {N : Type*} [Fintype N] : Continuous (delay (N := N)) := by
  apply Continuous.subtype_mk
  exact continuous_finsetProd _ fun i _ => (continuous_factor.comp (continuous_apply i)).subtype_val

private theorem delay_boundary {N : Type*} [Fintype N] {u : I^N}
    (h : u ∈ Cube.boundary N) : delay u = 0 := by
  classical
  obtain ⟨i, hi | hi⟩ := h
  all_goals
    apply Subtype.ext
    change (∏ j, (factor (u j) : ℝ)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    suffices factor (u i) = 0 by simp [this]
    rw [hi]
    apply projIcc_eq_zero.mpr
    norm_num

private theorem delay_of_interior {N : Type*} [Fintype N] {u : I^N}
    (h : pad (1, u) ∉ Cube.boundary N) : delay u = 1 := by
  apply Subtype.ext
  change (∏ j, (factor (u j) : ℝ)) = 1
  apply Finset.prod_eq_one
  intro i _
  have h₀ : ¬ 2 * (u i : ℝ) - 1 / 2 ≤ 0 := by
    intro hn
    apply h
    exact ⟨i, Or.inl (projIcc_eq_zero.mpr (by simpa [pad, one_add_one_eq_two] using hn))⟩
  have h₁ : ¬ 1 ≤ 2 * (u i : ℝ) - 1 / 2 := by
    intro hn
    apply h
    exact ⟨i, Or.inr (projIcc_eq_one.mpr (by simpa [pad, one_add_one_eq_two] using hn))⟩
  have hf : factor (u i) = 1 := projIcc_eq_one.mpr (by
    have ha : |4 * (u i : ℝ) - 2| ≤ 1 := abs_le.mpr
      ⟨by linarith [lt_of_not_ge h₀], by linarith [lt_of_not_ge h₁]⟩
    linarith)
  simp [hf]

private theorem homotopyGroup_trivial {X N : Type*} [TopologicalSpace X] [Fintype N]
    [ContractibleSpace X] (x : X) : Subsingleton (HomotopyGroup N X x) := by
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic X
  suffices h : ∀ f : GenLoop N X x, GenLoop.Homotopic f GenLoop.const by
    constructor
    intro a b
    obtain ⟨f, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective b
    exact Quotient.sound ((h f).trans (h g).symm)
  intro f
  let f' : C(I^N, X) := ⟨fun u => f (pad (1, u)),
    f.1.continuous.comp (continuous_pad.comp (continuous_const.prodMk continuous_id))⟩
  let v : C(I^N, X) := ⟨fun u => H (delay u, f' u),
    H.continuous.comp (continuous_delay.prodMk f'.continuous)⟩
  let w : C(I^N, X) := ⟨fun u => H (delay u, x),
    H.continuous.comp (continuous_delay.prodMk continuous_const)⟩
  have hvw : v = w := by
    ext u
    change H (delay u, f (pad (1, u))) = H (delay u, x)
    by_cases hu : pad (1, u) ∈ Cube.boundary N
    · rw [GenLoop.boundary f _ hu]
    · rw [delay_of_interior hu, H.apply_one, H.apply_one]
      rfl
  let time (p : I × (I^N)) : I :=
    ⟨(p.1 : ℝ) * (delay p.2 : ℝ), unitInterval.mul_mem p.1.2 (delay p.2).2⟩
  have htime : Continuous time := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_fst |>.mul
      (continuous_delay.comp continuous_snd).subtype_val
  have htime_zero (u : I^N) : time (0, u) = 0 := by ext; simp [time]
  have htime_one (u : I^N) : time (1, u) = delay u := by ext; simp [time]
  have htime_boundary (t : I) (u : I^N) (hu : u ∈ Cube.boundary N) :
      time (t, u) = 0 := by ext; simp [time, delay_boundary hu]
  let A : f.1.HomotopyRel f' (Cube.boundary N) := {
    toFun := fun p => f (pad p)
    continuous_toFun := f.1.continuous.comp continuous_pad
    map_zero_left := by intro u; rw [pad_zero]; rfl
    map_one_left := fun _ => rfl
    prop' := by
      intro t u hu
      change f (pad (t, u)) = f u
      rw [GenLoop.boundary f _ (pad_boundary hu t), GenLoop.boundary f _ hu] }
  let B : f'.HomotopyRel v (Cube.boundary N) := {
    toFun := fun p => H (time p, f' p.2)
    continuous_toFun := H.continuous.comp (htime.prodMk (f'.continuous.comp continuous_snd))
    map_zero_left := by intro u; rw [htime_zero, H.apply_zero]; rfl
    map_one_left := by intro u; rw [htime_one]; rfl
    prop' := by
      intro t u hu
      change H (time (t, u), f' u) = f' u
      rw [htime_boundary t u hu, H.apply_zero]
      rfl }
  let C : (ContinuousMap.const (I^N) x).HomotopyRel w (Cube.boundary N) := {
    toFun := fun p => H (time p, x)
    continuous_toFun := H.continuous.comp (htime.prodMk continuous_const)
    map_zero_left := by intro u; rw [htime_zero, H.apply_zero]; rfl
    map_one_left := by intro u; rw [htime_one]; rfl
    prop' := by
      intro t u hu
      change H (time (t, u), x) = x
      rw [htime_boundary t u hu, H.apply_zero]
      rfl }
  have C' : v.HomotopyRel (ContinuousMap.const (I^N) x) (Cube.boundary N) := by
    rw [hvw]
    exact C.symm
  exact ⟨A.trans (B.trans C')⟩

end OMA.Mo222571Proof

theorem OMA.solution : type_of% @OMA.S_mo_222571.main := by
  let := OMA.Mo222571Proof.quotient₃_contractible
  exact ⟨inferInstance, fun _ x _ => OMA.Mo222571Proof.homotopyGroup_trivial x⟩
