import OMAStatements.S_mo_264263

open CategoryTheory Limits AlgebraicGeometry

namespace OMA.S_mo_264263

universe u

/-- The degree-zero ring of the standard homogeneous coordinate ring is the base field. -/
private lemma projectiveSpaceMap_proper (k : Type u) [Field k] (n : ℕ) :
    IsProper (projectiveSpaceMap k n) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  let c := constantInDegreeZero k n
  have hc : Function.Bijective c := by
    constructor
    · intro a b h
      exact MvPolynomial.C_injective (Fin (n + 1)) k (congrArg Subtype.val h)
    · intro p
      have hp : (p : MvPolynomial (Fin (n + 1)) k).IsHomogeneous 0 := p.2
      have hd := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (n + 1))).mpr hp
      exact ⟨_, Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd).symm⟩
  have : IsIso (CommRingCat.ofHom c) := (ConcreteCategory.isIso_iff_bijective _).mpr hc
  have : Algebra.FiniteType (grading k n 0) (MvPolynomial (Fin (n + 1)) k) := by
    rw [← RingHom.finiteType_algebraMap]
    apply RingHom.FiniteType.of_comp_finiteType (f := c)
    change (algebraMap k (MvPolynomial (Fin (n + 1)) k)).FiniteType
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  unfold projectiveSpaceMap
  exact inferInstanceAs (IsProper (Proj.toSpecZero (grading k n) ≫
    Spec.map (CommRingCat.ofHom c)))

private lemma smoothRespectsIso : MorphismProperty.RespectsIso (@Smooth.{u}) := by
  rw [HasRingHomProperty.eq_affineLocally (@Smooth.{u})]
  exact affineLocally_respectsIso _ RingHom.Smooth.propertyIsLocal.respectsIso

private lemma openSource_fiber_smooth {X Y W : Scheme.{u}} (f : X ⟶ Y) (i : W ⟶ X)
    [IsOpenImmersion i] (y : Y) (h : Smooth (f.fiberToSpecResidueField y)) :
    Smooth ((i ≫ f).fiberToSpecResidueField y) := by
  have := smoothRespectsIso.{u}
  change Smooth (pullback.snd (i ≫ f) (Y.fromSpecResidueField y))
  rw [← pullbackRightPullbackFstIso_inv_snd_snd]
  rw [MorphismProperty.cancel_left_of_respectsIso (@Smooth.{u})]
  have : IsOpenImmersion (pullback.snd i (pullback.fst f (Y.fromSpecResidueField y))) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have : Smooth (pullback.snd f (Y.fromSpecResidueField y)) := h
  infer_instance

set_option maxHeartbeats 1000000 in
/-- Smoothness of one fiber forces formal smoothness of the stalk maps along it. -/
private lemma stalkSmooth_of_fiberSmooth {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [Flat f] (x : X)
    (h : Smooth (f.fiberToSpecResidueField (f x))) :
    (f.stalkMap x).hom.FormallySmooth := by
  wlog hY : ∃ R, Y = Spec R
  · obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
    let i := hU.fromSpec
    have hiOpen : IsOpenImmersion i := IsAffineOpen.isOpenImmersion_fromSpec hU
    let g := pullback.snd f i
    obtain ⟨z, hz⟩ : x ∈ Set.range (pullback.fst f i) := by
      rw [Scheme.Pullback.range_fst, hU.range_fromSpec]
      exact hxU
    have hi : i (g z) = f x := by
      rw [← hz, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    have hg : Smooth (g.fiberToSpecResidueField (g z)) := by
      apply MorphismProperty.of_isPullback (P := @Smooth)
        (isPullback_fiberToSpecResidueField_of_isPullback
          (IsPullback.of_hasPullback f i) (g z))
      rwa [hi]
    have hg' := this g z hg ⟨_, rfl⟩
    have hc : ((g ≫ i).stalkMap z).hom.FormallySmooth := by
      rw [Scheme.Hom.stalkMap_comp]
      exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _).mpr hg'
    have he : g ≫ i = pullback.fst f i ≫ f := pullback.condition.symm
    rw [he, Scheme.Hom.stalkMap_comp] at hc
    have hh : (f.stalkMap (pullback.fst f i z)).hom.FormallySmooth :=
      (RingHom.FormallySmooth.respectsIso.cancel_right_isIso _ _).mp hc
    rwa [hz] at hh
  obtain ⟨R, rfl⟩ := hY
  wlog hX : ∃ S, X = Spec S
  · obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let i := hV.fromSpec
    have hiOpen : IsOpenImmersion i := IsAffineOpen.isOpenImmersion_fromSpec hV
    obtain ⟨z, hz⟩ : x ∈ Set.range i := by
      rwa [hV.range_fromSpec]
    have hg : Smooth ((i ≫ f).fiberToSpecResidueField ((i ≫ f) z)) := by
      apply openSource_fiber_smooth
      change Smooth (f.fiberToSpecResidueField (f (i z)))
      rwa [hz]
    have hh := this (f := i ≫ f) (x := z) (R := R) hg ⟨_, rfl⟩
    rw [Scheme.Hom.stalkMap_comp] at hh
    have hs : (f.stalkMap (i z)).hom.FormallySmooth :=
      (RingHom.FormallySmooth.respectsIso.cancel_right_isIso _ _).mp hh
    rwa [hz] at hs
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have hf := (HasRingHomProperty.Spec_iff (P := @Flat) (φ := φ)).mp inferInstance
  have hp := (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation) (φ := φ)).mp
    inferInstance
  algebraize [φ.hom]
  let p := x.comap φ.hom
  have h' : Algebra.FormallySmooth p.asIdeal.ResidueField (p.asIdeal.Fiber S) := by
    have := smoothRespectsIso.{u}
    rw [← RingHom.formallySmooth_algebraMap]
    apply RingHom.Smooth.formallySmooth
    rw [← CommRingCat.hom_ofHom (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber S)),
      ← HasRingHomProperty.Spec_iff (P := @Smooth),
      ← MorphismProperty.arrow_mk_iso_iff (@Smooth.{u}) (Spec.fiberToSpecResidueFieldIso R S p)]
    exact h
  have hxPrime : x.asIdeal.IsPrime := (show PrimeSpectrum S from x).isPrime
  have : x.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hs := Algebra.IsSmoothAt.of_formallySmooth_fiber p.asIdeal x.asIdeal
  rw [RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (Scheme.arrowStalkMapSpecIso φ x)]
  let := Localization.AtPrime.algebraOfLiesOver p.asIdeal x.asIdeal
  change (algebraMap (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime x.asIdeal)).FormallySmooth
  rw [RingHom.formallySmooth_algebraMap]
  exact Algebra.FormallySmooth.iff_restrictScalars.mp hs

/-- A fiber is smooth exactly when it is contained in the relative smooth locus. -/
private lemma smoothFiber_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [Flat f] (y : Y) :
    Smooth (f.fiberToSpecResidueField y) ↔ ∀ x : X, f x = y → x ∈ f.smoothLocus := by
  have := smoothRespectsIso.{u}
  constructor
  · intro h x hx
    apply stalkSmooth_of_fiberSmooth f x
    rwa [hx]
  · intro h
    let U := f.smoothLocus
    have hU : Smooth (U.ι ≫ f) := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
      ext z
      exact iff_of_true z.2 trivial
    let j := pullback.snd U.ι (f.fiberι y)
    have hj : Surjective j := by
      rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_snd, U.range_ι]
      apply Set.eq_univ_of_forall
      intro z
      apply h
      exact congrFun (congrArg (fun g : f.fiber y ⟶ Y => ⇑g) (f.fiber_fac y)) z |>.trans
        (Y.fromSpecResidueField_apply y _)
    have : IsIso j := (isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨inferInstanceAs (IsOpenImmersion (pullback.snd U.ι (f.fiberι y))), hj⟩
    apply (MorphismProperty.cancel_left_of_respectsIso (@Smooth.{u}) j _).mp
    change Smooth (pullback.snd U.ι (pullback.fst f (Y.fromSpecResidueField y)) ≫
      pullback.snd f (Y.fromSpecResidueField y))
    rw [← pullbackRightPullbackFstIso_hom_snd,
      MorphismProperty.cancel_left_of_respectsIso (@Smooth.{u})]
    exact MorphismProperty.of_isPullback (P := @Smooth.{u})
      (IsPullback.of_hasPullback (U.ι ≫ f) (Y.fromSpecResidueField y)) hU

private lemma smooth_baseChangeIso {X Y T U : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y)
    (d : U ⟶ T) [IsIso d] :
    Smooth (pullback.snd f (d ≫ g)) ↔ Smooth (pullback.snd f g) := by
  have := smoothRespectsIso.{u}
  have h := IsPullback.of_right' (IsPullback.of_hasPullback f (d ≫ g))
    (IsPullback.of_hasPullback f g)
  have := h.isIso_fst_of_isIso
  have hw := h.w
  rw [← MorphismProperty.cancel_right_of_respectsIso (@Smooth.{u}) (pullback.snd f (d ≫ g)) d,
    ← hw, MorphismProperty.cancel_left_of_respectsIso (@Smooth.{u})]

/-- A rational point induces an isomorphism from its residue field to the base field. -/
private lemma smoothPullbackAtPoint_iff {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Spec (.of k)) (a : Spec (.of k) ⟶ Y) (ha : a ≫ p = 𝟙 _) :
    Smooth (pullback.snd f a) ↔
      Smooth (f.fiberToSpecResidueField (a (IsLocalRing.closedPoint k))) := by
  let y := a (IsLocalRing.closedPoint k)
  let r := Scheme.descResidueField (Scheme.stalkClosedPointTo a)
  have hr : Spec.map r ≫ Y.fromSpecResidueField y = a :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k Y a
  obtain ⟨s, hs⟩ := Spec.map_surjective (Y.fromSpecResidueField y ≫ p)
  have hrs : s ≫ r = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hs, ← Category.assoc, hr, ha, Spec.map_id]
  have : IsIso r := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨r.hom.injective, fun b => ⟨s.hom b, congrArg (fun g : CommRingCat.of k ⟶ _ => g.hom b) hrs⟩⟩
  change Smooth (pullback.snd f a) ↔ Smooth (pullback.snd f (Y.fromSpecResidueField y))
  conv_lhs => rw [← hr]
  exact smooth_baseChangeIso f _ _

end OMA.S_mo_264263

open OMA.S_mo_264263 in
theorem OMA.solution : type_of% @OMA.S_mo_264263.main := by
  intro k _ _ X _ x _ hx H
  have hProperX : IsProper x := by
    obtain ⟨n, i, hi, rfl⟩ := hx
    have := projectiveSpaceMap_proper k n
    infer_instance
  let f := H.projection
  have : IsClosedImmersion H.embedding := H.closedEmbedding
  have : IsProper f := inferInstanceAs (IsProper (H.embedding ≫ pullback.snd x H.base))
  have : Flat f := H.flatFamily
  have : LocallyOfFinitePresentation f := H.finitelyPresentedFamily
  let bad : Set H.family := (f.smoothLocus : Set H.family)ᶜ
  refine ⟨⟨(f '' bad)ᶜ, (f.isClosedMap bad f.smoothLocus.2.isClosed_compl).isOpen_compl⟩, ?_⟩
  intro a ha
  rw [smoothPullbackAtPoint_iff f H.base a ha, smoothFiber_iff]
  change a (IsLocalRing.closedPoint k) ∉ f '' bad ↔ _
  constructor
  · intro hy z hz
    by_contra h
    exact hy ⟨z, h, hz⟩
  · rintro h ⟨z, hz, he⟩
    exact hz (h z he)
