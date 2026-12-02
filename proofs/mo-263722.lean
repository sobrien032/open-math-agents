import OMAStatements.S_mo_263722

universe v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite PrimeSpectrum

private theorem bijective_restrict_pair_of_disjoint {R : Type v} [Ring R] {X : TopCat.{v}}
    (F : X.Sheaf (ModuleCat.{v} R)) {U V W : Opens X}
    (hd : U ⊓ V = ⊥) (hc : U ⊔ V = W) (hu : U ≤ W) (hv : V ≤ W) :
    Function.Bijective (fun s : F.obj.obj (op W) =>
      (F.obj.map (homOfLE hu).op s, F.obj.map (homOfLE hv).op s)) := by
  subst W
  let H := F.isProductOfDisjoint U V hd
  let elemHom (N : ModuleCat.{v} R) (a : N) : ModuleCat.of R R ⟶ N :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R N a)
  have elem_comp {N P : ModuleCat.{v} R} (f : N ⟶ P) (x : N) :
      elemHom N x ≫ f = elemHom P (f x) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change f (r • x) = r • f x
    exact f.hom.map_smul r x
  constructor
  · intro a b hab
    have h₁ : F.obj.map (homOfLE hu).op a = F.obj.map (homOfLE hu).op b :=
      congrArg Prod.fst hab
    have h₂ : F.obj.map (homOfLE hv).op a = F.obj.map (homOfLE hv).op b :=
      congrArg Prod.snd hab
    have heq : elemHom _ a = elemHom _ b := by
      apply BinaryFan.IsLimit.hom_ext H
      · change elemHom _ a ≫ F.obj.map (homOfLE hu).op =
          elemHom _ b ≫ F.obj.map (homOfLE hu).op
        rw [elem_comp, elem_comp, h₁]
      · change elemHom _ a ≫ F.obj.map (homOfLE hv).op =
          elemHom _ b ≫ F.obj.map (homOfLE hv).op
        rw [elem_comp, elem_comp, h₂]
    simpa [elemHom, ModuleCat.ofHom_apply, LinearMap.toSpanSingleton_apply] using
      ConcreteCategory.congr_hom heq (1 : R)
  · rintro ⟨a, b⟩
    let f := elemHom _ a
    let g := elemHom _ b
    refine ⟨BinaryFan.IsLimit.lift H f g (1 : R), Prod.ext ?_ ?_⟩
    · have hl := ConcreteCategory.congr_hom (BinaryFan.IsLimit.lift_fst H f g) (1 : R)
      change F.obj.map (homOfLE hu).op (BinaryFan.IsLimit.lift H f g (1 : R)) = f (1 : R) at hl
      exact hl.trans (one_smul R a)
    · have hr := ConcreteCategory.congr_hom (BinaryFan.IsLimit.lift_snd H f g) (1 : R)
      change F.obj.map (homOfLE hv).op (BinaryFan.IsLimit.lift H f g (1 : R)) = g (1 : R) at hr
      exact hr.trans (one_smul R b)

/-- A restriction to a principal open of an affine Boolean ring is module localization. -/
private theorem quasicoherent_of_idempotents {R : CommRingCat.{v}}
    (hR : ∀ e : R, IsIdempotentElem e) (M : (Spec R).Modules) :
    M.IsQuasicoherent := by
  rw [isQuasicoherent_iff_isIso_fromTildeΓ,
    isIso_fromTildeΓ_iff_isLocalizing]
  intro e
  let F := modulesSpecToSheaf.obj M
  let U : (Spec R).Opens := basicOpen e
  let V : (Spec R).Opens := basicOpen (1 - e)
  let f := F.obj.map U.leTop.op
  let g := F.obj.map V.leTop.op
  change IsLocalizedModule (Submonoid.powers e) f.hom
  have hz : (1 - e) * e = 0 := by rw [sub_mul, one_mul, (hR e).eq, sub_self]
  have hud : U ⊓ V = ⊥ := by
    change basicOpen e ⊓ basicOpen (1 - e) = ⊥
    rw [← basicOpen_mul, mul_comm, hz, basicOpen_zero]
  have huv : U ⊔ V = ⊤ := by
    apply top_unique
    intro p _
    change p ∈ U ∨ p ∈ V
    by_contra! h
    have hp : e ∈ p.asIdeal := by
      by_contra hp
      exact h.1 ((mem_basicOpen e p).2 hp)
    have hq : 1 - e ∈ p.asIdeal := by
      by_contra hp
      exact h.2 ((mem_basicOpen (1 - e) p).2 hp)
    have hone : (1 : R) ∈ p.asIdeal := by simpa using add_mem hq hp
    apply p.isPrime.ne_top
    rwa [Ideal.eq_top_iff_one]
  have hpair := bijective_restrict_pair_of_disjoint F hud huv (le_top : U ≤ ⊤) (le_top : V ≤ ⊤)
  have vreg : IsSMulRegular (F.obj.obj (op V)) (1 - e : R) :=
    M.isSMulRegular_of_le_basicOpen (U := V) le_rfl
  have vone (x : F.obj.obj (op V)) : e • x = 0 := by
    apply vreg
    change (1 - e) • (e • x) = (1 - e) • (0 : F.obj.obj (op V))
    rw [smul_smul, hz, zero_smul, smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨n, hn⟩ := s.2
    change IsUnit (algebraMap R (Module.End R (F.obj.obj (op U))) s.1)
    rw [← hn, map_pow]
    exact (M.isUnit_algebraMap_end_of_le_basicOpen (U := U) e le_rfl).pow n
  · intro a
    obtain ⟨b, hb⟩ := hpair.surjective (a, 0)
    refine ⟨(b, 1), ?_⟩
    have hb' : f b = a := congrArg Prod.fst hb
    change f.hom b = a at hb'
    simpa only [one_smul] using hb'.symm
  · intro a b hab
    refine ⟨⟨e, ⟨1, pow_one e⟩⟩, ?_⟩
    change e • a = e • b
    apply hpair.injective
    apply Prod.ext
    · change f.hom (e • a) = f.hom (e • b)
      rw [map_smul, map_smul, hab]
    · change g (e • a) = g (e • b)
      change g.hom (e • a) = g.hom (e • b)
      rw [map_smul, map_smul, vone, vone]

open OMA.S_mo_263722

private theorem nonempty_type_of_constant_section {X : TopCat.{v}} (A : Type v)
    {W : Opens X} (y : X) (hy : y ∈ W)
    (s : ((constantSheaf (Opens.grothendieckTopology X) (Type v)).obj A).obj.obj (op W)) :
    Nonempty A := by
  let J := Opens.grothendieckTopology X
  let P := (Functor.const (Opens X)ᵒᵖ).obj A
  let η := CategoryTheory.toSheafify J P
  have hη := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (Type v) P
  let t := (TopCat.Presheaf.stalkFunctor (Type v) y).map η
  have : IsIso t := hη
  let z := (CategoryTheory.inv t) (TopCat.Presheaf.germ (CategoryTheory.sheafify J P) W y hy s)
  obtain ⟨_, _, a, _⟩ := TopCat.Presheaf.exists_germ_eq P z
  exact ⟨a⟩

/-- Extension of the terminal sheaf on an open by the empty set. -/
private def openSubterminal {X : TopCat.{v}} (V : Opens X) : X.Sheaf (Type v) :=
  ⟨CategoryTheory.yoneda.obj V, by
    apply TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types
    intro ι U s _
    refine ⟨homOfLE (iSup_le fun i => (s i).le), ?_, ?_⟩
    · intro i
      exact @Subsingleton.elim (U i ⟶ V) _ _ _
    · intro t _
      exact @Subsingleton.elim (iSup U ⟶ V) _ _ _⟩

private theorem closed_of_locally_constant_yoneda {X : Scheme.{v}} (V : X.Opens)
    (h : IsLocallyConstantSheaf X (openSubterminal V)) :
    IsClosed (V : Set X) := by
  let E := openSubterminal V
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hxU, hC⟩ := h x
  refine ⟨U, ?_, U.isOpen, hxU⟩
  intro y hyU hyV
  let F := (U.sheafRestrict (C := Type v)).obj E
  have hF : F.IsConstant (Opens.grothendieckTopology U) := hC
  obtain ⟨A, ⟨i⟩⟩ := hF.mem_essImage
  let W := (Opens.map U.inclusion').obj V
  have hyW : (⟨y, hyU⟩ : U) ∈ W := hyV
  have aW : F.obj.obj (op W) := by
    change U.isOpenEmbedding.functor.obj W ⟶ V
    rw [show U.isOpenEmbedding.functor.obj W = V ⊓ U from Opens.functor_map_eq_inf U V]
    exact homOfLE inf_le_left
  obtain ⟨a⟩ := nonempty_type_of_constant_section (X := TopCat.of U) A ⟨y, hyU⟩ hyW
    (i.inv.hom.app (op W) aW)
  let P := (Functor.const (Opens U)ᵒᵖ).obj A
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology U) P
  have aU : F.obj.obj (op ⊤) := i.hom.hom.app (op ⊤) (η.app (op ⊤) a)
  change U.isOpenEmbedding.functor.obj ⊤ ⟶ V at aU
  exact hx (aU.le ⟨⟨x, hxU⟩, trivial, rfl⟩)

private abbrev BinarySequences := ULift.{v} ℕ → ZMod 2

private def coordinate (i : ℕ) : BinarySequences := fun j => if j.down = i then 1 else 0

private def coordinatePoint (j : ℕ) : PrimeSpectrum BinarySequences :=
  PrimeSpectrum.comap (Pi.evalRingHom (fun _ : ULift.{v} ℕ => ZMod 2) (ULift.up j))
    ⟨⊥, Ideal.isPrime_bot⟩

private theorem coordinate_mem (i j : ℕ) :
    coordinatePoint.{v} j ∈ basicOpen (coordinate i) ↔ j = i := by
  rw [mem_basicOpen]
  change coordinate.{v} i (ULift.up j) ∉ (⊥ : Ideal (ZMod 2)) ↔ j = i
  by_cases h : j = i <;> simp [coordinate, h]

private def unionOpen : Opens (PrimeSpectrum BinarySequences) :=
  ⨆ i, basicOpen (coordinate i)

/-- A finite subcover would miss the point of evaluation at an unselected coordinate. -/
private theorem unionOpen_not_closed :
    ¬ IsClosed (unionOpen.{v} : Set (PrimeSpectrum BinarySequences.{v})) := by
  intro h
  have hc : IsCompact (unionOpen.{v} : Set (PrimeSpectrum BinarySequences.{v})) := h.isCompact
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover
    (fun i : ℕ => (basicOpen (coordinate i) : Set (PrimeSpectrum BinarySequences)))
    (fun i => (basicOpen (coordinate i)).isOpen)
    (by rw [unionOpen, Opens.coe_iSup])
  obtain ⟨j, hj⟩ := s.exists_notMem
  have hjU : coordinatePoint.{v} j ∈ unionOpen.{v} := by
    exact Opens.mem_iSup.mpr ⟨j, (coordinate_mem j j).2 rfl⟩
  rcases Set.mem_iUnion.1 (hs hjU) with ⟨i, hi⟩
  rcases Set.mem_iUnion.1 hi with ⟨his, hji⟩
  exact hj ((coordinate_mem i j).1 hji ▸ his)

private theorem binarySequences_idempotent (e : BinarySequences) : IsIdempotentElem e := by
  change e * e = e
  funext n
  have h : ∀ a : ZMod 2, a * a = a := by decide
  exact h (e n)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263722.main) := by
  intro h
  exact
    let X := Spec (CommRingCat.of BinarySequences)
    let U : X.Opens := unionOpen
    let E := openSubterminal U
    unionOpen_not_closed (closed_of_locally_constant_yoneda U
      (h X E (quasicoherent_of_idempotents binarySequences_idempotent (freeModule X E))))
