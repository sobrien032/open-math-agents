import OMAStatements.S_mo_277378

open CategoryTheory Limits Abelian
universe u v w u' v' w'
namespace OMAMo277378Proof

open OMA.S_mo_277378 (Representations regular PositiveExtVanishes)

section Generic
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] {F : C ⥤ D} {G : D ⥤ C}
  [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

-- Apply the adjunction degreewise, then localize at quasi-isomorphisms.
private def cochainAdj (h : F ⊣ G) :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⊣ G.mapHomologicalComplex (ComplexShape.up ℤ) :=
  Adjunction.mkOfUnitCounit {
    unit := h.unit.mapHomologicalComplex (ComplexShape.up ℤ)
    counit := h.counit.mapHomologicalComplex (ComplexShape.up ℤ)
    left_triangle := by
      apply NatTrans.ext
      funext X
      apply HomologicalComplex.Hom.ext
      funext i
      simp
      change F.map (h.unit.app (X.X i)) ≫ h.counit.app (F.obj (X.X i)) = 𝟙 _
      exact h.left_triangle_components (X.X i)
    right_triangle := by
      apply NatTrans.ext
      funext X
      apply HomologicalComplex.Hom.ext
      funext i
      simp
      change h.unit.app (G.obj (X.X i)) ≫ G.map (h.counit.app (X.X i)) = 𝟙 _
      exact h.right_triangle_components (X.X i) }

private noncomputable def derivedAdj [HasDerivedCategory C] [HasDerivedCategory D]
    (h : F ⊣ G) : F.mapDerivedCategory ⊣ G.mapDerivedCategory := by
  letI : CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ))
    DerivedCategory.Q DerivedCategory.Q F.mapDerivedCategory := ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (ComplexShape.up ℤ))
    DerivedCategory.Q DerivedCategory.Q G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (cochainAdj h).localization DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso D (.up ℤ)) F.mapDerivedCategory
    G.mapDerivedCategory

private noncomputable def extAdj [HasExt.{w} C] [HasExt.{w'} D]
    (h : F ⊣ G) (X : C) (Y : D) (n : ℕ) :
    Ext.{w'} (F.obj X) Y n ≃ Ext.{w} X (G.obj Y) n := by
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  let a := (F.mapDerivedCategorySingleFunctor 0).app X
  let b := (G.mapDerivedCategorySingleFunctor 0).app Y
  let c := G.mapDerivedCategory.commShiftIso (n : ℤ)
  exact Ext.homEquiv.trans <|
    (Iso.homCongr a.symm (Iso.refl _)).trans <|
    ((derivedAdj h).homEquiv _ _).trans <|
    (Iso.homCongr (Iso.refl _) ((c.app _) ≪≫ (shiftFunctor _ (n : ℤ)).mapIso b)).trans
      Ext.homEquiv.symm

end Generic

section Eval

variable {R V : Type u} [CommRing R] [Quiver.{u} V]
variable (s : Paths V)

private noncomputable abbrev induced : (ModuleCat.{u} R) ⥤ Representations R V := evaluationLeftAdjoint (ModuleCat.{u} R) s
private noncomputable abbrev coinduced : (ModuleCat.{u} R) ⥤ Representations R V := evaluationRightAdjoint (ModuleCat.{u} R) s

scoped instance inducedLeft : (induced s : (ModuleCat.{u} R) ⥤ Representations R V).IsLeftAdjoint :=
  ⟨_, ⟨evaluationAdjunctionRight (ModuleCat.{u} R) s⟩⟩
scoped instance coinducedRight : (coinduced s : (ModuleCat.{u} R) ⥤ Representations R V).IsRightAdjoint :=
  ⟨_, ⟨evaluationAdjunctionLeft (ModuleCat.{u} R) s⟩⟩

-- The remaining exactness conditions are the exactness of sums and products of modules.
scoped instance inducedFiniteLim : PreservesFiniteLimits (induced s : (ModuleCat.{u} R) ⥤ Representations R V) := by
  apply preservesFiniteLimits_of_evaluation
  intro t
  change PreservesFiniteLimits ((Functor.const (Discrete (s ⟶ t)) : (ModuleCat.{u} R) ⥤ _) ⋙ colim)
  infer_instance

scoped instance coinducedFiniteColim : PreservesFiniteColimits (coinduced s : (ModuleCat.{u} R) ⥤ Representations R V) := by
  apply preservesFiniteColimits_of_evaluation
  intro t
  change PreservesFiniteColimits ((Functor.const (Discrete (t ⟶ s)) : (ModuleCat.{u} R) ⥤ _) ⋙ lim)
  infer_instance

scoped instance inducedAdditive : (induced s : (ModuleCat.{u} R) ⥤ Representations R V).Additive :=
  (induced s).additive_of_preserves_binary_products
scoped instance coinducedAdditive : (coinduced s : (ModuleCat.{u} R) ⥤ Representations R V).Additive :=
  (coinduced s).additive_of_preserves_binary_products

scoped instance : HasExt.{u+1} (Representations R V) :=
  letI := HasDerivedCategory.standard (Representations R V)
  hasExt_of_hasDerivedCategory _

end Eval

section Resolution
variable {V : Type u} [Quiver.{u} V]
private abbrev Out (s : V) : Type u := Σ t : V, (s ⟶ t)
private abbrev Tail (s t : V) : Type u := Σ a : Out s, Quiver.Path a.1 t

-- A nontrivial path from the source has a unique first arrow and remaining path.
private def first {s : V} : ∀ {t : V}, Quiver.Path s t → PSum (s = t) (Tail s t)
  | _, .nil => .inl rfl
  | _, .cons p e =>
    match first p with
    | .inl h => by
      cases h
      exact .inr ⟨⟨_, e⟩, .nil⟩
    | .inr ⟨a, q⟩ => .inr ⟨a, q.cons e⟩

private def join {s t : V} (a : Tail s t) : Quiver.Path s t :=
  a.1.2.toPath.comp a.2

private lemma first_join {s t : V} (a : Tail s t) :
    first (join a) = .inr a := by
  obtain ⟨⟨v, e⟩, p⟩ := a
  induction p with
  | nil => rfl
  | cons p f ih =>
    change first ((e.toPath.comp p).cons f) = .inr ⟨⟨v, e⟩, p.cons f⟩
    change first (e.toPath.comp p) = .inr ⟨⟨v, e⟩, p⟩ at ih
    simp only [first, ih]

private lemma join_bijective {s t : V} (h : t ≠ s) :
    Function.Bijective (join (s := s) (t := t)) := by
  constructor
  · intro a b hab
    simpa only [first_join, PSum.inr.injEq] using congrArg first hab
  · intro p
    have hp : p.length ≠ 0 := fun h0 => h (p.eq_of_length_zero h0).symm
    obtain ⟨v, e, q, hp, _⟩ := (p.length_ne_zero_iff_eq_comp).1 hp
    exact ⟨⟨⟨v, e⟩, q⟩, hp.symm⟩

private lemma eq_nil_of_source {s : V} (hs : ∀ v : V, IsEmpty (v ⟶ s)) :
    ∀ p : Quiver.Path s s, p = .nil := by
  intro p
  cases p with
  | nil => rfl
  | cons p e => exact (hs _).false e |>.elim

private lemma path_to_source_isEmpty {s t : V} (hs : ∀ v : V, IsEmpty (v ⟶ s)) (ht : t ≠ s) :
    IsEmpty (Quiver.Path t s) :=
  ⟨fun p => by
    cases p with
    | nil => exact ht rfl
    | cons p e => exact (hs _).false e⟩

private lemma join_ne_nil {s : V} (a : Tail s s) :
    join a ≠ .nil := by
  intro h
  have := congrArg Quiver.Path.length h
  simp [join] at this

private lemma path_nodup
    (acyclic : ∀ (v : V) (p : Quiver.Path v v), p.length = 0)
    {v w : V} (p : Quiver.Path v w) : p.vertices.Nodup := by
  induction p with
  | nil => simp
  | @cons b c p e ih =>
    have hc : c ∉ p.vertices := by
      intro h
      obtain ⟨_, q, _⟩ := p.exists_eq_comp_of_mem_vertices h
      have hcyc := acyclic c (q.cons e)
      simp at hcyc
    rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append]
    exact ⟨ih, by simp, by simpa using (fun a ha (h : a = c) => hc (h ▸ ha))⟩

private lemma bounded_finite [Finite V] [∀ v w : V, Finite (v ⟶ w)] (n : ℕ) :
    ∀ v w : V, Finite (Quiver.Path.BoundedPaths v w n) := by
  induction n with
  | zero => intro v w; infer_instance
  | succ n ih =>
    intro v w
    let : Finite (PLift (v = w)) := Finite.of_subsingleton
    let : ∀ a : V, Finite (Quiver.Path.BoundedPaths v a n) := ih v
    let : ∀ a : V, Finite (Quiver.Path.BoundedPaths v a n × (a ⟶ w)) :=
      fun _ => inferInstance
    let f : (PLift (v = w) ⊕ (Σ a : V, Quiver.Path.BoundedPaths v a n × (a ⟶ w))) →
        Quiver.Path.BoundedPaths v w (n + 1)
      | .inl ⟨h⟩ => by cases h; exact ⟨.nil, Nat.zero_le _⟩
      | .inr ⟨_, ⟨p, hp⟩, e⟩ => ⟨p.cons e, Nat.succ_le_succ hp⟩
    apply Finite.of_surjective f
    rintro ⟨p, hp⟩
    cases p with
    | nil => exact ⟨.inl ⟨rfl⟩, rfl⟩
    | cons p e => exact ⟨.inr ⟨_, ⟨p, Nat.le_of_succ_le_succ hp⟩, e⟩, rfl⟩

private lemma paths_finite [Finite V] [∀ v w : V, Finite (v ⟶ w)]
    (acyclic : ∀ (v : V) (p : Quiver.Path v v), p.length = 0)
    (v w : V) : Finite (Quiver.Path v w) := by
  let := Fintype.ofFinite V
  let := bounded_finite (Fintype.card V) v w
  let f (p : Quiver.Path v w) : Quiver.Path.BoundedPaths v w (Fintype.card V) := ⟨p, by
    have h := (path_nodup acyclic p).length_le_card
    rw [Quiver.Path.vertices_length] at h
    omega⟩
  exact Finite.of_injective f (fun _ _ h => congrArg Subtype.val h)

section ShortExact

variable {R : Type u} [CommRing R]
private noncomputable def sourceUnit (s : Paths V) (X : Representations R V) : X ⟶ (coinduced (R := R) s).obj (X.obj s) :=
  (evaluationAdjunctionLeft (ModuleCat.{u} R) s).unit.app X

private lemma sourceUnit_π (s v : Paths V) (X : Representations R V) (p : v ⟶ s) :
    (sourceUnit s X).app v ≫ Pi.π (fun _ : v ⟶ s => X.obj s) p = X.map p := by
  rw [sourceUnit, evaluationAdjunctionLeft_unit_app_app]
  exact Pi.lift_π _ _

private lemma stalk_zero {s v : Paths V} (hs : ∀ t : V, IsEmpty (t ⟶ (s : V)))
    (hv : v ≠ s) (A : (ModuleCat.{u} R)) : IsZero (((coinduced (R := R) s).obj A).obj v) := by
  have he : IsEmpty (v ⟶ s) := path_to_source_isEmpty hs hv
  apply (IsZero.iff_id_eq_zero _).2
  change 𝟙 (∏ᶜ fun _ : v ⟶ s => A) = 0
  apply Pi.hom_ext
  intro p
  exact (he.false p).elim

private lemma sourceUnit_iso {s : Paths V} (hs : ∀ t : V, IsEmpty (t ⟶ (s : V)))
    (X : Representations R V) : IsIso ((sourceUnit s X).app s) := by
  let ρ := Pi.π (fun _ : s ⟶ s => X.obj s) (𝟙 s)
  refine ⟨⟨ρ, ?_, ?_⟩⟩
  · simp [ρ, sourceUnit_π]
  · change ρ ≫ (sourceUnit s X).app s = 𝟙 (∏ᶜ fun _ : s ⟶ s => X.obj s)
    apply Pi.hom_ext
    intro p
    have hp : p = 𝟙 s := eq_nil_of_source hs p
    subst p
    erw [Category.assoc, sourceUnit_π, X.map_id, Category.comp_id]

private lemma shortExact_at_source {s : Paths V} {X Y Z : Representations R V}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hX : IsZero (X.obj s)) (hg : IsIso (g.app s))
    (hZ : ∀ v, v ≠ s → IsZero (Z.obj v)) (hf : ∀ v, v ≠ s → IsIso (f.app v)) :
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact := by
  have w : f ≫ g = 0 := by
    apply NatTrans.ext
    funext v
    change f.app v ≫ g.app v = 0
    by_cases hv : v = s
    · subst v
      exact hX.eq_of_src _ _
    · exact (hZ _ hv).eq_of_tgt _ _
  refine ⟨w, ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · let Q := ShortComplex.mk f g w
    show Q.Exact
    apply (ShortComplex.exact_iff_isZero_homology Q).2
    apply (IsZero.iff_id_eq_zero _).2
    apply NatTrans.ext
    funext v
    change 𝟙 (Q.homology.obj v) = 0
    let E := (evaluation (Paths V) (ModuleCat.{u} R)).obj v
    have h : (Q.map E).Exact := by
      by_cases hv : v = s
      · subst v
        have hz : (Q.map ((evaluation (Paths V) (ModuleCat.{u} R)).obj s)).f = 0 := hX.eq_of_src _ _
        have hm : Mono (g.app s) := IsIso.mono_of_iso _
        exact (ShortComplex.exact_iff_mono _ hz).2 hm
      · have hz : (Q.map E).g = 0 := (hZ _ hv).eq_of_tgt _ _
        let := hf v hv
        have he : Epi (f.app v) := inferInstance
        exact (ShortComplex.exact_iff_epi _ hz).2 he
    exact (IsZero.iff_id_eq_zero _).1
      (IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).1 h) (Q.mapHomologyIso E).symm)
  · change Mono f
    rw [NatTrans.mono_iff_mono_app']
    intro v
    by_cases hv : v = s
    · subst v
      exact hX.mono _
    · let := hf v hv
      infer_instance
  · change Epi g
    rw [NatTrans.epi_iff_epi_app']
    intro v
    by_cases hv : v = s
    · subst v
      infer_instance
    · exact (hZ _ hv).epi _

private noncomputable def flattenCofan {C : Type*} [Category* C] {B : Type*}
    {J : B → Type*} {X : B → C} {L A : C} {i : ∀ b, X b ⟶ L}
    (hi : IsColimit (Cofan.mk L i)) (k : ∀ b, J b → (A ⟶ X b))
    (hk : ∀ b, IsColimit (Cofan.mk (X b) (k b))) :
    IsColimit (Cofan.mk L (fun j : Σ b, J b => k j.1 j.2 ≫ i j.1)) := by
  refine Cofan.IsColimit.mk _ (fun t => Cofan.IsColimit.desc hi (fun b => Cofan.IsColimit.desc (hk b) fun j => t.inj ⟨b, j⟩)) ?_ ?_
  · intro t j
    change (k j.1 j.2 ≫ i j.1) ≫ _ = _
    erw [Category.assoc, Cofan.IsColimit.fac hi, Cofan.IsColimit.fac (hk _)]
  · intro t m hm
    apply Cofan.IsColimit.hom_ext hi
    intro b
    rw [Cofan.IsColimit.fac]
    apply Cofan.IsColimit.hom_ext (hk b)
    intro j
    rw [Cofan.IsColimit.fac]
    exact (Category.assoc _ _ _).symm.trans (hm ⟨b, j⟩)

private noncomputable def precomposePath {a b : Paths V} (e : a ⟶ b) (A : ModuleCat.{u} R) :
    (induced b).obj A ⟶ (induced a).obj A where
  app v := Sigma.desc fun p : b ⟶ v => Sigma.ι (fun _ : a ⟶ v => A) (e ≫ p)
  naturality {v w} p := by
    apply Sigma.hom_ext
    intro q
    simp only [evaluationLeftAdjoint_obj_map]
    erw [Sigma.ι_desc_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc, Sigma.ι_desc]
    rw [Category.assoc]

private noncomputable def tailSum (s : Paths V) (A : ModuleCat.{u} R) : Representations R V :=
  ∐ fun a : Out (V := V) s => (induced ((Paths.of V).obj a.1)).obj A

private noncomputable def tailMap (s : Paths V) (A : ModuleCat.{u} R) :
    tailSum s A ⟶ (induced s).obj A :=
  Sigma.desc fun a => precomposePath ((Paths.of V).map a.2) A

private noncomputable def tailInclusion (s v : Paths V) (A : ModuleCat.{u} R)
    (j : Tail (V := V) s v) : A ⟶ (tailSum s A).obj v :=
  Sigma.ι (fun _ : ((Paths.of V).obj j.1.1) ⟶ v => A) j.2 ≫
    (Sigma.ι (fun a : Out (V := V) s => (induced ((Paths.of V).obj a.1)).obj A) j.1).app v

private noncomputable def tailCofanIsColimit (s v : Paths V) (A : ModuleCat.{u} R) :
    IsColimit (Cofan.mk ((tailSum s A).obj v) (tailInclusion s v A)) :=
  flattenCofan (B := Out (V := V) s) (J := fun a => ((Paths.of V).obj a.1 ⟶ v))
    (isColimitOfHasCoproductOfPreservesColimit ((evaluation (Paths V) (ModuleCat.{u} R)).obj v)
      (fun a : Out (V := V) s => (induced ((Paths.of V).obj a.1)).obj A))
    (fun a => Sigma.ι (fun _ : ((Paths.of V).obj a.1) ⟶ v => A))
    (fun _ => coproductIsCoproduct _)

private lemma tailMap_precomp (s v : Paths V) (A : ModuleCat.{u} R)
    (j : Tail (V := V) s v) :
    tailInclusion s v A j ≫ (tailMap s A).app v =
      Sigma.ι (fun _ : s ⟶ v => A) (join j) := by
  unfold tailInclusion
  erw [Category.assoc]
  have h : (Sigma.ι (fun a : Out (V := V) s => (induced ((Paths.of V).obj a.1)).obj A) j.1).app v ≫
      (tailMap s A).app v = (precomposePath ((Paths.of V).map j.1.2) A).app v := by
    exact congrArg (fun k => k.app v) (Sigma.ι_desc (fun a => precomposePath ((Paths.of V).map a.2) A) j.1)
  erw [h]
  exact Sigma.ι_desc _ _

private lemma tailMap_iso {s v : Paths V} (hv : v ≠ s) (A : ModuleCat.{u} R) :
    IsIso ((tailMap s A).app v) := by
  classical
  let e := Equiv.ofBijective _ (join_bijective (V := V) hv)
  let g : ((induced s).obj A).obj v ⟶ (tailSum s A).obj v :=
    Sigma.desc (fun p : s ⟶ v => tailInclusion s v A (e.symm p))
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply Cofan.IsColimit.hom_ext (tailCofanIsColimit s v A)
    intro j
    change tailInclusion s v A j ≫ ((tailMap s A).app v ≫ g) =
      tailInclusion s v A j ≫ 𝟙 _
    erw [← Category.assoc, tailMap_precomp, Category.comp_id]
    dsimp only [g]
    erw [Sigma.ι_desc]
    exact congrArg (tailInclusion s v A) (e.symm_apply_apply j)
  · apply Sigma.hom_ext
    intro p
    erw [← Category.assoc, Category.comp_id]
    dsimp only [g]
    erw [Sigma.ι_desc, tailMap_precomp]
    exact congrArg (Sigma.ι (fun _ : s ⟶ v => A)) (e.apply_symm_apply p)

private lemma tailSum_at_source_zero {s : Paths V} (hs : ∀ t : V, IsEmpty (t ⟶ (s : V)))
    (A : ModuleCat.{u} R) : IsZero ((tailSum s A).obj s) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply Cofan.IsColimit.hom_ext (tailCofanIsColimit s s A)
  intro j
  exact (join_ne_nil j (eq_nil_of_source hs _)).elim

private noncomputable def headProjection (s : Paths V) (A : ModuleCat.{u} R) :
    ((induced s).obj A).obj s ⟶ A :=
  Sigma.desc fun _ : s ⟶ s => 𝟙 A

private lemma headProjection_iso {s : Paths V} (hs : ∀ t : V, IsEmpty (t ⟶ (s : V)))
    (A : ModuleCat.{u} R) : IsIso (headProjection s A) := by
  let i := Sigma.ι (fun _ : s ⟶ s => A) (𝟙 s)
  refine ⟨⟨i, ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    intro p
    have hp : p = 𝟙 s := eq_nil_of_source hs p
    subst p
    erw [headProjection, Sigma.ι_desc_assoc, Category.id_comp]
  · exact Sigma.ι_desc (fun _ : s ⟶ s => 𝟙 A) (𝟙 s)

private noncomputable def ontoStalk (s : Paths V) (A : ModuleCat.{u} R) :
    (induced s).obj A ⟶ (coinduced (R := R) s).obj A :=
  sourceUnit s ((induced s).obj A) ≫ (coinduced (R := R) s).map (headProjection s A)

-- The source stalk is the quotient of the induced representation by all nontrivial paths.
private lemma source_resolution {s : Paths V} (hs : ∀ t : V, IsEmpty (t ⟶ (s : V)))
    (A : ModuleCat.{u} R) :
    ∃ w : tailMap s A ≫ ontoStalk s A = 0, (ShortComplex.mk (tailMap s A) (ontoStalk s A) w).ShortExact := by
  apply shortExact_at_source _ _ (tailSum_at_source_zero hs A) _ (fun v hv => stalk_zero hs hv A)
    (fun v hv => tailMap_iso hv A)
  let := sourceUnit_iso hs ((induced s).obj A)
  let := headProjection_iso hs A
  change IsIso ((sourceUnit s ((induced s).obj A)).app s ≫ ((coinduced (R := R) s).map (headProjection s A)).app s)
  infer_instance

end ShortExact
end Resolution

section ExtVanishing

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]

private lemma extRightRetract {A B X : C} {n : ℕ} (i : A ⟶ B) (r : B ⟶ A) (hr : i ≫ r = 𝟙 A)
    (h : Subsingleton (Ext.{w} X B n)) : Subsingleton (Ext.{w} X A n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hz : x.comp (Ext.mk₀ i) (add_zero n) = 0 := h.elim _ _
  simpa only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hr, Ext.comp_mk₀_id,
    Ext.zero_comp] using
      congrArg (fun z : Ext.{w} X B n => z.comp (Ext.mk₀ r) (add_zero n)) hz

private lemma extLeftRetract {A B X : C} {n : ℕ} (i : A ⟶ B) (r : B ⟶ A) (hr : i ≫ r = 𝟙 A)
    (h : Subsingleton (Ext.{w} B X n)) : Subsingleton (Ext.{w} A X n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hz : (Ext.mk₀ r).comp x (zero_add n) = 0 := h.elim _ _
  simpa only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hr, Ext.mk₀_id_comp,
    Ext.comp_zero] using
      congrArg (fun z : Ext.{w} B X n => (Ext.mk₀ i).comp z (zero_add n)) hz

private lemma extRightCofan {J : Type*} [Finite J] {f : J → C} {L X : C}
    {i : ∀ j, f j ⟶ L} (hi : IsColimit (Cofan.mk L i))
    (n : ℕ) (h : ∀ j, Subsingleton (Ext.{w} X (f j) n)) :
    Subsingleton (Ext.{w} X L n) := by
  let := Fintype.ofFinite J
  let := Abelian.hasFiniteBiproducts (C := C)
  let := h
  let e := IsColimit.coconePointUniqueUpToIso hi (biproduct.isColimit f)
  have hb : Subsingleton (Ext.{w} X (⨁ f) n) :=
    (Ext.addEquivBiproduct X (biproduct.isBilimit f) n).injective.subsingleton
  exact extRightRetract e.hom e.inv e.hom_inv_id hb

private lemma extLeftCofan {J : Type*} [Finite J] {f : J → C} {L X : C}
    {i : ∀ j, f j ⟶ L} (hi : IsColimit (Cofan.mk L i))
    (n : ℕ) (h : ∀ j, Subsingleton (Ext.{w} (f j) X n)) :
    Subsingleton (Ext.{w} L X n) := by
  let := Fintype.ofFinite J
  let := Abelian.hasFiniteBiproducts (C := C)
  let := h
  let e := IsColimit.coconePointUniqueUpToIso hi (biproduct.isColimit f)
  have hb : Subsingleton (Ext.{w} (⨁ f) X n) :=
    (Ext.biproductAddEquiv (biproduct.isBilimit f) X n).injective.subsingleton
  exact extLeftRetract e.hom e.inv e.hom_inv_id hb

private lemma extRightExact {T : ShortComplex C} (hT : T.ShortExact) (X : C) (n : ℕ)
    (h₂ : Subsingleton (Ext.{w} X T.X₂ n)) (h₁ : Subsingleton (Ext.{w} X T.X₁ (n + 1))) :
    Subsingleton (Ext.{w} X T.X₃ n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ X hT x rfl (h₁.elim _ _)
  rw [h₂.elim y 0, Ext.zero_comp] at hy
  exact hy.symm

private lemma extLeftExact {T : ShortComplex C} (hT : T.ShortExact) (Y : C) (n : ℕ)
    (h₂ : Subsingleton (Ext.{w} T.X₂ Y (n + 1))) (h₁ : Subsingleton (Ext.{w} T.X₁ Y n)) :
    Subsingleton (Ext.{w} T.X₃ Y (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hT Y x (h₂.elim _ _) (Nat.add_comm 1 n)
  rw [h₁.elim y 0, Ext.comp_zero] at hy
  exact hy.symm

private lemma extLeftExactMiddle {T : ShortComplex C} (hT : T.ShortExact) (Y : C) (n : ℕ)
    (h₂ : Subsingleton (Ext.{w} T.X₂ Y n)) (h₃ : Subsingleton (Ext.{w} T.X₃ Y (n + 1))) :
    Subsingleton (Ext.{w} T.X₁ Y n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hT Y x (Nat.add_comm 1 n) (h₃.elim _ _)
  rw [h₂.elim y 0, Ext.comp_zero] at hy
  exact hy.symm

end ExtVanishing

section Finish

variable {R V : Type u} [CommRing R] [Quiver.{u} V] [Finite V]
  [∀ v w : V, Finite (v ⟶ w)]

private lemma regular_component (acyclic : ∀ (v : V) (p : Quiver.Path v v), p.length = 0)
    (v : Paths V) (A : ModuleCat.{u} R) (n : ℕ)
    (h : Subsingleton (Ext.{u} A (ModuleCat.of R R) n)) :
    Subsingleton (Ext.{u} A ((regular R V).obj v) n) := by
  let : Finite (Paths V) := ‹Finite V›
  let (t : Paths V) : Finite (t ⟶ v) := paths_finite (V := V) acyclic t v
  let : Finite (Σ t : Paths V, (t ⟶ v)) := inferInstance
  let base := ModuleCat.of R R
  let f (t : Paths V) := (induced t).obj base
  let k (t : Paths V) := Sigma.ι (fun _ : t ⟶ v => base)
  have hcol := flattenCofan (J := fun t : Paths V => t ⟶ v)
    (isColimitOfHasCoproductOfPreservesColimit ((evaluation (Paths V) (ModuleCat.{u} R)).obj v) f)
    k (fun t => coproductIsCoproduct (fun _ : t ⟶ v => base))
  exact extRightCofan (X := A) hcol n (fun _ => h)

private lemma vanish_after_erasure
    (acyclic : ∀ (v : V) (p : Quiver.Path v v), p.length = 0)
    (s : Paths V) (hs : ∀ v : V, IsEmpty (v ⟶ (s : V)))
    (X X' : Representations R V) (i : X' ⟶ X) (hzero : IsZero (X'.obj s))
    (hiso : ∀ v : Paths V, v ≠ s → IsIso (i.app v))
    (hX : PositiveExtVanishes X (regular R V)) :
    PositiveExtVanishes X' (regular R V) := by
  classical
  let Y := regular R V
  let A := ModuleCat.of R R
  let M := X.obj s
  let finiteOutgoing (v : V) : Finite (Out v) := by
    unfold Out
    infer_instance
  let : Finite (Out (V := V) s) := finiteOutgoing s
  have hP (t : Paths V) (n : ℕ) (hn : 0 < n) :
      Subsingleton (Ext.{u+1} X ((induced t).obj A) n) := by
    let ι := Sigma.ι (fun v : Paths V => (induced v).obj A) t
    exact extRightRetract ι (retraction ι) (IsSplitMono.id ι) (hX n hn)
  -- First recover vanishing for the source module against the coefficient ring.
  obtain ⟨_, hresA⟩ := source_resolution hs A
  have hStalk (n : ℕ) (hn : 0 < n) : Subsingleton (Ext.{u+1} X ((coinduced s).obj A) n) := by
    exact extRightExact hresA X n (hP s n hn)
      (extRightCofan (coproductIsCoproduct _) (n + 1) fun a => hP ((Paths.of V).obj a.1) _ (by omega))
  have hModule (n : ℕ) (hn : 0 < n) : Subsingleton (Ext.{u} M A n) := by
    let := hStalk n hn
    exact (extAdj (evaluationAdjunctionLeft (ModuleCat.{u} R) s) X A n).injective.subsingleton
  have hInduced (t : Paths V) (n : ℕ) (hn : 0 < n) :
      Subsingleton (Ext.{u+1} ((induced t).obj M) Y n) := by
    let : Subsingleton (Ext.{u} M (((evaluation (Paths V) (ModuleCat.{u} R)).obj t).obj Y) n) :=
      regular_component acyclic t M n (hModule n hn)
    exact (extAdj (evaluationAdjunctionRight (ModuleCat.{u} R) t) M Y n).injective.subsingleton
  -- Resolve the source quotient and use the sequence for the erasure inclusion.
  obtain ⟨_, hresM⟩ := source_resolution hs M
  have hQuotient (n : ℕ) (hn : 0 < n) :
      Subsingleton (Ext.{u+1} ((coinduced s).obj M) Y (n + 1)) := by
    exact extLeftExact hresM Y n (hInduced s _ (by omega))
      (extLeftCofan (coproductIsCoproduct _) n fun a => hInduced ((Paths.of V).obj a.1) n hn)
  obtain ⟨_, hi⟩ := shortExact_at_source i (sourceUnit s X) hzero (sourceUnit_iso hs X)
    (fun v hv => stalk_zero hs hv M) hiso
  intro n hn
  exact extLeftExactMiddle hi Y n (hX n hn) (hQuotient n hn)

end Finish

end OMAMo277378Proof

open OMAMo277378Proof in
theorem OMA.solution : type_of% @OMA.S_mo_277378.main := by
  intro R V _ _ _ _ _ acyclic s hs X X' i hzero hiso hX
  exact vanish_after_erasure acyclic s hs X X' i hzero hiso hX
