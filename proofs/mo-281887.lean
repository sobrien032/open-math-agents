import OMAStatements.S_mo_281887

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.Functor
open scoped AlgebraicGeometry

namespace OMA.S_mo_281887

noncomputable section

universe u

variable {X Y Z : Scheme.{u}}

abbrev sectionFunctor (X : Scheme.{u}) (U : X.Opens) : X.Modules ⥤ AddCommGrpCat.{u} :=
  Scheme.Modules.toPresheaf X ⋙ (CategoryTheory.evaluation _ _).obj (.op U)

instance sectionFunctor_preservesZero (X : Scheme.{u}) (U : X.Opens) :
    (sectionFunctor X U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

instance sectionFunctor_preservesKernels (X : Scheme.{u}) (U : X.Opens) :
    PreservesLimitsOfShape WalkingParallelPair (sectionFunctor X U) :=
  haveI : PreservesLimitsOfShape WalkingParallelPair
      ((CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (.op U)) :=
    evaluation_preservesLimitsOfShape (op U)
  comp_preservesLimitsOfShape _ _

def idealSectionsIso (i : Y ⟶ X) (U : X.Opens) :
    Γ(idealModule i, U) ≅ AddCommGrpCat.of (RingHom.ker (i.app U).hom) :=
  PreservesKernel.iso (sectionFunctor X U) (structureMap i) ≪≫
    AddCommGrpCat.kernelIsoKer ((structureMap i).app U)

lemma idealSectionsIso_coe (i : Y ⟶ X) (U : X.Opens) (x : Γ(idealModule i, U)) :
    ((idealSectionsIso i U).hom x : Γ(X, U)) = (idealIncl i).app U x := by
  let G := sectionFunctor X U
  let α := PreservesKernel.iso G (structureMap i)
  let β := AddCommGrpCat.kernelIsoKer (G.map (structureMap i))
  change (β.hom (α.hom x)).val = (idealIncl i).app U x
  have h₁ : (β.hom (α.hom x)).val = (kernel.ι (G.map (structureMap i))) (α.hom x) :=
    ConcreteCategory.congr_hom (AddCommGrpCat.kernelIsoKer_hom_comp_subtype _) _
  have h₂ : α.hom ≫ kernel.ι (G.map (structureMap i)) = G.map (idealIncl i) :=
    (congrArg (fun m ↦ m ≫ kernel.ι (G.map (structureMap i)))
      (PreservesKernel.iso_hom G (structureMap i))).trans
      (kernelComparison_comp_ι (structureMap i) G)
  exact h₁.trans (ConcreteCategory.congr_hom h₂ x)

lemma idealIncl_app_injective (i : Y ⟶ X) (U : X.Opens) :
    Function.Injective ((idealIncl i).app U) := by
  intro x y h
  apply (ConcreteCategory.bijective_of_isIso (idealSectionsIso i U).hom).1
  apply Subtype.ext
  rwa [idealSectionsIso_coe, idealSectionsIso_coe]

lemma idealIncl_app_range (i : Y ⟶ X) (U : X.Opens) :
    Set.range ((idealIncl i).app U) = (RingHom.ker (i.app U).hom : Set Γ(X, U)) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [← idealSectionsIso_coe]
    exact ((idealSectionsIso i U).hom y).2
  · intro hx
    obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (idealSectionsIso i U).hom).2 ⟨x, hx⟩
    exact ⟨y, (idealSectionsIso_coe i U y).symm.trans (congrArg Subtype.val hy)⟩

def fromTopSection {M : X.Modules} (s : Γ(M, ⊤)) : structureModule X ⟶ M :=
  (SheafOfModules.unitHomEquiv M).symm <|
    PresheafOfModules.sectionsMk
      (fun U ↦ M.presheaf.map U.unop.leTop.op s)
      (by intro U V f; exact (ConcreteCategory.congr_hom (M.presheaf.map_comp U.unop.leTop.op f) s).symm)

lemma fromTopSection_app {M : X.Modules} (s : Γ(M, ⊤)) (U : X.Opens) (r : Γ(X, U)) :
    (fromTopSection s).app U r = r • M.presheaf.map U.leTop.op s := rfl

abbrev mulTop (X : Scheme.{u}) (a : Γ(X, ⊤)) : structureModule X ⟶ structureModule X :=
  fromTopSection (M := structureModule X) a

lemma unit_hom_ext_top {M : X.Modules} {a b : structureModule X ⟶ M}
    (h : a.app ⊤ (1 : Γ(X, ⊤)) = b.app ⊤ (1 : Γ(X, ⊤))) : a = b := by
  apply (SheafOfModules.unitHomEquiv M).injective
  apply PresheafOfModules.sections_ext
  intro U
  have ha := ((SheafOfModules.unitHomEquiv M) a).property U.unop.leTop.op
  have hb := ((SheafOfModules.unitHomEquiv M) b).property U.unop.leTop.op
  rw [← ha, ← hb]
  exact congrArg (M.presheaf.map U.unop.leTop.op) h

def pullbackUnit (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).obj (structureModule X) ⟶ structureModule Y :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (structureMap f)

lemma fromTopSection_app_top {M : X.Modules} (s : Γ(M, ⊤)) (r : Γ(X, ⊤)) :
    (fromTopSection s).app ⊤ r = r • s := by
  have hh := fromTopSection_app s ⊤ r
  rw [show (⊤ : X.Opens).leTop = 𝟙 _ from Subsingleton.elim _ _,
    op_id, M.presheaf.map_id] at hh
  have he := ConcreteCategory.id_apply (C := AddCommGrpCat) s
  rw [he] at hh
  exact hh

def homTopEquiv (M : X.Modules) : (structureModule X ⟶ M) ≃ Γ(M, ⊤) :=
  Equiv.ofBijective (fun p ↦ p.app ⊤ (1 : Γ(X, ⊤))) ⟨fun _ _ h ↦ unit_hom_ext_top h,
    fun s ↦ ⟨fromTopSection s, (fromTopSection_app_top s 1).trans (one_smul _ _)⟩⟩

set_option maxHeartbeats 1000000 in
lemma isIso_pullbackUnit (f : Y ⟶ X) : IsIso (pullbackUnit f) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let h := (adj.homEquiv (structureModule X) M).trans
    (homTopEquiv ((Scheme.Modules.pushforward f).obj M))
  have hu : (adj.homEquiv _ _) (pullbackUnit f) = structureMap f :=
    Equiv.apply_symm_apply (adj.homEquiv _ _) _
  have hh (p : structureModule Y ⟶ M) : h (pullbackUnit f ≫ p) = homTopEquiv M p := by
    change homTopEquiv _ ((adj.homEquiv _ _) (pullbackUnit f ≫ p)) = _
    rw [adj.homEquiv_naturality_right, hu]
    change p.app ⊤ (f.appTop (1 : Γ(X, ⊤))) = p.app ⊤ (1 : Γ(Y, ⊤))
    exact congrArg (fun a : Γ(Y, ⊤) ↦ p.app ⊤ a) (map_one f.appTop.hom)
  have hb : Function.Bijective (h ∘ fun p : structureModule Y ⟶ M ↦ pullbackUnit f ≫ p) :=
    (show (h ∘ fun p : structureModule Y ⟶ M ↦ pullbackUnit f ≫ p) = homTopEquiv M from
      funext hh) ▸ (homTopEquiv M).bijective
  exact (h.bijective.of_comp_iff' _).mp hb

set_option maxHeartbeats 1000000 in
lemma pullback_mulTop (f : Y ⟶ X) (a : Γ(X, ⊤)) :
    (Scheme.Modules.pullback f).map (mulTop X a) ≫ pullbackUnit f =
      pullbackUnit f ≫ mulTop Y (f.appTop a) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  have hu : (adj.homEquiv _ _) (pullbackUnit f) = structureMap f :=
    Equiv.apply_symm_apply (adj.homEquiv _ _) _
  rw [hu]
  apply unit_hom_ext_top
  change f.appTop ((mulTop X a).app ⊤ (1 : Γ(X, ⊤))) =
    (mulTop Y (f.appTop a)).app ⊤ (f.appTop 1)
  have hX : (mulTop X a).app ⊤ (1 : Γ(X, ⊤)) = a :=
    (fromTopSection_app_top (M := structureModule X) a 1).trans (one_smul _ _)
  have hY : (mulTop Y (f.appTop a)).app ⊤ (1 : Γ(Y, ⊤)) = f.appTop a :=
    (fromTopSection_app_top (M := structureModule Y) (f.appTop a) 1).trans (one_smul _ _)
  exact (congrArg (fun b : Γ(X, ⊤) ↦ f.appTop b) hX).trans
    ((congrArg (fun b : Γ(Y, ⊤) ↦ (mulTop Y (f.appTop a)).app ⊤ b)
      (map_one f.appTop.hom)).trans hY).symm

lemma chart_preimage_eq (i : Y ⟶ X) (f : Z ⟶ X) (U : X.Opens) :
    pullback.fst f i ⁻¹ᵁ (f ⁻¹ᵁ U) = pullback.snd f i ⁻¹ᵁ (i ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.condition]

lemma chart_pullback (i : Y ⟶ X) (f : Z ⟶ X) (U : X.Opens) :
    IsPullback ((pullback.fst f i) ∣_ (f ⁻¹ᵁ U))
      ((pullback.snd f i).resLE (i ⁻¹ᵁ U) (pullback.fst f i ⁻¹ᵁ (f ⁻¹ᵁ U))
        (chart_preimage_eq i f U).le)
      (f ∣_ U) (i ∣_ U) := by
  have hp := Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback f i)
      (US := U) (UT := i ⁻¹ᵁ U) (UX := f ⁻¹ᵁ U) le_rfl le_rfl
      (UY := pullback.fst f i ⁻¹ᵁ (f ⁻¹ᵁ U)) (by rw [← chart_preimage_eq i f U, inf_idem])
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_eq_morphismRestrict,
    Scheme.Hom.resLE_eq_morphismRestrict] at hp
  exact hp

lemma ker_pushout_of_surjective {R A B C : CommRingCat.{u}} {p : R ⟶ A} {q : R ⟶ B}
    {r : A ⟶ C} {s : B ⟶ C} (h : IsPushout p q r s)
    (hq : Function.Surjective q) :
    RingHom.ker r.hom = Ideal.map p.hom (RingHom.ker q.hom) := by
  let I : Ideal A := Ideal.map p.hom (RingHom.ker q.hom)
  let π : A ⟶ CommRingCat.of (A ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hk : RingHom.ker q.hom ≤ RingHom.ker (p ≫ π).hom := by
    intro z hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem p.hom hz)
  let t : B ⟶ CommRingCat.of (A ⧸ I) :=
    CommRingCat.ofHom (q.hom.liftOfSurjective hq ⟨(p ≫ π).hom, hk⟩)
  have ht : p ≫ π = q ≫ t := by
    ext z
    exact (q.hom.liftOfSurjective_comp_apply hq ⟨(p ≫ π).hom, hk⟩ z).symm
  apply le_antisymm
  · intro z hz
    have he := ConcreteCategory.congr_hom (h.inl_desc π t ht) z
    change (h.desc π t ht) (r z) = π z at he
    rw [show r z = 0 from hz, map_zero] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    have he := ConcreteCategory.congr_hom h.w z
    change r (p z) = s (q z) at he
    rw [show q z = 0 from hz, map_zero] at he
    exact he


open Scheme.Modules in
lemma chart_range_ker (i : Y ⟶ X) (U : X.Opens) :
    Set.range (((restrictFunctor U.ι).map (idealIncl i) ≫ (restrictUnitIso U.ι).hom).app ⊤) =
      (RingHom.ker (i ∣_ U).appTop.hom : Set Γ(U.toScheme, ⊤)) := by
  let e := U.ι.appIso (⊤ : U.toScheme.Opens)
  have he (r : Γ(X, U.ι ''ᵁ (⊤ : U.toScheme.Opens))) :
      (i ∣_ U).appTop (e.hom r) = 0 ↔ i.app (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) r = 0 := by
    have hinj : Function.Injective (Y.presheaf.map
        (eqToHom (image_morphismRestrict_preimage i U (⊤ : U.toScheme.Opens))).op) :=
      (ConcreteCategory.bijective_of_isIso _).1
    have hh : (i ∣_ U).appTop (e.hom r) = Y.presheaf.map
        (eqToHom (image_morphismRestrict_preimage i U (⊤ : U.toScheme.Opens))).op
        (i.app (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) r) := by
      dsimp only [e]
      rw [Scheme.Opens.ι_appIso]
      change (i ∣_ U).app ⊤ _ = _
      rw [morphismRestrict_app]
      rfl
    rw [hh]
    exact ⟨fun h ↦ hinj (h.trans (map_zero _).symm), fun h ↦
      (congrArg _ h).trans (map_zero _)⟩
  ext r
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 r
  change (∃ t : Γ((idealModule i).restrict U.ι, ⊤),
    e.hom ((idealIncl i).app (U.ι ''ᵁ ⊤) t) = e.hom s) ↔ (i ∣_ U).appTop (e.hom s) = 0
  rw [he]
  change (∃ t : Γ(idealModule i, U.ι ''ᵁ (⊤ : U.toScheme.Opens)),
    e.hom ((idealIncl i).app (U.ι ''ᵁ ⊤) t) = e.hom s) ↔ _
  have hinj := (ConcreteCategory.bijective_of_isIso e.hom).1
  have hr : s ∈ Set.range ((idealIncl i).app (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) ↔
      i.app (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) s = 0 := by rw [idealIncl_app_range]; rfl
  exact ⟨fun ⟨t, ht⟩ ↦ hr.mp ⟨t, hinj ht⟩, fun ht ↦ by
    obtain ⟨t, ht⟩ := hr.mpr ht
    exact ⟨t, congrArg (e.hom ·) ht⟩⟩

lemma mulTop_app_top (X : Scheme.{u}) (a r : Γ(X, ⊤)) :
    (mulTop X a).app ⊤ r = r * a := by
  exact fromTopSection_app_top (M := structureModule X) a r

open Scheme.Modules in
lemma localEquation_spec (i : Y ⟶ X) (U : X.Opens)
    (e : structureModule U.toScheme ≅ (idealModule i).restrict U.ι) :
    e.hom ≫ (restrictFunctor U.ι).map (idealIncl i) ≫ (restrictUnitIso U.ι).hom =
      mulTop _ (localEquation i U e) := by
  apply unit_hom_ext_top
  exact (one_mul (localEquation i U e)).symm.trans (mulTop_app_top _ _ 1).symm

open Scheme.Modules in
lemma localEquation_ker (i : Y ⟶ X) (U : X.Opens)
    (e : structureModule U.toScheme ≅ (idealModule i).restrict U.ι) :
    RingHom.ker (i ∣_ U).appTop.hom = Ideal.span {localEquation i U e} := by
  ext r
  have hr : r ∈ RingHom.ker (i ∣_ U).appTop.hom ↔ r ∈
      Set.range (((restrictFunctor U.ι).map (idealIncl i) ≫ (restrictUnitIso U.ι).hom).app ⊤) :=
    Iff.of_eq (congrArg (r ∈ ·) (chart_range_ker i U)).symm
  rw [hr, Ideal.mem_span_singleton]
  have hval (x : Γ(U.toScheme, ⊤)) :
      (((restrictFunctor U.ι).map (idealIncl i) ≫ (restrictUnitIso U.ι).hom).app ⊤)
        (e.hom.app ⊤ x) = x * localEquation i U e :=
    (congrArg (fun h : structureModule U.toScheme ⟶ structureModule U.toScheme ↦ h.app ⊤ x)
      (localEquation_spec i U e)).trans (mulTop_app_top _ _ _)
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).2 y
    let x' : Γ(U.toScheme, ⊤) := x
    exact ⟨x', hy.symm.trans ((hval x').trans (mul_comm x' (localEquation i U e)))⟩
  · rintro ⟨x, hx⟩
    exact ⟨e.hom.app ⊤ x, (hval x).trans ((mul_comm x (localEquation i U e)).trans hx.symm)⟩


lemma appLE_congr_map {P : Scheme.{u}} {f g : P ⟶ X} (h : f = g)
    (U : X.Opens) (W : P.Opens) (hf : W ≤ f ⁻¹ᵁ U) (hg : W ≤ g ⁻¹ᵁ U) :
    f.appLE U W hf = g.appLE U W hg := by
  subst g
  rfl

open Scheme.Modules in
lemma comparisonZero (i : Y ⟶ X) (f : Z ⟶ X) :
    (Scheme.Modules.pullback f).map (idealIncl i) ≫ pullbackUnit f ≫ structureMap (pullback.fst f i) = 0 := by
  let adj := pullbackPushforwardAdjunction f
  apply (adj.homEquiv _ _).injective
  rw [← Category.assoc, adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]
  have hu : (adj.homEquiv _ _) (pullbackUnit f) = structureMap f :=
    Equiv.apply_symm_apply (adj.homEquiv _ _) _
  rw [hu]
  let J := (pushforward (pullback.fst f i)).obj (structureModule (Limits.pullback f i))
  have hz : (adj.homEquiv (idealModule i) J)
      (0 : (Scheme.Modules.pullback f).obj (idealModule i) ⟶ J) = 0 := by
    rw [Adjunction.homEquiv_unit]
    simp
  rw [hz]
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change (pullback.fst f i).app (f ⁻¹ᵁ U) (f.app U ((idealIncl i).app U x)) = 0
  let W := pullback.fst f i ⁻¹ᵁ (f ⁻¹ᵁ U)
  let leW : W ≤ pullback.snd f i ⁻¹ᵁ (i ⁻¹ᵁ U) := (chart_preimage_eq i f U).le
  have hh : f.app U ≫ (pullback.fst f i).app (f ⁻¹ᵁ U) =
      i.app U ≫ (pullback.snd f i).appLE (i ⁻¹ᵁ U) W leW := by
    calc
      _ = (pullback.fst f i ≫ f).appLE U W le_rfl := by
        have ha := Scheme.Hom.comp_appLE (pullback.fst f i) f U W (le_rfl :
          W ≤ (pullback.fst f i ≫ f) ⁻¹ᵁ U)
        have hb : (pullback.fst f i).appLE (f ⁻¹ᵁ U) W le_rfl =
            (pullback.fst f i).app (f ⁻¹ᵁ U) := Scheme.Hom.appLE_eq_app _
        exact (ha.trans (congrArg (f.app U ≫ ·) hb)).symm
      _ = (pullback.snd f i ≫ i).appLE U W leW :=
        appLE_congr_map pullback.condition U W le_rfl leW
      _ = _ := Scheme.Hom.comp_appLE _ _ _ _ _
  have h := ConcreteCategory.congr_hom hh ((idealIncl i).app U x)
  change _ = (pullback.snd f i).appLE (i ⁻¹ᵁ U) W leW (i.app U ((idealIncl i).app U x)) at h
  have hm : ((idealIncl i).app U x : Γ(X, U)) ∈ RingHom.ker (i.app U).hom := by
    have ht : ((idealIncl i).app U x : Γ(X, U)) ∈ Set.range ((idealIncl i).app U) := ⟨x, rfl⟩
    rwa [idealIncl_app_range] at ht
  rw [show i.app U ((idealIncl i).app U x) = 0 from hm, map_zero] at h
  exact h

open Scheme.Modules in
def compareIdeals (i : Y ⟶ X) (f : Z ⟶ X) :
    (Scheme.Modules.pullback f).obj (idealModule i) ⟶ idealModule (pullback.fst f i) :=
  kernel.lift (structureMap (pullback.fst f i))
    ((Scheme.Modules.pullback f).map (idealIncl i) ≫ pullbackUnit f) (by
      rw [Category.assoc]
      exact comparisonZero i f)

open Scheme.Modules in
lemma compareIdeals_comp (i : Y ⟶ X) (f : Z ⟶ X) :
    compareIdeals i f ≫ idealIncl (pullback.fst f i) =
      (Scheme.Modules.pullback f).map (idealIncl i) ≫ pullbackUnit f :=
  kernel.lift_ι _ _ _

open Scheme.Modules in
def pullbackRestrictChart (f : Z ⟶ X) (U : X.Opens) :
    Scheme.Modules.pullback f ⋙ restrictFunctor (f ⁻¹ᵁ U).ι ≅ restrictFunctor U.ι ⋙ Scheme.Modules.pullback (f ∣_ U) :=
  isoWhiskerLeft (Scheme.Modules.pullback f) (restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι) ≪≫
    pullbackComp (f ⁻¹ᵁ U).ι f ≪≫ pullbackCongr (morphismRestrict_ι f U).symm ≪≫
    (pullbackComp (f ∣_ U) U.ι).symm ≪≫
    isoWhiskerRight (restrictFunctorIsoPullback U.ι).symm (Scheme.Modules.pullback (f ∣_ U))

lemma factor_along_natIso {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (E : F ≅ G) {A B : C} {P Q : D} (m : A ⟶ B)
    (d : P ≅ G.obj A) (v : G.obj B ≅ Q) :
    (d ≪≫ (E.app A).symm).hom ≫ F.map m ≫ (E.app B ≪≫ v).hom =
      d.hom ≫ G.map m ≫ v.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  change d.hom ≫ E.inv.app A ≫ F.map m ≫ E.hom.app B ≫ v.hom =
    d.hom ≫ G.map m ≫ v.hom
  rw [← E.inv.naturality_assoc, Iso.inv_hom_id_app_assoc]

lemma map_factor {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {A B P : C} {Q : D}
    (e : P ≅ A) (m : A ⟶ B) (v : B ≅ P) (c : G.obj P ≅ Q)
    {a : P ⟶ P} {b : Q ⟶ Q}
    (ha : e.hom ≫ m ≫ v.hom = a) (hb : G.map a ≫ c.hom = c.hom ≫ b) :
    (c.symm ≪≫ G.mapIso e).hom ≫ G.map m ≫ (G.mapIso v ≪≫ c).hom = b := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, ha,
    hb, Iso.inv_hom_id_assoc]

lemma map_eq_of_comp_eq {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B B' P : C} {Q : D}
    (f : A ⟶ B) (g : B ⟶ P) (f' : A ⟶ B') (g' : B' ⟶ P)
    (t : F.obj P ⟶ Q) (h : f ≫ g = f' ≫ g') :
    F.map f ≫ F.map g ≫ t = F.map f' ≫ F.map g' ≫ t := by
  simp only [← Functor.map_comp_assoc, h]

open Scheme.Modules in
lemma app_bijective_of_iso {M N : X.Modules} (e : M ≅ N) (U : X.Opens) :
    Function.Bijective (e.hom.app U) := by
  let : IsIso (e.hom.app U) := Hom.isIso_iff_isIso_app.mp e.isIso_hom U
  exact ConcreteCategory.bijective_of_isIso _

open Scheme.Modules in
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma local_compare_factor (i : Y ⟶ X) (f : Z ⟶ X) (U : X.Opens)
    (e : structureModule U.toScheme ≅ (idealModule i).restrict U.ι) :
    let V := f ⁻¹ᵁ U
    let F := Scheme.Modules.pullback f ⋙ restrictFunctor V.ι
    ∃ (d : structureModule V.toScheme ≅ F.obj (idealModule i))
      (t : structureModule V.toScheme ≅ structureModule V.toScheme),
      d.hom ≫ (restrictFunctor V.ι).map (compareIdeals i f) ≫
        (restrictFunctor V.ι).map (idealIncl (pullback.fst f i)) ≫ (restrictUnitIso V.ι).hom =
        mulTop _ ((f ∣_ U).appTop (localEquation i U e)) ≫ t.hom := by
  dsimp only
  let V := f ⁻¹ᵁ U
  let g := f ∣_ U
  let F := Scheme.Modules.pullback f ⋙ restrictFunctor V.ι
  let E := pullbackRestrictChart f U
  let : IsIso (pullbackUnit g) := isIso_pullbackUnit g
  let : IsIso (pullbackUnit f) := isIso_pullbackUnit f
  let G := Scheme.Modules.pullback g
  let k := asIso (pullbackUnit g)
  let R := restrictFunctor V.ι
  let d₀ := k.symm ≪≫ G.mapIso e
  let v₀ := G.mapIso (restrictUnitIso U.ι) ≪≫ k
  let d : structureModule V.toScheme ≅ F.obj (idealModule i) :=
    d₀ ≪≫ (E.app _).symm
  let v : F.obj (structureModule X) ≅ structureModule V.toScheme :=
    E.app _ ≪≫ v₀
  let t : structureModule V.toScheme ≅ structureModule V.toScheme :=
    v.symm ≪≫ R.mapIso (asIso (pullbackUnit f)) ≪≫ restrictUnitIso V.ι
  refine ⟨d, t, ?_⟩
  have h : d.hom ≫ F.map (idealIncl i) ≫ v.hom =
      mulTop _ (g.appTop (localEquation i U e)) :=
    (factor_along_natIso E (idealIncl i) d₀ v₀).trans
      (map_factor G e ((restrictFunctor U.ι).map (idealIncl i)) (restrictUnitIso U.ι)
        k (localEquation_spec i U e) (pullback_mulTop g (localEquation i U e)))
  rw [← h]
  simp only [t, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact congrArg (d.hom ≫ ·) (map_eq_of_comp_eq R (compareIdeals i f)
    (idealIncl (pullback.fst f i)) ((Scheme.Modules.pullback f).map (idealIncl i))
    (pullbackUnit f) (restrictUnitIso V.ι).hom (compareIdeals_comp i f))

lemma regular_of_smooth_coordinate {k R : Type u} [Field k] [CommRing R]
    (u : k →+* R) (a : R)
    (h : IsUnit a ∨ (Polynomial.eval₂RingHom u a).Smooth) :
    Function.Injective (fun r : R ↦ r * a) := by
  rcases h with h | h
  · exact h.mul_left_injective
  let p := Polynomial.eval₂RingHom u a
  have hp : p.Flat := h.flat
  let : Algebra (Polynomial k) R := p.toAlgebra
  let : Module.Flat (Polynomial k) R := hp
  have hX : IsRegular (Polynomial.X : Polynomial k) :=
    IsRegular.of_ne_zero Polynomial.X_ne_zero
  have hreg : IsSMulRegular R (Polynomial.X : Polynomial k) :=
    Module.Flat.isSMulRegular_of_isRegular hX
  have hs (r : R) : (Polynomial.X : Polynomial k) • r = r * a := by
    change p Polynomial.X * r = _
    simp [p, mul_comm]
  intro x y hxy
  apply hreg
  change Polynomial.X • x = Polynomial.X • y
  rwa [hs, hs]

lemma intersection_chart_ker (i : Y ⟶ X) (f : Z ⟶ X) [IsClosedImmersion i]
    [IsClosedImmersion f] (U : X.Opens) (hU : IsAffineOpen U)
    (e : structureModule U.toScheme ≅ (idealModule i).restrict U.ι) :
    RingHom.ker ((pullback.fst f i) ∣_ (f ⁻¹ᵁ U)).appTop.hom =
      Ideal.span {(f ∣_ U).appTop (localEquation i U e)} := by
  let : IsAffine U.toScheme := hU
  let : IsAffine (i ⁻¹ᵁ U).toScheme := hU.preimage i
  let : IsAffine (f ⁻¹ᵁ U).toScheme := hU.preimage f
  have hp := isPushout_appTop_of_isPullback (chart_pullback i f U)
  have hi := (IsClosedImmersion.isAffine_surjective_of_isAffine (i ∣_ U)).2
  rw [ker_pushout_of_surjective hp hi, localEquation_ker i U e, Ideal.map_span,
    Set.image_singleton]

open Scheme.Modules in
set_option maxHeartbeats 2000000 in
lemma comparison_bijective_on_chart (i : Y ⟶ X) (f : Z ⟶ X) [IsClosedImmersion i]
    [IsClosedImmersion f] (U : X.Opens) (hU : IsAffineOpen U)
    (e : structureModule U.toScheme ≅ (idealModule i).restrict U.ι)
    (hregular : Function.Injective
      (fun r : Γ((f ⁻¹ᵁ U).toScheme, ⊤) ↦ r * (f ∣_ U).appTop (localEquation i U e))) :
    Function.Bijective ((compareIdeals i f).app (f ⁻¹ᵁ U)) := by
  let V := f ⁻¹ᵁ U
  let j := pullback.fst f i
  let a := (f ∣_ U).appTop (localEquation i U e)
  let b := (restrictFunctor V.ι).map (compareIdeals i f)
  let c := (restrictFunctor V.ι).map (idealIncl j) ≫ (restrictUnitIso V.ι).hom
  obtain ⟨d, t, h⟩ := local_compare_factor i f U e
  have hval (r : Γ(V.toScheme, ⊤)) :
      c.app ⊤ (b.app ⊤ (d.hom.app ⊤ r)) = t.hom.app ⊤ (r * a) := by
    exact (congrArg (fun m : structureModule V.toScheme ⟶ structureModule V.toScheme ↦
      m.app ⊤ r) h).trans (congrArg (fun z : Γ(V.toScheme, ⊤) ↦ t.hom.app ⊤ z)
        (mulTop_app_top _ a r))
  let T : Γ(V.toScheme, ⊤) → Γ(V.toScheme, ⊤) := t.hom.app ⊤
  let C : Γ((idealModule j).restrict V.ι, ⊤) → Γ(V.toScheme, ⊤) := c.app ⊤
  have hcomm (r : Γ(V.toScheme, ⊤)) : T (r * a) = T r * a := by
    have he : T (a * r) = a * T r := Hom.app_smul t.hom a r
    exact (congrArg T (mul_comm r a)).trans (he.trans (mul_comm a (T r)))
  have hc : Function.Injective C :=
    (app_bijective_of_iso (restrictUnitIso V.ι) ⊤).1.comp
      (idealIncl_app_injective j (V.ι ''ᵁ (⊤ : V.toScheme.Opens)))
  have hr : Set.range C = (Ideal.span {a} : Set Γ(V.toScheme, ⊤)) := by
    have heq : RingHom.ker (j ∣_ V).appTop.hom = Ideal.span {a} :=
      intersection_chart_ker i f U hU e
    have heq' := congrArg (fun I : Ideal Γ(V.toScheme, ⊤) ↦ (I : Set Γ(V.toScheme, ⊤))) heq
    exact (chart_range_ker j V).trans heq'
  have hb : Function.Bijective (b.app ⊤) := by
    constructor
    · intro x y hxy
      obtain ⟨r, rfl⟩ := (app_bijective_of_iso d ⊤).2 x
      obtain ⟨s, rfl⟩ := (app_bijective_of_iso d ⊤).2 y
      have he := congrArg C hxy
      have he' := hregular ((app_bijective_of_iso t ⊤).1
        ((hval r).symm.trans (he.trans (hval s))))
      exact congrArg (fun z : Γ(V.toScheme, ⊤) ↦ d.hom.app ⊤ z) he'
    · intro w
      have hw : C w ∈ Set.range C := ⟨w, rfl⟩
      rw [hr] at hw
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hw
      obtain ⟨r, hr⟩ := (app_bijective_of_iso t ⊤).2 q
      refine ⟨d.hom.app ⊤ r, hc ?_⟩
      exact (hval r).trans ((hcomm r).trans
        ((congrArg (fun z : Γ(V.toScheme, ⊤) ↦ z * a) hr).trans ((mul_comm q a).trans hq.symm)))
  change Function.Bijective ((compareIdeals i f).app V)
  rw [← V.ι_image_top]
  exact hb

open Scheme.Modules in
lemma iso_of_bijective_on_basis {M N : X.Modules} (c : M ⟶ N) {B : Set X.Opens}
    (hB : Opens.IsBasis B) (h : ∀ U ∈ B, Function.Bijective (c.app U)) : IsIso c := by
  let f : (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab X) ⟶ ⟨N.presheaf, N.isSheaf⟩ :=
    ⟨c.mapPresheaf⟩
  have hs (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map f.hom) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · exact TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis hB
        (α := c.mapPresheaf) (fun U hU ↦ (h U hU).1) x
    · intro s
      obtain ⟨U, hx, hU, t, rfl⟩ :=
        TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB N.presheaf x s
      obtain ⟨r, hr⟩ := (h U hU).2 t
      exact ⟨M.presheaf.germ U x hx r, (TopCat.Presheaf.stalkFunctor_map_germ_apply
        U x hx c.mapPresheaf r).trans (congrArg (N.presheaf.germ U x hx ·) hr)⟩
  have hf : IsIso f := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso f
  let e := @asIso (TopCat.Sheaf Ab X) _ _ _ f hf
  let : IsIso ((toPresheaf X).map c) :=
    ((TopCat.Sheaf.forget Ab X).mapIso e).isIso_hom
  exact isIso_of_reflects_iso c (toPresheaf X)

lemma iso_of_transverse (k : Type u) [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (i : Y ⟶ X) (f : Z ⟶ X) [IsClosedImmersion i] [IsClosedImmersion f]
    (htrans : Transverse k p i f) :
    IsIso (compareIdeals i f) := by
  let B : Set Z.Opens := {V | Function.Bijective ((compareIdeals i f).app V)}
  have hB : Opens.IsBasis B := by
    rw [Opens.isBasis_iff_nbhd]
    intro W y hW
    have hf := (IsClosedImmersion.isClosedEmbedding (f := f)).isInducing
    let W' := hf.functorObj W
    have hW' : f ⁻¹ᵁ W' = W := hf.map_functorObj W
    obtain ⟨U, hU, hle, hy, e, h⟩ := htrans y W' ((hf.mem_functorObj_iff W).2 hW)
    have hb := comparison_bijective_on_chart i f U hU e (regular_of_smooth_coordinate _ _ h)
    exact ⟨f ⁻¹ᵁ U, hb, hy, (f.preimage_mono hle).trans_eq hW'⟩
  exact iso_of_bijective_on_basis (compareIdeals i f) hB (fun _ hU ↦ hU)

end

end OMA.S_mo_281887

open OMA.S_mo_281887 in
theorem OMA.solution : type_of% @OMA.S_mo_281887.main := by
  intro k hk X D₁ D₂ p i₁ i₂ _ _ _ _ ci₁ ci₂ _ _ _ _ ht _
  let : IsClosedImmersion i₁ := ci₁
  let : IsClosedImmersion i₂ := ci₂
  have : IsIso (compareIdeals i₁ i₂) := iso_of_transverse k p i₁ i₂ ht
  exact ⟨asIso (compareIdeals i₁ i₂)⟩
