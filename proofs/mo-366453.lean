import OMAStatements.S_mo_366453

open scoped Matrix

noncomputable section

namespace MO366453

open Polynomial

private abbrev F := ZMod 2
private abbrev P := Polynomial F
private abbrev M := Matrix (Fin 2) (Fin 2) P
private abbrev V := Fin 2 → P

/-- Matrices with polynomial first row, zero lower-left entry and constant lower-right entry. -/
private def witnessRing : Subring M where
  carrier := {m | m 1 0 = 0 ∧ ∃ c : F, m 1 1 = C c}
  zero_mem' := ⟨rfl, 0, by simp⟩
  one_mem' := ⟨by simp, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
    exact ⟨by simp [hx, hy], a + b, by simp [ha, hb]⟩
  neg_mem' := by
    rintro x ⟨hx, a, ha⟩
    exact ⟨by simp [hx], -a, by rw [Matrix.neg_apply, ha, map_neg]⟩
  mul_mem' := by
    rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
    refine ⟨?_, a * b, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hx, ha, hb]

private abbrev R := ↥witnessRing

private instance : Module R V := Module.compHom V witnessRing.subtype

-- Select the restricted matrix action over the pointwise function action.
private instance (priority := 2000) : SMul R V := ⟨fun r v => r.val *ᵥ v⟩

private def bottomRight : R →+* F where
  toFun r := (r.val 1 1).coeff 0
  map_zero' := by change (0 : P).coeff 0 = 0; simp
  map_one' := by change ((1 : M) 1 1).coeff 0 = 1; simp
  map_add' r s := by simp [Polynomial.coeff_add]
  map_mul' r s := by
    have hr := r.property.1
    change ((r.val * s.val) 1 1).coeff 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, hr, ← Polynomial.constantCoeff_apply]

private instance : Module R F := Module.compHom F bottomRight

private lemma act_def (r : R) (v : V) : r • v = r.val *ᵥ v := rfl

private lemma act_second (r : R) (v : V) :
    (r • v) 1 = C (bottomRight r) * v 1 := by
  obtain ⟨hz, a, ha⟩ := r.property
  have he : bottomRight r = a := by change (r.val 1 1).coeff 0 = a; simp [ha]
  simp [act_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz, ha, he]

/-- Multiplication by the indeterminate on both coordinates. -/
private def mulX : V →ₗ[R] V where
  toFun v i := X * v i
  map_add' v w := by funext i; exact mul_add _ _ _
  map_smul' r v := by
    funext i
    change X * (r.val *ᵥ v) i = (r.val *ᵥ (fun j => X * v j)) i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Take the coefficient of degree one in the second coordinate. -/
private def gLinear : V →ₗ[R] F where
  toFun v := (v 1).coeff 1
  map_add' v w := Polynomial.coeff_add _ _ _
  map_smul' r v := by
    change ((r • v) 1).coeff 1 = bottomRight r * (v 1).coeff 1
    rw [act_second, Polynomial.coeff_C_mul]

private def gAlt : V →ₗ[R] F := gLinear - gLinear.comp mulX

private lemma gAlt_apply (v : V) : gAlt v = (v 1).coeff 1 - (v 1).coeff 0 := by
  change (v 1).coeff 1 - (X * v 1).coeff 1 = _
  rw [Polynomial.coeff_X_mul (v 1) 0]

private lemma comp_mulX : gAlt.comp mulX = gLinear.comp mulX := by
  ext v
  change gAlt (mulX v) = (X * v 1).coeff 1
  rw [gAlt_apply]
  change (X * v 1).coeff 1 - (X * v 1).coeff 0 = _
  simp

private def entry₀₀ (p : P) : R :=
  ⟨Matrix.single 0 0 p, by exact ⟨by simp, 0, by simp⟩⟩

private def entry₀₁ : R :=
  ⟨Matrix.single 0 1 1, by exact ⟨by simp, 0, by simp⟩⟩

private lemma entry₀₀_act (p : P) (v : V) :
    entry₀₀ p • v = Pi.single 0 (p * v 0) := by
  rw [act_def]
  change Matrix.single 0 0 p *ᵥ v = _
  rw [Matrix.single_mulVec]
  funext i
  simp [Function.update_apply, Pi.single_apply]

private lemma entry₀₁_act (v : V) :
    entry₀₁ • v = Pi.single 0 (v 1) := by
  rw [act_def]
  change Matrix.single 0 1 1 *ᵥ v = _
  rw [Matrix.single_mulVec, one_mul]
  funext i
  simp [Function.update_apply, Pi.single_apply]

/-- A kernel equivalence would send the second coordinate of the vector (0, 1)
to a polynomial that is both a unit and zero. -/
private theorem kernels_not_equiv (e : LinearMap.ker gLinear ≃ₗ[R] LinearMap.ker gAlt) :
    False := by
  let v : LinearMap.ker gLinear :=
    ⟨Pi.single 1 1, by simp [LinearMap.mem_ker, gLinear, Polynomial.coeff_one]⟩
  let w : LinearMap.ker gAlt := ⟨Pi.single 0 1, by simp [LinearMap.mem_ker, gAlt_apply]⟩
  let p : P := (e v).val 1
  have h : entry₀₀ p • w = e (entry₀₁ • v) := by
    rw [map_smul]
    apply Subtype.ext
    change entry₀₀ p • w.val = entry₀₁ • (e v).val
    simp [entry₀₀_act, entry₀₁_act, w, p]
  have h' := congrArg (fun y : LinearMap.ker gAlt => (e.symm y).val 0) h
  change (e.symm (entry₀₀ p • w)).val 0 = (e.symm (e (entry₀₁ • v))).val 0 at h'
  rw [map_smul, e.symm_apply_apply] at h'
  change (entry₀₀ p • (e.symm w).val) 0 = (entry₀₁ • v.val) 0 at h'
  have hp : IsUnit p := isUnit_iff_dvd_one.mpr ⟨(e.symm w).val 0, by
    simpa [entry₀₀_act, entry₀₁_act, v] using h'.symm⟩
  have hp' : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hp)
  have hker : p.coeff 1 - p.coeff 0 = 0 := by
    rw [← gAlt_apply]
    exact (e v).property
  have hzero : p.coeff 0 = 0 := by
    have hc : p.coeff 1 = 0 := by conv_lhs => rw [hp']; simp
    simpa [hc] using hker
  exact hp.ne_zero (by rw [hp', hzero, map_zero])

end MO366453


open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex CochainComplex


namespace MO366453

private abbrev singleZero (D : Type*) [Category* D] [HasZeroMorphisms D] [HasZeroObject D] :=
  HomologicalComplex.single D (ComplexShape.up ℤ) 0

/-- The cone on a map between complexes concentrated in degree zero has the kernel
of the original map as its degree minus one homology. -/
private def singleConeHomology {D : Type*} [Category* D] [Abelian D]
    {U W : D} (f : U ⟶ W) : (mappingCone ((singleZero D).map f)).homology (-1) ≅ kernel f := by
  let q := (singleZero D).map f
  let K := mappingCone q
  let S := K.sc' (-2) (-1) 0
  have zL (i : ℤ) (hi : i ≠ 0) : IsZero (((singleZero D).obj U).X i) :=
    isZero_single_obj_X _ _ _ _ hi
  have zR (i : ℤ) (hi : i ≠ 0) : IsZero (((singleZero D).obj W).X i) :=
    isZero_single_obj_X _ _ _ _ hi
  have hS : S.f = 0 := by
    apply IsZero.eq_of_src
    exact (mappingCone.isZero_X_iff q (-2)).2 ⟨zL ((-2 : ℤ) + 1) (by decide), zR (-2) (by decide)⟩
  let i₁ : K.X (-1) ≅ ((singleZero D).obj U).X 0 :=
    { hom := (mappingCone.fst q).1.v (-1) 0 (by decide)
      inv := (mappingCone.inl q).v 0 (-1) (by decide)
      hom_inv_id := by
        have hz : (mappingCone.snd q).v (-1) (-1) (by decide) = 0 :=
          (zR (-1) (by decide)).eq_of_tgt _ _
        simpa only [hz, zero_comp, add_zero] using mappingCone.id_X q (-1) 0 (by decide)
      inv_hom_id := mappingCone.inl_v_fst_v q 0 (-1) (by decide) }
  let i₂ : K.X 0 ≅ ((singleZero D).obj W).X 0 :=
    { hom := (mappingCone.snd q).v 0 0 (by decide)
      inv := (mappingCone.inr q).f 0
      hom_inv_id := by
        have hz : (mappingCone.fst q).1.v 0 1 (by decide) = 0 :=
          (zL 1 (by decide)).eq_of_tgt _ _
        simpa only [hz, zero_comp, zero_add] using mappingCone.id_X q 0 1 (by decide)
      inv_hom_id := mappingCone.inr_f_snd_v q 0 }
  have hd : S.g ≫ i₂.hom = i₁.hom ≫ q.f 0 := by
    let : IsIso i₁.inv := i₁.isIso_inv
    apply (cancel_epi i₁.inv).1
    change (mappingCone.inl q).v 0 (-1) (by decide) ≫
      K.d (-1) 0 ≫ (mappingCone.snd q).v 0 0 (by decide) =
      i₁.inv ≫ i₁.hom ≫ q.f 0
    rw [Iso.inv_hom_id_assoc, ← assoc, mappingCone.inl_v_d q 0 (-1) 1 (by decide) (by decide)]
    simp only [q, singleZero, single_obj_d, zero_comp, sub_zero, assoc,
      mappingCone.inr_f_snd_v, comp_id]
  let l := singleObjXSelf (ComplexShape.up ℤ) 0 U
  let r := singleObjXSelf (ComplexShape.up ℤ) 0 W
  have he : q.f 0 ≫ r.hom = l.hom ≫ f := by
    dsimp only [q, singleZero, l, r]
    simp [single_map_f_self]
  exact K.homologyIsoSc' (-2) (-1) 0 (by simp) (by simp) ≪≫
    (ShortComplex.LeftHomologyData.ofHasKernel S hS).homologyIso ≪≫
    kernel.mapIso S.g (q.f 0) i₁ i₂ hd ≪≫
    kernel.mapIso (q.f 0) f l r he

end MO366453

namespace MO366453

/-- Transport the concrete vector and scalar modules into the universes of the claim. -/
private def liftMap.{u, v} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (f : A →ₗ[R] B) :
    ULift.{v} A →ₗ[ULift.{u} R] ULift.{v} B where
  toFun x := ULift.up (f x.down)
  map_add' x y := ULift.ext _ _ (f.map_add x.down y.down)
  map_smul' r x := ULift.ext _ _ (f.map_smul r.down x.down)

private lemma liftMap_comp.{u, v} {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    liftMap.{u, v} (g.comp f) = (liftMap.{u, v} g).comp (liftMap.{u, v} f) := rfl

private lemma liftMap_add.{u, v} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (f g : A →ₗ[R] B) :
    liftMap.{u, v} (f + g) = liftMap.{u, v} f + liftMap.{u, v} g := rfl

private def liftKer.{u, v} (f : V →ₗ[R] F) : f.ker ≃ (liftMap.{u, v} f).ker where
  toFun x := ⟨ULift.up x.val, congrArg ULift.up x.property⟩
  invFun x := ⟨x.val.down, congrArg ULift.down x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem lifted_kernels_not_equiv.{u, v}
    (e : (liftMap.{u, v} gLinear).ker ≃ₗ[ULift.{u} R] (liftMap.{u, v} gAlt).ker) : False := by
  apply kernels_not_equiv
  refine
    { toEquiv := ((liftKer.{u, v} gLinear).trans e.toEquiv).trans (liftKer.{u, v} gAlt).symm
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    apply Subtype.ext
    exact congrArg (fun z : (liftMap.{u, v} gAlt).ker => z.val.down)
      (e.map_add (liftKer.{u, v} gLinear x) (liftKer.{u, v} gLinear y))
  · intro r x
    apply Subtype.ext
    exact congrArg (fun z : (liftMap.{u, v} gAlt).ker => z.val.down)
      (e.map_smul (ULift.up r) (liftKer.{u, v} gLinear x))

end MO366453

namespace MO366453

universe u v

private abbrev V₀ := (singleZero (ModuleCat.{v} (ULift.{u} R))).obj
  (ModuleCat.of (ULift.{u} R) (ULift.{v} V))
private abbrev F₀ := (singleZero (ModuleCat.{v} (ULift.{u} R))).obj
  (ModuleCat.of (ULift.{u} R) (ULift.{v} F))

private def uMap : V₀.{u, v} ⟶ V₀ :=
  (singleZero (ModuleCat.{v} (ULift.{u} R))).map (ModuleCat.ofHom (liftMap.{u, v} mulX))
private def gMap : V₀.{u, v} ⟶ F₀ :=
  (singleZero (ModuleCat.{v} (ULift.{u} R))).map (ModuleCat.ofHom (liftMap.{u, v} gLinear))
private def gAltMap : V₀.{u, v} ⟶ F₀ :=
  (singleZero (ModuleCat.{v} (ULift.{u} R))).map (ModuleCat.ofHom (liftMap.{u, v} gAlt))

private lemma first_square : uMap.{u, v} ≫ gAltMap.{u, v} = uMap.{u, v} ≫ gMap := by
  simp only [uMap, gMap, gAltMap, ← Functor.map_comp, ← ModuleCat.ofHom_comp, ← liftMap_comp, comp_mulX]

private lemma g_decomposition : gMap.{u, v} = gAltMap.{u, v} + uMap.{u, v} ≫ gAltMap := by
  rw [first_square]
  simp only [uMap, gMap, gAltMap, ← Functor.map_comp, ← Functor.map_add, ← ModuleCat.ofHom_comp,
    ← ModuleCat.ofHom_add, ← liftMap_comp, ← liftMap_add, gAlt, sub_add_cancel]

end MO366453

open MO366453

/-- The same counterexample applies at each choice of ring and module universes. -/
private theorem refute.{u, v} : ¬ (type_of% @OMA.S_mo_366453.main.{u, v}) := by
  intro claim
  let := HasDerivedCategory.standard (ModuleCat.{v} (ULift.{u} R))
  let Q := DerivedCategory.Q (C := ModuleCat.{v} (ULift.{u} R))
  let s := uMap.{u, v} ≫ gAltMap.{u, v}
  let h := (mappingConeCompTriangle uMap.{u, v} gAltMap.{u, v}).mor₁
  let T := Q.mapTriangle.obj (mappingCone.triangle uMap)
  let T' := Q.mapTriangle.obj (mappingCone.triangle s)
  let φ := Q.mapTriangle.map (mappingCone.triangleMap uMap s (𝟙 V₀) gAltMap (by simp [s]))
  have dT : T ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished uMap
  have dT' : T' ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished s
  have comm₁ : Q.map (𝟙 V₀) ≫ T'.mor₁ = T.mor₁ ≫ Q.map gMap := by
    change Q.map (𝟙 V₀) ≫ Q.map s = Q.map uMap ≫ Q.map gMap
    rw [Q.map_id, id_comp, ← Q.map_comp, ← first_square]
  have comm₂ : Q.map gMap ≫ T'.mor₂ = T.mor₂ ≫ Q.map h := by
    have hh : T.mor₂ ≫ Q.map h = Q.map gAltMap ≫ T'.mor₂ := φ.comm₂
    rw [hh]
    change Q.map gMap ≫ Q.map (mappingCone.inr s) =
      Q.map gAltMap ≫ Q.map (mappingCone.inr s)
    -- Changing the second component from gAltMap to gMap adds a zero composite.
    have hz : Q.map (uMap ≫ gAltMap) ≫ Q.map (mappingCone.inr s) = 0 :=
      comp_distTriang_mor_zero₁₂ T' dT'
    rw [g_decomposition, Q.map_add, Preadditive.add_comp, hz, add_zero]
  have comm₃ : Q.map h ≫ T'.mor₃ = T.mor₃ ≫ (Q.map (𝟙 V₀))⟦(1 : ℤ)⟧' :=
    φ.comm₃.symm
  obtain ⟨k, hk⟩ := claim (ULift.{u} R) V₀ V₀ (mappingCone uMap) V₀ F₀ (mappingCone s)
    T.mor₁ T.mor₂ T.mor₃ T'.mor₁ T'.mor₂ T'.mor₃
    (𝟙 V₀) gMap h dT dT' comm₁ comm₂ comm₃ (by infer_instance)
  have isoH := (quasiIsoAt_iff_isIso_homologyMap k (-1)).mp (hk.quasiIsoAt (-1))
  let kIso := @asIso _ _ _ _ (homologyMap k (-1)) isoH
  let e : kernel (ModuleCat.ofHom (liftMap.{u, v} gLinear)) ≅
      kernel (ModuleCat.ofHom (liftMap.{u, v} gAlt)) :=
    (singleConeHomology (ModuleCat.ofHom (liftMap.{u, v} gLinear))).symm ≪≫
      kIso ≪≫
      ((mappingConeCompHomotopyEquiv uMap gAltMap).toHomologyIso (-1)).symm ≪≫
      singleConeHomology (ModuleCat.ofHom (liftMap.{u, v} gAlt))
  exact lifted_kernels_not_equiv
    ((ModuleCat.kernelIsoKer (ModuleCat.ofHom (liftMap.{u, v} gLinear))).symm ≪≫ e ≪≫
      ModuleCat.kernelIsoKer (ModuleCat.ofHom (liftMap.{u, v} gAlt))).toLinearEquiv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366453.main) := refute
