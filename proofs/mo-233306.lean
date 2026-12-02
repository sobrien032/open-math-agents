import OMAStatements.S_mo_233306

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace OMA.S_mo_233306

universe u

private def modTwo : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide) (ZMod 2)

private def liftValue (a b : ZMod 2) : ZMod 4 :=
  (a.val : ZMod 4) - 2 * (b.val : ZMod 4)

private theorem liftValue_reduces : ∀ a b : ZMod 2, modTwo (liftValue a b) = a := by
  decide

-- On the oriented triangle, the coboundary of the 0/1 lift is twice the cup square.
-- Subtracting twice a primitive of the square gives a mod-four cocycle.
private theorem liftTriangle :
    ∀ a₀ a₁ a₂ b₀ b₁ b₂ : ZMod 2,
      a₀ - a₁ + a₂ = 0 → b₀ - b₁ + b₂ = a₂ * a₀ →
      liftValue a₀ b₀ - liftValue a₁ b₁ + liftValue a₂ b₂ = 0 := by
  decide

private theorem two_nsmul_modTwo : ∀ a : ZMod 2, 2 • a = 0 := by
  decide

private theorem reduction_of_two_torsion : ∀ a : ZMod 4, 2 • a = 0 → modTwo a = 0 := by
  decide

private theorem hom_reduction_zero {H A : Type*} [AddCommGroup H] [AddCommGroup A]
    {r : ℕ} (e : H ≃+ (Fin r → ZMod 2) × A) (hOdd : Odd (Nat.card A))
    (f : H →+ ZMod 4) (z : H) : modTwo (f z) = 0 := by
  let g := f.comp e.symm.toAddMonoidHom
  have h₂ (p : Fin r → ZMod 2) : modTwo (g (p, 0)) = 0 := by
    apply reduction_of_two_torsion
    rw [← map_nsmul]
    have hp : 2 • p = 0 := by
      funext i
      exact two_nsmul_modTwo (p i)
    rw [Prod.smul_mk, hp, nsmul_zero, ← Prod.zero_eq_mk, map_zero]
  have hA (a : A) : modTwo (g (0, a)) = 0 := by
    let j := modTwo.toAddMonoidHom.comp g
    have hz : Nat.card A • j (0, a) = 0 := by
      rw [← map_nsmul, Prod.smul_mk, nsmul_zero, card_nsmul_eq_zero', ← Prod.zero_eq_mk, map_zero]
    rw [nsmul_eq_mul, ZMod.natCast_eq_one_iff_odd.mpr hOdd, one_mul] at hz
    exact hz
  have hz : g (e z) = f z := congrArg f (e.symm_apply_apply z)
  rw [← hz]
  obtain ⟨p, a⟩ := e z
  have pair : (p, a) = (p, 0) + (0, a) := by simp
  rw [pair, map_add, map_add, h₂, hA, add_zero]

private noncomputable abbrev integralUnit : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

private noncomputable def simplexChain (S : SSet.{u}) {n : ℕ} (t : S _⦋n⦌) :
    (IntegralChains S).X n :=
  (S.ιChainComplex (R := integralUnit) t) ⟨1⟩

private noncomputable def evalCochain (S : SSet.{u}) {G : Type} [AddCommGroup G] {n : ℕ}
    (c : S _⦋n⦌ → G) :
    (IntegralChains S).X n ⟶ ModuleCat.of ℤ (ULift.{u} G) :=
  Sigma.desc (fun t : S _⦋n⦌ ↦ ModuleCat.ofHom
    ((LinearMap.toSpanSingleton ℤ (ULift.{u} G) ⟨c t⟩).comp
      (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).toLinearMap))

private theorem eval_simplex (S : SSet.{u}) {G : Type} [AddCommGroup G] {n : ℕ}
    (c : S _⦋n⦌ → G) (t : S _⦋n⦌) :
    evalCochain S c (simplexChain S t) = ⟨c t⟩ := by
  let maps (s : S _⦋n⦌) : integralUnit ⟶ ModuleCat.of ℤ (ULift.{u} G) :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ (ULift.{u} G) ⟨c s⟩).comp
      (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ).toLinearMap)
  have h := congrArg (fun f : integralUnit ⟶ ModuleCat.of ℤ (ULift.{u} G) ↦ f ⟨1⟩)
    (Sigma.ι_desc maps t)
  exact h.trans (LinearMap.toSpanSingleton_apply_one ℤ (ULift.{u} G) ⟨c t⟩)

private theorem boundary_chain (S : SSet.{u}) {n : ℕ} (t : S _⦋n + 1⦌) :
    (IntegralChains S).d (n + 1) n (simplexChain S t) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • simplexChain S (S.δ i t) := by
  let atOne : (integralUnit ⟶ (IntegralChains S).X n) →+ (IntegralChains S).X n :=
    { toFun := fun f ↦ f.hom ⟨1⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have h := congrArg atOne (S.ιChainComplex_d (R := integralUnit) t)
  simp only [map_sum, map_zsmul] at h
  exact h

private theorem edge_boundary (S : SSet.{u}) (t : S _⦋1⦌) :
    (IntegralChains S).d 1 0 (simplexChain S t) =
      simplexChain S (S.δ 0 t) - simplexChain S (S.δ 1 t) := by
  simpa [Fin.sum_univ_succ, sub_eq_add_neg] using boundary_chain S (n := 0) t

private theorem triangle_boundary (S : SSet.{u}) (t : S _⦋2⦌) :
    (IntegralChains S).d 2 1 (simplexChain S t) =
      simplexChain S (S.δ 0 t) - simplexChain S (S.δ 1 t) + simplexChain S (S.δ 2 t) := by
  simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using boundary_chain S (n := 1) t

private theorem eval_cocycle (S : SSet.{u}) {G : Type} [AddCommGroup G]
    (c : S _⦋1⦌ → G)
    (hc : ∀ t : S _⦋2⦌, c (S.δ 0 t) - c (S.δ 1 t) + c (S.δ 2 t) = 0) :
    (IntegralChains S).d 2 1 ≫ evalCochain S c = 0 := by
  apply SSet.chainComplex_hom_ext
  intro t
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ⟨z⟩
  have h : (⟨z⟩ : ULift.{u} ℤ) = z • (⟨1⟩ : ULift.{u} ℤ) := by
    apply ULift.ext
    change z = z * 1
    simp
  have atOne :
      (S.ιChainComplex (R := integralUnit) t ≫ (IntegralChains S).d 2 1 ≫
        evalCochain S c).hom ⟨1⟩ = 0 := by
    change evalCochain S c ((IntegralChains S).d 2 1 (simplexChain S t)) = 0
    rw [triangle_boundary, map_add, map_sub, eval_simplex, eval_simplex, eval_simplex]
    apply ULift.ext
    exact hc t
  simp only [h, map_zsmul, atOne, comp_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

private theorem vanishes_on_cycles (S : SSet.{u}) {A : Type*} [AddCommGroup A] {r : ℕ}
    (e : (IntegralChains S).homology 1 ≃+ (Fin r → ZMod 2) × A)
    (hOdd : Odd (Nat.card A))
    (g : S _⦋1⦌ → ZMod 4)
    (hg : ∀ t : S _⦋2⦌, g (S.δ 0 t) - g (S.δ 1 t) + g (S.δ 2 t) = 0)
    (z : (IntegralChains S).X 1) (hz : (IntegralChains S).d 1 0 z = 0) :
    modTwo (evalCochain S g z).down = 0 := by
  let C := (IntegralChains S).sc' 2 1 0
  let D := C.moduleCatLeftHomologyData
  let cochain : C.X₂ ⟶ ModuleCat.of ℤ (ULift.{u} (ZMod 4)) := evalCochain S g
  let restrict := D.i ≫ cochain
  have hD : D.f' ≫ restrict = 0 :=
    (D.f'_i_assoc cochain).trans (eval_cocycle S g hg)
  let cls : D.K := ⟨z, LinearMap.mem_ker.mpr hz⟩
  let factor := D.descH restrict hD
  have hf : evalCochain S g z = factor (D.π cls) := by
    have hh := congrArg (fun f : D.K ⟶ ModuleCat.of ℤ (ULift.{u} (ZMod 4)) ↦ f cls)
      (D.π_descH restrict hD)
    exact hh.symm
  rw [hf]
  let homologyIso : (IntegralChains S).homology 1 ≅ D.H :=
    (IntegralChains S).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫ D.homologyIso
  let e' := homologyIso.symm.toLinearEquiv.toAddEquiv.trans e
  let f : D.H →+ ZMod 4 :=
    (AddEquiv.ulift : ULift.{u} (ZMod 4) ≃+ ZMod 4).toAddMonoidHom.comp factor.hom.toAddMonoidHom
  exact hom_reduction_zero e' hOdd f (D.π cls)

private noncomputable def baseEdge {M : Type u} [TopologicalSpace M] [PathConnectedSpace M]
    (base : M) (v : (TopCat.toSSet.obj (TopCat.of M)) _⦋0⦌) :
    SSet.Edge (X := TopCat.toSSet.obj (TopCat.of M))
      (TopCat.toSSetObj₀Equiv.symm base) v := by
  let X := TopCat.of M
  let point := (TopCat.toSSetObj₀Equiv (X := X)) v
  have edge := (TopCat.toSSetObjEdgeEquiv (X := X)).symm
    (TopCat.pathEquiv.symm (PathConnectedSpace.somePath base point))
  simpa [point] using edge

end OMA.S_mo_233306

open OMA.S_mo_233306 in
theorem OMA.solution : type_of% @OMA.S_mo_233306.main := by
  intro M _ _ _ _ _ r A _ _ _ hOdd ⟨e⟩ x hx hs
  let S := TopCat.toSSet.obj (TopCat.of M)
  obtain ⟨c, rfl⟩ := (Coboundaries S 0).mkQ_surjective x
  change Submodule.Quotient.mk (squareCocycle S c) = 0 at hs
  rcases (Submodule.Quotient.mk_eq_zero _).mp hs with ⟨b, hb⟩
  let g : S _⦋1⦌ → ZMod 4 := fun t ↦ liftValue (c.val t) (b t)
  have hg (t : S _⦋2⦌) : g (S.δ 0 t) - g (S.δ 1 t) + g (S.δ 2 t) = 0 := by
    have hc := congrFun (LinearMap.mem_ker.mp c.property) t
    have hbt := congrFun hb t
    apply liftTriangle
    · simpa [coboundary, Fin.sum_univ_succ, -ZMod.neg_eq_self_mod_two, sub_eq_add_neg,
        add_assoc] using hc
    · simpa [coboundary, Fin.sum_univ_succ, squareCocycle, squareCochain,
        -ZMod.neg_eq_self_mod_two, sub_eq_add_neg, add_assoc] using hbt
  let base : M := Classical.arbitrary M
  let p (v : S _⦋0⦌) := (baseEdge base v).edge
  have hbdy (v : S _⦋0⦌) :
      (IntegralChains S).d 1 0 (simplexChain S (p v)) =
        simplexChain S v - simplexChain S (TopCat.toSSetObj₀Equiv.symm base) := by
    rw [edge_boundary]
    simp [p, SSet.Edge.src_eq, SSet.Edge.tgt_eq]
  apply hx
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨fun v ↦ c.val (p v), ?_⟩
  funext t
  let z := simplexChain S t - simplexChain S (p (S.δ 0 t)) + simplexChain S (p (S.δ 1 t))
  have hz : (IntegralChains S).d 1 0 z = 0 := by
    dsimp only [z]
    simp only [map_add, map_sub, hbdy, edge_boundary S t]
    abel
  have hzero := vanishes_on_cycles S e hOdd g hg z hz
  dsimp only [z] at hzero
  rw [map_add, map_sub, eval_simplex, eval_simplex, eval_simplex] at hzero
  change modTwo (g t - g (p (S.δ 0 t)) + g (p (S.δ 1 t))) = 0 at hzero
  simp only [map_add, map_sub, g, liftValue_reduces] at hzero
  simp [coboundary, Fin.sum_univ_succ, -ZMod.neg_eq_self_mod_two]
  linear_combination -hzero
