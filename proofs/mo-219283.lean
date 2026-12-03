import OMAStatements.S_mo_219283

open scoped BigOperators
open OMA.S_mo_219283

namespace Mo219283Proof

private abbrev P := Equiv.Perm (Fin 7)

private def t : P where
  toFun x := x + 1
  invFun x := x - 1
  left_inv := by decide
  right_inv := by decide

private def s : P where
  toFun x := 2 * x
  invFun x := 4 * x
  left_inv := by decide
  right_inv := by decide

private theorem perm_eq_iff (u v : P) : u = v ↔ ∀ x, u x = v x :=
  ⟨fun h x => congrArg (fun w : P => w x) h, Equiv.ext⟩

private def images : Bool → P
  | false => s
  | true => t

private def representation : G₀ 3 2 →* P := by
  refine PresentedGroup.toGroup (f := images) ?_
  intro r hr
  simp only [relations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  all_goals simp only [map_pow, map_mul, map_inv, FreeGroup.lift_apply_of, images, perm_eq_iff]
  all_goals decide

private theorem repr_sigma : representation (σ 3 2) = s :=
  PresentedGroup.toGroup.of _

private theorem repr_tau : representation (τ 3 2) = t :=
  PresentedGroup.toGroup.of _

private theorem directSupport : ∀ (j : Fin 3) (i : Fin 7),
    t ^ (i : ℕ) * s ^ (j : ℕ) = s ↔ i = 0 ∧ j = 1 := by
  simp only [perm_eq_iff]
  decide

private theorem inverseSupport : ∀ (j : Fin 3) (i : Fin 7),
    (t ^ (i : ℕ) * s ^ (j : ℕ))⁻¹ = s ↔ i = 0 ∧ j = 2 := by
  simp only [perm_eq_iff]
  decide

private noncomputable def inversion : R 3 2 →ₗ[F] R 3 2 :=
  MonoidAlgebra.mapDomainLinearMap F F (fun g => g⁻¹)

private theorem inversion_single (g : G 3 2) (b : F) :
    inversion (MonoidAlgebra.single g b) = MonoidAlgebra.single g⁻¹ b :=
  MonoidAlgebra.mapDomainLinearMap_single _ _ _

private theorem inversion_involutive : Function.Involutive inversion := by
  intro x
  refine MonoidAlgebra.induction_on (motive := fun z => inversion (inversion z) = z) x ?_ ?_ ?_
  · intro g
    change inversion (inversion (MonoidAlgebra.single g 1)) = _
    rw [inversion_single, inversion_single, inv_inv]
    rfl
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro r x hx
    simp only [map_smul, hx]

private theorem inversion_mul (x y : R 3 2) : inversion (x * y) = inversion y * inversion x := by
  refine MonoidAlgebra.induction_on (motive := fun z => inversion (z * y) = inversion y * inversion z) x ?_ ?_ ?_
  · intro g
    refine MonoidAlgebra.induction_on
      (motive := fun z => inversion (MonoidAlgebra.of F (G 3 2) g * z) =
        inversion z * inversion (MonoidAlgebra.of F (G 3 2) g)) y ?_ ?_ ?_
    · intro h
      change inversion (MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1) =
        inversion (MonoidAlgebra.single h 1) * inversion (MonoidAlgebra.single g 1)
      simp only [MonoidAlgebra.single_mul_single, inversion_single, one_mul, mul_inv_rev]
    · intro u v hu hv
      rw [mul_add, map_add, hu, hv, map_add, add_mul]
    · intro r u hu
      rw [mul_smul_comm, map_smul, hu, map_smul, smul_mul_assoc]
  · intro u v hu hv
    rw [add_mul, map_add, hu, hv, map_add, mul_add]
  · intro r u hu
    rw [smul_mul_assoc, map_smul, hu, map_smul, mul_smul_comm]

private theorem inversion_generator (r : ZMod 2) (g : G₀ 3 2) :
    inversion (MonoidAlgebra.single (Multiplicative.ofAdd r, g) 1) =
      (1 : R 3 2) ^ r.val * MonoidAlgebra.single (Multiplicative.ofAdd r, g⁻¹) 1 := by
  have hr : -r = r := CharTwo.neg_eq r
  simp only [inversion_single, one_pow, one_mul, Prod.inv_mk, ← ofAdd_neg, hr]

private noncomputable def cubic : Polynomial (ZMod 2) :=
  Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1

private theorem cubic_degree : cubic.natDegree = 3 := by
  unfold cubic
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp)]
    simp

private theorem cubic_ne_zero : cubic ≠ 0 := by
  intro h
  have hd := cubic_degree
  simp [h] at hd

private theorem binary (r : ZMod 2) : r = 0 ∨ r = 1 :=
  by revert r; decide

private theorem exists_normal : ∃ x : F, IsPrimitiveRoot x 7 ∧ normalRoot 3 x := by
  have hdeg : cubic.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree cubic_ne_zero, cubic_degree]
    decide
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero F cubic hdeg
  have hx' : x ^ 3 + x ^ 2 + 1 = 0 := by simpa [cubic] using hx
  have twozero : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hne : x ≠ 1 := by
    intro h
    rw [h, one_pow, one_pow] at hx'
    exact one_ne_zero (by linear_combination hx' - twozero)
  have hpow : x ^ 7 = 1 := by
    linear_combination (x ^ 4 + x ^ 3 + x ^ 2 + 1) * hx' -
      (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + 1) * twozero
  have hp : IsPrimitiveRoot x 7 := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide) _ hne
    exact (Polynomial.mem_nthRootsFinset (by decide) 1).2 hpow
  refine ⟨x, hp, ?_⟩
  let v := fun j : Fin 3 => x ^ (2 ^ (j : ℕ) : ℕ)
  change LinearIndependent (ZMod 2) v ∧
    Submodule.span (ZMod 2) (Set.range v) =
      (IntermediateField.adjoin (ZMod 2) ({x} : Set F)).toSubalgebra.toSubmodule
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hpow
  have distinct {i j : ℕ} (hi : i < 7) (hj : j < 7) (hne : i ≠ j) :
      x ^ i + x ^ j ≠ 0 := by
    intro h
    exact hne (hp.pow_inj hi hj (CharTwo.add_eq_zero.mp h))
  have h12 : x + x ^ 2 ≠ 0 := by simpa using distinct (i := 1) (j := 2) (by decide) (by decide) (by decide)
  have h14 : x + x ^ 4 ≠ 0 := by simpa using distinct (i := 1) (j := 4) (by decide) (by decide) (by decide)
  have h24 : x ^ 2 + x ^ 4 ≠ 0 := distinct (by decide) (by decide) (by decide)
  have h124 : x + x ^ 2 + x ^ 4 = 1 := by
    linear_combination (x - 1) * hx' + x ^ 2 * twozero
  have hv : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • x + g 1 • x ^ 2 + g 2 • x ^ 4 = 0 := by
      simpa [Fin.sum_univ_three, v, pow_one] using hg
    rcases binary (g 0) with h0 | h0 <;>
      rcases binary (g 1) with h1 | h1 <;>
      rcases binary (g 2) with h2 | h2
    · intro j
      fin_cases j <;> assumption
    all_goals simp_all
  refine ⟨hv, ?_⟩
  let L := IntermediateField.adjoin (ZMod 2) ({x} : Set F)
  have hxL : x ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton x)
  have hle : Submodule.span (ZMod 2) (Set.range v) ≤ L.toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change x ^ (2 ^ (j : ℕ) : ℕ) ∈ L
    exact pow_mem hxL (2 ^ (j : ℕ))
  have hInt : IsIntegral (ZMod 2) x := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x)
  let : FiniteDimensional (ZMod 2) L := (IntermediateField.adjoin.powerBasis hInt).finite
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hupper : Module.finrank (ZMod 2) L ≤ 3 := by
    rw [IntermediateField.adjoin.finrank hInt, ← cubic_degree]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd (ZMod 2) x hx) cubic_ne_zero
  have hlower := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hv, Fintype.card_fin] at hlower ⊢
  change 3 = Module.finrank (ZMod 2) L
  exact Nat.le_antisymm hlower hupper

private noncomputable def project : R 3 2 →ₗ[F] MonoidAlgebra F P :=
  MonoidAlgebra.mapDomainLinearMap F F (fun g => representation g.2)

private theorem project_single (r : Multiplicative (ZMod 2)) (g : G₀ 3 2) (b : F) :
    project (MonoidAlgebra.single (r, g) b) = MonoidAlgebra.single (representation g) b :=
  MonoidAlgebra.mapDomainLinearMap_single _ _ _

open Classical in
private theorem coeff_at_sigma (g : P) (b : F) :
    (MonoidAlgebra.single g b).coeff s = if g = s then b else 0 :=
  Finsupp.single_apply

private theorem isolate (j₀ : Fin 3) (b : Fin 3 → Fin 7 → F) :
    (∑ j : Fin 3, ∑ i : Fin 7, if i = 0 ∧ j = j₀ then b j i else 0) = b j₀ 0 := by
  rw [Finset.sum_eq_single j₀]
  · simp [Finset.sum_ite_eq']
  · intro j _ hj
    simp [hj]
  · simp

private theorem witness_coefficients (x : F)
    (h : inversion (aMixed (f₀ := 2) x 1 (1 : Fin 3)) =
      aMixed (f₀ := 2) x 6 (1 : Fin 3)) : x ^ (8 : ℕ) = x ^ (4 : ℕ) := by
  classical
  have he := congrArg (fun a : R 3 2 => (project a).coeff s) h
  simp only [aMixed, map_sum, inversion_single, Prod.inv_mk, project_single,
    map_mul, map_pow, map_inv, repr_tau, repr_sigma, MonoidAlgebra.coeff_sum] at he
  let b (κ : ℤ) (j : Fin 3) (i : Fin 7) :=
    x ^ ((2 : ℤ) ^ (j : ℕ) * ((2 : ℤ) ^ ((1 : Fin 3) : ℕ) - κ * (i : ℤ)))
  change
    (∑ j : Fin 3, ∑ i : Fin 7,
      (MonoidAlgebra.single (t ^ (i : ℕ) * s ^ (j : ℕ))⁻¹ (b 1 j i)).coeff s) =
    (∑ j : Fin 3, ∑ i : Fin 7,
      (MonoidAlgebra.single (t ^ (i : ℕ) * s ^ (j : ℕ)) (b 6 j i)).coeff s) at he
  simp_rw [coeff_at_sigma, inverseSupport, directSupport] at he
  rw [isolate (2 : Fin 3), isolate (1 : Fin 3)] at he
  dsimp only [b] at he
  have hl : ((2 : ℤ) ^ ((2 : Fin 3) : ℕ) *
      ((2 : ℤ) ^ ((1 : Fin 3) : ℕ) - 1 * ((0 : Fin 7) : ℤ))) = 8 := by decide
  have hr : ((2 : ℤ) ^ ((1 : Fin 3) : ℕ) *
      ((2 : ℤ) ^ ((1 : Fin 3) : ℕ) - 6 * ((0 : Fin 7) : ℤ))) = 4 := by decide
  rw [hl, hr] at he
  change x ^ ((8 : ℕ) : ℤ) = x ^ ((4 : ℕ) : ℤ) at he
  simpa only [zpow_natCast] using he

end Mo219283Proof

open Mo219283Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219283.main) := by
  intro h
  obtain ⟨x, hp, hn⟩ := exists_normal
  have hstar := (h 3 2 (by decide) (by decide) (by decide) x hp hn 1 inversion
    (by simp) inversion_involutive inversion_mul inversion_generator
    (1 : Fin 7) (1 : Fin 7) (1 : Fin 3)).1
  have h' := witness_coefficients x hstar
  have hseven := hp.pow_eq_one
  have hx8 : x ^ (8 : ℕ) = x := by rw [show (8 : ℕ) = 7 + 1 by decide, pow_add, hseven, one_mul, pow_one]
  rw [hx8] at h'
  have heq : x ^ (1 : ℕ) = x ^ (4 : ℕ) := by simpa only [pow_one] using h'
  exact (by decide : (1 : ℕ) ≠ 4) (hp.pow_inj (by decide) (by decide) heq)
