import OMAStatements.S_mo_203799

open scoped TensorProduct

/-- An affine domain over an algebraically closed field has a point avoiding any
given nonzero element. -/
private theorem exists_point_avoiding
    {k B : Type*} [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] {b : B} (hb : b ≠ 0) :
    ∃ f : B →ₐ[k] k, f b ≠ 0 := by
  let := IsLocalization.Away.isDomain (S := Localization.Away b) hb
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := Localization.Away b)
  let := Ideal.Quotient.field m
  let : Module.Finite k (Localization.Away b ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing k _
  let e : k ≃ₐ[k] (Localization.Away b ⧸ m) :=
    AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let f : B →ₐ[k] k :=
    e.symm.toAlgHom.comp ((Ideal.Quotient.mkₐ k m).comp
      (IsScalarTower.toAlgHom k B (Localization.Away b)))
  refine ⟨f, ?_⟩
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b
  exact (hunit.map (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m))).ne_zero

/-- A single specialization on the right factor can keep both tensors nonzero. -/
private theorem exists_tensor_point_avoiding
    {k K B : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    {x y : K ⊗[k] B} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f : K ⊗[k] B →ₐ[K] K, f x ≠ 0 ∧ f y ≠ 0 := by
  classical
  let basis := Module.Basis.ofVectorSpace k K
  let coeff := TensorProduct.equivFinsuppOfBasisLeft (N := B) basis
  have coord_ne_zero (z : K ⊗[k] B) (hz : z ≠ 0) : ∃ i, coeff z i ≠ 0 := by
    by_contra! h
    exact hz (coeff.injective (by ext i; simpa using h i))
  obtain ⟨i, hi⟩ := coord_ne_zero x hx
  obtain ⟨j, hj⟩ := coord_ne_zero y hy
  obtain ⟨φ, hφ⟩ := exists_point_avoiding (k := k) (mul_ne_zero hi hj)
  let f := AlgHom.liftEquiv k K B K ((Algebra.ofId k K).comp φ)
  have eval_coord (z : K ⊗[k] B) (l : Module.Basis.ofVectorSpaceIndex k K) :
      basis.repr (f z) l = φ (coeff z l) := by
    induction z with
    | zero => simp
    | tmul a b =>
      have htmul : f (a ⊗ₜ[k] b) = φ b • a := by
        simp [f, Algebra.smul_def, mul_comm]
      rw [htmul, map_smul, Finsupp.smul_apply]
      change φ b • basis.repr a l =
        φ (TensorProduct.equivFinsuppOfBasisLeft basis (a ⊗ₜ[k] b) l)
      simp only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        Algebra.smul_def, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, mul_comm]
    | add z w hz hw => simp [hz, hw, Finsupp.add_apply]
  rw [map_mul] at hφ
  refine ⟨f, ?_, ?_⟩
  · intro hz
    have hz' := eval_coord x i
    rw [hz, map_zero, Finsupp.zero_apply] at hz'
    exact hφ (by rw [← hz', zero_mul])
  · intro hz
    have hz' := eval_coord y j
    rw [hz, map_zero, Finsupp.zero_apply] at hz'
    exact hφ (by rw [← hz', mul_zero])

private theorem tensor_isDomain
    (k K B : Type*) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] :
    IsDomain (K ⊗[k] B) := by
  have : NoZeroDivisors (K ⊗[k] B) := by
    constructor
    intro x y hxy
    by_contra! h
    obtain ⟨f, hx, hy⟩ := exists_tensor_point_avoiding h.1 h.2
    exact mul_ne_zero hx hy (by rw [← map_mul, hxy, map_zero])
  exact NoZeroDivisors.to_isDomain _

private theorem tensor_fraction_mem_range
    {k K B F : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [IsDomain (K ⊗[k] B)]
    [Field F] [Algebra (K ⊗[k] B) F] [IsFractionRing (K ⊗[k] B) F]
    [Algebra K F] [IsScalarTower K (K ⊗[k] B) F]
    (z : F) (hz : IsAlgebraic K z) : z ∈ Set.range (algebraMap K F) := by
  let C := K ⊗[k] B
  have hzInt : IsIntegral K z := hz.isIntegral
  obtain ⟨n, d, hd, hfrac⟩ := IsFractionRing.div_surjective C z
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  obtain ⟨f, hf, _⟩ := exists_tensor_point_avoiding (k := k) hd0 hd0
  -- The denominator is invertible both in the fraction field and at this specialization.
  let L := Localization.Away d
  let specialize : L →ₐ[K] K := IsLocalization.Away.liftAlgHom d (IsUnit.mk0 _ hf)
  let incl : C →ₐ[K] F := IsScalarTower.toAlgHom K C F
  have hdenom : algebraMap C F d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have hunit : IsUnit (incl d) := IsUnit.mk0 _ hdenom
  let g : L →ₐ[K] F := IsLocalization.Away.liftAlgHom d hunit
  have g_on (v : C) : g (algebraMap C L v) = algebraMap C F v :=
    IsLocalization.Away.lift_eq d (g := incl.toRingHom) hunit v
  have hg : Function.Injective g := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d)
      g.toRingHom).mpr
    intro x y
    change algebraMap C L x = algebraMap C L y ↔
      g (algebraMap C L x) = g (algebraMap C L y)
    rw [g_on, g_on]
    exact ⟨fun h => congrArg (algebraMap C F) ((IsLocalization.injective L
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd0)) h),
      fun h => congrArg (algebraMap C L) (IsFractionRing.injective C F h)⟩
  let denominator : Submonoid.powers d := ⟨d, Submonoid.mem_powers d⟩
  let q : L := IsLocalization.mk' L n denominator
  have hq : g q = z := by
    have h := congrArg g (IsLocalization.mk'_spec L n denominator)
    change g (q * algebraMap C L d) = g (algebraMap C L n) at h
    rw [map_mul, g_on, g_on] at h
    rw [← hfrac]
    exact (eq_div_iff hdenom).mpr h
  -- The minimal polynomial vanishes before and after specialization.
  have hvanish : Polynomial.aeval q (minpoly K z) = 0 := by
    apply hg
    rw [← Polynomial.aeval_algHom_apply g, hq, minpoly.aeval, map_zero]
  have hroot : Polynomial.aeval (specialize q) (minpoly K z) = 0 := by
    rw [Polynomial.aeval_algHom_apply, hvanish, map_zero]
  have hlinear : minpoly K z = Polynomial.X - Polynomial.C (specialize q) := by
    rw [minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hzInt) hroot
      (minpoly.monic hzInt), minpoly.eq_X_sub_C']
  refine ⟨specialize q, ?_⟩
  have heval := minpoly.aeval K z
  rw [hlinear, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at heval
  exact heval.symm

theorem OMA.solution : type_of% @OMA.S_mo_203799.main := by
  intro k _ _ _ B _ _ _ _ A _ K
  intros
  let := tensor_isDomain k K B
  refine ⟨inferInstance, ?_⟩
  intro M _ _ _ _ _ z hz
  exact tensor_fraction_mem_range (k := k) (B := B) z hz
