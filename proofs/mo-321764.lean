import OMAStatements.S_mo_321764

/-! Proof of mo-321764: a k-algebra smooth at its generic point is smooth on a basic open. -/

open Algebra

theorem OMA.solution : type_of% @OMA.S_mo_321764.main := by
  intro k K _ _ _ _ _ E
  have : PerfectField k := IsAlgClosed.perfectField k
  -- A₀ = k[E] ⊆ K, a finitely presented domain
  set A₀ : Subalgebra k K := Algebra.adjoin k (E : Set K) with hA₀
  have hFT : Algebra.FiniteType k A₀ := (Subalgebra.fg_iff_finiteType A₀).mp (Subalgebra.fg_adjoin_finset E)
  have : Algebra.FinitePresentation k A₀ := Algebra.FinitePresentation.of_finiteType.mp hFT
  have : (⊥ : Ideal A₀).IsPrime := Ideal.isPrime_bot
  -- the generic point is formally smooth (perfect base field)
  have hM : (⊥ : Ideal A₀).primeCompl = nonZeroDivisors A₀ := by
    ext x; simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
  have : IsLocalization (nonZeroDivisors A₀) (Localization.AtPrime (⊥ : Ideal A₀)) := by
    rw [← hM]; infer_instance
  let e : FractionRing A₀ ≃ₐ[A₀] Localization.AtPrime (⊥ : Ideal A₀) :=
    IsLocalization.algEquiv (nonZeroDivisors A₀) _ _
  have : Algebra.EssFiniteType A₀ (FractionRing A₀) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A₀)
  have : Algebra.EssFiniteType k A₀ := inferInstance
  have : Algebra.EssFiniteType k (FractionRing A₀) :=
    Algebra.EssFiniteType.comp k A₀ (FractionRing A₀)
  have : Algebra.FormallySmooth k (FractionRing A₀) := Algebra.FormallySmooth.of_perfectField
  have : Algebra.IsSmoothAt k (⊥ : Ideal A₀) :=
    Algebra.FormallySmooth.of_equiv (e.restrictScalars k)
  -- spread out: some A₀[1/f], f ≠ 0, is smooth
  obtain ⟨f, hf, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal A₀)
  have hf0 : f ≠ 0 := by simpa using hf
  have hunit : ∀ y : Submonoid.powers f, IsUnit (A₀.val (y : A₀)) := by
    rintro ⟨y, n, rfl⟩
    have : (f : K) ≠ 0 := by simpa using hf0
    simpa using (IsUnit.mk0 _ this).pow n
  let φ : Localization.Away f →ₐ[k] K := IsLocalization.liftAlgHom (M := Submonoid.powers f) hunit
  have hφ : Function.Injective φ := by
    have h1 : Function.Injective (algebraMap A₀ (Localization.Away f)) :=
      IsLocalization.injective (Localization.Away f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
    have h2 : Function.Injective (A₀.val : A₀ → K) := Subtype.val_injective
    change Function.Injective (IsLocalization.lift (M := Submonoid.powers f) (g := A₀.val.toRingHom) hunit)
    rw [IsLocalization.lift_injective_iff]
    intro x y
    exact ⟨fun h => congrArg _ (h1 h), fun h => congrArg _ (h2 h)⟩
  refine ⟨φ.range, ?_, ?_⟩
  · intro x hx
    have hxA : x ∈ A₀ := Algebra.subset_adjoin hx
    refine ⟨algebraMap A₀ (Localization.Away f) ⟨x, hxA⟩, ?_⟩
    simp [φ, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  · let ψ : Localization.Away f ≃ₐ[k] φ.range := AlgEquiv.ofInjective φ hφ
    exact Algebra.Smooth.of_equiv ψ
