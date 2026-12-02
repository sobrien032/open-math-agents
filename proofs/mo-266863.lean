import OMAStatements.S_mo_266863

open scoped BigOperators
open OMA.S_mo_266863

section
variable {F L : Type*} [Field F] [Field L] [Algebra ℂ F] [Algebra ℂ L]
  [Algebra F L] [IsScalarTower ℂ F L] [FiniteDimensional F L]

-- Extend as an integer-linear derivation, then use its vanishing on the complex scalars.
private noncomputable def extendDerivation (D : Derivation ℂ F F) : Derivation ℂ L L := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  letI : Differential F := ⟨D.restrictScalars ℤ⟩
  letI : Differential L := Differential.differentialFiniteDimensional F L
  letI : DifferentialAlgebra F L := Differential.differentialAlgebraFiniteDimensional
  refine
    { toFun := (Differential.deriv : Derivation ℤ L L)
      map_add' := (Differential.deriv : Derivation ℤ L L).map_add
      map_smul' := ?_
      map_one_eq_zero' := (Differential.deriv : Derivation ℤ L L).map_one_eq_zero
      leibniz' := (Differential.deriv : Derivation ℤ L L).leibniz }
  intro c x
  change Differential.deriv (c • x) = c • Differential.deriv x
  rw [Algebra.smul_def, Derivation.leibniz, IsScalarTower.algebraMap_apply ℂ F L,
    deriv_algebraMap]
  change _ + x • algebraMap F L ((D.restrictScalars ℤ) (algebraMap ℂ F c)) = _
  simp [Algebra.smul_def, D.map_algebraMap, IsScalarTower.algebraMap_apply ℂ F L]

private lemma extendDerivation_apply (D : Derivation ℂ F F) (a : F) :
    extendDerivation (L := L) D (algebraMap F L a) = algebraMap F L (D a) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  let : Differential F := ⟨D.restrictScalars ℤ⟩
  let : Differential L := Differential.differentialFiniteDimensional F L
  let : DifferentialAlgebra F L := Differential.differentialAlgebraFiniteDimensional
  exact deriv_algebraMap a

open Classical in
private lemma isRegular_map {d m : ℕ} (D : Fin d → Derivation ℂ F F) (a : F)
    (ha : IsRegular D m a) :
    IsRegular (fun i => extendDerivation (L := L) (D i)) m (algebraMap F L a) := by
  intro V hV
  let f := algebraMap F L
  let W := V.comap f
  have hW (c : ℂ) : algebraMap ℂ F c ∈ W := by
    change f (algebraMap ℂ F c) ∈ V
    rw [← IsScalarTower.algebraMap_apply ℂ F L]
    exact hV c
  have haW := ha W hW
  let P := regularCoefficients (fun i => extendDerivation (L := L) (D i)) m V
  change f a ∈ P
  unfold regularCoefficients at haW
  refine Submodule.span_induction (p := fun x _ => f x ∈ P) ?_ ?_ ?_ ?_ haW
  · rintro _ ⟨x, rfl⟩
    apply Submodule.subset_span
    refine ⟨fun k j => ⟨f (x k j : F), (x k j).2⟩, ?_⟩
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro k _
    change Matrix.det (fun i j => extendDerivation (L := L) (D i) (f (x k j : F)) :
        Matrix (Fin d) (Fin d) L) =
      f (Matrix.det (fun i j => D i (x k j : F) : Matrix (Fin d) (Fin d) F))
    let M : Matrix (Fin d) (Fin d) F := Matrix.of fun i j => D i (x k j : F)
    apply Eq.trans _ (f.map_det M).symm
    apply congrArg Matrix.det
    exact Matrix.ext fun i j => extendDerivation_apply (D i) (x k j)
  · simpa only [map_zero] using P.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact P.add_mem hx hy
  · intro w x _ hx
    change f ((w : F) * x) ∈ P
    rw [map_mul]
    exact P.smul_mem (⟨f (w : F), w.2⟩ : V) hx

open Classical in
private lemma generalType_of_finiteExtension (h : IsOfGeneralType F) : IsOfGeneralType L := by
  obtain ⟨d, t, D, ht, hD, m, hm, a, b, ha, hr, hb, hind⟩ := h
  let f := algebraMap F L
  refine ⟨d, f ∘ t, fun i => extendDerivation (L := L) (D i), ht.algebraMap_comp,
    ?_, m, hm, f a, f ∘ b, (map_ne_zero f).mpr ha, isRegular_map D a hr,
    fun i => isRegular_map D (b i) (hb i), ?_⟩
  · intro i j
    change extendDerivation (L := L) (D i) (f (t j)) = _
    rw [extendDerivation_apply, hD]
    split_ifs <;> simp
  · have H := hind.map (f := IsScalarTower.toAlgHom ℂ F L) f.injective.injOn
    convert H using 1
    ext i
    exact (map_div₀ f (b i) a).symm

end

theorem OMA.solution : type_of% @OMA.S_mo_266863.main := by
  intro X Y _ _ sX sY φ _ _ _ _ hφ
  dsimp only [IsDominantGenericallyFinite] at hφ
  obtain ⟨f, _, hf⟩ := hφ
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra sY
  let := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  let : FiniteDimensional Y.functionField X.functionField := hf
  exact generalType_of_finiteExtension
