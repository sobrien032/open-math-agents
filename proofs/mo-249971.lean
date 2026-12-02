import OMAStatements.S_mo_249971

open scoped ContDiff

namespace OMA.S_mo_249971

private abbrev Space := Fin 3 → ℝ

private def dx : Space →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0

private def dy : Space →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1

private noncomputable def exampleForm (x : Space) : Space →L[ℝ] ℝ :=
  dx + dx x • dy

private lemma example_smooth : ContDiff ℝ ∞ exampleForm :=
  contDiff_const.add (dx.contDiff.smul_const dy)

private lemma wedgeOne_apply (a b : Space →L[ℝ] ℝ) (w : Fin 2 → Space) :
    wedgeOne a b w = a (w 0) * b (w 1) - a (w 1) * b (w 0) := by
  have oneForm_apply (c : Space →L[ℝ] ℝ) (u : Fin 1 → Space) :
      asOneForm c u = c (u 0) := rfl
  rw [wedgeOne, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp [ContinuousLinearMap.smulRight_apply, oneForm_apply, Fin.removeNth, Fin.tail,
    sub_eq_add_neg]

private lemma example_derivative (x : Space) :
    extDeriv (fun z ↦ asOneForm (exampleForm z)) x = wedgeOne dx dy := by
  have h :
      HasFDerivAt (fun z : Space ↦ asOneForm dx + dx z • asOneForm dy)
        (dx.smulRight (asOneForm dy)) x :=
    (dx.hasFDerivAt.smul_const (asOneForm dy)).const_add (asOneForm dx)
  have hform :
      (fun z ↦ asOneForm (exampleForm z)) = fun z : Space ↦ asOneForm dx + dx z • asOneForm dy := by
    funext z
    simp only [exampleForm, asOneForm, map_add, map_smul]
  simp only [extDeriv, hform, h.fderiv, wedgeOne]

private lemma example_factor (x : Space) :
    wedgeOne dx dy = wedgeOne (exampleForm x) dy := by
  ext w
  simp only [wedgeOne_apply, exampleForm, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma example_coeff (x : Space) : firstCoeff (exampleForm x) = 1 := by
  simp [firstCoeff, exampleForm, dx, dy, firstVector]

private lemma example_not_closed :
    extDeriv (fun z ↦ asOneForm (exampleForm z)) 0 ≠ 0 := by
  rw [example_derivative]
  intro h
  let w : Fin 2 → Space := ![firstVector 2, Pi.single (1 : Fin 3) 1]
  have hw := congrArg (fun a : Space [⋀^Fin 2]→L[ℝ] ℝ ↦ a w) h
  norm_num [wedgeOne_apply, w, dx, dy, firstVector, Pi.single_apply] at hw

end OMA.S_mo_249971

open OMA.S_mo_249971 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249971.main) := by
  intro claim
  have factor :
      ∀ x ∈ (Set.univ : Set Space), ∃ (V : Set Space) (σ : Space → Space →L[ℝ] ℝ),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Set.univ ∧ ContDiffOn ℝ ∞ σ V ∧
          ∀ y ∈ V, extDerivWithin (fun z ↦ asOneForm (exampleForm z)) Set.univ y =
            wedgeOne (exampleForm y) (σ y) := by
    intro x hx
    refine ⟨Set.univ, fun _ ↦ dy, isOpen_univ, hx, subset_rfl, contDiffOn_const, ?_⟩
    intro y _
    rw [extDerivWithin_univ, example_derivative, example_factor]
  have nonzero : ∀ x ∈ (Set.univ : Set Space), firstCoeff (exampleForm x) ≠ 0 := by
    intro x _
    rw [example_coeff]
    exact one_ne_zero
  have closed := (claim 2 Set.univ exampleForm isOpen_univ
    example_smooth.contDiffOn nonzero factor).1 0 (Set.mem_univ 0)
  have hnorm (x : Space) : OMA.S_mo_249971.normalize (exampleForm x) = exampleForm x := by
    unfold OMA.S_mo_249971.normalize
    rw [example_coeff, inv_one, one_smul]
  exact example_not_closed (by simpa only [extDerivWithin_univ, hnorm] using closed)
