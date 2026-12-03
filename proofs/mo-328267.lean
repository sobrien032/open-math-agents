import OMAStatements.S_mo_328267

open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise Topology
open Filter OMA.S_mo_328267

private noncomputable def detMultilinear (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Coord n) ℂ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := show Continuous (Matrix.det : Coeff n → ℂ) from continuous_id.matrix_det

private theorem hasFDerivAt_det {n : ℕ} (A : Coeff n) :
    HasFDerivAt (Matrix.det : Coeff n → ℂ)
      (((detMultilinear n).linearDeriv A).restrictScalars ℝ) A :=
  ((detMultilinear n).hasFDerivAt A).restrictScalars ℝ

private theorem det_updateRow_trace_term {n : ℕ} (A B : Coeff n) (i : Fin n) :
    (A.updateRow i (B i)).det = (B * A.adjugate) i i := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ i, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.updateRow_self]
  congr 1
  simp only [Matrix.adjugate_apply, Matrix.updateRow_idem]

private theorem jacobi {n : ℕ} {A : Coord n → Coeff n} {x : Coord n}
    (hA : DifferentiableAt ℝ A x) (hu : (A x).det ≠ 0) (v : Coord n) :
    fderiv ℝ (fun y => (A y).det) x v =
      (A x).det * Matrix.trace ((A x)⁻¹ * fderiv ℝ A x v) := by
  have hd := (hasFDerivAt_det (A x)).comp x hA.hasFDerivAt
  rw [show (fun y => (A y).det) = Matrix.det ∘ A from rfl, hd.fderiv]
  let a : Fin n → Coord n := A x
  let b : Fin n → Coord n := fderiv ℝ A x v
  change (detMultilinear n).linearDeriv a b = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  let B := fderiv ℝ A x v
  change (∑ i, ((A x).updateRow i (B i)).det) = _
  simp_rw [det_updateRow_trace_term]
  change Matrix.trace (B * (A x).adjugate) =
    (A x).det * Matrix.trace ((A x)⁻¹ * B)
  rw [Matrix.trace_mul_comm B, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  field_simp

private theorem smooth_partialBar {n : ℕ} {u : Coord n → ℂ} {s : Set (Coord n)}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (i : Fin n) :
    ContDiffOn ℝ ∞ (partialBar u i) s := by
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hu).2
  unfold partialBar
  exact (contDiffOn_const (c := (1 / 2 : ℂ))).smul
    ((hd.clm_apply contDiffOn_const).add
      ((contDiffOn_const (c := Complex.I)).smul (hd.clm_apply contDiffOn_const)))

private theorem smooth_partialZ {n : ℕ} {u : Coord n → ℂ} {s : Set (Coord n)}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (i : Fin n) :
    ContDiffOn ℝ ∞ (partialZ u i) s := by
  have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hu).2
  unfold partialZ
  exact (contDiffOn_const (c := (1 / 2 : ℂ))).smul
    ((hd.clm_apply contDiffOn_const).sub
      ((contDiffOn_const (c := Complex.I)).smul (hd.clm_apply contDiffOn_const)))

private theorem smooth_mixedHessian {n : ℕ} {u : Coord n → ℂ} {s : Set (Coord n)}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) :
    ContDiffOn ℝ ∞ (mixedHessian u) s := by
  change ContDiffOn ℝ ∞ (fun x => fun i j => partialZ (partialBar u j) i x) s
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
    smooth_partialZ hs (smooth_partialBar hs hu j) i

private theorem differentiate_equation {n : ℕ} {G H : Coord n → Coeff n}
    {F : Coord n → ℝ} {x : Coord n} (hg : DifferentiableAt ℝ G x)
    (hh : DifferentiableAt ℝ H x) (hf : DifferentiableAt ℝ F x)
    (hdet : (G x).det ≠ 0)
    (heq : (fun y => (G y + H y).det) =ᶠ[𝓝 x]
      (fun y => (Real.exp (F y) : ℂ) * (G y).det)) (v : Coord n) :
    fderiv ℝ (fun y => (F y : ℂ)) x v =
      Matrix.trace ((G x + H x)⁻¹ * (fderiv ℝ G x v + fderiv ℝ H x v)) -
        Matrix.trace ((G x)⁻¹ * fderiv ℝ G x v) := by
  have hexp : (Real.exp (F x) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_ne_zero (F x))
  have h0 := heq.eq_of_nhds
  have hpdet : (G x + H x).det ≠ 0 := by
    simpa only [h0] using mul_ne_zero hexp hdet
  have hExpDeriv := Complex.ofRealCLM.hasFDerivAt.comp x (hf.hasFDerivAt.exp)
  have hFDeriv := Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have hGDeriv := (hasFDerivAt_det (G x)).comp x hg.hasFDerivAt
  have hProd := hExpDeriv.mul hGDeriv
  have heval : fderiv ℝ (fun y => (Real.exp (F y) : ℂ) * (G y).det) x v =
      ((G x).det) * ((Real.exp (F x) : ℂ) * fderiv ℝ (fun y => (F y : ℂ)) x v) +
        (Real.exp (F x) : ℂ) * fderiv ℝ (fun y => (G y).det) x v := by
    change fderiv ℝ ((Complex.ofRealCLM ∘ (fun y => Real.exp (F y))) * (Matrix.det ∘ G)) x v = _
    rw [hProd.fderiv]
    rw [show (fun y => (F y : ℂ)) = Complex.ofRealCLM ∘ F from rfl, hFDeriv.fderiv]
    rw [show (fun y => (G y).det) = Matrix.det ∘ G from rfl, hGDeriv.fderiv]
    simp [Complex.real_smul, smul_eq_mul, add_comm]
  have hd := calc
    (G x + H x).det *
        Matrix.trace ((G x + H x)⁻¹ * (fderiv ℝ G x v + fderiv ℝ H x v)) =
        fderiv ℝ (fun y => (G y + H y).det) x v := by
          have hsum : DifferentiableAt ℝ (fun y => G y + H y) x := hg.add hh
          have hadd : fderiv ℝ (fun y => G y + H y) x =
              fderiv ℝ G x + fderiv ℝ H x := fderiv_add hg hh
          rw [jacobi hsum hpdet, hadd, add_apply]
    _ = fderiv ℝ (fun y => (Real.exp (F y) : ℂ) * (G y).det) x v := by
          rw [heq.fderiv_eq]
    _ = (G x).det * ((Real.exp (F x) : ℂ) * fderiv ℝ (fun y => (F y : ℂ)) x v) +
        (Real.exp (F x) : ℂ) *
          ((G x).det * Matrix.trace ((G x)⁻¹ * fderiv ℝ G x v)) := by
          rw [heval, jacobi hg hdet]
  rw [h0] at hd
  apply mul_left_cancel₀ (mul_ne_zero hexp hdet)
  linear_combination -hd

private theorem ordinary_eq_covariant {n : ℕ} (G H : Coord n → Coeff n)
    (x : Coord n) (i : Fin n) (hg : IsUnit (G x).det) (hp : IsUnit (G x + H x).det) :
    ordinaryExpression G H i x =
      Matrix.trace ((G x + H x)⁻¹ * covariantBar G H i x) := by
  let B := (G x)⁻¹ * partialBar G i x
  have hGB : G x * B = partialBar G i x := Matrix.mul_nonsing_inv_cancel_left _ _ hg
  have hPB : (G x + H x)⁻¹ * ((G x + H x) * B) = B :=
    Matrix.nonsing_inv_mul_cancel_left _ _ hp
  have hsplit : partialBar G i x + partialBar H i x =
      (partialBar H i x - H x * B) + (G x + H x) * B := by
    rw [Matrix.add_mul, hGB]
    abel
  unfold ordinaryExpression covariantBar
  change Matrix.trace ((G x + H x)⁻¹ * (partialBar G i x + partialBar H i x)) -
    Matrix.trace B = Matrix.trace ((G x + H x)⁻¹ * (partialBar H i x - H x * B))
  rw [hsplit, Matrix.mul_add, Matrix.trace_add, hPB, add_sub_cancel_right]

private theorem combine_coordinate_directions (a b c d e f s w : ℂ) :
    s * ((a + b - c) + w * (d + e - f)) =
      s * (a + w * d) + s * (b + w * e) - s * (c + w * f) := by
  ring

/-- Differentiate the determinant equation and cancel the common connection trace. -/
theorem OMA.solution : type_of% @OMA.S_mo_328267.main := by
  intro n M _ _ _ _ _ _ g φ f hφ hf hMA e x hx i
  let G := g.coeff e
  let H := mixedHessian (fun y => (φ (e.1.symm y) : ℂ))
  let F : Coord n → ℝ := f ∘ e.1.symm
  have hs := e.1.open_target
  have hn := hs.mem_nhds hx
  have hg : DifferentiableAt ℝ G x :=
    ((g.smooth e).differentiableOn (by simp) x hx).differentiableAt hn
  have hφc : ContDiffOn ℝ ∞ (fun y => (φ (e.1.symm y) : ℂ)) e.1.target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hφ e)
  have hh : DifferentiableAt ℝ H x :=
    ((smooth_mixedHessian hs hφc).differentiableOn (by simp) x hx).differentiableAt hn
  have hf' : DifferentiableAt ℝ F x :=
    ((hf e).differentiableOn (by simp) x hx).differentiableAt hn
  have hdet : (G x).det ≠ 0 := ne_of_gt (g.posDef e x hx).det_pos
  have hdet' : (G x + H x).det ≠ 0 := by
    rw [hMA e x hx]
    exact mul_ne_zero (by exact_mod_cast Real.exp_ne_zero (F x)) hdet
  have heq : (fun y => (G y + H y).det) =ᶠ[𝓝 x]
      (fun y => (Real.exp (F y) : ℂ) * (G y).det) :=
    Filter.mem_of_superset hn fun y hy => hMA e y hy
  have hOrd : partialBar (fun y => (F y : ℂ)) i x = ordinaryExpression G H i x := by
    unfold ordinaryExpression partialBar
    rw [differentiate_equation hg hh hf' hdet heq (coordVector i),
      differentiate_equation hg hh hf' hdet heq (Complex.I • coordVector i)]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    exact combine_coordinate_directions _ _ _ _ _ _ _ _
  have hCov := ordinary_eq_covariant G H x i hdet.isUnit hdet'.isUnit
  exact ⟨hOrd.trans hCov, hCov⟩

