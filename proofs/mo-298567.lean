import OMAStatements.S_mo_298567

namespace OMA.S_mo_298567

open scoped Quaternion

private def axis (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

private noncomputable def quarterRadius : ℝ := Real.sqrt (1 / 2)

private theorem quarterRadius_sq : quarterRadius ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

private noncomputable def turn1 : SU2 :=
  ⟨QuaternionAlgebra.mk quarterRadius quarterRadius 0 0, by
    refine (Quaternion.normSq_def' (_ : ℍ[ℝ])).trans ?_
    change quarterRadius ^ 2 + quarterRadius ^ 2 + (0 : ℝ) ^ 2 + 0 ^ 2 = 1
    norm_num [quarterRadius_sq]⟩

private noncomputable def turn2 : SU2 :=
  ⟨QuaternionAlgebra.mk quarterRadius 0 quarterRadius 0, by
    refine (Quaternion.normSq_def' (_ : ℍ[ℝ])).trans ?_
    change quarterRadius ^ 2 + (0 : ℝ) ^ 2 + quarterRadius ^ 2 + 0 ^ 2 = 1
    norm_num [quarterRadius_sq]⟩

private theorem turn1_in_circle : FirstCircle turn1 := ⟨rfl, rfl⟩

private theorem adjoint_zero (q : SU2) : adjointCoordinates q 0 = 0 := by
  have h : imaginaryQuaternion 0 = 0 := rfl
  rw [adjointCoordinates, h, mul_zero, zero_mul]
  funext i
  fin_cases i <;> rfl

private theorem turn1_axis : adjointCoordinates turn1 (axis 1) = axis 2 := by
  let q : ℍ[ℝ,-1,0,-1] := ⟨quarterRadius, quarterRadius, 0, 0⟩
  have h : q * ⟨0, 0, 1, 0⟩ * star q = ⟨0, 0, 0, 1⟩ := by
    apply QuaternionAlgebra.ext <;> simp [q]
    all_goals nlinarith only [quarterRadius_sq]
  calc
    adjointCoordinates turn1 (axis 1) =
        imaginaryCoordinates ((q * ⟨0, 0, 1, 0⟩ * star q) : ℍ[ℝ,-1,0,-1]) := rfl
    _ = imaginaryCoordinates ⟨0, 0, 0, 1⟩ := congrArg imaginaryCoordinates h
    _ = axis 2 := by
      funext i
      fin_cases i <;> rfl

private theorem turn2_axis : adjointCoordinates turn2 (axis 2) = axis 0 := by
  let q : ℍ[ℝ,-1,0,-1] := ⟨quarterRadius, 0, quarterRadius, 0⟩
  have h : q * ⟨0, 0, 0, 1⟩ * star q = ⟨0, 1, 0, 0⟩ := by
    apply QuaternionAlgebra.ext <;> simp [q]
    all_goals nlinarith only [quarterRadius_sq]
  calc
    adjointCoordinates turn2 (axis 2) =
        imaginaryCoordinates ((q * ⟨0, 0, 0, 1⟩ * star q) : ℍ[ℝ,-1,0,-1]) := rfl
    _ = imaginaryCoordinates ⟨0, 1, 0, 0⟩ := congrArg imaginaryCoordinates h
    _ = axis 0 := by
      funext i
      fin_cases i <;> rfl

private theorem metric_plus_axis (A B : Fin 3 → ℝ) (p : Slice) (i : Fin 3) :
    metric A B p (axis i, 0) (axis i, 0) = (2 * A i)^2 := by
  fin_cases i <;> simp [metric, axis, Pi.single_apply]

private theorem metric_minus_axis (A B : Fin 3 → ℝ) (p : Slice) (i : Fin 3) :
    metric A B p (0, axis i) (0, axis i) = (2 * B i)^2 := by
  fin_cases i <;> simp [metric, axis, Pi.single_apply]

private theorem lengths_equal {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (2 * a)^2 = (2 * b)^2) : a = b := by
  have hfactor : (a - b) * (a + b) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hfactor with hdifference | hsum <;> linarith

private theorem lengths_of_turn (A B : Fin 3 → ℝ) (hA : ∀ i, 0 < A i)
    (hB : ∀ i, 0 < B i) (q : SU2) (i j : Fin 3)
    (hturn : adjointCoordinates q (axis i) = axis j)
    (hpres : Preserves A B (rightAction q)) : A i = A j ∧ B i = B j := by
  let p : Slice := (q, q)
  have hplus := hpres.1 p (axis i, 0) (axis i, 0)
  have hminus := hpres.1 p (0, axis i) (0, axis i)
  change metric A B ((rightAction q).point p)
      (adjointCoordinates q (axis i), adjointCoordinates q 0)
      (adjointCoordinates q (axis i), adjointCoordinates q 0) = _ at hplus
  change metric A B ((rightAction q).point p)
      (adjointCoordinates q 0, adjointCoordinates q (axis i))
      (adjointCoordinates q 0, adjointCoordinates q (axis i)) = _ at hminus
  rw [hturn, adjoint_zero, metric_plus_axis, metric_plus_axis] at hplus
  rw [hturn, adjoint_zero, metric_minus_axis, metric_minus_axis] at hminus
  exact ⟨lengths_equal (hA i) (hA j) hplus.symm, lengths_equal (hB i) (hB j) hminus.symm⟩

end OMA.S_mo_298567

open OMA.S_mo_298567 in
theorem OMA.solution : type_of% @OMA.S_mo_298567.main := by
  intro A B hA hB
  refine ⟨fun h => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_, ?_⟩
  · intro h
    exact lengths_of_turn A B hA hB turn1 1 2 turn1_axis (h turn1 turn1_in_circle)
  · intro h
    obtain ⟨hA23, hB23⟩ := lengths_of_turn A B hA hB turn1 1 2 turn1_axis (h turn1)
    obtain ⟨hA31, hB31⟩ := lengths_of_turn A B hA hB turn2 2 0 turn2_axis (h turn2)
    exact ⟨⟨(hA23.trans hA31).symm, hA23⟩, ⟨(hB23.trans hB31).symm, hB23⟩⟩
