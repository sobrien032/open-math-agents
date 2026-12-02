import OMAStatements.S_mo_486686

open scoped ComplexOrder

namespace OMA.S_mo_486686

open Matrix

private theorem partial_zero {n : ℕ} (s : Set (Model n)) (p : Model n) (a : FrameIndex n) :
    wirtinger s (fun _ ↦ 0) p a = 0 := by
  simp [wirtinger, fderivWithin_const_apply]

/-- Compare the two connections by lowering the output index in the commuting frame. -/
private theorem entry_identity {n : ℕ} (s : Set (Model n)) (H : Model n → Coefficients n)
    (p : Model n) (a b c : FrameIndex n) :
    chernEntry s H p a b c = leviCivitaEntry s H p a b c -
      (1 / 2 : ℂ) * (eigenvalue a * dOmegaEntry s H p a b c) := by
  obtain ⟨ta, i⟩ := a
  obtain ⟨tb, j⟩ := b
  obtain ⟨tc, k⟩ := c
  cases ta <;> cases tb <;> cases tc <;>
    simp [chernEntry, leviCivitaEntry, dOmegaEntry, eigenvalue, metricPartial, metricEntry,
      partial_zero, mul_add, ← mul_assoc, Complex.I_mul_I] <;> ring

private theorem contract_identity {n : ℕ} (s : Set (Model n)) (H : Model n → Coefficients n)
    (p : Model n) (X Y : ComplexTangent n) :
    contract (chernEntry s H p) X Y = contract (leviCivitaEntry s H p) X Y -
      (1 / 2 : ℂ) • contract (dOmegaEntry s H p) (J X) Y := by
  funext c
  simp only [contract, J, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [entry_identity]
  ring

private theorem lower_add {n : ℕ} (H : Coefficients n) (u v : ComplexTangent n) :
    lower H (u + v) = lower H u + lower H v := by
  funext c
  obtain ⟨t, j⟩ := c
  cases t <;>
    simp [lower, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_add, add_mul, Finset.sum_add_distrib]

private theorem lower_raise {n : ℕ} (H : Coefficients n) (h : IsUnit H.det)
    (v : ComplexTangent n) : lower H (raise H v) = v := by
  funext c
  obtain ⟨t, j⟩ := c
  cases t <;> simp [lower, raise, Matrix.mul_nonsing_inv _ h, Matrix.nonsing_inv_mul _ h]

private theorem connection_identity {n : ℕ} (s : Set (Model n)) (H : Model n → Coefficients n)
    (p : Model n) (h : IsUnit (H p).det) (X Z : ComplexTangent n)
    (Y : Model n → ComplexTangent n) :
    pairing (H p) (chern s H p X Y) Z = pairing (H p) (leviCivita s H p X Y) Z -
      (1 / 2 : ℂ) * dOmega s H p (J X) (Y p) Z := by
  unfold chern leviCivita pairing dOmega
  rw [lower_add, lower_add, lower_raise _ h, lower_raise _ h, contract_identity,
    ← add_sub_assoc, sub_dotProduct, smul_dotProduct, smul_eq_mul]

private theorem chern_preserves_type {n : ℕ} (s : Set (Model n)) (H : Model n → Coefficients n)
    (p : Model n) (X : ComplexTangent n) (Y : Model n → Model n) (j : Fin n) :
    chern s H p X (fun q ↦ ofPlus (Y q)) (true, j) = 0 := by
  have h : (fun k ↦ contract (chernEntry s H p) X (ofPlus (Y p)) (false, k)) = 0 := by
    funext k
    unfold contract
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    obtain ⟨t, l⟩ := b
    cases t <;> simp [ofPlus, chernEntry, metricPartial, metricEntry, partial_zero]
  change coordinateDerivative s p X (fun q ↦ ofPlus (Y q)) (true, j) +
    ((H p)⁻¹ *ᵥ (fun k ↦ contract (chernEntry s H p) X (ofPlus (Y p)) (false, k))) j = 0
  simp [coordinateDerivative, ofPlus, partial_zero, h]

private theorem pairing_same_type {n : ℕ} (H : Coefficients n) (v : ComplexTangent n)
    (hv : ∀ j, v (true, j) = 0) (z : Model n) : pairing H v (ofPlus z) = 0 := by
  unfold pairing dotProduct
  apply Finset.sum_eq_zero
  intro c _
  obtain ⟨t, j⟩ := c
  cases t <;> simp [lower, ofPlus, hv, Matrix.mulVec, dotProduct]

/-- Opposite-type testing recovers the entire vector when the vector has type (1,0). -/
private theorem mixed_pairing_detects {n : ℕ} (H : Coefficients n) (h : IsUnit H.det)
    (v : ComplexTangent n) (hv : ∀ j, v (true, j) = 0) :
    (∀ z, pairing H v (ofMinus z) = 0) ↔ v = 0 := by
  constructor
  · intro hzero
    have hrow : (fun j ↦ v (false, j)) ᵥ* H = 0 := by
      funext j
      have hsingle : ofMinus (Pi.single j (1 : ℂ)) = Pi.single (true, j) 1 := by
        funext c
        obtain ⟨t, k⟩ := c
        cases t <;> simp [ofMinus, Pi.single_apply, Prod.mk.injEq]
      have hj := hzero (Pi.single j 1)
      rw [hsingle, pairing, dotProduct_single_one] at hj
      exact hj
    have hplus := congrArg (fun w ↦ w ᵥ* H⁻¹) hrow
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hplus
    funext c
    obtain ⟨t, j⟩ := c
    cases t
    · exact congrFun hplus j
    · exact hv j
  · rintro rfl z
    have hzero : lower H 0 = 0 := by
      funext c
      obtain ⟨t, j⟩ := c
      cases t <;> simp [lower, Matrix.mulVec, Matrix.vecMul, dotProduct]
    simp [pairing, hzero]

end OMA.S_mo_486686

open OMA.S_mo_486686 in
theorem OMA.solution : type_of% @OMA.S_mo_486686.main := by
  intro n M _ _ _ _ _ g
  constructor
  · intro e he p hp X Z Y _
    exact connection_identity e.target (g.coefficients e) p
      ((Matrix.isUnit_iff_isUnit_det _).mp (g.positive e he p hp).isUnit) X Z
      (fun q ↦ ofPlus (Y q))
  · intro hk e he p hp X Y _
    dsimp
    have hclosed : contract (dOmegaEntry e.target (g.coefficients e) p) (J X) (ofPlus (Y p)) = 0 := by
      funext c
      simp [contract, hk e he p hp]
    have heq : leviCivita e.target (g.coefficients e) p X (fun q ↦ ofPlus (Y q)) =
        chern e.target (g.coefficients e) p X (fun q ↦ ofPlus (Y q)) := by
      unfold leviCivita chern
      rw [contract_identity, hclosed, smul_zero, sub_zero]
    have htype : ∀ j, leviCivita e.target (g.coefficients e) p X (fun q ↦ ofPlus (Y q)) (true, j) = 0 := by
      rw [heq]
      exact chern_preserves_type e.target (g.coefficients e) p X Y
    exact ⟨heq, htype, pairing_same_type _ _ htype,
      mixed_pairing_detects _ ((Matrix.isUnit_iff_isUnit_det _).mp (g.positive e he p hp).isUnit) _ htype⟩
