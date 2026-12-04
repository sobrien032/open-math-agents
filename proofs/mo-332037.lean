import OMAStatements.S_mo_332037

namespace OMA.S_mo_332037

open scoped commutatorElement

/-- Four coordinates in a subgroup of the integral upper unitriangular four-by-four matrices.
The upper triangular entries in row order are a, c, d, b, b², 2b. -/
private structure Witness where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def witnessMul (x y : Witness) : Witness :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b,
    x.d + y.d + 2 * x.c * y.b + x.a * y.b ^ 2⟩

private def witnessOne : Witness := ⟨0, 0, 0, 0⟩

private def witnessInv (x : Witness) : Witness :=
  ⟨-x.a, -x.b, -x.c + x.a * x.b, -x.d + 2 * x.c * x.b - x.a * x.b ^ 2⟩

private theorem witness_ext {x y : Witness}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x
  cases y
  cases ha
  cases hb
  cases hc
  cases hd
  rfl

private instance : Group Witness where
  mul := witnessMul
  one := witnessOne
  inv := witnessInv
  mul_assoc x y z := by
    change witnessMul (witnessMul x y) z = witnessMul x (witnessMul y z)
    apply witness_ext <;> simp [witnessMul] <;> ring
  one_mul x := by
    change witnessMul witnessOne x = x
    apply witness_ext <;> simp [witnessMul, witnessOne]
  mul_one x := by
    change witnessMul x witnessOne = x
    apply witness_ext <;> simp [witnessMul, witnessOne]
  inv_mul_cancel x := by
    change witnessMul (witnessInv x) x = witnessOne
    apply witness_ext <;> simp [witnessMul, witnessInv, witnessOne]
    ring

@[simp] private theorem a_mul (x y : Witness) : (x * y).a = x.a + y.a := rfl
@[simp] private theorem b_mul (x y : Witness) : (x * y).b = x.b + y.b := rfl
@[simp] private theorem c_mul (x y : Witness) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] private theorem d_mul (x y : Witness) :
    (x * y).d = x.d + y.d + 2 * x.c * y.b + x.a * y.b ^ 2 := rfl

@[simp] private theorem a_inv (x : Witness) : (x⁻¹).a = -x.a := rfl
@[simp] private theorem b_inv (x : Witness) : (x⁻¹).b = -x.b := rfl
@[simp] private theorem c_inv (x : Witness) : (x⁻¹).c = -x.c + x.a * x.b := rfl
@[simp] private theorem d_inv (x : Witness) :
    (x⁻¹).d = -x.d + 2 * x.c * x.b - x.a * x.b ^ 2 := rfl

@[simp] private theorem a_one : (1 : Witness).a = 0 := rfl
@[simp] private theorem b_one : (1 : Witness).b = 0 := rfl
@[simp] private theorem c_one : (1 : Witness).c = 0 := rfl

private def degreeTwo : Subgroup Witness where
  carrier := {x | x.a = 0 ∧ x.b = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro x y ⟨ha, hb⟩ ⟨ha', hb'⟩
    exact ⟨by simp [ha, ha'], by simp [hb, hb']⟩
  inv_mem' := by
    rintro x ⟨ha, hb⟩
    exact ⟨by simp [ha], by simp [hb]⟩

private def degreeThree : Subgroup Witness where
  carrier := {x | x.a = 0 ∧ x.b = 0 ∧ x.c = 0}
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' := by
    rintro x y ⟨ha, hb, hc⟩ ⟨ha', hb', hc'⟩
    exact ⟨by simp [ha, ha'], by simp [hb, hb'], by simp [ha, hc, hc']⟩
  inv_mem' := by
    rintro x ⟨ha, hb, hc⟩
    exact ⟨by simp [ha], by simp [hb], by simp [ha, hc]⟩

private theorem witness_nilpotent : (⊤ : Subgroup Witness).lowerCentralSeries 3 = ⊥ := by
  let T : Subgroup Witness := ⊤
  have h₁ : ⁅T, T⁆ ≤ degreeTwo := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change (⁅x, y⁆ : Witness).a = 0 ∧ (⁅x, y⁆ : Witness).b = 0
    constructor <;> simp [commutatorElement_def]
  have h₂ : ⁅degreeTwo, T⁆ ≤ degreeThree := by
    apply Subgroup.commutator_le.mpr
    rintro x ⟨ha, hb⟩ y _
    change (⁅x, y⁆ : Witness).a = 0 ∧
      (⁅x, y⁆ : Witness).b = 0 ∧ (⁅x, y⁆ : Witness).c = 0
    refine ⟨?_, ?_, ?_⟩ <;> simp [commutatorElement_def, ha, hb]
  have h₃ : ⁅degreeThree, T⁆ ≤ ⊥ := by
    apply Subgroup.commutator_le.mpr
    rintro x ⟨ha, hb, hc⟩ y _
    change (⁅x, y⁆ : Witness) = 1
    rw [commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    apply witness_ext <;> simp [ha, hb, hc]
    ring
  apply le_antisymm _ bot_le
  exact (Subgroup.commutator_mono (le_trans (Subgroup.commutator_mono h₁ le_rfl) h₂)
    le_rfl).trans h₃

private def xWitness : Witness := ⟨1, 0, 0, 0⟩
private def yWitness : Witness := ⟨0, 1, 0, 0⟩

/-- The first handle on each side receives the two indicated elements. -/
private def firstHandle {n : ℕ} (x y : Witness) (i : Fin (n + 1)) (b : Bool) : Witness :=
  Fin.cases (cond b y x) (fun _ => 1) i

private theorem boundary_first {n : ℕ} (x y : Witness) :
    boundaryWord (firstHandle (n := n) x y) = ⁅x, y⁆ := by
  simp [boundaryWord, List.ofFn_succ, firstHandle, List.ofFn_const]

/-- The two first handles receive x, y and y, x respectively, so their
commutators cancel in the surface relation. -/
private def witnessLabels (l r : ℕ) : Generator (l + 1) (r + 1) → Witness
  | .inl (i, b) => firstHandle xWitness yWitness i b
  | .inr (i, b) => firstHandle yWitness xWitness i b

private theorem witness_left (l r : ℕ) :
    FreeGroup.lift (witnessLabels l r) (leftWord (l + 1) (r + 1)) = ⁅xWitness, yWitness⁆ := by
  simpa only [leftWord, boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement, FreeGroup.lift_apply_of, witnessLabels] using
    (boundary_first (n := l) xWitness yWitness)

private theorem witness_right (l r : ℕ) :
    FreeGroup.lift (witnessLabels l r) (rightWord (l + 1) (r + 1)) = ⁅yWitness, xWitness⁆ := by
  simpa only [rightWord, boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement, FreeGroup.lift_apply_of, witnessLabels] using
    (boundary_first (n := r) yWitness xWitness)

private def surfaceWitness (l r : ℕ) : SurfaceGroup (l + 1) (r + 1) →* Witness :=
  PresentedGroup.toGroup (f := witnessLabels l r) (by
    intro w hw
    rw [surfaceRelators, Set.mem_singleton_iff] at hw
    subst w
    rw [map_mul, witness_left, witness_right,
      ← commutatorElement_inv (g₁ := xWitness) (g₂ := yWitness), mul_inv_cancel])

private def quotientWitness (l r : ℕ) : Stage (l + 1) (r + 1) 3 →* Witness :=
  QuotientGroup.lift _ (surfaceWitness l r) (by
    intro x hx
    have hmap : ((lower (l + 1) (r + 1) 3).map (surfaceWitness l r)) ≤
        (⊤ : Subgroup Witness).lowerCentralSeries 3 := by
      rw [lower, Subgroup.map_lowerCentralSeries]
      exact Subgroup.lowerCentralSeries_mono 3 le_top
    have h := hmap (Subgroup.mem_map_of_mem (surfaceWitness l r) hx)
    rw [witness_nilpotent] at h
    exact h)

private theorem witness_seam (l r : ℕ) :
    surfaceWitness l r (seam (l + 1) (r + 1)) = ⁅xWitness, yWitness⁆ := by
  simpa only [boundaryWord, seam, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement, surfaceWitness, generator, PresentedGroup.toGroup.of,
    witnessLabels] using (boundary_first (n := l) xWitness yWitness)

private theorem commutator_power (n : ℕ) :
    (⁅xWitness, yWitness⁆ : Witness) ^ n = ⟨0, 0, n, -(n : ℤ)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (⁅xWitness, yWitness⁆ : Witness) = ⟨0, 0, 1, -1⟩ := rfl
    rw [pow_succ, ih, h]
    apply witness_ext <;> simp [Nat.cast_succ]
    ring

private theorem witness_detects (n : ℕ) (hn : 0 < n) :
    MulAut.conj ((⁅xWitness, yWitness⁆ : Witness) ^ n) yWitness ≠ yWitness := by
  intro h
  have hd := congrArg Witness.d h
  rw [commutator_power] at hd
  simp [yWitness] at hd
  omega

private theorem twist_fixes_seam (l r : ℕ) : separatingTwist l r (seam l r) = seam l r := by
  change twistHom (seam l r) (by simp) (seam l r) = seam l r
  calc
    _ = MulAut.conj (seam l r) (seam l r) := by
      simp only [seam, boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def,
        map_commutatorElement, twistHom, generator, PresentedGroup.toGroup.of, twistGenerator]
    _ = _ := by simp [mul_assoc]

private theorem stage_left (l r : ℕ) (i : Fin l × Bool) :
    stageTwist l r 3 (QuotientGroup.mk' _ (generator (.inl i))) =
      MulAut.conj (QuotientGroup.mk' _ (seam l r))
        (QuotientGroup.mk' _ (generator (.inl i))) := by
  have h : separatingTwist l r (generator (.inl i)) =
      seam l r * generator (.inl i) * (seam l r)⁻¹ := by
    change twistHom (seam l r) (by simp) (generator (.inl i)) = _
    simp only [twistHom, generator, PresentedGroup.toGroup.of, twistGenerator, MulAut.conj_apply]
  calc
    _ = QuotientGroup.mk' (lower l r 3) (separatingTwist l r (generator (.inl i))) := rfl
    _ = _ := by
      rw [h]
      simp only [MulAut.conj_apply, map_mul, map_inv]

private theorem stage_right (l r : ℕ) (i : Fin r × Bool) :
    stageTwist l r 3 (QuotientGroup.mk' _ (generator (.inr i))) =
      QuotientGroup.mk' _ (generator (.inr i)) := rfl

private theorem partial_conjugation_power {G : Type*} [Group G]
    (t : MulAut G) (s a : G) (hs : t s = s) (ha : t a = MulAut.conj s a) (n : ℕ) :
    (t ^ n) a = MulAut.conj (s ^ n) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, MulAut.conj_apply, map_mul, map_mul, map_inv,
      map_pow, hs, ha, pow_succ', MulAut.conj_apply, MulAut.conj_apply]
    group

end OMA.S_mo_332037

open scoped commutatorElement in
open OMA.S_mo_332037 in
theorem OMA.solution : type_of% @OMA.S_mo_332037.main := by
  intro l r
  let G := Stage (l + 1) (r + 1) 3
  let := innerNormal G
  let t : MulAut G := stageTwist (l + 1) (r + 1) 3
  let q : SurfaceGroup (l + 1) (r + 1) →* G := QuotientGroup.mk' _
  let s := q (seam (l + 1) (r + 1))
  let a := q (generator (.inl (0, true)))
  let b := q (generator (.inr (0, false)))
  let w := quotientWitness l r
  have hs : t s = s := by
    change q (separatingTwist (l + 1) (r + 1) (seam (l + 1) (r + 1))) = s
    rw [twist_fixes_seam]
  have ha : t a = MulAut.conj s a := stage_left _ _ _
  have hb : t b = b := stage_right _ _ _
  have hwa : w a = yWitness := rfl
  have hwb : w b = yWitness := rfl
  have hws : w s = ⁅xWitness, yWitness⁆ := witness_seam l r
  change orderOf (QuotientGroup.mk' (MulAut.conj (G := G)).range t) = 0
  rw [orderOf_eq_zero_iff']
  intro n hn h
  rw [← map_pow] at h
  obtain ⟨g, hg⟩ := (QuotientGroup.eq_one_iff _).mp h
  have hta := DFunLike.congr_fun hg a
  have htb := DFunLike.congr_fun hg b
  have hb_power (k : ℕ) : (t ^ k) b = b := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, hb]
  rw [partial_conjugation_power t s a hs ha, MulAut.conj_apply, MulAut.conj_apply] at hta
  rw [hb_power n, MulAut.conj_apply] at htb
  have hta' := congrArg w hta
  have htb' := congrArg w htb
  simp only [map_mul, map_inv, map_pow, hwa, hwb, hws] at hta' htb'
  apply witness_detects n hn
  exact hta'.symm.trans htb'
