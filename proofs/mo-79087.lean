import OMAStatements.S_mo_79087

open OMA.S_mo_79087

namespace OMA.Mo79087Proof

noncomputable section

private abbrev F₂ := ZMod 2
private abbrev TestRing := TrivSqZeroExt F₂ (F₂ × F₂)
private abbrev testIdeal : Ideal TestRing := TrivSqZeroExt.kerIdeal F₂ (F₂ × F₂)

private theorem test_mem {a : TestRing} : a ∈ testIdeal ↔ a.fst = 0 := Iff.rfl

private def raw : ℕ → TestRing → TestRing
  | 0, _ => 1
  | 1, a => a
  | 2, a => TrivSqZeroExt.inr (0, a.snd.1)
  | _ + 3, _ => 0

private theorem raw_high {n : ℕ} (hn : 3 ≤ n) (a : TestRing) : raw n a = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  rfl

private theorem raw_mem {n : ℕ} (hn : n ≠ 0) {a : TestRing} (ha : a ∈ testIdeal) :
    raw n a ∈ testIdeal := by
  rcases n with _ | _ | _ | n
  · exact (hn rfl).elim
  · exact ha
  · exact test_mem.mpr rfl
  · exact testIdeal.zero_mem

private theorem test_mul_zero {a b : TestRing} (ha : a ∈ testIdeal) (hb : b ∈ testIdeal) :
    a * b = 0 := by
  rw [TrivSqZeroExt.mem_kerIdeal_iff_inr] at ha hb
  conv_lhs => rw [ha, hb]
  exact TrivSqZeroExt.inr_mul_inr F₂ _ _

private theorem raw_add {n : ℕ} {a b : TestRing} (ha : a ∈ testIdeal) (hb : b ∈ testIdeal) :
    raw n (a + b) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, raw ij.1 a * raw ij.2 b := by
  cases n with
  | zero => simp [raw]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    have hs : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, raw (ij.1 + 1) a * raw ij.2 b) =
        raw (n + 1) a := by
      rw [Finset.sum_eq_single (n, 0)]
      · simp [raw]
      · rintro ⟨i, j⟩ hj hne
        have hij : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
        have hj0 : j ≠ 0 := by
          intro hz
          subst j
          simp only [Nat.add_zero] at hij
          subst i
          exact hne rfl
        exact test_mul_zero (raw_mem (Nat.succ_ne_zero i) ha) (raw_mem hj0 hb)
      · simp
    rw [hs, show raw 0 a = 1 from rfl, one_mul,
      add_comm (raw (n + 1) b) (raw (n + 1) a)]
    rcases n with _ | _ | n
    · rfl
    · simp [raw, ← TrivSqZeroExt.inr_add]
    · simp [raw]

private theorem mul_test_ideal (a : TestRing) {b : TestRing} (hb : b ∈ testIdeal) :
    a * b = TrivSqZeroExt.inr (a.fst • b.snd) := by
  have h := test_mem.mp hb
  apply TrivSqZeroExt.ext
  · simp [h]
  · simp [h]

private theorem raw_mul {n : ℕ} (a : TestRing) {b : TestRing} (hb : b ∈ testIdeal) :
    raw n (a * b) = a ^ n * raw n b := by
  rcases n with _ | _ | _ | n
  · simp [raw]
  · simp [raw]
  · rw [mul_test_ideal (a ^ 2) (raw_mem (by decide : (2 : ℕ) ≠ 0) hb),
      mul_test_ideal a hb]
    have h : a.fst ^ 2 = a.fst := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact ZMod.pow_card a.fst
    simp [raw, TrivSqZeroExt.fst_pow, h]
  · simp [raw]

private theorem raw_mul_dpow {m n : ℕ} {a : TestRing} (ha : a ∈ testIdeal) :
    raw m a * raw n a = (Nat.choose (m + n) m : TestRing) * raw (m + n) a := by
  by_cases hm : m = 0
  · subst m
    simp [raw]
  by_cases hn : n = 0
  · subst n
    simp [raw]
  rw [test_mul_zero (raw_mem hm ha) (raw_mem hn ha)]
  by_cases h : m + n = 2
  · obtain rfl : m = 1 := by omega
    obtain rfl : n = 1 := by omega
    have ht : (2 : TestRing) = 0 := by
      apply TrivSqZeroExt.ext
      · decide
      · rfl
    change 0 = (2 : TestRing) * raw 2 a
    rw [ht, zero_mul]
  · rw [raw_high (by omega), mul_zero]

private theorem raw_comp {m n : ℕ} {a : TestRing} (hn : n ≠ 0) :
    raw m (raw n a) = (Nat.uniformBell m n : TestRing) * raw (m * n) a := by
  by_cases hm : m = 0
  · subst m
    simp [raw, Nat.uniformBell_zero_left]
  by_cases hm₁ : m = 1
  · subst m
    simp [raw, Nat.uniformBell_one_left]
  by_cases hn₁ : n = 1
  · subst n
    simp [raw, Nat.uniformBell_one_right]
  have hmn : 3 ≤ m * n := by
    have h : 2 * 2 ≤ m * n := Nat.mul_le_mul (by omega) (by omega)
    omega
  rw [raw_high hmn, mul_zero]
  by_cases hm₂ : m = 2
  · subst m
    by_cases hn₂ : n = 2
    · subst n
      exact TrivSqZeroExt.inr_zero F₂
    · rw [raw_high (n := n) (by omega)]
      exact TrivSqZeroExt.inr_zero F₂
  · exact raw_high (by omega) _

open Classical in
/-- The detecting PD ideal is square zero, with the second divided power
sending the first basis vector to the second and killing the second. -/
private noncomputable def testPD : DividedPowers testIdeal where
  dpow n a := if a ∈ testIdeal then raw n a else 0
  dpow_null ha := if_neg ha
  dpow_zero ha := if_pos ha
  dpow_one ha := if_pos ha
  dpow_mem hn ha := by
    rw [if_pos ha]
    exact raw_mem hn ha
  dpow_add ha hb := by
    simpa only [if_pos ha, if_pos hb, if_pos (testIdeal.add_mem ha hb)] using raw_add ha hb
  dpow_mul ha := by
    simpa only [if_pos ha, if_pos (testIdeal.mul_mem_left _ ha)] using raw_mul _ ha
  mul_dpow ha := by
    simpa only [if_pos ha] using raw_mul_dpow ha
  dpow_comp hn ha := by
    simpa only [if_pos ha, if_pos (raw_mem hn ha)] using raw_comp hn

private def testX : TestRing := TrivSqZeroExt.inr (1, 0)

private theorem testX_mem : testX ∈ testIdeal := test_mem.mpr rfl
private theorem testX_sq : testX ^ 2 = 0 := by
  rw [pow_two]
  exact test_mul_zero testX_mem testX_mem

private theorem test_detects : testPD.dpow 2 testX ≠ testPD.dpow 2 0 := by
  classical
  unfold testPD
  dsimp only
  rw [if_pos testX_mem, if_pos testIdeal.zero_mem]
  intro h
  have he : (1 : F₂) = 0 := congrArg (fun a : TestRing => a.snd.2) h
  exact one_ne_zero he

open Polynomial

private abbrev R := Polynomial ℤ
private abbrev flip : R ≃+* R := Polynomial.algEquivAevalNegX.toRingEquiv

private theorem flip_apply (p : R) : flip p = p.comp (-X) := rfl

private theorem flip_X : flip X = -X := by simp [flip_apply]

private theorem flip_C (a : ℤ) : flip (C a) = C a := by simp

private theorem flip_sq : flip * flip = 1 := by
  ext p : 1
  exact Polynomial.comp_neg_X_comp_neg_X p

private def signGroup : Subgroup (R ≃+* R) where
  carrier := {e | e = 1 ∨ e = flip}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul flip)
    · exact Or.inr (mul_one flip)
    · exact Or.inl flip_sq
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right flip_sq)

private abbrev G := ↥signGroup

private theorem sign_on_X (g : G) : g • (X : R) = X ∨ g • (X : R) = -X := by
  obtain h | h := g.property
  · exact Or.inl (show g.val X = X from h ▸ rfl)
  · exact Or.inr (show g.val X = -X from h ▸ flip_X)

private theorem flip_coeff_one (p : R) : (flip p).coeff 1 = -p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, neg_add_rev]
    exact add_comm _ _
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, flip_C, flip_X,
      neg_pow, show (-1 : R) = C (-1 : ℤ) by simp, ← C_pow, ← mul_assoc, ← C_mul,
      C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]
    by_cases hn : n = 1
    · subst n
      simp
    · simp [coeff_monomial, hn]

private theorem fixed_coeff_one {p : R} (hp : flip p = p) : p.coeff 1 = 0 := by
  have h : -p.coeff 1 = p.coeff 1 :=
    (flip_coeff_one p).symm.trans (congrArg (fun q : R => q.coeff 1) hp)
  omega

private def testEval (a : TestRing) : R →+* TestRing :=
  Polynomial.eval₂RingHom (Int.castRingHom TestRing) a

@[simp] private theorem testEval_X (a : TestRing) : testEval a X = a := by
  simp [testEval]

private theorem testEval_formula (a : TestRing) (ha : a ^ 2 = 0) (p : R) :
    testEval a p = (p.coeff 0 : TestRing) + (p.coeff 1 : TestRing) * a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp only [coeff_add, Int.cast_add]
    ring
  | monomial n z =>
    simp only [testEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Int.coe_castRingHom, coeff_monomial]
    rcases n with _ | _ | n
    · simp
    · simp
    · have ha' : a ^ (n + 2) = 0 := by rw [pow_add, ha, mul_zero]
      simp [ha']

universe u v

-- Lift the example to the universes of the theorem.
private abbrev UpR : Type u := ULift.{u} R
private abbrev UpG : Type v := ULift.{v} G

private instance : MulSemiringAction UpG.{v} UpR.{u} where
  smul g p := ⟨g.down • p.down⟩
  one_smul p := congrArg ULift.up (one_smul G p.down)
  mul_smul g h p := congrArg ULift.up (mul_smul g.down h.down p.down)
  smul_zero g := congrArg ULift.up (smul_zero g.down)
  smul_one g := congrArg ULift.up (smul_one g.down)
  smul_add g p q := congrArg ULift.up (smul_add g.down p.down q.down)
  smul_mul g p q := congrArg ULift.up (smul_mul' g.down p.down q.down)

private abbrev S : Subring UpR.{u} := FixedPoints.subring UpR.{u} UpG.{v}
private abbrev upX : UpR.{u} := ULift.up (X : R)
private abbrev I : Ideal UpR.{u} := Ideal.span {upX}
private abbrev J : Ideal S.{u, v} := I.comap S.subtype

private theorem X_mem : upX.{u} ∈ I := Ideal.subset_span (Set.mem_singleton _)

private theorem up_sign_on_X (g : UpG.{v}) :
    g • upX.{u} = upX.{u} ∨ g • upX.{u} = -upX.{u} := by
  obtain h | h := sign_on_X g.down
  · exact Or.inl (congrArg ULift.up h)
  · exact Or.inr (congrArg ULift.up h)

private theorem stable_I : Stable UpG.{v} I.{u} := by
  intro g
  rw [Ideal.map_span, Ideal.span_le]
  rintro p ⟨q, hq, rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp hq
  change g • upX ∈ I
  obtain h | h := up_sign_on_X g
  · rw [h]; exact X_mem
  · rw [h]; exact I.neg_mem X_mem

private abbrev UpTest : Type u := ULift.{u} TestRing
private abbrev testUp : TestRing ≃+* UpTest.{u} := ULift.ringEquiv.symm
private abbrev UpTestIdeal : Ideal UpTest.{u} := testIdeal.map testUp
private def upPD : DividedPowers UpTestIdeal.{u} :=
  DividedPowers.ofRingEquiv (e := testUp) rfl testPD

private def upEval (a : TestRing) : UpR.{u} →+* UpTest.{u} :=
  testUp.toRingHom.comp ((testEval a).comp ULift.ringEquiv.toRingHom)

@[simp] private theorem upEval_X (a : TestRing) : upEval a upX = testUp a := by
  change testUp (testEval a X) = testUp a
  rw [testEval_X]

private theorem upEval_into {a : TestRing} (ha : a ∈ testIdeal) :
    I.map (upEval a) ≤ UpTestIdeal.{u} := by
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff, upEval_X]
  exact Ideal.mem_map_of_mem testUp ha

private theorem upEval_agree :
    (upEval testX).comp S.{u, v}.subtype = (upEval 0).comp S.{u, v}.subtype := by
  ext p : 1
  change testUp (testEval testX p.val.down) = testUp (testEval 0 p.val.down)
  congr 1
  let g : UpG.{v} := ULift.up (⟨flip, Or.inr rfl⟩ : G)
  have hp : flip p.val.down = p.val.down := congrArg ULift.down (p.property g)
  rw [testEval_formula testX testX_sq, testEval_formula 0 (by simp), fixed_coeff_one hp]
  simp

private theorem lift_spec {A B : Type u} [CommRing A] [CommRing B] {L : Ideal A} {K : Ideal B}
    (D : Envelope A L) (δ : DividedPowers K) (f : A →+* B) (hf : L.map f ≤ K) :
    DividedPowers.IsDPMorphism D.pd δ (D.lift δ f hf) ∧ (D.lift δ f hf).comp D.ι = f :=
  (D.universal δ f hf).exists.choose_spec

private theorem lift_ext {A B : Type u} [CommRing A] [CommRing B] {L : Ideal A} {K : Ideal B}
    (D : Envelope A L) (δ : DividedPowers K) {f g : D.Carrier →+* B}
    (hf : DividedPowers.IsDPMorphism D.pd δ f)
    (hg : DividedPowers.IsDPMorphism D.pd δ g)
    (he : f.comp D.ι = g.comp D.ι) : f = g := by
  have h : L.map (f.comp D.ι) ≤ K := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono D.intoIdeal).trans hf.ideal_comp
  exact (D.universal δ (f.comp D.ι) h).unique ⟨hf, rfl⟩ ⟨hg, he.symm⟩

-- Uniqueness forces the two evaluations to agree on the comparison image.
private theorem not_in_range (D : Envelope S.{u, v} J) (E : Envelope UpR.{u} I) :
    E.pd.dpow 2 (E.ι upX) ∉ Set.range (comparison S D E) := by
  let f := E.lift upPD (upEval testX) (upEval_into testX_mem)
  let g := E.lift upPD (upEval 0) (upEval_into testIdeal.zero_mem)
  have hf := lift_spec E upPD (upEval testX) (upEval_into testX_mem)
  have hg := lift_spec E upPD (upEval 0) (upEval_into testIdeal.zero_mem)
  have hc : DividedPowers.IsDPMorphism D.pd E.pd (comparison S D E) ∧
      (comparison S D E).comp D.ι = E.ι.comp S.subtype :=
    lift_spec D _ _ _
  have he : f.comp (comparison S D E) = g.comp (comparison S D E) := by
    apply lift_ext D upPD (DividedPowers.IsDPMorphism.comp upPD hf.1 hc.1)
      (DividedPowers.IsDPMorphism.comp upPD hg.1 hc.1)
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hc.2, ← RingHom.comp_assoc S.subtype E.ι f,
      ← RingHom.comp_assoc S.subtype E.ι g, show f.comp E.ι = upEval testX from hf.2,
      show g.comp E.ι = upEval 0 from hg.2, upEval_agree]
  rintro ⟨z, hz⟩
  have hz' := RingHom.congr_fun he z
  change f ((comparison S D E) z) = g ((comparison S D E) z) at hz'
  have hx : E.ι upX ∈ E.ideal := E.intoIdeal (Ideal.mem_map_of_mem _ X_mem)
  rw [hz, hf.1.map_dpow hx, hg.1.map_dpow hx] at hz'
  change upPD.dpow 2 ((f.comp E.ι) upX) = upPD.dpow 2 ((g.comp E.ι) upX) at hz'
  rw [show f.comp E.ι = upEval testX from hf.2, show g.comp E.ι = upEval 0 from hg.2,
    upEval_X, upEval_X] at hz'
  exact test_detects (testUp.injective hz')

private theorem fixed_witness (E : Envelope UpR.{u} I) (g : UpG.{v}) :
    E.act stable_I g (E.pd.dpow 2 (E.ι upX)) = E.pd.dpow 2 (E.ι upX) := by
  have he : DividedPowers.IsDPMorphism E.pd E.pd (E.act stable_I g) ∧
      (E.act stable_I g).comp E.ι =
        E.ι.comp (MulSemiringAction.toRingHom UpG UpR g) := lift_spec E _ _ _
  have hx : E.ι upX ∈ E.ideal := E.intoIdeal (Ideal.mem_map_of_mem _ X_mem)
  rw [he.1.map_dpow hx]
  change E.pd.dpow 2 (((E.act stable_I g).comp E.ι) upX) = _
  rw [he.2]
  change E.pd.dpow 2 (E.ι (g • upX)) = _
  obtain h | h := up_sign_on_X g
  · rw [h]
  · rw [h, map_neg, ← neg_one_mul (E.ι upX), E.pd.dpow_mul hx]
    simp

end

end OMA.Mo79087Proof

open OMA.Mo79087Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_79087.main) := by
  intro h
  obtain ⟨D, E, hDE⟩ := h UpR UpG I stable_I
  apply not_in_range D E
  rw [hDE]
  exact fixed_witness E
