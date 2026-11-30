import OMAStatements.S_mo_330037

namespace OMA.S_mo_330037

/-- Project to level one, reduce coefficients modulo `p`, and extend a character. -/
private noncomputable def specialize (p : ℕ) [Fact p.Prime]
    (character : (ZMod (p ^ 1))ˣ →* ZMod p) : CompletedGroupAlgebra p →+* ZMod p :=
  (MonoidAlgebra.liftNCRingHom (PadicInt.toZMod : PadicInt p →+* ZMod p)
    character (fun x y => Commute.all (PadicInt.toZMod x) (character y))).comp
    ((Pi.evalRingHom (Layer p) 1).comp (compatibleFamilies p).subtype)

private lemma specialize_sigma (p : ℕ) [Fact p.Prime]
    (character : (ZMod (p ^ 1))ˣ →* ZMod p) (u : (PadicInt p)ˣ) :
    specialize p character (sigma p u) = character (unitResidue p 1 u) := by
  change MonoidAlgebra.liftNCRingHom PadicInt.toZMod character
    (fun x y => Commute.all (PadicInt.toZMod x) (character y))
    (MonoidAlgebra.single (unitResidue p 1 u) 1) = _
  rw [MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]

/-- The cyclotomic character modulo `p`: a unit residue viewed in `ZMod p`. -/
private noncomputable def residueCharacter (p : ℕ) : (ZMod (p ^ 1))ˣ →* ZMod p :=
  (ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p)).toMonoidHom.comp
    (Units.coeHom (ZMod (p ^ 1)))

private lemma residueCharacter_natural (p : ℕ) [Fact p.Prime] (g : ℕ) (u : (PadicInt p)ˣ)
    (hu : (u : PadicInt p) = (g : PadicInt p)) :
    residueCharacter p (unitResidue p 1 u) = (g : ZMod p) := by
  change ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p)
    (PadicInt.toZModPow 1 (u : PadicInt p)) = _
  rw [hu, map_natCast, map_natCast]

/-- For every input, neither difference is a unit: the cyclotomic character modulo `p` kills
`g - σ_g` and the augmentation modulo `p` kills `1 - σ_g`. -/
private lemma neither_isUnit (p : ℕ) [Fact p.Prime] (g : ℕ) (u : (PadicInt p)ˣ)
    (hu : (u : PadicInt p) = (g : PadicInt p)) :
    ¬ IsUnit ((g : CompletedGroupAlgebra p) - sigma p u) ∧ ¬ IsUnit (1 - sigma p u) := by
  constructor
  · intro hunit
    have h := hunit.map (specialize p (residueCharacter p))
    rw [map_sub, map_natCast, specialize_sigma, residueCharacter_natural p g u hu,
      sub_self] at h
    exact not_isUnit_zero h
  · intro hunit
    have h := hunit.map (specialize p 1)
    rw [map_sub, map_one, specialize_sigma, MonoidHom.one_apply, sub_self] at h
    exact not_isUnit_zero h

/-- The natural number `2` is a unit of the `3`-adic integers. -/
private lemma isUnit_two : IsUnit ((2 : ℕ) : PadicInt 3) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by norm_num))

/-- `2` generates the unit group modulo `3 ^ n` for every `n ≥ 1`. -/
private lemma two_generates (m : ℕ) (x : (ZMod (3 ^ (m + 1)))ˣ)
    (hx : (x : ZMod (3 ^ (m + 1))) = 2) : Subgroup.zpowers x = ⊤ := by
  have hcard : Nat.card (ZMod (3 ^ (m + 1)))ˣ = 3 ^ m * 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_three]
  have h4 : orderOf (x ^ 2) = 3 ^ m := by
    rw [← orderOf_units, Units.val_pow_eq_pow_val, hx]
    have e : (2 : ZMod (3 ^ (m + 1))) ^ 2 = 1 + ((3 : ℕ) : ZMod (3 ^ (m + 1))) := by
      push_cast
      norm_num
    rw [e]
    exact ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) m
  have hne : x ^ (3 ^ m) ≠ 1 := by
    intro h
    have h' : ((x ^ (3 ^ m) : (ZMod (3 ^ (m + 1)))ˣ) : ZMod (3 ^ (m + 1))) = 1 := by
      rw [h, Units.val_one]
    rw [Units.val_pow_eq_pow_val, hx] at h'
    have h3 := congrArg (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero m)) (ZMod 3)) h'
    rw [map_pow, map_ofNat, map_one, ZMod.pow_card_pow] at h3
    exact absurd h3 (by decide)
  have h2 : orderOf (x ^ (3 ^ m)) = 2 := by
    apply orderOf_eq_prime
    · rw [← pow_mul, ← hcard]
      exact pow_card_eq_one'
    · exact hne
  have hdvd1 : 3 ^ m ∣ orderOf x := h4 ▸ orderOf_pow_dvd 2
  have hdvd2 : 2 ∣ orderOf x := h2 ▸ orderOf_pow_dvd (3 ^ m)
  have hdvd : 3 ^ m * 2 ∣ orderOf x :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left m (by norm_num)) hdvd1 hdvd2
  have hord : orderOf x = Nat.card (ZMod (3 ^ (m + 1)))ˣ := by
    rw [hcard]
    exact Nat.dvd_antisymm (hcard ▸ orderOf_dvd_natCard x) hdvd
  rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, hord]

/-- The admissible input `p = 3`, `g = 2`: `2` generates the units modulo every `3 ^ n`. -/
private lemma two_generates_all :
    ∀ n : ℕ, 0 < n → Subgroup.zpowers (unitResidue 3 n isUnit_two.unit) = ⊤ := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  apply two_generates
  change PadicInt.toZModPow (m + 1) (isUnit_two.unit : PadicInt 3) = 2
  rw [IsUnit.unit_spec, map_natCast, Nat.cast_ofNat]

end OMA.S_mo_330037

open OMA.S_mo_330037 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330037.main) := by
  intro h
  have hu : ((isUnit_two.unit : (PadicInt 3)ˣ) : PadicInt 3) = ((2 : ℕ) : PadicInt 3) :=
    IsUnit.unit_spec isUnit_two
  obtain ⟨h1, h2⟩ := neither_isUnit 3 2 isUnit_two.unit hu
  exact (h 3 2 isUnit_two.unit hu two_generates_all).elim h1 h2
