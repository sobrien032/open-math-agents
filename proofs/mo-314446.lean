import OMAStatements.S_mo_314446

open Fin BigOperators CategoryTheory

namespace MO314446Proof

/-- The inhomogeneous differential, with its first face twisted by a character. -/
private def coboundary {G : Type*} [Mul G] (w : G → ℤ) {n : ℕ}
    (f : (Fin n → G) → ℤ) (xs : Fin (n + 1) → G) : ℤ :=
  w (xs 0) * f (tail xs) +
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) * f (contractNth j (· * ·) xs)

private lemma contract_zero {G : Type*} [Mul G] {n : ℕ}
    (a : G) (xs : Fin (n + 1) → G) :
    contractNth 0 (· * ·) (cons a xs) = cons (a * xs 0) (tail xs) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [contractNth, Fin.castSucc_zero]
  · simp [contractNth, tail]

private lemma contract_succ {G : Type*} [Mul G] {n : ℕ}
    (a : G) (xs : Fin (n + 1) → G) (j : Fin (n + 1)) :
    contractNth j.succ (· * ·) (cons a xs) = cons a (contractNth j (· * ·) xs) := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [contractNth]
  · simp [contractNth]

private lemma coboundary_pair {G : Type*} [Mul G] (w : G → ℤ) {n : ℕ}
    (f : (Fin (n + 2) → G) → ℤ) (a b : G) (xs : Fin (n + 1) → G) :
    coboundary w f (cons a (cons b xs)) =
      w a * f (cons b xs) - f (cons (a * b) xs) +
      f (cons a (cons (b * xs 0) (tail xs))) +
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) *
        f (cons a (cons b (contractNth j (· * ·) xs))) := by
  rw [coboundary, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hsign (j : Fin (n + 1)) :
      (-1 : ℤ) ^ ((j : ℕ) + 1 + 1 + 1) = (-1 : ℤ) ^ ((j : ℕ) + 1) := by
    rw [show (j : ℕ) + 1 + 1 + 1 = ((j : ℕ) + 1) + 2 by omega, pow_add]
    norm_num
  simp only [cons_zero, tail_cons, contract_zero, contract_succ, Fin.val_zero, Fin.val_succ, hsign]
  norm_num
  ring

/-- Cup product with a degree-two cochain, using the action on the second factor. -/
private def prependCocycle {G : Type*} [Mul G] (c : G → G → ℤ) (p : G → ℤ)
    {n : ℕ} (f : (Fin n → G) → ℤ) (xs : Fin (n + 2) → G) : ℤ :=
  c (xs 0) (tail xs 0) * p (xs 0 * tail xs 0) * f (tail (tail xs))

private lemma prepend_cocycle {G : Type*} [Monoid G] (w : G → ℤ) (p : G →* ℤ)
    (c : G → G → ℤ)
    (hc : ∀ a b z, w a * c b z - c (a * b) z + c a (b * z) - c a b = 0)
    {n : ℕ} (f : (Fin n → G) → ℤ) (hf : ∀ xs, coboundary p f xs = 0) :
    ∀ xs, coboundary (fun g => w g * p g) (prependCocycle c p f) xs = 0 := by
  intro xs
  refine Fin.consCases (fun a ys => Fin.consCases (fun b zs => ?_) ys) xs
  rw [coboundary_pair]
  simp only [prependCocycle, cons_zero, tail_cons]
  rw [show (∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) *
        (c a b * p (a * b) * f (contractNth j (· * ·) zs))) =
      c a b * p (a * b) *
        (∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) * f (contractNth j (· * ·) zs)) by
      rw [Finset.mul_sum]
      congr 1
      funext j
      ring]
  have h := hf zs
  unfold coboundary at h
  have h' := hc a b (zs 0)
  simp only [map_mul]
  linear_combination p a * p b * p (zs 0) * f (tail zs) * h' + c a b * p a * p b * h

/-- Sum over all pairs with first entry equal to the chosen generator. -/
private def pairSum {C : Type*} [Fintype C] (t : C) {n : ℕ}
    (f : (Fin (n + 2) → C) → ℤ) (xs : Fin n → C) : ℤ :=
  ∑ a : C, f (cons t (cons a xs))

private lemma pairSum_coboundary {C : Type*} [Group C] [Fintype C] (t : C)
    {n : ℕ} (f : (Fin (n + 2) → C) → ℤ) :
    pairSum t (coboundary (fun _ => 1) f) =
      coboundary (fun _ => 1) (pairSum t f) := by
  funext xs
  have hleft : (∑ a : C, f (cons (t * a) xs)) = ∑ a : C, f (cons a xs) :=
    Equiv.sum_comp (Equiv.mulLeft t) (fun a => f (cons a xs))
  have hright : (∑ a : C, f (cons t (cons (a * xs 0) (tail xs)))) =
      ∑ a : C, f (cons t (cons a (tail xs))) :=
    Equiv.sum_comp (Equiv.mulRight (xs 0)) (fun a => f (cons t (cons a (tail xs))))
  have hswap :
      (∑ a : C, ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) *
          f (cons t (cons a (contractNth j (· * ·) xs)))) =
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) *
          ∑ a : C, f (cons t (cons a (contractNth j (· * ·) xs))) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp only [pairSum, coboundary_pair, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hleft, hright, hswap, sub_self, zero_add]
  simp only [coboundary, pairSum, one_mul]

private lemma pairSum_coboundary_one {C : Type*} [Group C] [Fintype C] (t : C)
    (f : (Fin 1 → C) → ℤ) (xs : Fin 0 → C) :
    pairSum t (coboundary (fun _ => 1) f) xs = (Fintype.card C : ℤ) * f (cons t xs) := by
  have hleft : (∑ a : C, f (cons (t * a) xs)) = ∑ a : C, f (cons a xs) :=
    Equiv.sum_comp (Equiv.mulLeft t) (fun a => f (cons a xs))
  have hlast (a : C) :
      contractNth (1 : Fin 2) (· * ·) (cons t (cons a xs)) = cons t xs := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ by rfl, contract_succ]
    congr 1
    funext j
    exact Fin.elim0 j
  have hδ (a : C) :
      coboundary (fun _ => 1) f (cons t (cons a xs)) =
        f (cons a xs) - f (cons (t * a) xs) + f (cons t xs) := by
    simp [coboundary, Fin.sum_univ_two, hlast, contract_zero, sub_eq_add_neg]
    abel
  simp only [pairSum, hδ, Finset.sum_add_distrib, Finset.sum_sub_distrib, hleft,
    sub_self, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private def detection {C : Type*} [Fintype C] (t : C) :
    (m : ℕ) → ((Fin (2 * m) → C) → ℤ) → ℤ
  | 0, f => f Fin.elim0
  | m + 1, f => detection t m (pairSum t f)

private lemma detection_boundary {C : Type*} [Group C] [Fintype C] (t : C)
    (m : ℕ) (f : (Fin (2 * m + 1) → C) → ℤ) :
    (Fintype.card C : ℤ) ∣ detection t (m + 1) (coboundary (fun _ => 1) f) := by
  induction m with
  | zero =>
    change _ ∣ pairSum t (coboundary (fun _ => 1) f) Fin.elim0
    rw [pairSum_coboundary_one]
    exact dvd_mul_right _ _
  | succ m ih =>
    change _ ∣ detection t (m + 1) (pairSum t (coboundary (fun _ => 1) f))
    rw [pairSum_coboundary]
    exact ih _

open DihedralGroup OMA.S_mo_314446

private abbrev D := DihedralGroup 3

private def sign : D →* ℤ where
  toFun := fun | r _ => 1 | sr _ => -1
  map_one' := rfl
  map_mul' := by rintro (a|a) (b|b) <;> decide +revert

private def centered (a : ZMod 3) : ℤ :=
  if a = 0 then 0 else if a = 1 then 1 else -1

private def offset : D → ℤ
  | r a => centered a
  | sr a => centered (-a)

/-- The integer carry for centered lifts of the affine translation coordinates. -/
private def carry (g h : D) : ℤ := (offset g + sign g * offset h - offset (g * h)) / 3

private lemma carry_cocycle :
    ∀ g h j : D, sign g * carry h j - carry (g * h) j + carry g (h * j) - carry g h = 0 := by
  decide

private def rotationInclusion : C3 →* D where
  toFun a := r a.toAdd
  map_one' := rfl
  map_mul' _ _ := rfl

private def generator : C3 := Multiplicative.ofAdd (1 : ZMod 3)

private lemma carry_sum : ∑ a : C3, carry (rotationInclusion generator) (rotationInclusion a) = 1 := by
  decide

private def affineAction : D → Equiv.Perm (ZMod 3)
  | r a => Equiv.addLeft a
  | sr a => (Equiv.addLeft a).trans (Equiv.neg _)

private def affine : D →* S3 where
  toFun := affineAction
  map_one' := by
    apply Equiv.Perm.ext
    decide
  map_mul' := by
    have h : ∀ a b : D, ∀ x : ZMod 3,
        affineAction (a * b) x = affineAction a (affineAction b x) := by decide
    exact fun a b => Equiv.Perm.ext (h a b)

private noncomputable def affineEquiv : D ≃* S3 :=
  MulEquiv.ofBijective affine (by
    classical
    apply (Fintype.bijective_iff_injective_and_card affine).mpr
    constructor
    · have h : ∀ a b : D, (∀ x : ZMod 3, affineAction a x = affineAction b x) → a = b := by
        decide
      intro a b hab
      exact h a b (fun x => congrArg (fun p : S3 => p x) hab)
    · rw [DihedralGroup.card, Fintype.card_perm, ZMod.card]
      decide)

private lemma affine_inclusion : affineEquiv.symm.toMonoidHom.comp inclusion = rotationInclusion := by
  ext a
  apply affineEquiv.injective
  exact affineEquiv.apply_symm_apply (inclusion a)

private def signPower (m : ℕ) : D →* ℤ where
  toFun g := sign g ^ m
  map_one' := by simp
  map_mul' a b := by simp [mul_pow]

private lemma signPower_even {m : ℕ} (hm : Even m) (g : D) : signPower m g = 1 := by
  obtain ⟨k, rfl⟩ := hm
  change sign g ^ (k + k) = 1
  rw [← two_mul, pow_mul]
  have hg : sign g ^ 2 = 1 := by cases g <;> decide +revert
  simp [hg]

private def carryPower : (m : ℕ) → (Fin (2 * m) → D) → ℤ
  | 0, _ => 1
  | m + 1, xs => prependCocycle carry (signPower m) (carryPower m) xs

private lemma carryPower_cocycle (m : ℕ) :
    ∀ xs, coboundary (signPower m) (carryPower m) xs = 0 := by
  induction m with
  | zero => intro xs; simp [coboundary, signPower, carryPower]
  | succ m ih =>
    have hw : (⇑(signPower (m + 1)) : D → ℤ) = fun g => sign g * signPower m g := by
      funext g
      exact pow_succ' _ _
    change ∀ xs : Fin (2 * m + 2 + 1) → D,
      coboundary (signPower (m + 1)) (prependCocycle carry (signPower m) (carryPower m)) xs = 0
    rw [hw]
    exact prepend_cocycle sign (signPower m) carry carry_cocycle (carryPower m) ih

private lemma signPower_rotations (m : ℕ) (a b : C3) :
    signPower m (rotationInclusion a * rotationInclusion b) = 1 := by
  change (sign (r _ * r _)) ^ m = 1
  rw [r_mul_r]
  exact one_pow _

private lemma rotation_cons {n : ℕ} (a : C3) (xs : Fin n → C3) :
    rotationInclusion ∘ cons a xs = cons (rotationInclusion a) (rotationInclusion ∘ xs) := by
  funext j
  exact Fin.cases (by simp) (fun i => by simp) j

private lemma detection_carryPower (m : ℕ) :
    detection generator m (fun xs => carryPower m (rotationInclusion ∘ xs)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hp : pairSum (n := 2 * m) generator (fun xs => carryPower (m + 1) (rotationInclusion ∘ xs)) =
        (fun xs => carryPower m (rotationInclusion ∘ xs)) := by
      funext xs
      simp only [pairSum, rotation_cons, carryPower, prependCocycle, cons_zero, tail_cons]
      simp only [signPower_rotations, mul_one, ← Finset.sum_mul, carry_sum, one_mul]
    change detection generator m
        (pairSum (n := 2 * m) generator (fun xs => carryPower (m + 1) (rotationInclusion ∘ xs))) = 1
    rw [hp]
    exact ih

/- Right cosets of the rotations have representatives 1 and sr 0.
   Multiplying the representative for s by g gives the indicated rotation
   followed by the representative for nextCoset s g. -/
private def nextCoset (s : Bool) : D → Bool
  | r _ => s
  | sr _ => !s

private def cosetSign : Bool → ℤ
  | false => 1
  | true => -1

private def cosetCoordinate (s : Bool) : D → C3
  | r a => Multiplicative.ofAdd (if s then -a else a)
  | sr a => Multiplicative.ofAdd (if s then a else -a)

private lemma coset_carry :
    ∀ (s : Bool) (a b : D),
      carry (rotationInclusion (cosetCoordinate s a)) (rotationInclusion (cosetCoordinate (nextCoset s a) b)) =
        cosetSign s * carry a b := by
  decide

private lemma coset_pair_sign :
    ∀ (s : Bool) (a b : D), cosetSign (nextCoset (nextCoset s a) b) =
      cosetSign s * sign (a * b) := by
  decide

private def cosetTuple : (m : ℕ) → Bool → (Fin (2 * m) → D) → Fin (2 * m) → C3
  | 0, _, _ => Fin.elim0
  | m + 1, s, xs =>
    let a := xs 0
    let b := tail xs 0
    let s' := nextCoset s a
    cons (cosetCoordinate s a) (cons (cosetCoordinate s' b)
      (cosetTuple m (nextCoset s' b) (tail (tail xs))))

private lemma carryPower_cosetTuple (m : ℕ) (s : Bool) (xs : Fin (2 * m) → D) :
    carryPower m (rotationInclusion ∘ cosetTuple m s xs) = cosetSign s ^ m * carryPower m xs := by
  induction m generalizing s with
  | zero => simp [carryPower]
  | succ m ih =>
    simp only [cosetTuple, rotation_cons, carryPower, prependCocycle, cons_zero, tail_cons,
      signPower_rotations, mul_one, ih, coset_carry, coset_pair_sign, mul_pow, pow_succ]
    simp [signPower]
    ring

/-- The transfer cochain sums evaluations over the two initial coset representatives. -/
private def transfer (m : ℕ) (f : (Fin (2 * m) → C3) → ℤ) (xs : Fin (2 * m) → D) : ℤ :=
  f (cosetTuple m false xs) + f (cosetTuple m true xs)

private lemma transfer_carryPower (m : ℕ) (hm : Even m) :
    transfer m (fun xs => carryPower m (rotationInclusion ∘ xs)) = fun xs => 2 * carryPower m xs := by
  funext xs
  simp only [transfer, carryPower_cosetTuple]
  rcases hm with ⟨k, rfl⟩
  norm_num [cosetSign, ← two_mul, pow_mul]

private lemma coboundary_scale {G : Type*} [Mul G] (w : G → ℤ) {n : ℕ}
    (q : ℤ) (f : (Fin n → G) → ℤ) (xs : Fin (n + 1) → G) :
    coboundary w (fun ys => q * f ys) xs = q * coboundary w f xs := by
  unfold coboundary
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    ring

private lemma detection_scale {C : Type*} [Fintype C] (t : C)
    (m : ℕ) (q : ℤ) (f : (Fin (2 * m) → C) → ℤ) :
    detection t m (fun xs => q * f xs) = q * detection t m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hp : pairSum (n := 2 * m) t (fun xs => q * f xs) =
        fun xs => q * pairSum (n := 2 * m) t f xs := by
      funext xs
      simp [pairSum, Finset.mul_sum]
    change detection t m (pairSum (n := 2 * m) t (fun xs => q * f xs)) =
      q * detection t m (pairSum (n := 2 * m) t f)
    rw [hp, ih]

private lemma differential {G : Type} [Group G] {n : ℕ}
    (f : (Fin n → G) → ℤ) (xs : Fin (n + 1) → G) :
    inhomogeneousCochains.d (coefficients G) n f xs = coboundary (fun _ => 1) f xs := by
  simp [inhomogeneousCochains.d_hom_apply, coboundary]
  rfl

/-- Vanishing of a cohomology class makes its representative a coboundary. -/
private lemma of_class_zero {G : Type} [Group G] {n : ℕ}
    (z : groupCohomology.cocycles (coefficients G) (n + 1))
    (hz : groupCohomology.π (coefficients G) (n + 1) z = 0) :
    ∃ f : (Fin n → G) → ℤ,
      coboundary (fun _ => 1) f = groupCohomology.iCocycles (coefficients G) (n + 1) z := by
  let K := groupCohomology.inhomogeneousCochains (coefficients G)
  let S := ShortComplex.mk (K.toCycles n (n + 1)) (K.homologyπ (n + 1))
    (K.toCycles_comp_homologyπ n (n + 1))
  have hprev : (ComplexShape.up ℕ).prev (n + 1) = n :=
    ComplexShape.prev_eq' (ComplexShape.up ℕ) (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)
  have hex : S.Exact := S.exact_of_g_is_cokernel (K.homologyIsCokernel n (n + 1) hprev)
  obtain ⟨f, hf⟩ := (S.moduleCat_exact_iff.mp hex) z hz
  change K.toCycles n (n + 1) f = z at hf
  refine ⟨f, ?_⟩
  funext xs
  have hd : K.d n (n + 1) = inhomogeneousCochains.d (coefficients G) n :=
    groupCohomology.inhomogeneousCochains.d_def (coefficients G) n
  have he := congrArg (fun (φ : K.X n ⟶ K.X (n + 1)) => φ f) (K.toCycles_i (i := n) (j := n + 1))
  simp only [ModuleCat.comp_apply, hf, hd] at he
  exact (differential f xs).symm.trans (congrFun he.symm xs)

set_option maxHeartbeats 600000 in
private lemma cyclic_restriction_nonzero (m : ℕ) (hm : Even (m + 1)) :
    restriction rotationInclusion (2 * (m + 1)) ≠ 0 := by
  let n := 2 * m + 1 + 1
  let f := transfer (m + 1) (fun xs => carryPower (m + 1) (rotationInclusion ∘ xs))
  have hscale : f = (fun xs => 2 * carryPower (m + 1) xs) := transfer_carryPower (m + 1) hm
  have hd : inhomogeneousCochains.d (coefficients D) n f = 0 := by
    funext xs
    rw [differential, hscale]
    change coboundary (n := 2 * (m + 1)) (fun _ => 1) (fun ys => 2 * carryPower (m + 1) ys) xs = 0
    rw [coboundary_scale (fun _ => 1) 2 (carryPower (m + 1)) xs]
    have hw : (⇑(signPower (m + 1)) : D → ℤ) = fun _ => 1 := funext (signPower_even hm)
    have hc := carryPower_cocycle (m + 1) xs
    rw [hw] at hc
    rw [hc, mul_zero]
  let z : groupCohomology.cocycles (coefficients D) n :=
    groupCohomology.cocyclesMk (A := coefficients D) (n := n) f hd
  let zr : groupCohomology.cocycles (coefficients C3) n :=
    groupCohomology.cocyclesMap rotationInclusion (𝟙 (coefficients C3)) n z
  intro hz
  have hz' : groupCohomology.π (coefficients C3) n zr = 0 := by
    have he := groupCohomology.π_map_apply rotationInclusion (𝟙 (coefficients C3)) n z
    change restriction rotationInclusion n = 0 at hz
    change restriction rotationInclusion n (groupCohomology.π (coefficients D) n z) =
      groupCohomology.π (coefficients C3) n zr at he
    rw [hz] at he
    simpa using he.symm
  have hfun : groupCohomology.iCocycles (coefficients C3) n zr =
      fun xs => f (rotationInclusion ∘ xs) := by
    have he := congrArg (fun φ => φ z)
      (HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap rotationInclusion
        (𝟙 (coefficients C3))) n)
    change groupCohomology.iCocycles (coefficients C3) n zr =
      ((groupCohomology.cochainsMap rotationInclusion (𝟙 (coefficients C3))).f n)
        (groupCohomology.iCocycles (coefficients D) n z) at he
    have hi : groupCohomology.iCocycles (coefficients D) n z = f :=
      groupCohomology.iCocycles_mk (A := coefficients D) (n := n) f hd
    rw [hi] at he
    exact he
  obtain ⟨p, hp⟩ := of_class_zero (n := 2 * m + 1) zr hz'
  have hb := detection_boundary generator m p
  have ht : detection generator (m + 1) (groupCohomology.iCocycles (coefficients C3) n zr) = 2 := by
    rw [hfun, hscale]
    calc
      _ = 2 * detection generator (m + 1) (fun xs => carryPower (m + 1) (rotationInclusion ∘ xs)) :=
        detection_scale generator (m + 1) 2 _
      _ = 2 := by rw [detection_carryPower, mul_one]
  change coboundary (fun _ => 1) p = groupCohomology.iCocycles (coefficients C3) n zr at hp
  rw [hp, ht] at hb
  norm_num [show Fintype.card C3 = 3 by decide] at hb

private lemma restriction_comp {G H L : Type} [Group G] [Group H] [Group L]
    (f : H →* L) (g : G →* H) (n : ℕ) :
    restriction (f.comp g) n = restriction f n ≫ restriction g n := by
  exact groupCohomology.map_comp (A := coefficients L) (B := coefficients H)
    (C := coefficients G) f g (𝟙 _) (𝟙 _) n

end MO314446Proof

open OMA.S_mo_314446 MO314446Proof

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_314446.main := by
  intro k hk hz
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = 2 * k := ⟨2 * k - 1, by omega⟩
  have hdegree : 2 * (m + 1) = 4 * k := by omega
  have hc := cyclic_restriction_nonzero m (show Even (m + 1) from ⟨k, by omega⟩)
  apply hc
  rw [hdegree]
  calc
    restriction rotationInclusion (4 * k) =
        restriction (affineEquiv.symm.toMonoidHom.comp inclusion) (4 * k) := by
      rw [affine_inclusion]
    _ = restriction affineEquiv.symm.toMonoidHom (4 * k) ≫ restriction inclusion (4 * k) :=
      restriction_comp _ _ _
    _ = 0 := by simp [hz]
