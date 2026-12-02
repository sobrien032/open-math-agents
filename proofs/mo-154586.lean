import OMAStatements.S_mo_154586

namespace OMA.S_mo_154586

noncomputable section

open Finsupp

private abbrev Series := MvPowerSeries (Fin 4) ℂ
private abbrev Plane := MvPowerSeries (Fin 2) ℂ
private abbrev Poly := MvPolynomial (Fin 4) ℂ

private abbrev v (i : Fin 4) : Series := MvPowerSeries.X i
private abbrev pvar (i : Fin 4) : Poly := MvPolynomial.X i

private def sub {m n : ℕ} (a : Fin m → MvPowerSeries (Fin n) ℂ)
    (h : ∀ i, (a i).constantCoeff = 0) :
    MvPowerSeries (Fin m) ℂ →ₐ[ℂ] MvPowerSeries (Fin n) ℂ :=
  MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero h)

@[simp] private theorem sub_X {m n : ℕ} (a : Fin m → MvPowerSeries (Fin n) ℂ)
    (h : ∀ i, (a i).constantCoeff = 0) (i : Fin m) :
    sub a h (MvPowerSeries.X i) = a i := MvPowerSeries.substAlgHom_X _ _

private theorem sub_comp {m n k : ℕ}
    {a : Fin m → MvPowerSeries (Fin n) ℂ} {b : Fin n → MvPowerSeries (Fin k) ℂ}
    {ha : ∀ i, (a i).constantCoeff = 0} {hb : ∀ i, (b i).constantCoeff = 0}
    {c : Fin m → MvPowerSeries (Fin k) ℂ} {hc : ∀ i, (c i).constantCoeff = 0}
    (h : ∀ i, sub b hb (a i) = c i) : (sub b hb).comp (sub a ha) = sub c hc := by
  ext1 f
  simp only [AlgHom.comp_apply, sub, MvPowerSeries.coe_substAlgHom]
  rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hb)]
  congr 1
  funext i
  simpa only [sub, MvPowerSeries.coe_substAlgHom] using h i

private theorem sub_id (n : ℕ) :
    sub (MvPowerSeries.X (σ := Fin n) (R := ℂ)) MvPowerSeries.constantCoeff_X =
      AlgHom.id ℂ _ := by
  ext1 f
  simp [sub, MvPowerSeries.subst_self]

private def valuesA : Fin 4 → Plane := ![0, 0, MvPowerSeries.X 0, MvPowerSeries.X 1]
private def valuesB : Fin 4 → Plane := ![(MvPowerSeries.X 1)^2, MvPowerSeries.X 0, 0,
  MvPowerSeries.X 1]
private def valuesSwap : Fin 4 → Series := ![v 3 ^ 2 - v 0, v 2, v 1, v 3]
private def valuesSection : Fin 2 → Series := ![v 2, v 3]

private theorem valuesA_zero (i : Fin 4) : (valuesA i).constantCoeff = 0 := by
  fin_cases i <;> simp [valuesA]

private theorem valuesB_zero (i : Fin 4) : (valuesB i).constantCoeff = 0 := by
  fin_cases i <;> simp [valuesB]

private def branchA := sub valuesA valuesA_zero
private def branchB := sub valuesB valuesB_zero
private def swap := sub valuesSwap (by intro i; fin_cases i <;> simp [valuesSwap])
private def sectionA := sub valuesSection (by intro i; fin_cases i <;> simp [valuesSection])

@[simp] private theorem branchA_X (i : Fin 4) : branchA (v i) = valuesA i := sub_X ..
@[simp] private theorem branchB_X (i : Fin 4) : branchB (v i) = valuesB i := sub_X ..
@[simp] private theorem swap_X (i : Fin 4) : swap (v i) = valuesSwap i := sub_X ..

private theorem branchA_comp_swap : branchA.comp swap = branchB := by
  unfold branchA swap branchB
  apply sub_comp
  intro i
  fin_cases i <;> simp [valuesA, valuesB, valuesSwap]

private theorem swap_involutive : Function.Involutive swap := by
  have hh : swap.comp swap = AlgHom.id ℂ _ := by
    rw [← sub_id 4]
    unfold swap
    apply sub_comp
    intro i
    fin_cases i <;> simp [valuesSwap]
  exact fun f => DFunLike.congr_fun hh f

private theorem branchA_surjective : Function.Surjective branchA := by
  have hh : branchA.comp sectionA = AlgHom.id ℂ _ := by
    rw [← sub_id 2]
    unfold branchA sectionA
    apply sub_comp
    intro i
    fin_cases i <;> simp [valuesSection, valuesA]
  exact fun f => ⟨sectionA f, DFunLike.congr_fun hh f⟩

private theorem branchB_surjective : Function.Surjective branchB := by
  rw [← branchA_comp_swap]
  exact branchA_surjective.comp swap_involutive.surjective

private def exponent (a b : ℕ) : Fin 2 →₀ ℕ := single 0 a + single 1 b

private theorem exponent_eq {a b c d : ℕ} (h : exponent a b = exponent c d) :
    a = c ∧ b = d := by
  constructor
  · simpa [exponent] using DFunLike.congr_fun h 0
  · simpa [exponent] using DFunLike.congr_fun h 1

private theorem prod_four (d : Fin 4 →₀ ℕ) (a : Fin 4 → Plane) :
    d.prod (fun i e ↦ a i ^ e) = a 0 ^ d 0 * a 1 ^ d 1 * a 2 ^ d 2 * a 3 ^ d 3 := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]

private theorem prod_A (d : Fin 4 →₀ ℕ) :
    d.prod (fun i e ↦ valuesA i ^ e) = if d 0 = 0 ∧ d 1 = 0 then
      MvPowerSeries.monomial (exponent (d 2) (d 3)) 1 else 0 := by
  rw [prod_four]
  by_cases h₀ : d 0 = 0 <;> by_cases h₁ : d 1 = 0 <;>
    simp [valuesA, h₀, h₁, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, exponent]

private theorem prod_B (d : Fin 4 →₀ ℕ) :
    d.prod (fun i e ↦ valuesB i ^ e) = if d 2 = 0 then
      MvPowerSeries.monomial (exponent (d 1) (2 * d 0 + d 3)) 1 else 0 := by
  rw [prod_four]
  by_cases h₂ : d 2 = 0
  · change ((MvPowerSeries.X (1 : Fin 2) : Plane) ^ 2) ^ d 0 *
        (MvPowerSeries.X (0 : Fin 2) : Plane) ^ d 1 * (0 : Plane) ^ d 2 *
        (MvPowerSeries.X (1 : Fin 2) : Plane) ^ d 3 = _
    rw [if_pos h₂, h₂, pow_zero, mul_one, ← pow_mul]
    simp only [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one, exponent]
    rw [add_comm (single 1 (2 * d 0)) (single 0 (d 1)), add_assoc, ← single_add]
  · simp [valuesB, h₂]

private theorem coeff_A (d : Fin 4 →₀ ℕ) (f : Series) (h₀ : d 0 = 0) (h₁ : d 1 = 0) :
    MvPowerSeries.coeff (exponent (d 2) (d 3)) (branchA f) = MvPowerSeries.coeff d f := by
  classical
  unfold branchA sub
  rw [MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero valuesA_zero) f,
    finsum_eq_single _ d]
  · simp only [prod_A, if_pos (And.intro h₀ h₁), MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
  · intro e he
    by_cases h : e 0 = 0 ∧ e 1 = 0
    · have hne : exponent (d 2) (d 3) ≠ exponent (e 2) (e 3) := by
        intro heq
        rcases exponent_eq heq with ⟨h₂, h₃⟩
        apply he
        ext i
        fin_cases i <;> simp_all
      simp only [prod_A, if_pos h, MvPowerSeries.coeff_monomial, if_neg hne, smul_zero]
    · simp only [prod_A, if_neg h, map_zero, smul_zero]

private theorem vanishes_A (f : Series) (hf : branchA f = 0) {d : Fin 4 →₀ ℕ}
    (h₀ : d 0 = 0) (h₁ : d 1 = 0) : MvPowerSeries.coeff d f = 0 := by
  rw [← coeff_A d f h₀ h₁, hf, map_zero]

private def primeA : Ideal Series := RingHom.ker branchA
private def primeB : Ideal Series := RingHom.ker branchB

private theorem primeA_prime : primeA.IsPrime := by
  let _ : IsDomain Plane := NoZeroDivisors.to_isDomain _
  exact RingHom.ker_isPrime branchA

private theorem primeB_prime : primeB.IsPrime := by
  let _ : IsDomain Plane := NoZeroDivisors.to_isDomain _
  exact RingHom.ker_isPrime branchB

private theorem primeA_span : primeA = Ideal.span {v 0, v 1} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro f hf
    change branchA f = 0 at hf
    let part : Series := fun d ↦ if d 0 = 0 then 0 else MvPowerSeries.coeff d f
    have hpart (d : Fin 4 →₀ ℕ) : MvPowerSeries.coeff d part =
        if d 0 = 0 then 0 else MvPowerSeries.coeff d f := rfl
    obtain ⟨a, ha⟩ : v 0 ∣ part := MvPowerSeries.X_dvd_iff.mpr (by simp +contextual [hpart])
    obtain ⟨b, hb⟩ : v 1 ∣ f - part := MvPowerSeries.X_dvd_iff.mpr (by
      intro d hd
      by_cases h₀ : d 0 = 0
      · simp [hpart, h₀, vanishes_A f hf h₀ hd]
      · simp [hpart, h₀])
    rw [Ideal.mem_span_pair]
    exact ⟨a, b, by rw [mul_comm a, mul_comm b, ← ha, ← hb]; abel⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl <;> simp [primeA, valuesA]

private theorem primeB_span : primeB = Ideal.span {v 0 - v 3 ^ 2, v 2} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro f hf
    have hs : swap f ∈ primeA := by
      change branchA (swap f) = 0
      change branchB f = 0 at hf
      rwa [← AlgHom.comp_apply, branchA_comp_swap]
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (primeA_span ▸ hs)
    refine Ideal.mem_span_pair.mpr ⟨-swap a, swap b, ?_⟩
    have hh := congrArg (fun f : Series => swap f) hab
    simp only [map_add, map_mul, swap_involutive f, swap_X, valuesSwap, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hh
    linear_combination hh
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl <;> simp [primeB, valuesB]

private def polyEquations : Fin 4 → Poly := ![pvar 0 * (pvar 0 - pvar 3 ^ 2),
  pvar 0 * pvar 2, pvar 1 * (pvar 0 - pvar 3 ^ 2), pvar 1 * pvar 2]

@[simp] private theorem polys_sub (p q : Poly) : ((p - q : Poly) : Series) = (p : Series) - q :=
  map_sub MvPolynomial.coeToMvPowerSeries.ringHom p q

private theorem poly_restricted (p : Poly) :
    (p : Series).IsRestricted (fun _ ↦ 1) := by
  classical
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [p.support.eventually_cofinite_notMem] with d hd
  simp [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hd]

private def exampleGerm : AnalyticGerm 4 4 where
  equations i := polyEquations i
  convergent i := ⟨1, zero_lt_one, poly_restricted (polyEquations i)⟩
  atOrigin i := by
    fin_cases i <;> simp [polyEquations]

private theorem equations_eq : Ideal.span (Set.range exampleGerm.equations) = primeA * primeB := by
  rw [primeA_span, primeB_span, Ideal.span_pair_mul_span_pair]
  congr 1
  have hh : exampleGerm.equations =
      ![v 0 * (v 0 - v 3 ^ 2), v 0 * v 2, v 1 * (v 0 - v 3 ^ 2), v 1 * v 2] := by
    funext i
    fin_cases i <;> simp [exampleGerm, polyEquations]
  rw [hh]
  ext f
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem completed_eq : exampleGerm.completedIdeal = primeA ⊓ primeB := by
  rw [AnalyticGerm.completedIdeal, equations_eq, Ideal.radical_mul,
    primeA_prime.radical, primeB_prime.radical]

private theorem minimal_cases {R : Type*} [CommRing R] {I A B P : Ideal R}
    (h : P ∈ I.minimalPrimes) (hA : A.IsPrime) (hB : B.IsPrime)
    (ha : I ≤ A) (hb : I ≤ B) (hm : A * B ≤ I) : P = A ∨ P = B := by
  rcases h.isPrime.mul_le.mp (hm.trans h.le) with hpa | hpb
  · exact Or.inl (le_antisymm (h.2 ⟨hA, ha⟩ hpa) hpa)
  · exact Or.inr (le_antisymm (h.2 ⟨hB, hb⟩ hpb) hpb)

private theorem component_dimension (P : Ideal Series) (hP : P ∈ exampleGerm.completedIdeal.minimalPrimes) :
    ringKrullDim (Series ⧸ P) = ringKrullDim Plane := by
  rw [completed_eq] at hP
  rcases minimal_cases hP primeA_prime primeB_prime inf_le_left inf_le_right
      (le_inf Ideal.mul_le_left Ideal.mul_le_right) with rfl | rfl
  · exact (RingHom.quotientKerEquivOfSurjective (f := branchA.toRingHom) branchA_surjective).ringKrullDim
  · exact (RingHom.quotientKerEquivOfSurjective (f := branchB.toRingHom) branchB_surjective).ringKrullDim

private theorem example_singular :
    ¬ ∃ d : ℕ, Nonempty ((Series ⧸ exampleGerm.completedIdeal) ≃+* MvPowerSeries (Fin d) ℂ) := by
  rw [completed_eq]
  rintro ⟨d, ⟨e⟩⟩
  let q := Ideal.Quotient.mk (primeA ⊓ primeB)
  have hprod : q (v 0 * v 2) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change branchA (v 0 * v 2) = 0 ∧ branchB (v 0 * v 2) = 0
    simp [valuesA, valuesB]
  rcases mul_eq_zero.mp (show e (q (v 0)) * e (q (v 2)) = 0 by
      simpa only [map_mul, map_zero] using congrArg e hprod) with h | h
  · have hx := Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h.trans (map_zero e).symm))
    have hB : (MvPowerSeries.X (1 : Fin 2) : Plane) ^ 2 = 0 := by
      simpa [primeB, valuesB] using (show v 0 ∈ primeB from hx.2)
    have hc := congrArg (MvPowerSeries.coeff (single 1 2)) hB
    simp [MvPowerSeries.X_pow_eq] at hc
  · have hz := Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h.trans (map_zero e).symm))
    have hA : (MvPowerSeries.X (0 : Fin 2) : Plane) = 0 := by
      simpa [primeA, valuesA] using (show v 2 ∈ primeA from hz.1)
    have hc := congrArg (MvPowerSeries.coeff (single 0 1)) hA
    simp at hc

private theorem degree_four (d : Fin 4 →₀ ℕ) : d.degree = d 0 + d 1 + d 2 + d 3 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]

-- A second monomial in the same substitution fiber either has smaller degree or
-- has zero x and y exponents. The order bound and the first branch exclude these cases.
private theorem vanishes_B_low (f : Series) (hfA : branchA f = 0) (hfB : branchB f = 0)
    (k : ℕ) (hmin : ∀ e : Fin 4 →₀ ℕ, e.degree < k → MvPowerSeries.coeff e f = 0)
    {d : Fin 4 →₀ ℕ} (hd : d.degree = k) (hd₂ : d 2 = 0)
    (hs : d 0 = 0 ∨ (d 0 = 1 ∧ d 1 = 0)) : MvPowerSeries.coeff d f = 0 := by
  classical
  have hsame : MvPowerSeries.coeff (exponent (d 1) (2 * d 0 + d 3)) (branchB f) =
      MvPowerSeries.coeff d f := by
    unfold branchB sub
    rw [MvPowerSeries.coe_substAlgHom,
      MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero valuesB_zero) f,
      finsum_eq_single _ d]
    · simp only [prod_B, if_pos hd₂, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
    · intro e he
      by_cases he₂ : e 2 = 0
      · by_cases heq : exponent (d 1) (2 * d 0 + d 3) = exponent (e 1) (2 * e 0 + e 3)
        · obtain ⟨h₁, hw⟩ := exponent_eq heq
          have h₀ : d 0 ≠ e 0 := by
            intro hx
            apply he
            have h₃ : d 3 = e 3 := by omega
            ext i
            fin_cases i <;> simp_all
          by_cases hlt : d 0 < e 0
          · have hedeg : e.degree < k := by rw [degree_four] at hd ⊢; omega
            simp [hmin e hedeg]
          · have hex : e 0 = 0 := by rcases hs with hs | ⟨hs, _⟩ <;> omega
            have hey : e 1 = 0 := by rcases hs with hs | ⟨_, hs⟩ <;> omega
            simp [vanishes_A f hfA hex hey]
        · simp only [prod_B, if_pos he₂, MvPowerSeries.coeff_monomial, if_neg heq, smul_zero]
      · simp only [prod_B, if_neg he₂, map_zero, smul_zero]
  rwa [hfB, map_zero, eq_comm] at hsame

private def cone : Ideal Poly := Ideal.span ((fun d : Fin 4 →₀ ℕ ↦ MvPolynomial.monomial d (1 : ℂ)) ''
  {single 0 1 + single 0 1, single 0 1 + single 2 1,
    single 1 1 + single 0 1, single 1 1 + single 2 1})

private theorem cone_mem_iff (p : Poly) : p ∈ cone ↔ ∀ d ∈ p.support,
    2 ≤ d 0 ∨ (0 < d 0 ∧ 0 < d 2) ∨ (0 < d 1 ∧ 0 < d 0) ∨ (0 < d 1 ∧ 0 < d 2) := by
  rw [cone, MvPolynomial.mem_ideal_span_monomial_image]
  apply forall₂_congr
  intro d _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_and_right, exists_or, exists_eq_left]
  have coords (e : Fin 4 →₀ ℕ) : e ≤ d ↔
      e 0 ≤ d 0 ∧ e 1 ≤ d 1 ∧ e 2 ≤ d 2 ∧ e 3 ≤ d 3 := by
    constructor
    · exact fun h ↦ ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h₀, h₁, h₂, h₃⟩ i
      fin_cases i <;> assumption
  simp [coords, Finsupp.add_apply]
  omega

private theorem tangent_le_cone : tangentIdeal exampleGerm.completedIdeal ≤ cone := by
  apply Ideal.span_le.mpr
  rintro p ⟨f, hf, k, hmin, hcoeff⟩
  rw [completed_eq] at hf
  change branchA f = 0 ∧ branchB f = 0 at hf
  apply (cone_mem_iff p).mpr
  intro d hd
  have hne := MvPolynomial.mem_support_iff.mp hd
  rw [hcoeff] at hne
  split_ifs at hne with hdeg <;> try contradiction
  by_contra! hc
  apply hne
  by_cases h₂ : d 2 = 0
  · apply vanishes_B_low f hf.1 hf.2 k hmin hdeg h₂
    rcases hc with ⟨h₀, _, h₁, _⟩
    omega
  · apply vanishes_A f hf.1
    · have hx := hc.2.1
      omega
    · have hy := hc.2.2.2
      omega

private theorem monomial_initial {d : Fin 4 →₀ ℕ} {g : Poly}
    (hm : ((MvPolynomial.monomial d 1 - g : Poly) : Series) ∈ exampleGerm.completedIdeal)
    (hg : ∀ e, e.degree ≤ d.degree → g.coeff e = 0) :
    MvPolynomial.monomial d 1 ∈ tangentIdeal exampleGerm.completedIdeal := by
  classical
  apply Ideal.subset_span
  refine ⟨_, hm, d.degree, ?_, ?_⟩
  · intro e he
    have hne : d ≠ e := by rintro rfl; exact (lt_irrefl _) he
    simp [MvPolynomial.coeff_coe, MvPowerSeries.coeff_monomial, hne.symm, hg e he.le]
  · intro e
    split_ifs with he
    · simp [MvPolynomial.coeff_coe, MvPowerSeries.coeff_monomial, eq_comm (a := d), hg e he.le]
    · have hne : d ≠ e := fun h ↦ he (congrArg Finsupp.degree h.symm)
      simp [MvPolynomial.coeff_monomial, hne]

private theorem equation_mem (i : Fin 4) : (polyEquations i : Series) ∈ exampleGerm.completedIdeal :=
  Ideal.le_radical (Ideal.subset_span (Set.mem_range_self i))

private theorem cubic_coeff (i : Fin 4) (d e : Fin 4 →₀ ℕ) (hd : d.degree = 2)
    (he : e.degree ≤ d.degree) : (pvar i * pvar 3 ^ 2).coeff e = 0 := by
  classical
  change (MvPolynomial.X i * MvPolynomial.X (3 : Fin 4) ^ 2 : Poly).coeff e = 0
  rw [MvPolynomial.X_pow_eq_monomial]
  change (MvPolynomial.monomial (single i 1) 1 * _ : Poly).coeff e = 0
  rw [MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
  have hne : single i 1 + single (3 : Fin 4) 2 ≠ e := by
    intro h
    have hh := congrArg Finsupp.degree h
    simp only [map_add, Finsupp.degree_single] at hh
    omega
  simp [hne]

private theorem cone_le_tangent : cone ≤ tangentIdeal exampleGerm.completedIdeal := by
  apply Ideal.span_le.mpr
  rintro p ⟨d, hd, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · apply monomial_initial (g := pvar 0 * pvar 3 ^ 2)
    · simpa [polyEquations, mul_sub, MvPolynomial.X, MvPolynomial.monomial_mul,
        MvPolynomial.X_pow_eq_monomial] using equation_mem 0
    · intro e he
      exact cubic_coeff 0 _ e (by simp [map_add]) he
  · apply monomial_initial (g := 0)
    · simpa [polyEquations, MvPolynomial.X, MvPolynomial.monomial_mul] using equation_mem 1
    · simp
  · apply monomial_initial (g := pvar 1 * pvar 3 ^ 2)
    · simpa [polyEquations, mul_sub, MvPolynomial.X, MvPolynomial.monomial_mul,
        MvPolynomial.X_pow_eq_monomial] using equation_mem 2
    · intro e he
      exact cubic_coeff 1 _ e (by simp [map_add]) he
  · apply monomial_initial (g := 0)
    · simpa [polyEquations, MvPolynomial.X, MvPolynomial.monomial_mul] using equation_mem 3
    · simp

private theorem tangent_eq : tangentIdeal exampleGerm.completedIdeal = cone :=
  le_antisymm tangent_le_cone cone_le_tangent

private def vars (s : Set (Fin 4)) : Ideal Poly := Ideal.span (MvPolynomial.X '' s)

private theorem vars_prime (s : Set (Fin 4)) : (vars s).IsPrime := by
  classical
  let e : {i : Fin 4 // i ∉ s} ↪ Fin 4 := ⟨Subtype.val, Subtype.val_injective⟩
  let f : Poly →ₐ[ℂ] MvPolynomial {i : Fin 4 // i ∉ s} ℂ :=
    MvPolynomial.killCompl e.injective
  have hker : vars s = RingHom.ker f := by
    ext p
    rw [vars, MvPolynomial.mem_ideal_span_X_image]
    change (∀ d ∈ p.support, ∃ i ∈ s, d i ≠ 0) ↔ f p = 0
    constructor
    · intro hp
      apply MvPolynomial.ext
      intro d
      rw [MvPolynomial.coeff_zero]
      change (MvPolynomial.killCompl e.injective p).coeff d = _
      rw [MvPolynomial.coeff_killCompl]
      apply MvPolynomial.notMem_support_iff.mp
      intro hd
      obtain ⟨i, his, hi⟩ := hp _ hd
      have hi' : i ∈ (d.mapDomain e).support := Finsupp.mem_support_iff.mpr hi
      rw [Finsupp.support_mapDomain_embedding, Finset.mem_map] at hi'
      obtain ⟨j, _, rfl⟩ := hi'
      exact j.2 his
    · intro hp d hd
      by_contra! h
      have hs : ↑d.support ⊆ Set.range e := by
        intro i hi
        have hn : i ∉ s := fun his ↦ Finsupp.mem_support_iff.mp hi (h i his)
        exact ⟨⟨i, hn⟩, rfl⟩
      obtain ⟨g, hg⟩ := (Finsupp.mem_range_embDomain_iff e d).mpr hs
      have hh := congrArg (MvPolynomial.coeff g) hp
      change (MvPolynomial.killCompl e.injective p).coeff g = _ at hh
      rw [MvPolynomial.coeff_killCompl, ← Finsupp.embDomain_eq_mapDomain, hg,
        MvPolynomial.coeff_zero] at hh
      exact MvPolynomial.mem_support_iff.mp hd hh
  rw [hker]
  exact RingHom.ker_isPrime f

private def coneP : Ideal Poly := vars {0, 1}
private def coneQ : Ideal Poly := vars {0, 2}
private def embedded : Ideal Poly := vars {0, 1, 2}

private theorem cone_product : cone = coneP * coneQ := by
  unfold cone coneP coneQ vars
  simp only [Set.image_insert_eq, Set.image_singleton]
  rw [Ideal.span_pair_mul_span_pair]
  simp [MvPolynomial.X, MvPolynomial.monomial_mul]

private theorem z_not_coneP : pvar 2 ∉ coneP := by
  intro h
  have hp := MvPolynomial.mem_ideal_span_X_image.mp h (single 2 1) (by simp [MvPolynomial.X])
  simp at hp

private theorem y_not_coneQ : pvar 1 ∉ coneQ := by
  intro h
  have hp := MvPolynomial.mem_ideal_span_X_image.mp h (single 1 1) (by simp [MvPolynomial.X])
  simp at hp

-- Multiplying by x shifts every monomial in the support by one in the x coordinate.
private theorem embedded_colon : (cone : Submodule Poly Poly).colon {pvar 0} = embedded := by
  ext p
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  change p * pvar 0 ∈ cone ↔ p ∈ vars {0, 1, 2}
  rw [cone_mem_iff, MvPolynomial.support_mul_X, vars, MvPolynomial.mem_ideal_span_X_image]
  have h₁ : (single (0 : Fin 4) (1 : ℕ)) 1 = 0 := by simp
  have h₂ : (single (0 : Fin 4) (1 : ℕ)) 2 = 0 := by simp
  simp only [Finset.forall_mem_map, addRightEmbedding_apply, Finsupp.add_apply, single_eq_same,
    h₁, h₂, add_zero, Set.mem_insert_iff, Set.mem_singleton_iff, or_and_right, exists_or, exists_eq_left]
  apply forall₂_congr
  intro d _
  omega

private theorem cone_embedded :
    ∃ P ∈ (cone : Submodule Poly Poly).associatedPrimes, P ∉ cone.minimalPrimes := by
  refine ⟨embedded, Submodule.isAssociatedPrime_def.mpr ⟨vars_prime _, pvar 0, ?_⟩, ?_⟩
  · rw [embedded_colon]
    exact (vars_prime {0, 1, 2}).radical.symm
  · intro h
    have hle : coneP ≤ embedded := Ideal.span_mono (Set.image_mono (by simp))
    have hP := h.2 ⟨vars_prime {0, 1}, by rw [cone_product]; exact Ideal.mul_le_left⟩ hle
    apply z_not_coneP
    exact hP (Ideal.subset_span ⟨2, by simp, rfl⟩)

private theorem cone_generically_reduced : ∀ P ∈ cone.minimalPrimes, ∀ f ∈ P,
    ∃ s ∉ P, s * f ∈ cone := by
  intro P hP f hf
  rw [cone_product] at hP ⊢
  rcases minimal_cases hP (vars_prime {0, 1}) (vars_prime {0, 2})
      Ideal.mul_le_left Ideal.mul_le_right le_rfl with rfl | rfl
  · refine ⟨pvar 2, z_not_coneP, ?_⟩
    rw [mul_comm (pvar 2) f]
    exact Ideal.mul_mem_mul hf (Ideal.subset_span ⟨2, by simp, rfl⟩)
  · exact ⟨pvar 1, y_not_coneQ, Ideal.mul_mem_mul (Ideal.subset_span ⟨1, by simp, rfl⟩) hf⟩

end

end OMA.S_mo_154586

open OMA.S_mo_154586 in
theorem OMA.solution : type_of% @OMA.S_mo_154586.main := by
  refine ⟨4, 4, exampleGerm, ?_, example_singular, ?_⟩
  · intro P hP Q hQ
    exact (component_dimension P hP).trans (component_dimension Q hQ).symm
  · rw [tangent_eq]
    exact ⟨cone_embedded, cone_generically_reduced⟩
