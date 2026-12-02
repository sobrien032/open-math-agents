import OMAStatements.S_mo_281211

namespace Mo281211

open MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K]

private noncomputable def surface : MvPolynomial (Fin 4) K :=
  X 0 ^ 3 - X 1 * X 3 ^ 2

private theorem surface_homogeneous : (surface (K := K)).IsHomogeneous 3 := by
  exact (isHomogeneous_X_pow 0 3).sub ((isHomogeneous_X K 1).mul (isHomogeneous_X_pow 3 2))

/-- Eisenstein in the variable `u`, with prime element `s` in the coefficient ring. -/
private theorem surface_prime : Prime (surface (K := K)) := by
  let R := MvPolynomial (Fin 3) K
  let a : R := X 0
  let b : R := X 2
  let f : Polynomial R := Polynomial.X ^ 3 - Polynomial.C (a * b ^ 2)
  have ha : Prime a := X_prime
  let P : Ideal R := Ideal.span {a}
  have hP : P.IsPrime := Ideal.isPrime_span_singleton_of_prime ha
  have hmonic : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hdeg : f.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C
  have heis : f.IsEisensteinAt P := by
    constructor
    · rw [hmonic.leadingCoeff]
      exact fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
    · intro j hj
      rw [hdeg] at hj
      have hj' : j ≠ 3 := by omega
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg hj',
        zero_sub]
      apply P.neg_mem
      rw [Polynomial.coeff_C]
      split
      · exact P.mul_mem_right _ (Ideal.mem_span_singleton_self a)
      · exact P.zero_mem
    · rw [show f.coeff 0 = -(a * b ^ 2) by
        simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero,
          if_neg (by decide : (0 : ℕ) ≠ 3), zero_sub]]
      rw [Ideal.neg_mem_iff]
      change a * b ^ 2 ∉ (Ideal.span {a}) ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro h
      obtain ⟨c, hc⟩ := h
      have hcancel : b ^ 2 = a * c := by
        apply mul_left_cancel₀ ha.ne_zero
        simpa [pow_two, mul_assoc] using hc
      have hab : a ∣ b ^ 2 := ⟨c, hcancel⟩
      obtain ⟨g, hg⟩ := ha.dvd_of_dvd_pow hab
      have he := congrArg (eval (![0, 0, 1] : Fin 3 → K)) hg
      simp [a, b] at he
  have hirr := heis.irreducible hP hmonic.isPrimitive (by omega)
  apply (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv K 3)).mp
  have hmap : MvPolynomial.finSuccEquiv K 3 (surface (K := K)) = f := by
    simp only [surface, f, a, b, map_sub, map_mul, map_pow, finSuccEquiv_X_zero,
      show (1 : Fin 4) = (0 : Fin 3).succ by decide, show (3 : Fin 4) = (2 : Fin 3).succ by decide,
      finSuccEquiv_X_succ]
  rw [hmap]
  exact hirr.prime

private theorem surface_singular : OMA.S_mo_281211.HasSingularPoint (surface (K := K)) := by
  refine ⟨![0, 1, 0, 0], ?_, ?_, ?_⟩
  · intro h
    simpa using congrFun h (1 : Fin 4)
  · simp [surface]
  · intro i
    fin_cases i <;> simp [surface, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]

/-- Homogeneous forms have a basis indexed by multisets of variable indices. -/
private theorem grade_finrank (r m : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin r) K m) = (r + m - 1).choose m := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let e := AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K)
    {s : Fin r →₀ ℕ | s.degree = m}
  let sym : Sym (Fin r) m ≃ ↑{s : Fin r →₀ ℕ | s.degree = m} := Sym.equivNatSum _ _
  rw [e.finrank_eq, Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne,
    ← Nat.card_congr sym, Sym.natCard_sym_eq_choose, Nat.card_fin]


open OMA.S_mo_281211

private noncomputable abbrev surfaceIdeal : Ideal (MvPolynomial (Fin 4) K) :=
  Ideal.span {surface}

private noncomputable def surfaceVariety : ProjectiveVariety K 3 := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := K)
  refine ⟨⟨surfaceIdeal, Ideal.homogeneous_span _ _ ?_⟩,
    Ideal.isPrime_span_singleton_of_prime surface_prime, ?_⟩
  · intro f hf
    have h : f = surface := hf
    subst f
    exact ⟨3, surface_homogeneous⟩
  · intro h
    have hX := h (HomogeneousIdeal.mem_irrelevant_of_mem _
      (show 0 < (1 : ℕ) by decide) (isHomogeneous_X K (1 : Fin 4)))
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hX
    have he := congrArg (eval (![0, 1, 0, 0] : Fin 4 → K)) hg
    simp [surface] at he

/-- In degree `3 + m`, the kernel of the quotient is multiplication by the cubic on degree `m`. -/
private theorem surface_hilbert (m : ℕ) :
    hilbertFunction (surfaceIdeal (K := K)) (3 + m) +
      (m + 3).choose 3 = (m + 6).choose 3 := by
  let G := homogeneousSubmodule (Fin 4) K
  let q := (Ideal.Quotient.mkₐ K (surfaceIdeal (K := K))).toLinearMap
  let f := q.comp (G (3 + m)).subtype
  let g : G m →ₗ[K] G (3 + m) :=
    ((LinearMap.mulLeft K (surface (K := K))).comp (G m).subtype).codRestrict _
      (fun y => surface_homogeneous.mul y.property)
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply mul_left_cancel₀ (surface_prime (K := K)).ne_zero
    exact congrArg Subtype.val hab
  have hker : LinearMap.ker f = LinearMap.range g := by
    ext y
    change Ideal.Quotient.mk _ y.val = 0 ↔ ∃ z : G m, g z = y
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hy
      refine ⟨⟨homogeneousComponent m z, homogeneousComponent_mem _ _⟩, Subtype.ext ?_⟩
      let : GradedAlgebra G := MvPolynomial.gradedAlgebra
      have he := DirectSum.coe_decompose_mul_add_of_left_mem G
        (a := surface) (b := z) (j := m) surface_homogeneous
      rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply,
        decomposition.decompose'_apply] at he
      rw [← hz, homogeneousComponent_eq_self y.property] at he
      exact he.symm
    · rintro ⟨z, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨z, rfl⟩
  have hrange : LinearMap.range f = (G (3 + m)).map q := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  let : Module.Finite K (G (3 + m)) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 4) K _)
  have hd := f.finrank_range_add_finrank_ker
  rw [hker, LinearMap.finrank_range_of_inj hg, hrange, grade_finrank, grade_finrank] at hd
  have ha : 4 + m - 1 = m + 3 := by omega
  have hb : 4 + (3 + m) - 1 = (3 + m) + 3 := by omega
  rw [ha, hb, Nat.choose_symm_add, Nat.choose_symm_add] at hd
  unfold hilbertFunction
  simpa only [show 3 + m + 3 = m + 6 by omega] using hd

private theorem choose_three (n : ℕ) :
    (6 : ℚ) * ((n + 3).choose 3 : ℚ) = (n + 1 : ℚ) * (n + 2) * (n + 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero,
    show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega] at h
  exact_mod_cast (show 6 * (n + 3).choose 3 = (n + 1) * (n + 2) * (n + 3) by
    simpa only [Nat.mul_assoc] using h.symm)

private theorem surface_dimension_degree :
    HasDimensionAndDegree (surfaceIdeal (K := K)) 2 3 := by
  let H : Polynomial ℚ :=
    Polynomial.C (3 / 2) * Polynomial.X ^ 2 + Polynomial.C (3 / 2) * Polynomial.X + 1
  have hdeg : H.natDegree = 2 := by
    simpa only [H, Polynomial.C_1] using
      (Polynomial.natDegree_quadratic (b := 3 / 2) (c := 1) (by norm_num : (3 / 2 : ℚ) ≠ 0))
  refine ⟨H, hdeg, ?_, Filter.eventually_atTop.2 ⟨3, ?_⟩⟩
  · rw [Polynomial.leadingCoeff, hdeg]
    norm_num [H, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := surface_hilbert (K := K) m
    have h' := congrArg (fun v : ℕ => (v : ℚ)) h
    push_cast at h'
    have ha := choose_three m
    have hb := choose_three (m + 3)
    rw [show m + 3 + 3 = m + 6 by omega] at hb
    simp only [H, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_ofNat]
    push_cast at hb
    linear_combination -h' + (1 / 6 : ℚ) * ha - (1 / 6 : ℚ) * hb

-- Ambient coordinates are ordered as u, s, t, v. Their exponents of z are 2, 0, 1, 3.
private def curveIndex : Fin 4 ≃ Fin 4 :=
  (Equiv.swap 0 2).trans (Equiv.swap 1 0)

private noncomputable def binaryCubic (j : Fin 4) : MvPolynomial (Fin 2) K :=
  X 0 ^ (3 - j.val) * X 1 ^ j.val

private noncomputable def curveMap : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval (binaryCubic ∘ curveIndex)

private theorem curveMap_X (i : Fin 4) :
    curveMap (X i : MvPolynomial (Fin 4) K) = binaryCubic (curveIndex i) :=
  aeval_X _ _

/-- The four coordinate forms span the binary cubics. -/
private theorem curve_grade_one :
    (homogeneousSubmodule (Fin 4) K 1).map (curveMap (K := K)).toLinearMap =
      homogeneousSubmodule (Fin 2) K 3 := by
  classical
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
  have hcomp : (curveMap (K := K)).toLinearMap ∘ X = binaryCubic ∘ curveIndex :=
    funext curveMap_X
  rw [hcomp]
  have hr : Set.range (binaryCubic (K := K) ∘ curveIndex) = Set.range (binaryCubic (K := K)) :=
    curveIndex.surjective.range_comp _
  rw [hr]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hj : 3 - j.val + j.val = 3 := Nat.sub_add_cancel (by omega)
    change (binaryCubic (K := K) j).IsHomogeneous 3
    simpa only [binaryCubic, hj] using (isHomogeneous_X_pow (R := K) (0 : Fin 2) (3 - j.val)).mul
      (isHomogeneous_X_pow (1 : Fin 2) j.val)
  · rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    have hs : e 0 + e 1 = 3 := by
      change e.degree = 3 at he
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using he
    let j : Fin 4 := ⟨e 1, by omega⟩
    have he' : e = Finsupp.single 0 (3 - j.val) + Finsupp.single 1 j.val := by
      ext i
      fin_cases i
      · simp [j]
        omega
      · simp [j]
    apply Submodule.subset_span
    refine ⟨j, ?_⟩
    change binaryCubic (K := K) j = monomial e 1
    rw [he', binaryCubic, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]

private theorem curve_grade (m : ℕ) :
    (homogeneousSubmodule (Fin 4) K m).map (curveMap (K := K)).toLinearMap =
      homogeneousSubmodule (Fin 2) K (3 * m) := by
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow, curve_grade_one,
    ← homogeneousSubmodule_one_pow (σ := Fin 2) (R := K) 3, ← pow_mul,
    homogeneousSubmodule_one_pow]

private noncomputable abbrev curveIdeal : Ideal (MvPolynomial (Fin 4) K) :=
  RingHom.ker (curveMap (K := K)).toRingHom

private theorem curve_component (f : MvPolynomial (Fin 4) K) (m : ℕ) :
    homogeneousComponent (3 * m) (curveMap f) = curveMap (homogeneousComponent m f) := by
  have hdegree (i : ℕ) : (curveMap (homogeneousComponent i f)).IsHomogeneous (3 * i) := by
    change _ ∈ homogeneousSubmodule (Fin 2) K (3 * i)
    rw [← curve_grade]
    exact Submodule.mem_map_of_mem (homogeneousComponent_mem _ _)
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, map_sum, Finset.sum_eq_single m]
  · exact homogeneousComponent_eq_self (hdegree m)
  · intro i _ hi
    rw [homogeneousComponent_of_mem (hdegree i), if_neg (by omega)]
  · intro hm
    have hz := homogeneousComponent_eq_zero (φ := f) (n := m) (by
      simp only [Finset.mem_range, not_lt] at hm
      omega)
    simp [hz]

private noncomputable def curveVariety : ProjectiveVariety K 3 := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := K)
  refine ⟨⟨curveIdeal, ?_⟩, RingHom.ker_isPrime (curveMap (K := K)).toRingHom, ?_⟩
  · intro m f hf
    change curveMap f = 0 at hf
    rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
    change curveMap (homogeneousComponent m f) = 0
    rw [← curve_component, hf, map_zero]
  · intro h
    have hX := h (HomogeneousIdeal.mem_irrelevant_of_mem _
      (show 0 < (1 : ℕ) by decide) (isHomogeneous_X K (1 : Fin 4)))
    change curveMap (X 1 : MvPolynomial (Fin 4) K) = 0 at hX
    have hi : curveIndex 1 = 0 := by decide
    simp [curveMap_X, hi, binaryCubic, X_ne_zero] at hX

/-- The quotient by the parametrization kernel identifies degree `m` with binary forms of degree `3m`. -/
private theorem curve_hilbert (m : ℕ) :
    hilbertFunction (curveIdeal (K := K)) m = 3 * m + 1 := by
  let ψ := Ideal.Quotient.liftₐ (curveIdeal (K := K)) curveMap (fun _ h => h)
  have hψ : Function.Injective ψ := by
    apply (injective_iff_map_eq_zero ψ).mpr
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    intro hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hψcomp : ψ.comp (Ideal.Quotient.mkₐ K (curveIdeal (K := K))) = curveMap :=
    Ideal.Quotient.liftₐ_comp _ _ _
  let S := homogeneousSubmodule (Fin 4) K m
  let T := S.map (Ideal.Quotient.mkₐ K (curveIdeal (K := K))).toLinearMap
  have hT : T.map ψ.toLinearMap = homogeneousSubmodule (Fin 2) K (3 * m) := by
    dsimp only [T]
    rw [← Submodule.map_comp, ← AlgHom.comp_toLinearMap, hψcomp, curve_grade]
  change Module.finrank K T = _
  calc
    _ = Module.finrank K (T.map ψ.toLinearMap) :=
      (Submodule.equivMapOfInjective ψ.toLinearMap hψ T).finrank_eq
    _ = _ := by
      rw [hT, grade_finrank, show 2 + 3 * m - 1 = 3 * m + 1 by omega,
        Nat.choose_symm_add, Nat.choose_one_right]

private theorem curve_dimension_degree :
    HasDimensionAndDegree (curveIdeal (K := K)) 1 3 := by
  let H : Polynomial ℚ := Polynomial.C 3 * Polynomial.X + 1
  have hdeg : H.natDegree = 1 := by
    simpa only [H, Polynomial.C_1] using
      (Polynomial.natDegree_linear (b := 1) (by norm_num : (3 : ℚ) ≠ 0))
  refine ⟨H, hdeg, ?_, Filter.Eventually.of_forall fun m => ?_⟩
  · rw [Polynomial.leadingCoeff, hdeg]
    norm_num [H, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
  · simp [H, curve_hilbert]

private theorem surface_le_curve : (surfaceIdeal (K := K)) ≤ curveIdeal := by
  rw [Ideal.span_singleton_le_iff_mem]
  change curveMap surface = 0
  have h0 : curveIndex 0 = 2 := by decide
  have h1 : curveIndex 1 = 0 := by decide
  have h3 : curveIndex 3 = 3 := by decide
  simp [surface, curveMap_X, h0, h1, h3, binaryCubic]
  ring

private theorem curve_no_linear_form (f : MvPolynomial (Fin 4) K)
    (hf : f.IsHomogeneous 1) (hzero : f ∈ curveIdeal) : f = 0 := by
  let S := homogeneousSubmodule (Fin 4) K 1
  let g := (curveMap (K := K)).toLinearMap.comp S.subtype
  let : Module.Finite K S := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 4) K _)
  have hrange : LinearMap.range g = homogeneousSubmodule (Fin 2) K 3 := by
    rw [LinearMap.range_comp, Submodule.range_subtype, curve_grade_one]
  have hd := g.finrank_range_add_finrank_ker
  rw [hrange, grade_finrank, grade_finrank] at hd
  have hk : Module.finrank K (LinearMap.ker g) = 0 := by
    change 4 + Module.finrank K (LinearMap.ker g) = 4 at hd
    omega
  have hker := Submodule.finrank_eq_zero.mp hk
  have hm : (⟨f, hf⟩ : S) ∈ LinearMap.ker g := hzero
  rw [hker, Submodule.mem_bot] at hm
  exact congrArg Subtype.val hm

private theorem surface_ne_curve : (surfaceIdeal (K := K)) ≠ curveIdeal := by
  intro h
  let g : MvPolynomial (Fin 4) K := X 2 ^ 2 - X 1 * X 0
  have hJ : g ∈ curveIdeal := by
    change curveMap g = 0
    have h0 : curveIndex 0 = 2 := by decide
    have h1 : curveIndex 1 = 0 := by decide
    have h2 : curveIndex 2 = 1 := by decide
    simp [g, curveMap_X, h0, h1, h2, binaryCubic]
    ring
  rw [← h] at hJ
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hJ
  have he := congrArg (eval (![0, 0, 1, 0] : Fin 4 → K)) hq
  simp [g, surface] at he

private theorem curve_not_linear_section :
    ¬ IsLinearSection (surfaceIdeal (K := K)) curveIdeal := by
  rintro ⟨L, hL, happ⟩
  have hbot : L = ⊥ := by
    apply le_bot_iff.mp
    intro f hf
    rw [Submodule.mem_bot]
    apply curve_no_linear_form f (hL hf)
    rw [← happ]
    apply Ideal.le_radical
    have hspan : Ideal.span (L : Set (MvPolynomial (Fin 4) K)) ≤
        surfaceIdeal ⊔ Ideal.span (L : Set (MvPolynomial (Fin 4) K)) := le_sup_right
    exact hspan (Ideal.subset_span hf)
  have hP := Ideal.isPrime_span_singleton_of_prime (surface_prime (K := K))
  have hs : (Ideal.span (L : Set (MvPolynomial (Fin 4) K))) = ⊥ := by
    rw [hbot]
    simp
  rw [hs, sup_bot_eq, hP.isRadical.radical] at happ
  exact surface_ne_curve happ

end Mo281211

theorem OMA.solution : type_of% @OMA.S_mo_281211.main := by
  classical
  refine ⟨ℂ, inferInstance, inferInstance, 3, 3, 1, by decide,
    Mo281211.surfaceVariety, Mo281211.curveVariety, ?_⟩
  exact ⟨⟨Mo281211.surface, Mo281211.surface_prime.ne_zero, Mo281211.surface_homogeneous,
    rfl, Mo281211.surface_singular⟩, Mo281211.surface_le_curve, Mo281211.surface_dimension_degree,
    Mo281211.curve_dimension_degree, Mo281211.curve_not_linear_section⟩
