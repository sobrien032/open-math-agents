import OMAStatements.S_mo_418665

namespace OMA.S_mo_418665

open MvPolynomial WithZero

private noncomputable def quartic {F : Type*} [Field F] (a b : F) : MvPolynomial (Fin 3) F :=
  X 0 ^ 4 + C a * X 1 ^ 4 - C b * X 2 ^ 4

private theorem quartic_homogeneous {F : Type*} [Field F] (a b : F) :
    (quartic a b).IsHomogeneous 4 :=
  ((isHomogeneous_X_pow (0 : Fin 3) 4).add (isHomogeneous_C_mul_X_pow a 1 4)).sub
    (isHomogeneous_C_mul_X_pow b 2 4)

private theorem quartic_map {F E : Type*} [Field F] [Field E] (f : F →+* E) (a b : F) :
    MvPolynomial.map f (quartic a b) = quartic (f a) (f b) := by
  simp [quartic]

private theorem ratFuncModelIsCurveFunctionField {K : Type*} [Field K] [Algebra ℂ K]
    (e : RatFunc ℂ ≃ₐ[ℂ] K) : IsComplexCurveFunctionField K := by
  let t := e RatFunc.X
  refine ⟨t, (isAlgebraic_algHom_iff e.toAlgHom e.injective).not.mpr RatFunc.transcendental_X, ?_⟩
  have hadj : IntermediateField.adjoin ℂ ({t} : Set K) = ⊤ := by
    rw [← show e.toAlgHom '' ({RatFunc.X} : Set (RatFunc ℂ)) = {t} by simp [t],
      ← IntermediateField.adjoin_map, RatFunc.adjoin_X]
    apply top_unique
    intro x _
    exact ⟨e.symm x, trivial, e.apply_symm_apply x⟩
  rw [hadj]
  exact Module.Finite.of_surjective (Algebra.linearMap (⊤ : IntermediateField ℂ K) K)
    (fun x => ⟨⟨x, trivial⟩, rfl⟩)

open Classical in
private theorem quartic_no_point (x : Fin 3 → RatFunc ℂ) (hx : x ≠ 0)
    (h : eval x (quartic RatFunc.X (RatFunc.X ^ 2)) = 0) : False := by
  let t : RatFunc ℂ := RatFunc.X
  let v := RatFunc.inftyValuation ℂ
  have ht : t ≠ 0 := RatFunc.X_ne_zero
  have hterm (j : ℕ) (a : RatFunc ℂ) (ha : a ≠ 0) :
      v (t ^ j * a ^ 4) = exp (j * 1 + 4 * a.intDegree : ℤ) := by
    have hv : v a = exp a.intDegree := RatFunc.inftyValuation_of_nonzero ℂ ha
    have hvt : v t = exp 1 := RatFunc.inftyValuation.X ℂ
    rw [map_mul, map_pow, map_pow, hvt, hv, exp_add, ← exp_nsmul, ← exp_nsmul]
    simp
  have hdistinct (i j : ℕ) (hij : i < j) (hj : j < 4) (a b : RatFunc ℂ)
      (hab : v (t ^ i * a ^ 4) = v (t ^ j * b ^ 4)) : a = 0 ∧ b = 0 := by
    by_cases ha : a = 0
    · have hb : v (t ^ j * b ^ 4) = 0 := by simpa [ha] using hab.symm
      exact ⟨ha, by simpa [ht] using hb⟩
    · by_cases hb : b = 0
      · have hzero : v (t ^ i * a ^ 4) = 0 := by simpa [hb] using hab
        simp [ht, ha] at hzero
      · rw [hterm i a ha, hterm j b hb, exp_inj, mul_one, mul_one] at hab
        omega
  have heq : t ^ 0 * x 0 ^ 4 + t ^ 1 * x 1 ^ 4 = t ^ 2 * x 2 ^ 4 := by
    simpa [quartic, t, sub_eq_zero] using h
  have hzero (h01 : x 0 = 0) (h11 : x 1 = 0) (h21 : x 2 = 0) : False := by
    apply hx
    funext i
    fin_cases i <;> assumption
  rcases lt_trichotomy (v (t ^ 0 * x 0 ^ 4)) (v (t ^ 1 * x 1 ^ 4)) with hlt | he | hgt
  · have h12 := v.map_add_eq_of_lt_right hlt
    rw [heq] at h12
    obtain ⟨h1, h2⟩ := hdistinct 1 2 (by decide) (by decide) _ _ h12.symm
    have h0 : x 0 = 0 := by simpa [h1, h2] using heq
    exact hzero h0 h1 h2
  · obtain ⟨h0, h1⟩ := hdistinct 0 1 (by decide) (by decide) _ _ he
    have h2 : x 2 = 0 := by simpa [h0, h1, ht] using heq.symm
    exact hzero h0 h1 h2
  · have h02 := v.map_add_eq_of_lt_left hgt
    rw [heq] at h02
    obtain ⟨h0, h2⟩ := hdistinct 0 2 (by decide) (by decide) _ _ h02.symm
    have h1 : x 1 = 0 := by simpa [h0, h2, ht] using heq
    exact hzero h0 h1 h2

end OMA.S_mo_418665
namespace OMA.S_mo_418665

open MvPolynomial

private theorem finrank_jacobianSpan_singleton {F : Type*} [Field F] {n : ℕ}
    (f : MvPolynomial (Fin n) F) (x : Fin n → F) (hx : eval x f = 0)
    (hn : (fun i => eval x (pderiv i f)) ≠ 0) :
    Module.finrank F (jacobianSpan (Ideal.span {f}) x) = 1 := by
  let g : Fin n → F := fun i => eval x (pderiv i f)
  have hspan : jacobianSpan (Ideal.span {f}) x = Submodule.span F {g} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      refine Submodule.mem_span_singleton.mpr ⟨eval x q, ?_⟩
      funext i
      simp [g, hx]
    · apply Submodule.span_le.mpr
      intro y hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      apply Submodule.subset_span
      exact ⟨f, Ideal.mem_span_singleton_self _, rfl⟩
  rw [hspan]
  exact finrank_span_singleton hn

private theorem quartic_gradient_ne_zero {F : Type*} [Field F] [CharZero F] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (x : Fin 3 → F) (hx : x ≠ 0) :
    (fun i => eval x (pderiv i (quartic a b))) ≠ 0 := by
  intro h
  apply hx
  funext i
  have hi := congrFun h i
  fin_cases i <;> simpa [quartic, pderiv_pow, pderiv_C_mul, pderiv_X, ha, hb] using hi

private theorem quartic_irreducible {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : Irreducible (quartic a b) := by
  classical
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (b / a) (by decide : 0 < (4 : ℕ))
  have hr₀ : r ≠ 0 := fun h => (div_ne_zero hb ha) (hr.symm.trans (by simp [h]))
  have hr₁ : a * r ^ 4 = b := by
    rw [mul_comm, hr, div_mul_cancel₀ _ ha]
  let R := MvPolynomial (Fin 1) F
  let z : R := X 0
  let d : R := C r * z
  let q : Polynomial R := Polynomial.X - Polynomial.C d
  let g : Polynomial R := Polynomial.C (C a) * Polynomial.X ^ 4 - Polynomial.C (C b * z ^ 4)
  let P : Ideal (Polynomial R) := Ideal.span {q}
  have hq : Prime q := Polynomial.prime_X_sub_C d
  have hP : P.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have hga : g.eval d = 0 := by
    have hz : C a * d ^ 4 = C b * z ^ 4 := by
      rw [show d = C r * z from rfl, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, hr₁]
    simpa [g, sub_eq_zero] using hz
  have hgp : q ∣ g := Polynomial.dvd_iff_isRoot.mpr hga
  have hgd : g.derivative.eval d ≠ 0 := by
    have hd : d ≠ 0 := mul_ne_zero (by simpa using hr₀) (MvPolynomial.X_ne_zero 0)
    have hdg : g.derivative = Polynomial.C (C a * 4) * Polynomial.X ^ 3 := by
      dsimp only [g]
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X_pow,
        Polynomial.derivative_C, sub_zero]
      rfl
    rw [hdg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero (mul_ne_zero (by simpa using ha) (by norm_num)) (pow_ne_zero _ hd)
  have hgp₂ : g ∉ P ^ 2 := by
    intro h
    change g ∈ Ideal.span {q} ^ 2 at h
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    obtain ⟨s, hs⟩ := h
    apply hgd
    have hqd : q.eval d = 0 := by
      dsimp only [q]
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
    rw [hs, pow_two, Polynomial.derivative_mul, Polynomial.derivative_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hqd, mul_zero, zero_mul, zero_add]
  let v : Polynomial (Polynomial R) := Polynomial.X ^ 4 + Polynomial.C g
  have hm : v.Monic := Polynomial.monic_X_pow_add_C _ (by decide)
  have hdeg : v.degree = 4 := Polynomial.degree_X_pow_add_C (by decide) _
  have hv : Irreducible v := by
    apply Polynomial.irreducible_of_eisenstein_criterion hP
    · rw [hm.leadingCoeff]
      exact hP.one_notMem
    · intro i hi
      rw [hdeg] at hi
      have hi4 : i ≠ 4 := by norm_cast at hi; omega
      by_cases hi0 : i = 0
      · subst i
        simpa [v, P, Ideal.mem_span_singleton, Polynomial.coeff_add] using hgp
      · simp [v, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, hi0, hi4]
    · rw [hdeg]; decide
    · simpa [v, Polynomial.coeff_add] using hgp₂
    · exact hm.isPrimitive
  let e := (MvPolynomial.finSuccEquiv F 2).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.finSuccEquiv F 1))
  have he : e (quartic a b) = v := by
    have hx0 : e (X 0) = Polynomial.X := by
      simp [e, MvPolynomial.finSuccEquiv_X_zero]
    have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    have h3 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    have hx1 : e (X 1) = Polynomial.C Polynomial.X := by
      simp only [e, h1, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ,
        Polynomial.coe_mapAlgEquiv, Polynomial.map_C]
      change Polynomial.C ((MvPolynomial.finSuccEquiv F 1) (X 0)) = _
      rw [MvPolynomial.finSuccEquiv_X_zero]
    have hx2 : e (X 2) = Polynomial.C (Polynomial.C z) := by
      simp only [e, h2, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ,
        Polynomial.coe_mapAlgEquiv, Polynomial.map_C, h3]
      change Polynomial.C ((MvPolynomial.finSuccEquiv F 1) (X (0 : Fin 1).succ)) = _
      rw [MvPolynomial.finSuccEquiv_X_succ]
    have hc (c : F) : e (C c) = Polynomial.C (Polynomial.C (C c)) := e.commutes c
    simp only [quartic, map_add, map_sub, map_mul, map_pow, hx0, hx1, hx2, hc]
    rw [← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
      ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul]
    dsimp only [v, g]
    rw [Polynomial.C_sub]
    ring
  exact Irreducible.of_map (f := e) (he.symm ▸ hv)

end OMA.S_mo_418665
namespace OMA.S_mo_418665

open MvPolynomial

/-- A degree-m monomial in three variables is determined by its first two exponents. -/
private noncomputable def exponentsEquiv (m : ℕ) :
    {a : Fin 3 →₀ ℕ // a.degree = m} ≃ (Σ i : Fin (m + 1), Fin (i.val + 1)) where
  toFun a :=
    ⟨⟨a.val 0 + a.val 1, by
        have ha := a.property
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at ha
        omega⟩, ⟨a.val 0, by change a.val 0 < a.val 0 + a.val 1 + 1; omega⟩⟩
  invFun p := ⟨Finsupp.equivFunOnFinite.symm ![p.2.val, p.1.val - p.2.val, m - p.1.val], by
    have hi := p.1.isLt
    have hj := p.2.isLt
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    change p.2.val + (p.1.val - p.2.val) + (m - p.1.val) = m
    omega⟩
  left_inv a := by
    have ha := a.property
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at ha
    apply Subtype.ext
    ext i
    fin_cases i <;> (simp; try omega)
  right_inv p := by
    obtain ⟨i, j⟩ := p
    have hi := i.isLt
    have hj := j.isLt
    have hij : j.val + (i.val - j.val) = i.val := by omega
    refine Sigma.ext (Fin.ext hij) ?_
    exact (Fin.heq_ext_iff (congrArg (· + 1) hij)).mpr rfl

private theorem twice_finrank_homogeneous {F : Type*} [Field F] (m : ℕ) :
    Module.finrank F (homogeneousSubmodule (Fin 3) F m) * 2 = (m + 1) * (m + 2) := by
  classical
  let E : Set (Fin 3 →₀ ℕ) := {a | a.degree = m}
  have hS : homogeneousSubmodule (Fin 3) F m = restrictSupport F E := by
    ext f
    rw [mem_homogeneousSubmodule, mem_restrictSupport_iff]
    simp [E, IsHomogeneous, IsWeightedHomogeneous, Finsupp.degree_eq_weight_one,
      Set.subset_def, mem_support_iff]
    exact ⟨fun h _ hd => h hd, fun h _ hd => h _ hd⟩
  let e : E ≃ (Σ i : Fin (m + 1), Fin (i.val + 1)) := exponentsEquiv m
  let _ : Fintype E := Fintype.ofEquiv _ e.symm
  rw [hS, Module.finrank_eq_card_basis (basisRestrictSupport F E),
    Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i + 1) (m + 1)]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.add_mul, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.cast_id]
  ring

private theorem hilbertFunction_singleton_add {F : Type*} [Field F] {n d : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) (hf₀ : f ≠ 0) (m : ℕ) :
    hilbertFunction (Ideal.span {f}) (d + m) +
      Module.finrank F (homogeneousSubmodule (Fin n) F m) =
      Module.finrank F (homogeneousSubmodule (Fin n) F (d + m)) := by
  classical
  let A := homogeneousSubmodule (Fin n) F
  let _ : GradedAlgebra A := MvPolynomial.gradedAlgebra
  let I : Ideal (MvPolynomial (Fin n) F) := Ideal.span {f}
  have hfA : f ∈ A d := hf
  let μ : A m →ₗ[F] A (d + m) :=
    { toFun := fun p => ⟨f * p.val, hf.mul p.property⟩
      map_add' := by intros; apply Subtype.ext; exact mul_add ..
      map_smul' := by intros; apply Subtype.ext; exact mul_smul_comm .. }
  let π := ((Ideal.Quotient.mkₐ F I).toLinearMap).domRestrict (A (d + m))
  have hμ : Function.Injective μ := by
    intro x y hxy
    apply Subtype.ext
    exact mul_left_cancel₀ hf₀ (congrArg Subtype.val hxy)
  have hker : π.ker = μ.range := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change Ideal.Quotient.mk I x.val = 0 ↔ ∃ y, μ y = x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
      refine ⟨DirectSum.decompose A y m, Subtype.ext ?_⟩
      change f * (DirectSum.decompose A y m : MvPolynomial (Fin n) F) = x.val
      rw [← DirectSum.coe_decompose_mul_add_of_left_mem A hfA, ← hy,
        DirectSum.decompose_coe, DirectSum.of_eq_same]
    · rintro ⟨y, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨y.val, rfl⟩
  have : Module.Finite F (A (d + m)) :=
    Module.Finite.iff_fg.mpr (weightedHomogeneousSubmodule_fg _ _ (by simp) _)
  have hrank := π.finrank_range_add_finrank_ker
  rw [hker, LinearMap.finrank_range_of_inj hμ, LinearMap.range_domRestrict] at hrank
  exact hrank

private theorem quartic_hilbertFunction {F : Type*} [Field F] {a b : F}
    (h : quartic a b ≠ 0) (m : ℕ) (hm : 4 ≤ m) :
    (hilbertFunction (Ideal.span {quartic a b}) m : ℤ) = 4 * (m : ℤ) + 1 - 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hdim := hilbertFunction_singleton_add (quartic_homogeneous a b) h k
  have h₁ := twice_finrank_homogeneous (F := F) (4 + k)
  have h₂ := twice_finrank_homogeneous (F := F) k
  zify at hdim h₁ h₂ ⊢
  nlinarith only [hdim, h₁, h₂]

end OMA.S_mo_418665
universe u

open OMA.S_mo_418665 in
private theorem disproofAtUniverse : ¬ (type_of% @OMA.S_mo_418665.main.{u}) := by
  intro h
  let K := ULift.{u} (RatFunc ℂ)
  let e : RatFunc ℂ ≃ₐ[ℂ] K := ULift.algEquiv.symm
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let t : K := e RatFunc.X
  let I : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {quartic t (t ^ 2)}
  have ht : t ≠ 0 := (map_ne_zero e).mpr RatFunc.X_ne_zero
  let f := algebraMap K (AlgebraicClosure K)
  have hbase : baseChangeIdeal I = Ideal.span {quartic (f t) (f (t ^ 2))} := by
    change I.map (MvPolynomial.map f) = _
    rw [show I = Ideal.span {quartic t (t ^ 2)} from rfl, Ideal.map_span,
      Set.image_singleton, quartic_map]
  have ha : f t ≠ 0 := (map_ne_zero f).mpr ht
  have hb : f (t ^ 2) ≠ 0 := (map_ne_zero f).mpr (pow_ne_zero _ ht)
  have hirr := quartic_irreducible ha hb
  have hne : quartic t (t ^ 2) ≠ 0 := by
    intro hz
    apply hirr.ne_zero
    rw [← quartic_map f, hz, map_zero]
  have hhom : homogeneousIdeal I := by
    let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 3) K) :=
      MvPolynomial.gradedAlgebra
    change I.IsHomogeneous _
    refine Ideal.homogeneous_span _ _ ?_
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ⟨4, quartic_homogeneous t (t ^ 2)⟩
  have hprime : (baseChangeIdeal I).IsPrime := by
    rw [hbase, Ideal.span_singleton_prime hirr.ne_zero]
    exact hirr.prime
  have hsm (x : Fin 3 → AlgebraicClosure K) (hx : x ≠ 0) (hz : coordZeros (baseChangeIdeal I) x) :
      Module.finrank (AlgebraicClosure K) (jacobianSpan (baseChangeIdeal I) x) + 2 = 3 := by
    rw [hbase] at hz ⊢
    rw [finrank_jacobianSpan_singleton _ _ (hz _ (Ideal.mem_span_singleton_self _))
      (quartic_gradient_ne_zero ha hb x hx)]
  obtain ⟨x, hx, hz⟩ := h K (ratFuncModelIsCurveFunctionField e) 3 I hhom hprime hsm
    ⟨4, 3, 4, by decide, by decide, fun m hm => quartic_hilbertFunction hne m hm⟩
  have hpoint := hz _ (Ideal.mem_span_singleton_self (quartic t (t ^ 2)))
  have hx' : e.symm ∘ x ≠ 0 := by
    intro h0
    apply hx
    funext i
    apply e.symm.injective
    simpa using congrFun h0 i
  apply quartic_no_point (e.symm ∘ x) hx'
  simpa [quartic, t, Function.comp_def] using congrArg e.symm hpoint

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418665.main) := disproofAtUniverse
