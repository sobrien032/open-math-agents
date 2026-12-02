import OMAStatements.S_mo_403684

open scoped TensorProduct
namespace QuadDescent

open Polynomial
open Algebra.TensorProduct (includeLeft includeRight)

variable {k E A : Type*} [Field k] [Field E] [Algebra k E] [CommRing A] [Algebra k A]

private noncomputable def scaling (s : A →ₐ[k] A[X]) : A ⊗[k] E →ₐ[k] (A ⊗[k] E)[X] :=
  Algebra.TensorProduct.lift
    ((Polynomial.mapAlgHom (includeLeft : A →ₐ[k] A ⊗[k] E)).comp s)
    ((Polynomial.CAlgHom : (A ⊗[k] E) →ₐ[k] (A ⊗[k] E)[X]).comp includeRight)
    (fun _ _ ↦ Commute.all _ _)

private theorem scaling_tmul (s : A →ₐ[k] A[X]) (a : A) (e : E) :
    scaling s (a ⊗ₜ[k] e) =
      (s a).map (includeLeft : A →ₐ[k] A ⊗[k] E).toRingHom * C (1 ⊗ₜ[k] e) := by
  simp [scaling, Algebra.TensorProduct.lift_tmul]

private theorem coeff_descent {ι : Type*} (B : Module.Basis ι k E)
    (s : A →ₐ[k] A[X]) (z : A ⊗[k] E) (i : ι) (n : ℕ) :
    (B.baseChange A).repr ((scaling s z).coeff n) i =
      (s ((B.baseChange A).repr z i)).coeff n := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a e =>
    rw [scaling_tmul, coeff_mul_C, coeff_map]
    simp [Polynomial.coeff_smul]
  | add a b ha hb => simp [ha, hb]

private theorem scaling_eval_one (s : A →ₐ[k] A[X])
    (hs : ∀ a, (s a).eval 1 = a) (z : A ⊗[k] E) : (scaling s z).eval 1 = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a e =>
    rw [scaling_tmul, eval_mul, eval_C, eval_map, eval₂_at_one, hs]
    change (a ⊗ₜ[k] (1 : E)) * (1 ⊗ₜ[k] e) = _
    simp [Algebra.TensorProduct.tmul_mul_tmul]

private theorem scaling_eval_zero (s : A →ₐ[k] A[X])
    (hs : ∀ a, ∃ c : k, (s a).eval 0 = algebraMap k A c) (z : A ⊗[k] E) :
    ∃ e, (scaling s z).eval 0 = 1 ⊗ₜ[k] (e : E) := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by rw [map_add, eval_add, hu, hv, TensorProduct.tmul_add]⟩
  | tmul a e =>
    obtain ⟨c, hc⟩ := hs a
    refine ⟨c • e, ?_⟩
    rw [scaling_tmul, eval_mul, eval_C, eval_zero_map, hc]
    change ((algebraMap k A c) ⊗ₜ[k] (1 : E)) * (1 ⊗ₜ[k] e) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]

private theorem dvd_of_tmul_dvd [Nontrivial A] {a b : A}
    (h : (a ⊗ₜ[k] (1 : E)) ∣ (b ⊗ₜ[k] (1 : E))) : a ∣ b := by
  let B := Module.Basis.ofVectorSpace k E
  obtain ⟨i, hi⟩ : ∃ i, B.repr 1 i ≠ 0 := by
    by_contra! h0
    exact one_ne_zero (B.repr.injective (by ext j; simp [h0]))
  obtain ⟨q, hq⟩ := h
  change algebraMap A (A ⊗[k] E) b = algebraMap A (A ⊗[k] E) a * q at hq
  rw [← Algebra.smul_def] at hq
  have he := congrArg ((B.baseChange A).coord i) hq
  change (B.baseChange A).coord i (b ⊗ₜ[k] (1 : E)) =
    (B.baseChange A).coord i (a • q) at he
  simp only [Module.Basis.coord_apply, Module.Basis.baseChange_repr_tmul, map_smul] at he
  refine ⟨(B.repr 1 i)⁻¹ • (B.baseChange A).repr q i, ?_⟩
  have he' := congrArg ((B.repr 1 i)⁻¹ • ·) he
  simpa [smul_smul, hi, smul_mul_assoc, mul_smul_comm, smul_eq_mul] using he'

private theorem domain_of_tensor [IsDomain (A ⊗[k] E)] : IsDomain A := by
  exact Function.Injective.isDomain (algebraMap A (A ⊗[k] E))
    (Algebra.TensorProduct.includeLeft_injective (S := A) (algebraMap k E).injective)

-- Project an extension-field least common multiple onto a nonzero basis coordinate.
-- Comparison of degrees shows that this coordinate generates the same principal ideal.
private theorem ufd_of_tensor [IsDomain (A ⊗[k] E)] [UniqueFactorizationMonoid (A ⊗[k] E)]
    [IsNoetherianRing A] (s : A →ₐ[k] A[X])
    (h1 : ∀ a, (s a).eval 1 = a)
    (h0 : ∀ a, ∃ c : k, (s a).eval 0 = algebraMap k A c) : UniqueFactorizationMonoid A := by
  classical
  let : IsDomain A := domain_of_tensor (k := k) (E := E)
  let := UniqueFactorizationMonoid.toGCDMonoid (A ⊗[k] E)
  have dl : ∀ (a b : A), ∃ d, a ∣ d ∧ b ∣ d ∧ ∀ c, a ∣ c → b ∣ c → d ∣ c := by
    intro a b
    by_cases ha : a = 0
    · subst a
      exact ⟨0, dvd_rfl, dvd_zero _, fun _ h _ ↦ h⟩
    by_cases hb : b = 0
    · subst b
      exact ⟨0, dvd_zero _, dvd_rfl, fun _ _ h ↦ h⟩
    let f : A →+* A ⊗[k] E := algebraMap A _
    have hf : Function.Injective f :=
      Algebra.TensorProduct.includeLeft_injective (S := A) (algebraMap k E).injective
    let z := lcm (f a) (f b)
    have hz : z ≠ 0 := lcm_ne_zero_iff.mpr
      ⟨fun h ↦ ha (hf (by simpa [f] using h)), fun h ↦ hb (hf (by simpa [f] using h))⟩
    let B := Module.Basis.ofVectorSpace k E
    obtain ⟨i, hi⟩ : ∃ i, (B.baseChange A).repr z i ≠ 0 := by
      by_contra! h
      exact hz ((B.baseChange A).repr.injective (by ext j; simp [h]))
    let d := (B.baseChange A).repr z i
    have proj_dvd (x : A) (hx : f x ∣ z) : x ∣ d := by
      obtain ⟨u, hu⟩ := hx
      change z = algebraMap A (A ⊗[k] E) x * u at hu
      rw [← Algebra.smul_def] at hu
      have h := congrArg ((B.baseChange A).coord i) hu
      change (B.baseChange A).coord i z = (B.baseChange A).coord i (x • u) at h
      exact ⟨(B.baseChange A).repr u i, by simpa [d, Module.Basis.coord_apply, smul_eq_mul] using h⟩
    have had := proj_dvd a (dvd_lcm_left (f a) (f b))
    have hbd := proj_dvd b (dvd_lcm_right (f a) (f b))
    obtain ⟨u, hu⟩ := lcm_dvd (map_dvd f had) (map_dvd f hbd)
    have hfd : f d ≠ 0 := fun h ↦ hi (hf (by simpa [f] using h))
    have hdeg : (scaling s (f d)).natDegree ≤ (scaling s z).natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn
      have hc := coeff_descent B s z i n
      rw [coeff_eq_zero_of_natDegree_lt hn] at hc
      change (scaling s (d ⊗ₜ[k] (1 : E))).coeff n = 0
      simp [scaling_tmul, coeff_map, ← hc, d]
    have hnz (x : A ⊗[k] E) (hx : x ≠ 0) : scaling s x ≠ 0 :=
      fun h ↦ hx (by simpa [h] using (scaling_eval_one s h1 x).symm)
    have hnu : u ≠ 0 := fun h ↦ hfd (by simp [hu, h])
    have hdu : (scaling s u).natDegree = 0 := by
      rw [hu, map_mul, natDegree_mul (hnz z hz) (hnz u hnu)] at hdeg
      omega
    have hue : u = (scaling s u).eval 0 := by
      calc
        u = (scaling s u).eval 1 := (scaling_eval_one s h1 u).symm
        _ = (scaling s u).eval 0 := by rw [eq_C_of_natDegree_eq_zero hdu]; simp
    obtain ⟨e, he⟩ := scaling_eval_zero s h0 u
    have he0 : e ≠ 0 := fun h ↦ hnu (by rw [hue, he, h, TensorProduct.tmul_zero])
    have hui : IsUnit u := by
      rw [hue, he]
      exact (isUnit_iff_ne_zero.mpr he0).map (includeRight : E →ₐ[k] A ⊗[k] E)
    refine ⟨d, had, hbd, fun c hac hbc ↦ dvd_of_tmul_dvd (k := k) (E := E) ?_⟩
    change f d ∣ f c
    rw [hu]
    exact (IsUnit.mul_right_dvd hui).mpr (lcm_dvd (map_dvd f hac) (map_dvd f hbc))
  let := gcdMonoidOfExistsLCM (fun a b ↦ by
    obtain ⟨d, ha, hb, hd⟩ := dl a b
    exact ⟨d, fun c ↦ ⟨fun h ↦ hd c h.1 h.2, fun h ↦ ⟨ha.trans h, hb.trans h⟩⟩⟩)
  infer_instance

end QuadDescent


namespace QuadSplit

open Polynomial

private noncomputable def relation {A : Type*} [CommRing A] (f : A) : A[X][X] :=
  C X * X + C (C f)

private theorem relation_prime {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {f : A} (hf : f ≠ 0) : Prime (relation f) := by
  apply Irreducible.prime
  apply irreducible_C_mul_X_add_C X_ne_zero
  apply irreducible_X.isRelPrime_iff_not_dvd.mpr
  simpa [X_dvd_iff] using hf

private theorem prime_image_X {A : Type*} [CommRing A] [IsDomain A]
    {f : A} (hf : Prime f) (hx : (Ideal.Quotient.mk (Ideal.span {relation f})) (C X) ≠ 0) :
    Prime ((Ideal.Quotient.mk (Ideal.span {relation f})) (C X)) := by
  let e := Polynomial.mapRingHom (Polynomial.constantCoeff : A[X] →+* A)
  have he : Function.Surjective e := Polynomial.map_surjective _
    (fun a ↦ ⟨C a, by simp⟩)
  let J : Ideal A[X] := Ideal.span {C f}
  have hJ : J = (Ideal.span {f}).map Polynomial.C := by rw [Ideal.map_span, Set.image_singleton]
  let : (Ideal.span {f} : Ideal A).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  let : IsDomain (A ⧸ (Ideal.span {f} : Ideal A)) := Ideal.Quotient.isDomain _
  let : J.IsPrime := by
    rw [hJ, ← Ideal.mk_ker (I := (Ideal.span {f} : Ideal A)), ← Polynomial.ker_mapRingHom]
    exact RingHom.ker_isPrime _
  have hk : RingHom.ker e = Ideal.span {C (X : A[X])} := by
    rw [Polynomial.ker_mapRingHom, Polynomial.ker_constantCoeff, Ideal.map_span,
      Set.image_singleton]
  have hJ' : Ideal.map e (Ideal.span {relation f}) = J := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    simp [e, relation]
  have Le : Ideal.span {relation f} ≤ J.comap e := by
    rw [← Ideal.map_le_iff_le_comap, hJ']
  have hp : (J.comap e).IsPrime := Ideal.comap_isPrime e J
  have hm := Ideal.isPrime_map_quotientMk_of_isPrime Le
  rw [← hJ', Ideal.comap_map_of_surjective' e he, hk, Ideal.map_sup,
    Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Set.image_singleton] at hm
  exact (Ideal.span_singleton_prime hx).mp hm

-- Invert the first variable and solve the equation for the second.
set_option maxHeartbeats 500000 in
private noncomputable def ringEquiv_away {A : Type*} [CommRing A] (f : A)
    (L S : Type*) [CommRing L] [CommRing S]
    [alg : Algebra (A[X][X] ⧸ Ideal.span {relation f}) L] [Algebra A[X] S]
    [IsLocalization.Away ((Ideal.Quotient.mk (Ideal.span {relation f})) (C X)) L]
    [IsLocalization.Away (X : A[X]) S] : L ≃+* S := by
  let I : Ideal A[X][X] := Ideal.span {relation f}
  let T := A[X][X] ⧸ I
  let aS : A[X] →+* S := algebraMap A[X] S
  let aL := @algebraMap _ _ _ _ alg
  let q : A[X][X] →+* T := Ideal.Quotient.mk I
  let x := q (C X)
  have mul_inv_S : aS X * IsLocalization.Away.invSelf (S := S) (X : A[X]) = 1 :=
    IsLocalization.Away.mul_invSelf _
  let yS := -(IsLocalization.Away.invSelf (S := S) (X : A[X]) * aS (C f))
  let evalS := Polynomial.eval₂RingHom aS yS
  have hS : evalS (relation f) = 0 := by
    change Polynomial.eval₂ aS yS (relation f) = 0
    simp only [relation, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, yS]
    rw [mul_neg, ← mul_assoc, mul_inv_S, one_mul, neg_add_cancel]
  let toS : T →+* S := Ideal.Quotient.lift I evalS
    (fun _ h ↦ (Ideal.span_le.mpr (by simpa [RingHom.mem_ker] using hS) : I ≤ RingHom.ker evalS) h)
  have toS_q (p) : toS (q p) = evalS p := rfl
  have toS_x : toS x = aS X := by change evalS (C X) = _; simp [evalS]
  let F : L →+* S := IsLocalization.Away.lift (S := L) x (g := toS)
    (toS_x ▸ IsLocalization.Away.algebraMap_isUnit (S := S) (X : A[X]))
  have hf (a) : F (aL a) = toS a := IsLocalization.Away.lift_eq _ _ _
  let fromB : A[X] →+* L := aL.comp (q.comp C)
  have hBu : IsUnit (fromB X) := IsLocalization.Away.algebraMap_isUnit (S := L) x
  let G : S →+* L := IsLocalization.Away.lift (S := S) (X : A[X]) (g := fromB) hBu
  have hg (a) : G (aS a) = fromB a := IsLocalization.Away.lift_eq _ _ _
  have hGF : G.comp F = RingHom.id L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    apply RingHom.ext
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change G (F (aL (q p))) = aL (q p)
    rw [hf, toS_q]
    have hh : G.comp evalS = aL.comp q := by
      apply Polynomial.ringHom_ext
      · intro b
        change G (evalS (C b)) = aL (q (C b))
        simpa [evalS, fromB] using hg b
      · rw [RingHom.comp_apply, RingHom.comp_apply]
        have hy : evalS (X : A[X][X]) = yS := by simp [evalS]
        rw [hy]
        let r := aL.comp q
        have hr0 : r (relation f) = 0 := by
          change aL (q (relation f)) = 0
          rw [show q (relation f) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_singleton (relation f))), map_zero]
        have hr : aL x * aL (q X) + aL (q (C (C f))) = 0 := by
          change r (C X) * r X + r (C (C f)) = 0
          simpa only [relation, map_add, map_mul] using hr0
        have hm := congrArg G mul_inv_S
        simp only [map_mul, map_one, hg] at hm
        apply hBu.mul_left_cancel
        change fromB X * G yS = fromB X * aL (q X)
        rw [show fromB X * aL (q X) = -aL (q (C (C f))) from eq_neg_of_add_eq_zero_left hr]
        simp [yS, hg, ← mul_assoc, fromB]
        change aL (q (C X)) * G (IsLocalization.Away.invSelf (S := S) (X : A[X])) = 1 at hm
        rw [hm, one_mul]
    exact DFunLike.congr_fun hh p
  have hFG : F.comp G = RingHom.id S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : A[X]))
    apply RingHom.ext
    intro p
    change F (G (aS p)) = aS p
    rw [hg]
    change F (aL (q (C p))) = aS p
    simp [hf, toS_q, evalS]
  exact RingEquiv.ofRingHom F G hFG hGF

set_option maxHeartbeats 2000000 in
private theorem split_ufd {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [IsNoetherianRing A] {f : A} (hf : Prime f) :
    let I : Ideal A[X][X] := Ideal.span {relation f}
    IsDomain (A[X][X] ⧸ I) ∧ UniqueFactorizationMonoid (A[X][X] ⧸ I) := by
  classical
  intro I
  have hrel := relation_prime hf.ne_zero
  let : I.IsPrime := (Ideal.span_singleton_prime hrel.ne_zero).mpr hrel
  let : IsDomain (A[X][X] ⧸ I) := Ideal.Quotient.isDomain _
  have hx : Ideal.Quotient.mk I (C X) ≠ 0 := by
    intro h
    have hdiv : relation f ∣ (C X : A[X][X]) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hn := Polynomial.natDegree_le_of_dvd hdiv (C_ne_zero.mpr X_ne_zero)
    have hdeg : (relation f).natDegree = 1 := by
      unfold relation
      compute_degree!
    rw [hdeg, natDegree_C] at hn
    omega
  have hp := prime_image_X hf hx
  refine ⟨inferInstance, (UniqueFactorizationMonoid.iff_localizationAway_of_prime (R := A[X][X] ⧸ I) hp).mpr ?_⟩
  let L := Localization.Away (Ideal.Quotient.mk I (C X))
  let S := Localization.Away (X : A[X])
  have e : L ≃+* S := ringEquiv_away f L S
  exact e.symm.toMulEquiv.uniqueFactorizationMonoid
    (UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (X : A[X])) _)

end QuadSplit


open Matrix

namespace QuadCoords

open OMA.S_mo_403684 (quadraticPolynomial)

private theorem quad_diagonal {k ι : Type*} [CommRing k] [Fintype ι] [DecidableEq ι]
    (w : ι → k) :
    quadraticPolynomial (Matrix.diagonal w) = ∑ i, MvPolynomial.C (w i) * MvPolynomial.X i ^ 2 := by
  unfold quadraticPolynomial
  rw [Matrix.diagonal_map (map_zero _)]
  simp [dotProduct, mulVec_diagonal, pow_two, mul_comm, mul_assoc]

private theorem quad_map {k E ι : Type*} [CommRing k] [CommRing E] [Fintype ι]
    (f : k →+* E) (A : Matrix ι ι k) :
    MvPolynomial.map f (quadraticPolynomial A) = quadraticPolynomial (A.map f) := by
  simp [quadraticPolynomial, dotProduct, Matrix.mulVec, Matrix.map_apply, map_mul, map_sum]

private noncomputable def sub {k ι κ : Type*} [CommRing k] [Fintype κ]
    (P : Matrix ι κ k) : MvPolynomial ι k →ₐ[k] MvPolynomial κ k :=
  MvPolynomial.aeval (P.map MvPolynomial.C *ᵥ MvPolynomial.X)

private theorem sub_X {k ι κ : Type*} [CommRing k] [Fintype κ]
    (P : Matrix ι κ k) (i : ι) : sub P (MvPolynomial.X i) =
      (P.map MvPolynomial.C *ᵥ MvPolynomial.X) i := by
  simp [sub]

private theorem sub_mulVec {k ι κ ε : Type*} [CommRing k] [Fintype κ] [Fintype ε]
    (Q : Matrix κ ε k) (P : Matrix ι κ k) (i : ι) :
    sub Q ((P.map MvPolynomial.C *ᵥ MvPolynomial.X) i) =
      ((P * Q).map MvPolynomial.C *ᵥ MvPolynomial.X) i := by
  rw [Matrix.map_mul (f := MvPolynomial.C), ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply, sub_X]

private noncomputable def change {k ι κ : Type*} [CommRing k] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (P : Matrix ι κ k) (Q : Matrix κ ι k)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) : MvPolynomial ι k ≃ₐ[k] MvPolynomial κ k :=
  AlgEquiv.ofAlgHom (sub P) (sub Q)
    (by ext i; simp [sub_X, sub_mulVec, hQP, Matrix.map_one _ (map_zero MvPolynomial.C) (map_one MvPolynomial.C)])
    (by ext i; simp [sub_X, sub_mulVec, hPQ, Matrix.map_one _ (map_zero MvPolynomial.C) (map_one MvPolynomial.C)])

private theorem sub_quad {k ι κ : Type*} [CommRing k] [Fintype ι] [Fintype κ]
    (P : Matrix ι κ k) (A : Matrix ι ι k) :
    sub P (quadraticPolynomial A) = quadraticPolynomial (Pᵀ * A * P) := by
  classical
  let X : κ → MvPolynomial κ k := MvPolynomial.X
  let p := P.map (MvPolynomial.C : k →+* MvPolynomial κ k)
  let a := A.map (MvPolynomial.C : k →+* MvPolynomial κ k)
  have h : sub P (quadraticPolynomial A) = (p *ᵥ X) ⬝ᵥ a *ᵥ (p *ᵥ X) := by
    simp [quadraticPolynomial, dotProduct, Matrix.mulVec, Matrix.map_apply, sub_X, X, p, a]
  rw [h, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mul_assoc]
  simp only [quadraticPolynomial, Matrix.map_mul (f := MvPolynomial.C), Matrix.transpose_map]
  rfl

set_option maxHeartbeats 2000000 in
private theorem diagonalize {k ι κ : Type*} [Field k] [Invertible (2 : k)]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (hcard : Fintype.card κ = Fintype.card ι) (A : Matrix ι ι k)
    (hs : A.IsSymm) (hd : A.det ≠ 0) :
    ∃ (w : κ → k), (∀ i, w i ≠ 0) ∧ ∃ e : MvPolynomial ι k ≃ₐ[k] MvPolynomial κ k,
      e (quadraticPolynomial A) = ∑ i, MvPolynomial.C (w i) * MvPolynomial.X i ^ 2 := by
  classical
  let B := A.toBilin'
  have hB : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hs
  have hBd : B.Nondegenerate := (Matrix.nondegenerate_iff_det_ne_zero.mpr hd).toBilin'
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) (LinearMap.BilinForm.isSymm_iff.mp hB)
  let e : Fin (Module.finrank k (ι → k)) ≃ κ := Fintype.equivOfCardEq (by
    simpa [Module.finrank_fintype_fun_eq_card] using hcard.symm)
  let c := b.reindex e
  have hc (i j : κ) (hij : i ≠ j) : B (c i) (c j) = 0 := by
    have hdij : e.symm i ≠ e.symm j := fun h ↦ hij (e.symm.injective h)
    have ho : B (b (e.symm i)) (b (e.symm j)) = 0 := @hb (e.symm i) (e.symm j) hdij
    simpa [c, Module.Basis.reindex_apply] using ho
  let w : κ → k := fun i ↦ B (c i) (c i)
  let t := c.equivFun.symm
  let P := LinearMap.toMatrix' (t : (κ → k) →ₗ[k] (ι → k))
  let Q := LinearMap.toMatrix' (t.symm : (ι → k) →ₗ[k] (κ → k))
  have hpq : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
    exact LinearMap.toMatrix'_id
  have hqp : Q * P = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
    exact LinearMap.toMatrix'_id
  have hw (i : κ) : w i ≠ 0 := by
    intro hi
    have hz : B (c i) = 0 := by
      apply c.ext
      intro j
      by_cases hh : i = j
      · subst j
        exact hi
      · exact hc i j hh
    exact c.ne_zero i (hBd.1 (c i) (fun v ↦ by rw [hz]; rfl))
  refine ⟨w, hw, change P Q hpq hqp, ?_⟩
  change sub P (quadraticPolynomial A) = _
  rw [sub_quad, ← quad_diagonal]
  congr 1
  have H := Matrix.toBilin'_comp A P P
  have ht (i : κ) : P.toLin' (Pi.single i 1) = c i := by
    rw [Matrix.toLin'_toMatrix']
    exact Basis.equivFun_symm_single c i
  ext i j
  have L := congrArg (fun B' : LinearMap.BilinForm k (κ → k) ↦
    B' (Pi.single i 1) (Pi.single j 1)) H
  simp only [LinearMap.BilinForm.comp_apply, ht, Matrix.toBilin'_single] at L
  rw [← L]
  by_cases h : i = j
  · subst j
    simp [w, B]
  · simpa [Matrix.diagonal_apply_ne _ h] using hc i j h

end QuadCoords


namespace QuadPair

open MvPolynomial

private abbrev Two (σ : Type*) := Option (Option σ)

private noncomputable def diagonalPoly {k σ : Type*} [CommRing k] [Fintype σ] (w : σ → k) :
    MvPolynomial σ k :=
  ∑ i, C (w i) * X i ^ 2

private noncomputable def pairMap {k σ : Type*} [Field k] (r s : k) :
    Two σ → MvPolynomial (Two σ) k
  | none => C r * X none + C s * X (some none)
  | some none => C r * X none - C s * X (some none)
  | some (some i) => X (some (some i))

private noncomputable def pairInv {k σ : Type*} [Field k] (r s : k) :
    Two σ → MvPolynomial (Two σ) k
  | none => C ((2 * r)⁻¹) * (X none + X (some none))
  | some none => C ((2 * s)⁻¹) * (X none - X (some none))
  | some (some i) => X (some (some i))

private noncomputable def pairEquiv {k σ : Type*} [Field k] (r s : k)
    (h2 : (2 : k) ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    MvPolynomial (Two σ) k ≃ₐ[k] MvPolynomial (Two σ) k := by
  let f := aeval (R := k) (pairMap (σ := σ) r s)
  let g := aeval (R := k) (pairInv (σ := σ) r s)
  have hnat : (2 : MvPolynomial (Two σ) k) = C (2 : k) :=
    (map_ofNat (C (σ := Two σ)) 2).symm
  have hr' : C ((2 * r)⁻¹) * (2 * C r) = (1 : MvPolynomial (Two σ) k) := by
    rw [hnat, ← map_mul, ← map_mul, inv_mul_cancel₀ (mul_ne_zero h2 hr), map_one]
  have hs' : C ((2 * s)⁻¹) * (2 * C s) = (1 : MvPolynomial (Two σ) k) := by
    rw [hnat, ← map_mul, ← map_mul, inv_mul_cancel₀ (mul_ne_zero h2 hs), map_one]
  have hhalf (t : k) (ht : t ≠ 0) :
      (C t : MvPolynomial (Two σ) k) * C ((2 * t)⁻¹) = C (2⁻¹ : k) := by
    rw [← map_mul, mul_inv, ← mul_assoc, mul_comm t, mul_assoc, mul_inv_cancel₀ ht, mul_one]
  have hd : C (2⁻¹ : k) + C (2⁻¹ : k) = (1 : MvPolynomial (Two σ) k) := by
    rw [← map_add, ← two_mul, mul_inv_cancel₀ h2, map_one]
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    rcases i with _ | (_ | i)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, aeval_X, pairMap, pairInv,
        map_mul, map_add, aeval_C, MvPolynomial.algebraMap_eq]
      rw [show C r * X none + C s * X (some none) + (C r * X none - C s * X (some none)) =
        (2 * C r) * X (σ := Two σ) none by ring, ← mul_assoc, hr', one_mul]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, aeval_X, pairMap, pairInv,
        map_mul, map_sub, aeval_C, MvPolynomial.algebraMap_eq]
      rw [show C r * X none + C s * X (some none) - (C r * X none - C s * X (some none)) =
        (2 * C s) * X (σ := Two σ) (some none) by ring, ← mul_assoc, hs', one_mul]
    · simp [f, g, pairMap, pairInv]
  · apply MvPolynomial.algHom_ext
    intro i
    rcases i with _ | (_ | i)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, aeval_X, pairMap, pairInv,
        map_mul, map_add, aeval_C, MvPolynomial.algebraMap_eq, ← mul_assoc, hhalf r hr, hhalf s hs]
      rw [← mul_add, add_add_sub_cancel, mul_add, ← add_mul, hd, one_mul]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, aeval_X, pairMap, pairInv,
        map_mul, map_sub, aeval_C, MvPolynomial.algebraMap_eq, ← mul_assoc, hhalf r hr, hhalf s hs]
      rw [← mul_sub, add_sub_sub_cancel, mul_add, ← add_mul, hd, one_mul]
    · simp [f, g, pairMap, pairInv]

private theorem pairEquiv_apply {k σ : Type*} [Field k] (r s : k)
    (h2 : (2 : k) ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (p : MvPolynomial (Two σ) k) :
    pairEquiv r s h2 hr hs p = MvPolynomial.aeval (R := k) (pairMap r s) p := rfl

private noncomputable def extractPair {k σ : Type*} [CommRing k] :
    MvPolynomial (Two σ) k ≃ₐ[k] Polynomial (Polynomial (MvPolynomial σ k)) :=
  (MvPolynomial.optionEquivLeft k (Option σ)).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.optionEquivLeft k σ))

private theorem extractPair_X_none {k σ : Type*} [CommRing k] :
    extractPair (k := k) (σ := σ) (X none) = Polynomial.X := by
  simp [extractPair, optionEquivLeft_X_none]

private theorem extractPair_X_some_none {k σ : Type*} [CommRing k] :
    extractPair (k := k) (σ := σ) (X (some none)) = Polynomial.C Polynomial.X := by
  simp [extractPair, optionEquivLeft_X_some, optionEquivLeft_X_none]

private theorem extractPair_X_some_some {k σ : Type*} [CommRing k] (i : σ) :
    extractPair (k := k) (σ := σ) (X (some (some i))) =
      Polynomial.C (Polynomial.C (X i)) := by
  simp [extractPair, optionEquivLeft_X_some]

private theorem extractPair_C {k σ : Type*} [CommRing k] (c : k) :
    extractPair (σ := σ) (C c) = Polynomial.C (Polynomial.C (C c)) := by
  simp [extractPair, optionEquivLeft_C]

private noncomputable def pairPoly {k σ : Type*} [Field k] [Fintype σ] (w : Two σ → k) :
    MvPolynomial (Two σ) k :=
  X (some none) * X none + ∑ i : σ, C (w (some (some i))) * X (some (some i)) ^ 2

private theorem aeval_pairPoly {k σ : Type*} [Field k] [Fintype σ] (w : Two σ → k)
    (r s : k) (hr : r ^ 2 = w none) (hs : s ^ 2 = -w (some none)) :
    aeval (R := k) (pairMap r s) (pairPoly w) = diagonalPoly w := by
  simp only [pairPoly, diagonalPoly, Fintype.sum_option, map_add, map_mul, map_sum, map_pow,
    aeval_C, MvPolynomial.algebraMap_eq, aeval_X, pairMap]
  have hr' : (C r : MvPolynomial (Two σ) k) ^ 2 = C (w none) := by rw [← map_pow, hr]
  have hs' : C (w (some none)) = -(C s : MvPolynomial (Two σ) k) ^ 2 := by
    rw [← map_pow, hs, map_neg, neg_neg]
  rw [← hr', hs']
  ring

private theorem extractPair_pairPoly {k σ : Type*} [Field k] [Fintype σ] (w : Two σ → k) :
    extractPair (pairPoly w) =
      Polynomial.C Polynomial.X * Polynomial.X +
        Polynomial.C (Polynomial.C (diagonalPoly (fun i ↦ w (some (some i))))) := by
  simp only [pairPoly, diagonalPoly, map_add, map_mul, map_sum, map_pow, extractPair_X_none,
    extractPair_C, extractPair_X_some_none, extractPair_X_some_some]

private theorem splitPair {k σ : Type*} [Field k] [IsAlgClosed k] [Fintype σ]
    (w : Two σ → k) (hw : ∀ i, w i ≠ 0) (h2 : (2 : k) ≠ 0) :
    ∃ e : MvPolynomial (Two σ) k ≃ₐ[k] Polynomial (Polynomial (MvPolynomial σ k)),
      e (diagonalPoly w) =
        Polynomial.C Polynomial.X * Polynomial.X +
          Polynomial.C (Polynomial.C (diagonalPoly (fun i ↦ w (some (some i))))) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (w none) zero_lt_two
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-w (some none)) zero_lt_two
  have hr0 : r ≠ 0 := fun h ↦ hw none (by simpa [h] using hr.symm)
  have hs0 : s ≠ 0 := fun h ↦ hw (some none) (by simpa [h] using hs.symm)
  let p := pairEquiv (σ := σ) r s h2 hr0 hs0
  have hp : p (pairPoly w) = diagonalPoly w :=
    (pairEquiv_apply r s h2 hr0 hs0 _).trans (aeval_pairPoly w r s hr hs)
  exact ⟨p.symm.trans extractPair, (congrArg extractPair (p.symm_apply_eq.mpr hp.symm)).trans
    (extractPair_pairPoly w)⟩

private theorem diagonalPoly_ne_zero {k σ : Type*} [Field k] [Fintype σ] [Nonempty σ]
    (w : σ → k) (hw : ∀ i, w i ≠ 0) : diagonalPoly w ≠ 0 := by
  classical
  obtain ⟨j⟩ := (inferInstance : Nonempty σ)
  intro h
  have hz := congrArg (MvPolynomial.coeff (Finsupp.single j 2)) h
  simp only [diagonalPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hz
  rw [Finset.sum_eq_single j] at hz
  · exact hw j (by simpa [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_C_mul] using hz)
  · intro i _ hij
    have hne : Finsupp.single i (2 : ℕ) ≠ Finsupp.single j 2 := by
      intro h'
      have hh := congrArg (fun d : σ →₀ ℕ ↦ d i) h'
      simp [Finsupp.single_eq_of_ne hij] at hh
    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_C_mul, hne]
  · simp

end QuadPair

open scoped TensorProduct

namespace QuadProof

open Matrix
open OMA.S_mo_403684 (quadraticPolynomial CoordinateRing)

private theorem prime_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) {a : A} (ha : Prime (f a)) : Prime a :=
  comap_prime f f.symm (fun x ↦ f.symm_apply_apply x) ha

set_option maxHeartbeats 1500000 in
private theorem split_over_closed {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (h2 : (2 : k) ≠ 0) (hn : 5 ≤ n)
    (A : Matrix (Fin n) (Fin n) k) (hs : A.IsSymm) (hd : A.det ≠ 0) :
    IsDomain (CoordinateRing A) ∧ UniqueFactorizationMonoid (CoordinateRing A) := by
  classical
  let := invertibleOfNonzero h2
  let σ := Fin (n - 4)
  let : Nonempty σ := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card (QuadPair.Two (QuadPair.Two σ)) = Fintype.card (Fin n) := by
    simp [QuadPair.Two, σ]
    omega
  obtain ⟨w, hw, e, he⟩ := QuadCoords.diagonalize hcard A hs hd
  change e (quadraticPolynomial A) = QuadPair.diagonalPoly w at he
  let w' : QuadPair.Two σ → k := fun i ↦ w (some (some i))
  let t : MvPolynomial (QuadPair.Two σ) k := QuadPair.diagonalPoly w'
  -- The first pair gives variables with product equal to the negative of the residual form.
  obtain ⟨g, hg⟩ := QuadPair.splitPair w hw h2
  change g (QuadPair.diagonalPoly w) = QuadSplit.relation t at hg
  -- The second pair and the nonzero remaining form make that residual form prime.
  obtain ⟨f, hf⟩ := QuadPair.splitPair w' (fun i ↦ hw (some (some i))) h2
  let u : MvPolynomial σ k := QuadPair.diagonalPoly (fun i ↦ w' (some (some i)))
  have hu : u ≠ 0 := QuadPair.diagonalPoly_ne_zero _ (fun i ↦ hw _)
  change f t = QuadSplit.relation u at hf
  have hft : Prime (f t) := by
    rw [hf]
    exact QuadSplit.relation_prime hu
  have ht : Prime t :=
    prime_of_ringEquiv (B := Polynomial (Polynomial (MvPolynomial σ k))) f.toRingEquiv hft
  let I := Ideal.span {quadraticPolynomial A}
  let J := Ideal.span {QuadSplit.relation t}
  have hIJ : J = Ideal.map ((e.trans g).toRingEquiv : _ →+* _) I := by
    rw [Ideal.map_span, Set.image_singleton]
    change J = Ideal.span {g (e (quadraticPolynomial A))}
    rw [he, hg]
  let equiv := Ideal.quotientEquiv I J (e.trans g).toRingEquiv hIJ
  obtain ⟨domain, ufd⟩ := QuadSplit.split_ufd ht
  let : IsDomain (Polynomial (Polynomial (MvPolynomial (QuadPair.Two σ) k)) ⧸ J) := domain
  exact ⟨Function.Injective.isDomain equiv equiv.injective,
    equiv.symm.toMulEquiv.uniqueFactorizationMonoid ufd⟩

private noncomputable def tensorEquiv {k E ι : Type*} [Field k] [Field E] [Algebra k E]
    [Fintype ι] (A : Matrix ι ι k) :
    CoordinateRing A ⊗[k] E ≃+* CoordinateRing (A.map (algebraMap k E)) := by
  let P := MvPolynomial ι k
  let I : Ideal P := Ideal.span {quadraticPolynomial A}
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := ι) k E
  let L := Ideal.map (Algebra.TensorProduct.includeRight : P →ₐ[k] E ⊗[k] P).toRingHom I
  let J := Ideal.span {quadraticPolynomial (A.map (algebraMap k E))}
  have hmap : J = Ideal.map (e.toRingEquiv : _ →+* _) L := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
    change J = Ideal.span {e (1 ⊗ₜ[k] quadraticPolynomial A)}
    rw [show e = MvPolynomial.algebraTensorAlgEquiv k E from rfl,
      MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
    rw [QuadCoords.quad_map]
  exact (Algebra.TensorProduct.comm k (CoordinateRing A) E).toRingEquiv.trans
    ((Algebra.TensorProduct.tensorQuotientEquiv (R := k) E P E I).toRingEquiv.trans
      (Ideal.quotientEquiv L J e.toRingEquiv hmap))

-- Sending each variable to its product with a common indeterminate records total degree.
private noncomputable def scalePolys {k ι : Type*} [Field k] [Fintype ι] (A : Matrix ι ι k) :
    MvPolynomial ι k →ₐ[k] Polynomial (CoordinateRing A) :=
  MvPolynomial.aeval (R := k) (S₁ := Polynomial (CoordinateRing A)) (fun i : ι ↦
    Polynomial.C (Ideal.Quotient.mk (Ideal.span {quadraticPolynomial A}) (MvPolynomial.X i)) *
      Polynomial.X)

private theorem scalePolys_quad {k ι : Type*} [Field k] [Fintype ι] (A : Matrix ι ι k) :
    scalePolys A (quadraticPolynomial A) = 0 := by
  let I : Ideal (MvPolynomial ι k) := Ideal.span {quadraticPolynomial A}
  let q := Ideal.Quotient.mk I
  have hq : q (quadraticPolynomial A) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hx (i : ι) : scalePolys A (MvPolynomial.X i) =
      Polynomial.C (q (MvPolynomial.X i)) * Polynomial.X :=
    MvPolynomial.aeval_X _ i
  have hc (c : k) : scalePolys A (MvPolynomial.C c) = Polynomial.C (q (MvPolynomial.C c)) :=
    MvPolynomial.aeval_C _ c
  have h : scalePolys A (quadraticPolynomial A) =
      Polynomial.C (q (quadraticPolynomial A)) * Polynomial.X ^ 2 := by
    simp only [quadraticPolynomial, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum,
      map_sum, map_mul, hx, hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h, hq, map_zero, zero_mul]

private noncomputable def scaleQuot {k ι : Type*} [Field k] [Fintype ι] (A : Matrix ι ι k) :
    CoordinateRing A →ₐ[k] Polynomial (CoordinateRing A) :=
  Ideal.Quotient.liftₐ _ (scalePolys A)
    (fun _ h ↦ (Ideal.span_le.mpr (by simpa [RingHom.mem_ker] using scalePolys_quad A) :
      Ideal.span {quadraticPolynomial A} ≤ RingHom.ker (scalePolys A).toRingHom) h)

private theorem scale_eval_one {k ι : Type*} [Field k] [Fintype ι] (A : Matrix ι ι k)
    (a : CoordinateRing A) : (scaleQuot A a).eval 1 = a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  let q := Ideal.Quotient.mkₐ k (Ideal.span {quadraticPolynomial A})
  have h : ((Polynomial.aeval (1 : CoordinateRing A)).restrictScalars k).comp
      (scalePolys A) = q := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [scalePolys, q]
  exact AlgHom.congr_fun h p

private theorem scale_eval_zero {k ι : Type*} [Field k] [Fintype ι] (A : Matrix ι ι k)
    (a : CoordinateRing A) : ∃ c : k, (scaleQuot A a).eval 0 = algebraMap k (CoordinateRing A) c := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  let f := MvPolynomial.aeval (R := k) (fun _ : ι ↦ (0 : k))
  have h : ((Polynomial.aeval (0 : CoordinateRing A)).restrictScalars k).comp
      (scalePolys A) = (Algebra.ofId k (CoordinateRing A)).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [scalePolys, f]
  exact ⟨f p, AlgHom.congr_fun h p⟩

end QuadProof

theorem OMA.solution : type_of% @OMA.S_mo_403684.main := by
  intro k _ n h2 hn A hs hd
  let E := AlgebraicClosure k
  let R := OMA.S_mo_403684.CoordinateRing A
  let A' := A.map (algebraMap k E)
  have h2' : (2 : E) ≠ 0 := by
    intro h
    apply h2
    exact (algebraMap k E).injective (by rw [map_ofNat, map_zero]; exact h)
  have hs' : A'.IsSymm := by
    exact congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M.map (algebraMap k E)) hs
  have hd' : A'.det ≠ 0 := by
    rw [show A'.det = algebraMap k E A.det from ((algebraMap k E).map_det A).symm]
    exact fun h ↦ hd ((algebraMap k E).injective (by simpa using h))
  obtain ⟨domain, ufd⟩ := QuadProof.split_over_closed h2' hn A' hs' hd'
  let e := QuadProof.tensorEquiv (E := E) A
  let : IsDomain (R ⊗[k] E) := Function.Injective.isDomain e e.injective
  let : UniqueFactorizationMonoid (R ⊗[k] E) := e.symm.toMulEquiv.uniqueFactorizationMonoid ufd
  exact ⟨QuadDescent.domain_of_tensor (k := k) (E := E),
    QuadDescent.ufd_of_tensor (E := E) (QuadProof.scaleQuot A) (QuadProof.scale_eval_one A)
      (QuadProof.scale_eval_zero A)⟩

