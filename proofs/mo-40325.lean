import OMAStatements.S_mo_40325

open OMA.S_mo_40325
open scoped Matrix

namespace OMA.P_mo_40325

/-! ### Section 1: The counterexample chain `SO(3) ⊂ SO(4) ⊂ SL(4)` -/

section CounterexampleDefs

variable (k : Type) [Field k]

/-- Matrix entry coordinate polynomial `X_{i, j}` in `k[X_{ij}]`. -/
noncomputable def Xij (i j : Fin 4) : MvPolynomial (Fin 4 × Fin 4) k :=
  MvPolynomial.X (i, j)

/-- Defining polynomial `det(X) - 1` of `SL_4`. -/
noncomputable def detSubOne : MvPolynomial (Fin 4 × Fin 4) k :=
  Matrix.det (Matrix.of fun i j : Fin 4 => Xij k i j) - 1

/-- Defining polynomial `(Xᵀ X - I)_{i, j}` of `O_4`. -/
noncomputable def orthPoly (i j : Fin 4) : MvPolynomial (Fin 4 × Fin 4) k :=
  (∑ r : Fin 4, Xij k r i * Xij k r j) - if i = j then 1 else 0

/-- Defining polynomials fixing the last row and column to match the identity (`SO_3 ⊂ SO_4`). -/
noncomputable def fixLastPolys : Set (MvPolynomial (Fin 4 × Fin 4) k) :=
  {p | ∃ i : Fin 4, p = Xij k i 3 - (if i = 3 then 1 else 0) ∨
    p = Xij k 3 i - (if i = 3 then 1 else 0)}

lemma aeval_detSubOne {R : Type} [CommRing R] [Algebra k R] (M : Matrix (Fin 4) (Fin 4) R) :
    MvPolynomial.aeval (fun ij : Fin 4 × Fin 4 => M ij.1 ij.2) (detSubOne k) = M.det - 1 := by
  simp only [detSubOne, map_sub, map_one, AlgHom.map_det]
  congr 2
  ext i j
  simp [Xij]

lemma aeval_orthPoly {R : Type} [CommRing R] [Algebra k R] (M : Matrix (Fin 4) (Fin 4) R)
    (i j : Fin 4) :
    MvPolynomial.aeval (fun ij : Fin 4 × Fin 4 => M ij.1 ij.2) (orthPoly k i j) =
      (Mᵀ * M) i j - (1 : Matrix (Fin 4) (Fin 4) R) i j := by
  simp only [orthPoly, map_sub, map_sum, map_mul, Xij, MvPolynomial.aeval_X,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- `SL_4` as a linear algebraic group over `k`. -/
noncomputable def SL4 : LinearAlgGroup k 4 where
  eqns := {detSubOne k}
  one_mem := by
    intro R _ _ p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    rw [aeval_detSubOne, Matrix.det_one, sub_self]
  mul_mem := by
    intro R _ _ g h hg hh p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    have hg' : g.1.det = 1 := sub_eq_zero.mp (by simpa [aeval_detSubOne] using hg _ rfl)
    have hh' : h.1.det = 1 := sub_eq_zero.mp (by simpa [aeval_detSubOne] using hh _ rfl)
    rw [aeval_detSubOne, Units.val_mul, Matrix.det_mul, hg', hh', mul_one, sub_self]
  inv_mem := by
    intro R _ _ g hg p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    have hg' : g.1.det = 1 := sub_eq_zero.mp (by simpa [aeval_detSubOne] using hg _ rfl)
    have hmul : g.1.det * g⁻¹.1.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [hg', one_mul] at hmul
    rw [aeval_detSubOne, hmul, sub_self]

lemma mem_SL4_points {R : Type} [CommRing R] [Algebra k R]
    (g : Matrix.GeneralLinearGroup (Fin 4) R) :
    g ∈ (SL4 k).points R ↔ g.1.det = 1 := by
  change (∀ p ∈ ({detSubOne k} : Set _), _) ↔ _
  simp [aeval_detSubOne, sub_eq_zero]

/-- `SO_4` as a linear algebraic group over `k`. -/
noncomputable def SO4 : LinearAlgGroup k 4 where
  eqns := insert (detSubOne k) (Set.range fun ij : Fin 4 × Fin 4 => orthPoly k ij.1 ij.2)
  one_mem := by
    intro R _ _ p hp
    rcases hp with rfl | ⟨⟨i, j⟩, rfl⟩
    · rw [aeval_detSubOne, Matrix.det_one, sub_self]
    · rw [aeval_orthPoly, Matrix.transpose_one, Matrix.one_mul, sub_self]
  mul_mem := by
    intro R _ _ g h hg hh p hp
    have hg_det : g.1.det = 1 :=
      sub_eq_zero.mp (by simpa [aeval_detSubOne] using hg _ (Set.mem_insert _ _))
    have hh_det : h.1.det = 1 :=
      sub_eq_zero.mp (by simpa [aeval_detSubOne] using hh _ (Set.mem_insert _ _))
    have hg_orth : g.1ᵀ * g.1 = 1 := by
      ext i j
      have := hg _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
      rw [aeval_orthPoly, sub_eq_zero] at this
      exact this
    have hh_orth : h.1ᵀ * h.1 = 1 := by
      ext i j
      have := hh _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
      rw [aeval_orthPoly, sub_eq_zero] at this
      exact this
    rcases hp with rfl | ⟨⟨i, j⟩, rfl⟩
    · rw [aeval_detSubOne, Units.val_mul, Matrix.det_mul, hg_det, hh_det, mul_one, sub_self]
    · rw [aeval_orthPoly, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc g.1ᵀ, hg_orth, Matrix.one_mul, hh_orth, sub_self]
  inv_mem := by
    intro R _ _ g hg p hp
    have hg_det : g.1.det = 1 :=
      sub_eq_zero.mp (by simpa [aeval_detSubOne] using hg _ (Set.mem_insert _ _))
    have hg_orth : g.1ᵀ * g.1 = 1 := by
      ext i j
      have := hg _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
      rw [aeval_orthPoly, sub_eq_zero] at this
      exact this
    have hinv_eq : g⁻¹.1 = g.1ᵀ := by
      calc g⁻¹.1 = 1 * g⁻¹.1 := (Matrix.one_mul _).symm
        _ = (g.1ᵀ * g.1) * g⁻¹.1 := by rw [hg_orth]
        _ = g.1ᵀ * (g.1 * g⁻¹.1) := Matrix.mul_assoc _ _ _
        _ = g.1ᵀ * 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        _ = g.1ᵀ := Matrix.mul_one _
    rcases hp with rfl | ⟨⟨i, j⟩, rfl⟩
    · rw [aeval_detSubOne, hinv_eq, Matrix.det_transpose, hg_det, sub_self]
    · rw [aeval_orthPoly, hinv_eq, Matrix.transpose_transpose, ← hinv_eq,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self]

lemma mem_SO4_points {R : Type} [CommRing R] [Algebra k R]
    (g : Matrix.GeneralLinearGroup (Fin 4) R) :
    g ∈ (SO4 k).points R ↔ g.1.det = 1 ∧ g.1ᵀ * g.1 = 1 := by
  constructor
  · intro hg
    refine ⟨?_, ?_⟩
    · exact sub_eq_zero.mp (by simpa [aeval_detSubOne] using hg _ (Set.mem_insert _ _))
    · ext i j
      have := hg _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
      rw [aeval_orthPoly, sub_eq_zero] at this
      exact this
  · rintro ⟨hdet, horth⟩ p (rfl | ⟨⟨i, j⟩, rfl⟩)
    · rw [aeval_detSubOne, hdet, sub_self]
    · rw [aeval_orthPoly, horth, sub_self]

/-- `SO_3` embedded in the top-left `3 × 3` block of `SO_4` as a linear algebraic group over `k`. -/
noncomputable def SO3Emb : LinearAlgGroup k 4 where
  eqns := (SO4 k).eqns ∪ fixLastPolys k
  one_mem := by
    intro R _ _ p hp
    rcases hp with hp | ⟨i, rfl | rfl⟩
    · exact (SO4 k).one_mem p hp
    · simp only [Xij, map_sub, MvPolynomial.aeval_X, Matrix.one_apply]
      split_ifs <;> simp
    · simp only [Xij, map_sub, MvPolynomial.aeval_X, Matrix.one_apply]
      split_ifs with h1 h2 <;> simp_all [eq_comm]
  mul_mem := by
    intro R _ _ g h hg hh p hp
    have hg_col : ∀ i : Fin 4, g.1 i 3 = if i = 3 then 1 else 0 := fun i => by
      have := hg _ (Or.inr ⟨i, Or.inl rfl⟩)
      simp only [Xij, map_sub, MvPolynomial.aeval_X, sub_eq_zero] at this
      split_ifs at this ⊢ <;> simpa using this
    have hg_row : ∀ i : Fin 4, g.1 3 i = if i = 3 then 1 else 0 := fun i => by
      have := hg _ (Or.inr ⟨i, Or.inr rfl⟩)
      simp only [Xij, map_sub, MvPolynomial.aeval_X, sub_eq_zero] at this
      split_ifs at this ⊢ <;> simpa using this
    have hh_col : ∀ i : Fin 4, h.1 i 3 = if i = 3 then 1 else 0 := fun i => by
      have := hh _ (Or.inr ⟨i, Or.inl rfl⟩)
      simp only [Xij, map_sub, MvPolynomial.aeval_X, sub_eq_zero] at this
      split_ifs at this ⊢ <;> simpa using this
    have hh_row : ∀ i : Fin 4, h.1 3 i = if i = 3 then 1 else 0 := fun i => by
      have := hh _ (Or.inr ⟨i, Or.inr rfl⟩)
      simp only [Xij, map_sub, MvPolynomial.aeval_X, sub_eq_zero] at this
      split_ifs at this ⊢ <;> simpa using this
    rcases hp with hp | ⟨i, rfl | rfl⟩
    · exact (SO4 k).mul_mem g h (fun q hq => hg q (Or.inl hq)) (fun q hq => hh q (Or.inl hq)) p hp
    · simp only [Xij, map_sub, MvPolynomial.aeval_X, Units.val_mul, Matrix.mul_apply,
        hh_col, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hg_col]
      split_ifs <;> simp
    · simp only [Xij, map_sub, MvPolynomial.aeval_X, Units.val_mul, Matrix.mul_apply,
        hg_row, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hh_row]
      split_ifs <;> simp
  inv_mem := by
    intro R _ _ g hg p hp
    have hg4 : g ∈ (SO4 k).points R := fun q hq => hg q (Or.inl hq)
    have ⟨_, hg_orth⟩ := (mem_SO4_points k g).mp hg4
    have hinv_eq : g⁻¹.1 = g.1ᵀ := by
      calc g⁻¹.1 = 1 * g⁻¹.1 := (Matrix.one_mul _).symm
        _ = (g.1ᵀ * g.1) * g⁻¹.1 := by rw [hg_orth]
        _ = g.1ᵀ * (g.1 * g⁻¹.1) := Matrix.mul_assoc _ _ _
        _ = g.1ᵀ * 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        _ = g.1ᵀ := Matrix.mul_one _
    rcases hp with hp | ⟨i, rfl | rfl⟩
    · exact (SO4 k).inv_mem g hg4 p hp
    · have := hg _ (Or.inr ⟨i, Or.inr rfl⟩)
      simpa [Xij, hinv_eq] using this
    · have := hg _ (Or.inr ⟨i, Or.inl rfl⟩)
      simpa [Xij, hinv_eq] using this

lemma mem_SO3Emb_points {R : Type} [CommRing R] [Algebra k R]
    (g : Matrix.GeneralLinearGroup (Fin 4) R) :
    g ∈ (SO3Emb k).points R ↔
      g.1.det = 1 ∧ g.1ᵀ * g.1 = 1 ∧
      (∀ i : Fin 4, g.1 i 3 = if i = 3 then 1 else 0) ∧
      (∀ j : Fin 4, g.1 3 j = if j = 3 then 1 else 0) := by
  constructor
  · intro hg
    have hg4 := (mem_SO4_points k g).mp (fun q hq => hg q (Or.inl hq))
    refine ⟨hg4.1, hg4.2, fun i => ?_, fun j => ?_⟩
    · have := hg _ (Or.inr ⟨i, Or.inl rfl⟩)
      simp only [Xij, map_sub, MvPolynomial.aeval_X, sub_eq_zero] at this
      split_ifs at this ⊢ <;> simpa using this
    · have := hg _ (Or.inr ⟨j, Or.inr rfl⟩)
      simp only [Xij, map_sub, MvPolynomial.aeval_X, sub_eq_zero] at this
      split_ifs at this ⊢ <;> simpa using this
  · rintro ⟨hdet, horth, hcol, hrow⟩ p (hp | ⟨i, rfl | rfl⟩)
    · exact ((mem_SO4_points k g).mpr ⟨hdet, horth⟩) p hp
    · simp only [Xij, map_sub, MvPolynomial.aeval_X, hcol]
      split_ifs <;> simp
    · simp only [Xij, map_sub, MvPolynomial.aeval_X, hrow]
      split_ifs <;> simp

lemma SO3Emb_isSubgroup_SO4 : (SO3Emb k).IsSubgroup (SO4 k) :=
  fun _ _ _ _ hg p hp => hg p (Or.inl hp)

lemma SO4_isSubgroup_SL4 : (SO4 k).IsSubgroup (SL4 k) :=
  fun _ _ _ _ hg p hp => by
    rcases Set.mem_singleton_iff.mp hp with rfl
    exact hg _ (Set.mem_insert _ _)

end CounterexampleDefs

/-! ### Section 2: Zariski connectedness of `SL_4`, `SO_4`, and `SO_3` -/

section Connectedness

/-- Build an element of `GL(n, R)` from a matrix of determinant `1`. -/
def glOfDetOne {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (hM : M.det = 1) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := M
  inv := M.adjugate
  val_inv := by rw [Matrix.mul_adjugate, hM, one_smul]
  inv_val := by rw [Matrix.adjugate_mul, hM, one_smul]

/-- Polynomial curve step inside `G(K)`: two matrices connected by a polynomial map `K → G(K)`. -/
def PolyStep {k : Type} [Field k] (G : LinearAlgGroup k 4)
    (A B : Matrix (Fin 4) (Fin 4) (AlgebraicClosure k)) : Prop :=
  ∃ P : Matrix (Fin 4) (Fin 4) (Polynomial (AlgebraicClosure k)),
    P.map (Polynomial.eval 0) = A ∧
    P.map (Polynomial.eval 1) = B ∧
    ∀ t : AlgebraicClosure k, ∃ h ∈ G.points (AlgebraicClosure k), h.1 = P.map (Polynomial.eval t)

lemma mat_map_eval_mul {K : Type*} [CommRing K] {n : ℕ} (t : K)
    (P Q : Matrix (Fin n) (Fin n) (Polynomial K)) :
    (P * Q).map (Polynomial.eval t) = P.map (Polynomial.eval t) * Q.map (Polynomial.eval t) :=
  ((Polynomial.evalRingHom t).mapMatrix.map_mul P Q)

lemma mat_map_eval_C {K : Type*} [CommRing K] {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) :
    (A.map Polynomial.C).map (Polynomial.eval t) = A := by
  ext i j; simp

lemma mat_map_eval_adjugate {K : Type*} [CommRing K] {n : ℕ} (t : K)
    (P : Matrix (Fin n) (Fin n) (Polynomial K)) :
    P.adjugate.map (Polynomial.eval t) = (P.map (Polynomial.eval t)).adjugate :=
  (Polynomial.evalRingHom t).map_adjugate P

/-- Master connectedness criterion: if every `g ∈ G(k̄)` has determinant `1` and can be joined to `I`
by a finite chain of polynomial curves inside `G(k̄)`, then `Spec k[G]` is connected. -/
lemma isConnected_of_polyChain {k : Type} [Field k] [CharZero k] (G : LinearAlgGroup k 4)
    (hdet : ∀ g ∈ G.points (AlgebraicClosure k), g.1.det = 1)
    (hreach : ∀ g ∈ G.points (AlgebraicClosure k), Relation.ReflTransGen (PolyStep G) 1 g.1) :
    G.IsConnected := by
  let K := AlgebraicClosure k
  -- Evaluation at the identity gives a `k`-algebra hom `k[G] → k`, hence a prime ideal.
  let ev1Raw : MvPolynomial (Option (Fin 4 × Fin 4)) k →ₐ[k] k :=
    MvPolynomial.aeval
      (Option.elim' (1 : k) (fun ij : Fin 4 × Fin 4 => (1 : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2))
  have hev1_ker : G.coordIdeal ≤ RingHom.ker ev1Raw.toRingHom := by
    rw [LinearAlgGroup.coordIdeal, Ideal.span_le]
    rintro q (rfl | ⟨p, hp, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      change ev1Raw (detPoly k 4 * MvPolynomial.X none - 1) = 0
      simp only [ev1Raw, detPoly, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
        Option.elim'_none, AlgHom.map_det]
      have hM : (MvPolynomial.aeval
          (Option.elim' (1 : k) fun ij : Fin 4 × Fin 4 =>
            (1 : Matrix (Fin 4) (Fin 4) k) ij.1 ij.2)).mapMatrix
          (Matrix.of fun i j : Fin 4 => MvPolynomial.X (R := k) (some (i, j))) =
          (1 : Matrix (Fin 4) (Fin 4) k) := by
        ext i j; simp
      rw [hM, Matrix.det_one, mul_one, sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      change MvPolynomial.aeval _ (MvPolynomial.rename some p) = 0
      rw [MvPolynomial.aeval_rename]
      exact G.one_mem p hp
  let ev1 : G.coordRing →ₐ[k] k := Ideal.Quotient.liftₐ G.coordIdeal ev1Raw (fun _ h => hev1_ker h)
  have hne_spec : Nonempty (PrimeSpectrum G.coordRing) :=
    ⟨⟨RingHom.ker ev1.toRingHom, RingHom.ker_isPrime _⟩⟩
  rw [LinearAlgGroup.IsConnected, connectedSpace_iff_clopen]
  refine ⟨hne_spec, fun s hs => ?_⟩
  rcases PrimeSpectrum.isClopen_iff.mp hs with ⟨e, he, rfl⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective e
  -- Helper: every point of `zeroLocus K G.coordIdeal` comes from `G.points K` with `none = 1`.
  have hzero_eq : ∀ x ∈ MvPolynomial.zeroLocus K G.coordIdeal,
      ∃ g ∈ G.points K, x = Option.elim' (1 : K) (fun ij : Fin 4 × Fin 4 => g.1 ij.1 ij.2) := by
    intro x hx
    let M : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j => x (some (i, j))
    let d : K := x none
    have hMd : M.det * d = 1 := by
      have h1 := hx (detPoly k 4 * MvPolynomial.X none - 1)
        (Ideal.subset_span (Set.mem_insert _ _))
      simp only [detPoly, map_sub, map_mul, map_one, MvPolynomial.aeval_X,
        AlgHom.map_det, sub_eq_zero] at h1
      have hmap : (MvPolynomial.aeval (R := k) x).mapMatrix
          (Matrix.of fun i j : Fin 4 => MvPolynomial.X (R := k) (some (i, j))) = M := by
        ext i j; simp [M]
      rw [hmap] at h1
      exact h1
    let g : Matrix.GeneralLinearGroup (Fin 4) K :=
      { val := M
        inv := d • M.adjugate
        val_inv := by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm d, hMd, one_smul]
        inv_val := by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm d, hMd, one_smul] }
    have hg : g ∈ G.points K := by
      intro q hq
      have h2 := hx (MvPolynomial.rename some q)
        (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩))
      rw [MvPolynomial.aeval_rename] at h2
      exact h2
    have hdet1 : M.det = 1 := hdet g hg
    have hd1 : d = 1 := by rw [hdet1, one_mul] at hMd; exact hMd
    refine ⟨g, hg, ?_⟩
    funext o
    cases o with
    | none => exact hd1
    | some ij => rfl
  -- Evaluate a polynomial at a matrix in `G(K)` with `none ↦ 1`.
  let evalM : Matrix (Fin 4) (Fin 4) K → K :=
    fun M => MvPolynomial.aeval (Option.elim' (1 : K) (fun ij : Fin 4 × Fin 4 => M ij.1 ij.2)) p
  have hidem_val : ∀ g ∈ G.points K, evalM g.1 * evalM g.1 = evalM g.1 := by
    intro g hg
    have hp2 : p * p - p ∈ G.coordIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
      exact sub_eq_zero.mpr he.eq
    have hx : Option.elim' (1 : K) (fun ij : Fin 4 × Fin 4 => g.1 ij.1 ij.2) ∈
        MvPolynomial.zeroLocus K G.coordIdeal := by
      rw [LinearAlgGroup.coordIdeal, MvPolynomial.zeroLocus_span]
      rintro q (rfl | ⟨r, hr, rfl⟩)
      · simp only [detPoly, map_sub, map_mul, map_one, MvPolynomial.aeval_X, Option.elim'_none,
          AlgHom.map_det, mul_one, sub_eq_zero]
        have hmap : (MvPolynomial.aeval (R := k)
            (Option.elim' (1 : K) fun ij : Fin 4 × Fin 4 => g.1 ij.1 ij.2)).mapMatrix
            (Matrix.of fun i j : Fin 4 => MvPolynomial.X (R := k) (some (i, j))) = g.1 := by
          ext i j; simp
        rw [hmap]
        exact hdet g hg
      · rw [MvPolynomial.aeval_rename]
        exact hg r hr
    have := hx _ hp2
    simp only [map_sub, map_mul, sub_eq_zero] at this
    exact this
  -- `evalM` is constant along any `PolyStep`.
  have hstep_eq : ∀ {A B : Matrix (Fin 4) (Fin 4) K}, PolyStep G A B → evalM A = evalM B := by
    rintro A B ⟨P, hP0, hP1, hPt⟩
    let Q : Polynomial K :=
      MvPolynomial.aeval
        (Option.elim' (1 : Polynomial K) (fun ij : Fin 4 × Fin 4 => P ij.1 ij.2)) p
    have hQ_eval : ∀ t : K, Polynomial.eval t Q = evalM (P.map (Polynomial.eval t)) := by
      intro t
      have hring : ∀ q : MvPolynomial (Option (Fin 4 × Fin 4)) k,
          Polynomial.eval t (MvPolynomial.aeval
            (Option.elim' (1 : Polynomial K) (fun ij : Fin 4 × Fin 4 => P ij.1 ij.2)) q) =
          MvPolynomial.aeval
            (Option.elim' (1 : K) (fun ij : Fin 4 × Fin 4 => (P.map (Polynomial.eval t)) ij.1 ij.2))
            q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a =>
          simp [IsScalarTower.algebraMap_apply k K (Polynomial K)]
        | add q₁ q₂ ih₁ ih₂ =>
          simp [map_add, ih₁, ih₂]
        | mul_X q₁ o ih =>
          cases o with
          | none => simp [map_mul, ih]
          | some ij => simp [map_mul, ih]
      exact hring p
    have hQ_sq : ∀ t : K, Polynomial.eval t (Q * Q - Q) = 0 := by
      intro t
      rcases hPt t with ⟨h, hh, hh_eq⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, hQ_eval, ← hh_eq, sub_eq_zero]
      exact hidem_val h hh
    have hQ_zero : Q * Q - Q = 0 := by
      classical
      by_contra hne
      have hfin : ((Q * Q - Q).roots.toFinset : Set K).Finite := Finset.finite_toSet _
      have huniv : (Set.univ : Set K) ⊆ ↑(Q * Q - Q).roots.toFinset := by
        intro t _
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
        exact hQ_sq t
      exact Set.infinite_univ (hfin.subset huniv)
    have hQ_const : Q = 0 ∨ Q = 1 := by
      have hfac : Q * (Q - 1) = 0 := by rw [mul_sub, mul_one]; exact hQ_zero
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rw [← hP0, ← hP1, ← hQ_eval 0, ← hQ_eval 1]
    rcases hQ_const with hQ0 | hQ1
    · rw [hQ0]; simp
    · rw [hQ1]; simp
  have hconst : ∀ g ∈ G.points K, evalM g.1 = evalM 1 := by
    intro g hg
    have hr := hreach g hg
    generalize hM : g.1 = M at hr
    clear hM g hg
    induction hr with
    | refl => rfl
    | tail _ hstep ih => exact (hstep_eq hstep).symm.trans ih
  -- `evalM 1` is `0` or `1`.
  have h1_val : evalM 1 = 0 ∨ evalM 1 = 1 := by
    have hsq := hidem_val 1 (G.points K).one_mem
    have hfac : evalM 1 * (evalM 1 - 1) = 0 := by rw [mul_sub, mul_one]; exact sub_eq_zero.mpr hsq
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have h1ne0 : (1 : G.coordRing) ≠ 0 := fun h => by
    have := congrArg ev1 h
    simp at this
  rcases h1_val with h0 | h1
  · left
    have hp_van : p ∈ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus K G.coordIdeal) := by
      intro x hx
      rcases hzero_eq x hx with ⟨g, hg, rfl⟩
      exact (hconst g hg).trans h0
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hp_van
    rcases hp_van with ⟨m, hm⟩
    have hpow : (Ideal.Quotient.mk G.coordIdeal p) ^ m = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hm
    cases m with
    | zero => exact (h1ne0 (by simpa using hpow)).elim
    | succ m' =>
      have he0 : Ideal.Quotient.mk G.coordIdeal p = 0 := by
        rw [← he.pow_succ_eq m', hpow]
      rw [he0, PrimeSpectrum.basicOpen_zero]
      rfl
  · right
    have hp_van : 1 - p ∈ MvPolynomial.vanishingIdeal k (MvPolynomial.zeroLocus K G.coordIdeal) := by
      intro x hx
      rcases hzero_eq x hx with ⟨g, hg, rfl⟩
      simp only [map_sub, map_one]
      exact sub_eq_zero.mpr ((hconst g hg).trans h1).symm
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hp_van
    rcases hp_van with ⟨m, hm⟩
    have hpow : (1 - Ideal.Quotient.mk G.coordIdeal p) ^ m = 0 := by
      rw [← map_one (Ideal.Quotient.mk G.coordIdeal), ← map_sub, ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hm
    cases m with
    | zero => exact (h1ne0 (by simpa using hpow)).elim
    | succ m' =>
      have he1 : 1 - Ideal.Quotient.mk G.coordIdeal p = 0 := by
        rw [← he.one_sub.pow_succ_eq m', hpow]
      have heq1 : Ideal.Quotient.mk G.coordIdeal p = 1 := (sub_eq_zero.mp he1).symm
      rw [heq1, PrimeSpectrum.basicOpen_one]
      rfl

/-! #### Connectedness of `SL_4` -/

lemma polyStep_SL4_mul_left {k : Type} [Field k]
    {A B C : Matrix (Fin 4) (Fin 4) (AlgebraicClosure k)} (hA : A.det = 1)
    (hBC : PolyStep (SL4 k) B C) : PolyStep (SL4 k) (A * B) (A * C) := by
  rcases hBC with ⟨P, hP0, hP1, hPt⟩
  refine ⟨A.map Polynomial.C * P, ?_, ?_, fun t => ?_⟩
  · rw [mat_map_eval_mul, mat_map_eval_C, hP0]
  · rw [mat_map_eval_mul, mat_map_eval_C, hP1]
  · rcases hPt t with ⟨h, hh, hh_eq⟩
    have hdet : (A * P.map (Polynomial.eval t)).det = 1 := by
      rw [Matrix.det_mul, hA, one_mul, ← hh_eq]
      exact (mem_SL4_points k h).mp hh
    refine ⟨glOfDetOne _ hdet, (mem_SL4_points k _).mpr hdet, ?_⟩
    change A * P.map (Polynomial.eval t) = (A.map Polynomial.C * P).map (Polynomial.eval t)
    rw [mat_map_eval_mul, mat_map_eval_C]

lemma polyChain_SL4_mul {k : Type} [Field k]
    {A B : Matrix (Fin 4) (Fin 4) (AlgebraicClosure k)}
    (hA : A.det = 1)
    (hA_ch : Relation.ReflTransGen (PolyStep (SL4 k)) 1 A)
    (hB_ch : Relation.ReflTransGen (PolyStep (SL4 k)) 1 B) :
    Relation.ReflTransGen (PolyStep (SL4 k)) 1 (A * B) := by
  have hAB : Relation.ReflTransGen (PolyStep (SL4 k)) (A * 1) (A * B) := by
    induction hB_ch with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (polyStep_SL4_mul_left hA hstep)
  rw [Matrix.mul_one] at hAB
  exact hA_ch.trans hAB

lemma polyStep_SL4_transvection {k : Type} [Field k]
    (i j : Fin 4) (hij : i ≠ j) (c : AlgebraicClosure k) :
    PolyStep (SL4 k) 1 (Matrix.transvection i j c) := by
  refine ⟨1 + Matrix.single i j (Polynomial.C c * Polynomial.X), ?_, ?_, fun t => ?_⟩
  · ext r s
    by_cases hr : i = r <;> by_cases hs : j = s <;> by_cases hrs : r = s <;>
      simp_all [Matrix.one_apply, Matrix.single]
  · ext r s
    by_cases hr : i = r <;> by_cases hs : j = s <;> by_cases hrs : r = s <;>
      simp_all [Matrix.transvection, Matrix.single]
  · have hmap : (1 + Matrix.single i j (Polynomial.C c * Polynomial.X)).map (Polynomial.eval t) =
        Matrix.transvection i j (c * t) := by
      ext r s
      by_cases hr : i = r <;> by_cases hs : j = s <;> by_cases hrs : r = s <;>
        simp_all [Matrix.transvection, Matrix.single]
    have hdet : (Matrix.transvection i j (c * t)).det = 1 :=
      Matrix.det_transvection_of_ne i j hij (c * t)
    exact ⟨glOfDetOne _ hdet, (mem_SL4_points k _).mpr hdet, hmap.symm⟩

/-- Diagonal matrix with `a` at index `i`, `a⁻¹` at index `j`, and `1` elsewhere (`i ≠ j`). -/
def diagPair {K : Type*} [Field K] {n : ℕ} (i j : Fin n) (a : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun r => if r = i then a else if r = j then a⁻¹ else 1

lemma diagPair_eq_transvections {K : Type*} [Field K] {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (a : K) (ha : a ≠ 0) :
    diagPair i j a =
      Matrix.transvection j i (a⁻¹ - 1) * Matrix.transvection i j 1 *
      Matrix.transvection j i (a - 1) * Matrix.transvection i j (-a⁻¹) := by
  have hji : j ≠ i := hij.symm
  have h1 : Matrix.transvection j i (a⁻¹ - 1) * Matrix.transvection i j 1 =
      1 + Matrix.single i j (1 : K) + Matrix.single j i (a⁻¹ - 1) + Matrix.single j j (a⁻¹ - 1) := by
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.single_mul_single_same, mul_one]
    abel
  have h2 : (1 + Matrix.single i j (1 : K) + Matrix.single j i (a⁻¹ - 1) +
      Matrix.single j j (a⁻¹ - 1)) * Matrix.transvection j i (a - 1) =
      1 + Matrix.single i i (a - 1) + Matrix.single i j 1 + Matrix.single j j (a⁻¹ - 1) := by
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij,
      add_zero, one_mul]
    have hcoeff : (a - 1) + (a⁻¹ - 1) + (a⁻¹ - 1) * (a - 1) = 0 := by field_simp; ring
    have hcombine :
        Matrix.single j i (a - 1) + Matrix.single j i (a⁻¹ - 1) +
          Matrix.single j i ((a⁻¹ - 1) * (a - 1)) = 0 := by
      rw [← Matrix.single_add, ← Matrix.single_add, hcoeff, Matrix.single_zero]
    calc 1 + Matrix.single i j 1 + Matrix.single j i (a⁻¹ - 1) + Matrix.single j j (a⁻¹ - 1) +
          (Matrix.single j i (a - 1) + Matrix.single i i (a - 1) +
            Matrix.single j i ((a⁻¹ - 1) * (a - 1)))
        = 1 + Matrix.single i i (a - 1) + Matrix.single i j 1 + Matrix.single j j (a⁻¹ - 1) +
          (Matrix.single j i (a - 1) + Matrix.single j i (a⁻¹ - 1) +
            Matrix.single j i ((a⁻¹ - 1) * (a - 1))) := by abel
      _ = 1 + Matrix.single i i (a - 1) + Matrix.single i j 1 + Matrix.single j j (a⁻¹ - 1) := by
          rw [hcombine, add_zero]
  have h3 : (1 + Matrix.single i i (a - 1) + Matrix.single i j (1 : K) +
      Matrix.single j j (a⁻¹ - 1)) * Matrix.transvection i j (-a⁻¹) =
      1 + Matrix.single i i (a - 1) + Matrix.single j j (a⁻¹ - 1) := by
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hji, add_zero]
    have hcoeff : -a⁻¹ + (a - 1) * -a⁻¹ + 1 = 0 := by field_simp; ring
    have hcombine :
        Matrix.single i j (-a⁻¹) + Matrix.single i j ((a - 1) * -a⁻¹) +
          Matrix.single i j (1 : K) = 0 := by
      rw [← Matrix.single_add, ← Matrix.single_add, hcoeff, Matrix.single_zero]
    calc 1 + Matrix.single i i (a - 1) + Matrix.single i j 1 + Matrix.single j j (a⁻¹ - 1) +
          (Matrix.single i j (-a⁻¹) + Matrix.single i j ((a - 1) * -a⁻¹))
        = 1 + Matrix.single i i (a - 1) + Matrix.single j j (a⁻¹ - 1) +
          (Matrix.single i j (-a⁻¹) + Matrix.single i j ((a - 1) * -a⁻¹) +
            Matrix.single i j 1) := by abel
      _ = 1 + Matrix.single i i (a - 1) + Matrix.single j j (a⁻¹ - 1) := by
          rw [hcombine, add_zero]
  rw [h1, h2, h3]
  ext r s
  by_cases hrs : r = s
  · subst hrs
    by_cases hri : r = i
    · subst hri; simp [diagPair, Matrix.single, hji]
    · by_cases hrj : r = j
      · subst hrj; simp [diagPair, Matrix.single, hij, hji]
      · simp [diagPair, Matrix.single, hri, hrj, Ne.symm hri, Ne.symm hrj]
  · simp only [diagPair, Matrix.diagonal_apply, hrs, ↓reduceIte, Matrix.add_apply,
      Matrix.one_apply, Matrix.single, Matrix.of_apply]
    have h1' : ¬(i = r ∧ i = s) := fun ⟨h1, h2⟩ => hrs (h1.symm.trans h2)
    have h2' : ¬(j = r ∧ j = s) := fun ⟨h1, h2⟩ => hrs (h1.symm.trans h2)
    simp [h1', h2']

lemma SL4_isConnected (k : Type) [Field k] [CharZero k] : (SL4 k).IsConnected := by
  apply isConnected_of_polyChain (SL4 k) (fun g hg => (mem_SL4_points k g).mp hg)
  intro g hg
  have hdet : g.1.det = 1 := (mem_SL4_points k g).mp hg
  let P : Matrix (Fin 4) (Fin 4) (AlgebraicClosure k) → Prop :=
    fun M => M.det = 1 ∧ Relation.ReflTransGen (PolyStep (SL4 k)) 1 M
  suffices hP : P g.1 from hP.2
  apply Matrix.diagonal_transvection_induction P g.1
  · intro D hD
    rw [hdet, Matrix.det_diagonal, Fin.prod_univ_four] at hD
    have h0 : D 0 ≠ 0 := fun h => by simp [h] at hD
    have h1 : D 1 ≠ 0 := fun h => by simp [h] at hD
    have h2 : D 2 ≠ 0 := fun h => by simp [h] at hD
    have h3 : D 3 ≠ 0 := fun h => by simp [h] at hD
    have hpair : ∀ (i j : Fin 4) (hij : i ≠ j) (a : AlgebraicClosure k) (ha : a ≠ 0),
        P (diagPair i j a) := by
      intro i j hij a ha
      rw [diagPair_eq_transvections i j hij a ha]
      have ht : ∀ (u v : Fin 4) (huv : u ≠ v) (c : AlgebraicClosure k),
          P (Matrix.transvection u v c) := fun u v huv c =>
        ⟨Matrix.det_transvection_of_ne u v huv c,
          Relation.ReflTransGen.single (polyStep_SL4_transvection u v huv c)⟩
      have hmul : ∀ A B, P A → P B → P (A * B) := fun A B hPA hPB =>
        ⟨by rw [Matrix.det_mul, hPA.1, hPB.1, mul_one], polyChain_SL4_mul hPA.1 hPA.2 hPB.2⟩
      exact hmul _ _ (hmul _ _ (hmul _ _ (ht j i hij.symm _) (ht i j hij _)) (ht j i hij.symm _))
        (ht i j hij _)
    have hfac : Matrix.diagonal D =
        diagPair (0 : Fin 4) 1 (D 0) * diagPair 1 2 (D 0 * D 1) *
        diagPair 2 3 (D 0 * D 1 * D 2) := by
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [diagPair, Matrix.mul_apply, Matrix.diagonal_apply]
      · field_simp
      · field_simp
      · have : D 3 = (D 0 * D 1 * D 2)⁻¹ := by
          apply eq_inv_of_mul_eq_one_right
          simpa [mul_assoc] using hD
        rw [this]
        field_simp
    rw [hfac]
    have hmul : ∀ A B, P A → P B → P (A * B) := fun A B hPA hPB =>
      ⟨by rw [Matrix.det_mul, hPA.1, hPB.1, mul_one], polyChain_SL4_mul hPA.1 hPA.2 hPB.2⟩
    exact hmul _ _ (hmul _ _ (hpair 0 1 (by decide) _ h0)
      (hpair 1 2 (by decide) _ (mul_ne_zero h0 h1)))
      (hpair 2 3 (by decide) _ (mul_ne_zero (mul_ne_zero h0 h1) h2))
  · intro t
    exact ⟨Matrix.det_transvection_of_ne t.i t.j t.hij t.c,
      Relation.ReflTransGen.single (polyStep_SL4_transvection t.i t.j t.hij t.c)⟩
  · intro A B hPA hPB
    exact ⟨by rw [Matrix.det_mul, hPA.1, hPB.1, mul_one], polyChain_SL4_mul hPA.1 hPA.2 hPB.2⟩

/-! #### Connectedness of `SO_4` and `SO_3` via `SL_2 × SL_2 ↠ SO_4` and Cartan-Dieudonné -/

/-- Orthogonal reflection across a vector `v` with `v ⬝ᵥ v = 1`. -/
def reflMat {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  1 - (2 : K) • Matrix.vecMulVec v v

lemma reflMat_mulVec {K : Type*} [CommRing K] {n : ℕ} (v x : Fin n → K) :
    reflMat v *ᵥ x = x - (2 * (v ⬝ᵥ x)) • v := by
  rw [reflMat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply,
    dotProduct, mul_assoc, ← Finset.mul_sum]
  ring

lemma reflMat_transpose {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K) :
    (reflMat v)ᵀ = reflMat v := by
  ext i j
  simp [reflMat, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]

lemma reflMat_mul_self {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K) (hv : v ⬝ᵥ v = 1) :
    reflMat v * reflMat v = 1 := by
  ext i j
  have hmul : (reflMat v * reflMat v) *ᵥ Pi.single j 1 = Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, dotProduct_sub, dotProduct_smul,
      hv, smul_eq_mul, mul_one]
    ext r
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have := congrFun hmul i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using this

lemma reflMat_orth {K : Type*} [CommRing K] {n : ℕ} (v : Fin n → K) (hv : v ⬝ᵥ v = 1) :
    (reflMat v)ᵀ * reflMat v = 1 := by
  rw [reflMat_transpose, reflMat_mul_self v hv]

/-- Cartan-Dieudonné over an algebraically closed field of characteristic zero: every orthogonal
`n × n` matrix is a product of reflections across unit vectors (`v ⬝ᵥ v = 1`). -/
lemma orth_eq_prod_refl {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) K), Mᵀ * M = 1 →
      ∃ l : List (Fin n → K), (∀ v ∈ l, v ⬝ᵥ v = 1) ∧ M = (l.map reflMat).prod := by
  intro n
  induction n with
  | zero =>
    intro M _
    exact ⟨[], fun _ h => (List.not_mem_nil h).elim, by ext i; exact Fin.elim0 i⟩
  | succ m ih =>
    intro M hM
    let e0 : Fin (m + 1) → K := Pi.single 0 1
    have he0 : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
    let x : Fin (m + 1) → K := M *ᵥ e0
    have hx : x ⬝ᵥ x = 1 := by
      have hdot : ∀ u v : Fin (m + 1) → K, (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ v := by
        intro u v
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM,
          Matrix.one_mulVec]
      rw [hdot, he0]
    -- Find 1 or 2 unit reflections sending `x` to `e0`.
    have hfix_step : ∃ pre : List (Fin (m + 1) → K),
        (∀ v ∈ pre, v ⬝ᵥ v = 1) ∧ ((pre.map reflMat).prod * M) *ᵥ e0 = e0 := by
      have hsum : (x - e0) ⬝ᵥ (x - e0) + (x + e0) ⬝ᵥ (x + e0) = 4 := by
        simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, hx, he0]
        rw [dotProduct_comm e0 x]
        ring
      by_cases hsub : (x - e0) ⬝ᵥ (x - e0) ≠ 0
      · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((x - e0) ⬝ᵥ (x - e0)) (by norm_num : 0 < 2)
        have hs0 : s ≠ 0 := fun h => hsub (by rw [← hs, h]; simp)
        let w : Fin (m + 1) → K := s⁻¹ • (x - e0)
        have hw : w ⬝ᵥ w = 1 := by
          simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hs, sq]
          field_simp
        refine ⟨[w], by simp [hw], ?_⟩
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]
        change reflMat w *ᵥ x = e0
        rw [reflMat_mulVec]
        have hwx : 2 * (w ⬝ᵥ x) = s := by
          have h1 : 2 * ((x - e0) ⬝ᵥ x) = (x - e0) ⬝ᵥ (x - e0) := by
            simp only [sub_dotProduct, dotProduct_sub, hx, he0]
            rw [dotProduct_comm e0 x]
            ring
          simp only [w, smul_dotProduct, smul_eq_mul]
          rw [mul_left_comm, h1, ← hs, sq]
          field_simp
        rw [hwx]
        ext i
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      · push Not at hsub
        have hadd : (x + e0) ⬝ᵥ (x + e0) ≠ 0 := by
          rw [hsub, zero_add] at hsum
          rw [hsum]
          norm_num
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((x + e0) ⬝ᵥ (x + e0)) (by norm_num : 0 < 2)
        have hs0 : s ≠ 0 := fun h => hadd (by rw [← hs, h]; simp)
        let w : Fin (m + 1) → K := s⁻¹ • (x + e0)
        have hw : w ⬝ᵥ w = 1 := by
          simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hs, sq]
          field_simp
        refine ⟨[e0, w], by simp [he0, hw], ?_⟩
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
          Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        change reflMat e0 *ᵥ (reflMat w *ᵥ x) = e0
        have hwx : 2 * (w ⬝ᵥ x) = s := by
          have h1 : 2 * ((x + e0) ⬝ᵥ x) = (x + e0) ⬝ᵥ (x + e0) := by
            simp only [add_dotProduct, dotProduct_add, hx, he0]
            rw [dotProduct_comm e0 x]
            ring
          simp only [w, smul_dotProduct, smul_eq_mul]
          rw [mul_left_comm, h1, ← hs, sq]
          field_simp
        have hrw : reflMat w *ᵥ x = -e0 := by
          rw [reflMat_mulVec, hwx]
          ext i
          simp only [w, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          field_simp
          ring
        rw [hrw, reflMat_mulVec, dotProduct_neg, he0]
        ext i
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
    rcases hfix_step with ⟨pre, hpre_unit, hfix⟩
    let Q := (pre.map reflMat).prod * M
    have hpre_orth : (pre.map reflMat).prodᵀ * (pre.map reflMat).prod = 1 := by
      clear hfix Q
      induction pre with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (reflMat v)ᵀ, reflMat_orth v (hpre_unit v List.mem_cons_self),
          Matrix.one_mul]
        exact ihv (fun u hu => hpre_unit u (List.mem_cons_of_mem _ hu))
    have hQ_orth : Qᵀ * Q = 1 := by
      simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (pre.map reflMat).prodᵀ, hpre_orth, Matrix.one_mul, hM]
    have hQ_col0 : ∀ i : Fin (m + 1), Q i 0 = if i = 0 then 1 else 0 := fun i => by
      have := congrFun hfix i
      simpa [Q, e0, Matrix.mulVec_single, Pi.single_apply] using this
    have hQ_row0 : ∀ j : Fin (m + 1), Q 0 j = if j = 0 then 1 else 0 := fun j => by
      have h0j := congrFun (congrFun hQ_orth 0) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hQ_col0, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply] at h0j
      simpa [eq_comm] using h0j
    -- Restrict `Q` to the bottom-right `m × m` block.
    let Qsub : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => Q i.succ j.succ
    have hQsub_orth : Qsubᵀ * Qsub = 1 := by
      ext i j
      have hij := congrFun (congrFun hQ_orth i.succ) j.succ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
        hQ_row0, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Matrix.one_apply,
        Fin.succ_inj] at hij
      exact hij
    obtain ⟨lsub, hlsub_unit, hQsub_eq⟩ := ih Qsub hQsub_orth
    let pad : (Fin m → K) → (Fin (m + 1) → K) := fun v => Fin.cons 0 v
    have hpad_unit : ∀ v : Fin m → K, v ⬝ᵥ v = 1 → pad v ⬝ᵥ pad v = 1 := fun v hv => by
      simp only [pad, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        mul_zero, zero_add]
      exact hv
    have hQ_eq : Q = ((lsub.map pad).map reflMat).prod := by
      -- Prove the block structure of `((lsub.map pad).map reflMat).prod` by induction on `lsub`.
      have hpad_prod : ∀ ls : List (Fin m → K),
          let P := ((ls.map pad).map reflMat).prod
          (∀ i : Fin (m + 1), P i 0 = if i = 0 then 1 else 0) ∧
          (∀ j : Fin (m + 1), P 0 j = if j = 0 then 1 else 0) ∧
          (Matrix.of fun i j : Fin m => P i.succ j.succ) = (ls.map reflMat).prod := by
        intro ls
        induction ls with
        | nil =>
          refine ⟨fun i => by simp [Matrix.one_apply], fun j => by simp [Matrix.one_apply, eq_comm],
            by ext i j; simp [Matrix.one_apply]⟩
        | cons v vs ihv =>
          rcases ihv with ⟨hcol, hrow, hsub⟩
          have hr_col : ∀ i : Fin (m + 1), reflMat (pad v) i 0 = if i = 0 then 1 else 0 := fun i => by
            simp [reflMat, pad, Matrix.one_apply, Matrix.vecMulVec_apply]
          have hr_row : ∀ j : Fin (m + 1), reflMat (pad v) 0 j = if j = 0 then 1 else 0 := fun j => by
            simp [reflMat, pad, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm]
          have hr_sub : (Matrix.of fun i j : Fin m => reflMat (pad v) i.succ j.succ) = reflMat v := by
            ext i j; simp [reflMat, pad, Matrix.one_apply, Matrix.vecMulVec_apply]
          refine ⟨fun i => ?_, fun j => ?_, ?_⟩
          · simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, hcol,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hr_col]
          · simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, hr_row,
              ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hrow]
          · ext i j
            simp only [List.map_cons, List.prod_cons, Matrix.of_apply, Matrix.mul_apply,
              Fin.sum_univ_succ, hr_col, Fin.succ_ne_zero, ↓reduceIte, hrow, mul_zero, zero_add]
            rw [← hsub, ← hr_sub]
            rfl
      rcases hpad_prod lsub with ⟨hcol, hrow, hsub⟩
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [hQ_row0 j, hrow j]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · rw [hQ_col0 i'.succ, hcol i'.succ]
        · have := congrFun (congrFun (hQsub_eq.trans hsub.symm) i') j'
          exact this
    -- Since `(pre.map reflMat).prod` has inverse `(pre.reverse.map reflMat).prod`:
    have hpre_inv : (pre.reverse.map reflMat).prod * (pre.map reflMat).prod = 1 := by
      clear hfix Q hQ_orth hQ_col0 hQ_row0 Qsub hQsub_orth lsub hlsub_unit hQsub_eq hQ_eq hpre_orth
      induction pre with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (reflMat v) (reflMat v),
          reflMat_mul_self v (hpre_unit v List.mem_cons_self), Matrix.one_mul]
        exact ihv (fun u hu => hpre_unit u (List.mem_cons_of_mem _ hu))
    refine ⟨pre.reverse ++ lsub.map pad, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · exact hpre_unit v (List.mem_reverse.mp hv1)
      · rcases List.mem_map.mp hv2 with ⟨u, hu, rfl⟩
        exact hpad_unit u (hlsub_unit u hu)
    · rw [List.map_append, List.prod_append, ← hQ_eq]
      simp only [Q, ← Matrix.mul_assoc, hpre_inv, Matrix.one_mul]

/-- Basis identification `K^4 ≃ M_2(K)` with `det(toMat2 im v) = v ⬝ᵥ v` and `e₃ = I_2`. -/
def toMat2 {K : Type*} [Field K] (im : K) (v : Fin 4 → K) : Matrix (Fin 2) (Fin 2) K :=
  !![v 3 + im * v 0, v 1 + im * v 2; -v 1 + im * v 2, v 3 - im * v 0]

/-- Inverse identification `M_2(K) ≃ K^4`. -/
def fromMat2 {K : Type*} [Field K] (im : K) (M : Matrix (Fin 2) (Fin 2) K) : Fin 4 → K :=
  ![-(im / 2) * (M 0 0 - M 1 1), (1 / 2 : K) * (M 0 1 - M 1 0),
    -(im / 2) * (M 0 1 + M 1 0), (1 / 2 : K) * (M 0 0 + M 1 1)]

lemma fromMat2_toMat2 {K : Type*} [Field K] [CharZero K] {im : K} (him : im ^ 2 = -1)
    (v : Fin 4 → K) : fromMat2 im (toMat2 im v) = v := by
  ext i
  fin_cases i <;>
    (simp [fromMat2, toMat2]; ring_nf; try rw [him]; ring)

lemma toMat2_fromMat2 {K : Type*} [Field K] [CharZero K] {im : K} (him : im ^ 2 = -1)
    (M : Matrix (Fin 2) (Fin 2) K) : toMat2 im (fromMat2 im M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [fromMat2, toMat2]; ring_nf; try rw [him]; ring)

lemma toMat2_add {K : Type*} [Field K] (im : K) (u v : Fin 4 → K) :
    toMat2 im (u + v) = toMat2 im u + toMat2 im v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat2] <;> ring

lemma toMat2_smul {K : Type*} [Field K] (im c : K) (v : Fin 4 → K) :
    toMat2 im (c • v) = c • toMat2 im v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat2] <;> ring

lemma det_toMat2 {K : Type*} [Field K] {im : K} (him : im ^ 2 = -1) (v : Fin 4 → K) :
    (toMat2 im v).det = v ⬝ᵥ v := by
  simp only [Matrix.det_fin_two, dotProduct, Fin.sum_univ_four]
  simp only [toMat2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have : (v 3 + im * v 0) * (v 3 - im * v 0) - (v 1 + im * v 2) * (-v 1 + im * v 2) =
      v 3 ^ 2 - im ^ 2 * v 0 ^ 2 + v 1 ^ 2 - im ^ 2 * v 2 ^ 2 := by ring
  rw [this, him]
  ring

/-- The homomorphism `SL_2(K) × SL_2(K) → SO_4(K)` given by `X ↦ A X adj(B)`. -/
def rho {K : Type*} [Field K] (im : K) (A B : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j => fromMat2 im (A * toMat2 im (Pi.single j 1) * B.adjugate) i

lemma rho_mulVec {K : Type*} [Field K] [CharZero K] {im : K} (_him : im ^ 2 = -1)
    (A B : Matrix (Fin 2) (Fin 2) K) (v : Fin 4 → K) :
    rho im A B *ᵥ v = fromMat2 im (A * toMat2 im v * B.adjugate) := by
  have hv : v = ∑ j : Fin 4, v j • Pi.single j 1 := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : toMat2 im v = ∑ j : Fin 4, v j • toMat2 im (Pi.single j 1) := by
    conv_lhs => rw [hv]
    rw [Fin.sum_univ_four, toMat2_add, toMat2_add, toMat2_add,
      toMat2_smul, toMat2_smul, toMat2_smul, toMat2_smul, Fin.sum_univ_four]
  have hfrom_add : ∀ M N : Matrix (Fin 2) (Fin 2) K,
      fromMat2 im (M + N) = fromMat2 im M + fromMat2 im N := fun M N => by
    ext r; fin_cases r <;> simp [fromMat2] <;> ring
  have hfrom_smul : ∀ (c : K) (M : Matrix (Fin 2) (Fin 2) K),
      fromMat2 im (c • M) = c • fromMat2 im M := fun c M => by
    ext r; fin_cases r <;> simp [fromMat2] <;> ring
  rw [hlin, Matrix.mul_sum, Matrix.sum_mul, Fin.sum_univ_four,
    hfrom_add, hfrom_add, hfrom_add]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hfrom_smul]
  ext i
  simp only [Matrix.mulVec, dotProduct, rho, Matrix.of_apply, Fin.sum_univ_four,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma rho_one {K : Type*} [Field K] [CharZero K] {im : K} (him : im ^ 2 = -1) :
    rho im 1 1 = 1 := by
  ext i j
  have h := congrFun (rho_mulVec him (1 : Matrix (Fin 2) (Fin 2) K) 1 (Pi.single j 1)) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Matrix.adjugate_one, fromMat2_toMat2 him,
    Pi.single_apply] using h

lemma rho_mul {K : Type*} [Field K] [CharZero K] {im : K} (him : im ^ 2 = -1)
    (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) K) :
    rho im (A₁ * A₂) (B₁ * B₂) = rho im A₁ B₁ * rho im A₂ B₂ := by
  ext i j
  have h1 := congrFun (rho_mulVec him (A₁ * A₂) (B₁ * B₂) (Pi.single j 1)) i
  have h2 := congrFun (by
    rw [← Matrix.mulVec_mulVec, rho_mulVec him A₂ B₂, rho_mulVec him A₁ B₁,
      toMat2_fromMat2 him]
    simp only [Matrix.mul_assoc] :
    (rho im A₁ B₁ * rho im A₂ B₂) *ᵥ Pi.single j 1 =
      fromMat2 im (A₁ * (A₂ * (toMat2 im (Pi.single j 1) * (B₂.adjugate * B₁.adjugate))))) i
  simp [Matrix.mulVec_single] at h1 h2
  rw [h1, h2, Matrix.adjugate_mul_distrib]
  simp only [Matrix.mul_assoc]

lemma rho_orth {K : Type*} [Field K] [CharZero K] {im : K} (him : im ^ 2 = -1)
    {A B : Matrix (Fin 2) (Fin 2) K} (hA : A.det = 1) (hB : B.det = 1) :
    (rho im A B)ᵀ * rho im A B = 1 := by
  have hquad : ∀ v : Fin 4 → K, (rho im A B *ᵥ v) ⬝ᵥ (rho im A B *ᵥ v) = v ⬝ᵥ v := fun v => by
    rw [rho_mulVec him, ← det_toMat2 him, toMat2_fromMat2 him, Matrix.det_mul, Matrix.det_mul,
      hA, one_mul, Matrix.det_adjugate, hB, one_pow, mul_one, det_toMat2 him]
  have hdot : ∀ u v : Fin 4 → K, (rho im A B *ᵥ u) ⬝ᵥ (rho im A B *ᵥ v) = u ⬝ᵥ v := by
    intro u v
    have h1 := hquad (u + v)
    have h2 := hquad u
    have h3 := hquad v
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (rho im A B *ᵥ v) (rho im A B *ᵥ u), h2, h3] at h1
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u] at h1
    have h2eq : (2 : K) * ((rho im A B *ᵥ u) ⬝ᵥ (rho im A B *ᵥ v)) = (2 : K) * (u ⬝ᵥ v) := by
      linear_combination h1
    exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) h2eq
  ext i j
  have h := hdot (Pi.single j 1) (Pi.single i 1)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single, Matrix.one_apply, dotProduct, Pi.single_apply, eq_comm] using h

/-- Polynomial version of `rho` for curves in `SL_2 × SL_2`. -/
noncomputable def rhoPoly {K : Type*} [Field K] (im : K)
    (A B : Matrix (Fin 2) (Fin 2) (Polynomial K)) : Matrix (Fin 4) (Fin 4) (Polynomial K) :=
  Matrix.of fun i j =>
    let X := (toMat2 im (Pi.single j 1)).map Polynomial.C
    let M := A * X * B.adjugate
    match i with
    | ⟨0, _⟩ => Polynomial.C (-(im / 2)) * (M 0 0 - M 1 1)
    | ⟨1, _⟩ => Polynomial.C (1 / 2) * (M 0 1 - M 1 0)
    | ⟨2, _⟩ => Polynomial.C (-(im / 2)) * (M 0 1 + M 1 0)
    | ⟨3, _⟩ => Polynomial.C (1 / 2) * (M 0 0 + M 1 1)

lemma rhoPoly_eval {K : Type*} [Field K] (im : K)
    (A B : Matrix (Fin 2) (Fin 2) (Polynomial K)) (t : K) :
    (rhoPoly im A B).map (Polynomial.eval t) =
      rho im (A.map (Polynomial.eval t)) (B.map (Polynomial.eval t)) := by
  ext i j
  have hM : (A * (toMat2 im (Pi.single j 1)).map Polynomial.C * B.adjugate).map (Polynomial.eval t) =
      A.map (Polynomial.eval t) * toMat2 im (Pi.single j 1) * (B.map (Polynomial.eval t)).adjugate := by
    rw [mat_map_eval_mul, mat_map_eval_mul, mat_map_eval_C, mat_map_eval_adjugate]
  have hM_entry : ∀ r s : Fin 2,
      Polynomial.eval t ((A * (toMat2 im (Pi.single j 1)).map Polynomial.C * B.adjugate) r s) =
      (A.map (Polynomial.eval t) * toMat2 im (Pi.single j 1) *
        (B.map (Polynomial.eval t)).adjugate) r s := fun r s => by
    rw [← hM]; rfl
  fin_cases i <;>
    simp [rhoPoly, rho, fromMat2, hM_entry]

lemma poly_eval_one_of_sq_one {K : Type*} [Field K] [CharZero K] (Q : Polynomial K)
    (hsq : ∀ t : K, Polynomial.eval t Q * Polynomial.eval t Q = 1)
    (h0 : Polynomial.eval 0 Q = 1) : Polynomial.eval 1 Q = 1 := by
  have hQ_zero : Q * Q - 1 = 0 := by
    classical
    by_contra hne
    have hfin : ((Q * Q - 1).roots.toFinset : Set K).Finite := Finset.finite_toSet _
    have huniv : (Set.univ : Set K) ⊆ ↑(Q * Q - 1).roots.toFinset := by
      intro t _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one]
      exact sub_eq_zero.mpr (hsq t)
    exact Set.infinite_univ (hfin.subset huniv)
  have hfac : (Q - 1) * (Q + 1) = 0 := by
    have h : (Q - 1) * (Q + 1) = Q * Q - 1 := by ring
    rw [h, hQ_zero]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hQ1 : Q = 1 := sub_eq_zero.mp h1
    rw [hQ1, Polynomial.eval_one]
  · have hQm1 : Q = -1 := eq_neg_of_add_eq_zero_left h2
    rw [hQm1, Polynomial.eval_neg, Polynomial.eval_one] at h0
    have : (2 : K) = 0 := by linear_combination -h0
    norm_num at this

lemma rho_det_one {K : Type*} [Field K] [CharZero K] {im : K} (him : im ^ 2 = -1)
    {A B : Matrix (Fin 2) (Fin 2) K} (hA : A.det = 1) (hB : B.det = 1) :
    (rho im A B).det = 1 := by
  -- First prove for `(A, 1)` and `(1, B)` via transvection induction on `SL_2(K)`.
  have htrans_left : ∀ (i j : Fin 2) (hij : i ≠ j) (c : K),
      (rho im (Matrix.transvection i j c) 1).det = 1 := by
    intro i j hij c
    let AP : Matrix (Fin 2) (Fin 2) (Polynomial K) :=
      1 + Matrix.single i j (Polynomial.C c * Polynomial.X)
    have hQ_eval : ∀ t : K,
        Polynomial.eval t (rhoPoly im AP 1).det = (rho im (Matrix.transvection i j (c * t)) 1).det := by
      intro t
      have hmap : AP.map (Polynomial.eval t) = Matrix.transvection i j (c * t) := by
        ext r s
        by_cases hr : i = r <;> by_cases hs : j = s <;> by_cases hrs : r = s <;>
          simp_all [AP, Matrix.transvection, Matrix.single]
      have h1map : (1 : Matrix (Fin 2) (Fin 2) (Polynomial K)).map (Polynomial.eval t) = 1 := by
        ext r s; by_cases h : r = s <;> simp [Matrix.one_apply, h]
      change (Polynomial.evalRingHom t) (rhoPoly im AP 1).det = _
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      change ((rhoPoly im AP 1).map (Polynomial.eval t)).det = _
      rw [rhoPoly_eval, hmap, h1map]
    have h1 : Polynomial.eval 1 (rhoPoly im AP 1).det = 1 := by
      apply poly_eval_one_of_sq_one (rhoPoly im AP 1).det
      · intro t
        rw [hQ_eval t]
        have horth := rho_orth him (Matrix.det_transvection_of_ne i j hij (c * t)) Matrix.det_one
        calc (rho im (Matrix.transvection i j (c * t)) 1).det *
              (rho im (Matrix.transvection i j (c * t)) 1).det
            = (rho im (Matrix.transvection i j (c * t)) 1)ᵀ.det *
              (rho im (Matrix.transvection i j (c * t)) 1).det := by rw [Matrix.det_transpose]
          _ = ((rho im (Matrix.transvection i j (c * t)) 1)ᵀ *
              rho im (Matrix.transvection i j (c * t)) 1).det := (Matrix.det_mul _ _).symm
          _ = 1 := by rw [horth, Matrix.det_one]
      · rw [hQ_eval 0, mul_zero, Matrix.transvection_zero, rho_one him, Matrix.det_one]
    rw [hQ_eval 1, mul_one] at h1
    exact h1
  have htrans_right : ∀ (i j : Fin 2) (hij : i ≠ j) (c : K),
      (rho im 1 (Matrix.transvection i j c)).det = 1 := by
    intro i j hij c
    let BP : Matrix (Fin 2) (Fin 2) (Polynomial K) :=
      1 + Matrix.single i j (Polynomial.C c * Polynomial.X)
    have hQ_eval : ∀ t : K,
        Polynomial.eval t (rhoPoly im 1 BP).det = (rho im 1 (Matrix.transvection i j (c * t))).det := by
      intro t
      have hmap : BP.map (Polynomial.eval t) = Matrix.transvection i j (c * t) := by
        ext r s
        by_cases hr : i = r <;> by_cases hs : j = s <;> by_cases hrs : r = s <;>
          simp_all [BP, Matrix.transvection, Matrix.single]
      have h1map : (1 : Matrix (Fin 2) (Fin 2) (Polynomial K)).map (Polynomial.eval t) = 1 := by
        ext r s; by_cases h : r = s <;> simp [Matrix.one_apply, h]
      change (Polynomial.evalRingHom t) (rhoPoly im 1 BP).det = _
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      change ((rhoPoly im 1 BP).map (Polynomial.eval t)).det = _
      rw [rhoPoly_eval, hmap, h1map]
    have h1 : Polynomial.eval 1 (rhoPoly im 1 BP).det = 1 := by
      apply poly_eval_one_of_sq_one (rhoPoly im 1 BP).det
      · intro t
        rw [hQ_eval t]
        have horth := rho_orth him Matrix.det_one (Matrix.det_transvection_of_ne i j hij (c * t))
        calc (rho im 1 (Matrix.transvection i j (c * t))).det *
              (rho im 1 (Matrix.transvection i j (c * t))).det
            = (rho im 1 (Matrix.transvection i j (c * t)))ᵀ.det *
              (rho im 1 (Matrix.transvection i j (c * t))).det := by rw [Matrix.det_transpose]
          _ = ((rho im 1 (Matrix.transvection i j (c * t)))ᵀ *
              rho im 1 (Matrix.transvection i j (c * t))).det := (Matrix.det_mul _ _).symm
          _ = 1 := by rw [horth, Matrix.det_one]
      · rw [hQ_eval 0, mul_zero, Matrix.transvection_zero, rho_one him, Matrix.det_one]
    rw [hQ_eval 1, mul_one] at h1
    exact h1
  have hleft : (rho im A 1).det = 1 := by
    apply Matrix.diagonal_transvection_induction (fun M => (rho im M 1).det = 1) A
    · intro D hD
      rw [hA, Matrix.det_diagonal, Fin.prod_univ_two] at hD
      have h0 : D 0 ≠ 0 := fun h => by simp [h] at hD
      have hD_eq : Matrix.diagonal D = diagPair (0 : Fin 2) 1 (D 0) := by
        ext r s
        fin_cases r <;> fin_cases s <;> simp [diagPair]
        exact eq_inv_of_mul_eq_one_right hD
      rw [hD_eq, diagPair_eq_transvections 0 1 (by decide) (D 0) h0]
      have hstep : ∀ X Y, (rho im X 1).det = 1 → (rho im Y 1).det = 1 →
          (rho im (X * Y) 1).det = 1 := fun X Y hX hY => by
        rw [show (1 : Matrix (Fin 2) (Fin 2) K) = 1 * 1 from (Matrix.mul_one 1).symm,
          rho_mul him, Matrix.det_mul, hX, hY, mul_one]
      exact hstep _ _ (hstep _ _ (hstep _ _ (htrans_left 1 0 (by decide) _)
        (htrans_left 0 1 (by decide) _)) (htrans_left 1 0 (by decide) _))
        (htrans_left 0 1 (by decide) _)
    · intro t; exact htrans_left t.i t.j t.hij t.c
    · intro X Y hX hY
      rw [show (1 : Matrix (Fin 2) (Fin 2) K) = 1 * 1 from (Matrix.mul_one 1).symm,
        rho_mul him, Matrix.det_mul, hX, hY, mul_one]
  have hright : (rho im 1 B).det = 1 := by
    apply Matrix.diagonal_transvection_induction (fun M => (rho im 1 M).det = 1) B
    · intro D hD
      rw [hB, Matrix.det_diagonal, Fin.prod_univ_two] at hD
      have h0 : D 0 ≠ 0 := fun h => by simp [h] at hD
      have hD_eq : Matrix.diagonal D = diagPair (0 : Fin 2) 1 (D 0) := by
        ext r s
        fin_cases r <;> fin_cases s <;> simp [diagPair]
        exact eq_inv_of_mul_eq_one_right hD
      rw [hD_eq, diagPair_eq_transvections 0 1 (by decide) (D 0) h0]
      have hstep : ∀ X Y, (rho im 1 X).det = 1 → (rho im 1 Y).det = 1 →
          (rho im 1 (X * Y)).det = 1 := fun X Y hX hY => by
        rw [show (1 : Matrix (Fin 2) (Fin 2) K) = 1 * 1 from (Matrix.mul_one 1).symm,
          rho_mul him, Matrix.det_mul, hX, hY, mul_one]
      exact hstep _ _ (hstep _ _ (hstep _ _ (htrans_right 1 0 (by decide) _)
        (htrans_right 0 1 (by decide) _)) (htrans_right 1 0 (by decide) _))
        (htrans_right 0 1 (by decide) _)
    · intro t; exact htrans_right t.i t.j t.hij t.c
    · intro X Y hX hY
      rw [show (1 : Matrix (Fin 2) (Fin 2) K) = 1 * 1 from (Matrix.mul_one 1).symm,
        rho_mul him, Matrix.det_mul, hX, hY, mul_one]
  rw [show A = A * 1 from (Matrix.mul_one A).symm,
    show B = 1 * B from (Matrix.one_mul B).symm,
    rho_mul him, Matrix.det_mul, hleft, hright, mul_one]

lemma rho_diag_mem_SO3 {K : Type*} [Field K] [CharZero K] {im : K} (him : im ^ 2 = -1)
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det = 1) :
    (∀ i : Fin 4, rho im A A i 3 = if i = 3 then 1 else 0) ∧
    (∀ j : Fin 4, rho im A A 3 j = if j = 3 then 1 else 0) := by
  have hcol : ∀ i : Fin 4, rho im A A i 3 = if i = 3 then 1 else 0 := fun i => by
    have he3 : toMat2 im (Pi.single (3 : Fin 4) (1 : K)) = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [toMat2]
    have h := congrFun (rho_mulVec him A A (Pi.single 3 1)) i
    rw [he3, Matrix.mul_one, Matrix.mul_adjugate, hA, one_smul] at h
    have hfrom1 : fromMat2 im (1 : Matrix (Fin 2) (Fin 2) K) = Pi.single 3 1 := by
      rw [← he3, fromMat2_toMat2 him]
    rw [hfrom1] at h
    simpa [Matrix.mulVec_single, Pi.single_apply] using h
  refine ⟨hcol, fun j => ?_⟩
  have horth := congrFun (congrFun (rho_orth him hA hA) 3) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply] at horth
  simpa [eq_comm] using horth

lemma reflMat_eq_rho_diag {K : Type*} [Field K] [CharZero K] {im : K} (him : im ^ 2 = -1)
    (v : Fin 4 → K) (hv : v ⬝ᵥ v = 1) :
    reflMat v = rho im (toMat2 im v) (toMat2 im v).adjugate * Matrix.diagonal ![1, 1, 1, -1] := by
  have hVdet : (toMat2 im v).det = 1 := (det_toMat2 him v).trans hv
  have hVadj : (toMat2 im v).adjugate.adjugate = toMat2 im v := by
    rw [Matrix.adjugate_adjugate', hVdet]; simp
  have hconj : ∀ x : Fin 4 → K,
      toMat2 im (Matrix.diagonal ![1, 1, 1, -1] *ᵥ x) = -(toMat2 im x).adjugate := fun x => by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [toMat2, Matrix.adjugate_fin_two, Matrix.mulVec_diagonal] <;> ring
  ext i j
  have h1 : (reflMat v *ᵥ Pi.single j 1) i =
      (fromMat2 im (-(toMat2 im v * (toMat2 im (Pi.single j 1)).adjugate * toMat2 im v))) i := by
    apply congrFun
    apply (show Function.Injective (toMat2 im) from
      Function.LeftInverse.injective (fromMat2_toMat2 him))
    rw [toMat2_fromMat2 him, reflMat_mulVec, sub_eq_add_neg, ← neg_smul, toMat2_add, toMat2_smul]
    -- Use the 2×2 identity `V * adj(X) + X * adj(V) = (2 * (v ⬝ᵥ x)) • 1` and `adj(V) * V = 1`.
    set x : Fin 4 → K := Pi.single j 1
    have hpol : toMat2 im v * (toMat2 im x).adjugate + toMat2 im x * (toMat2 im v).adjugate =
        (2 * (v ⬝ᵥ x)) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      ext r s
      fin_cases r <;> fin_cases s <;>
        (simp [toMat2, Matrix.adjugate_fin_two, dotProduct, Fin.sum_univ_four];
         ring_nf; try rw [him]; ring)
    have hmulV := congrArg (· * toMat2 im v) hpol
    rw [Matrix.add_mul, Matrix.mul_assoc (toMat2 im x), Matrix.adjugate_mul, hVdet, one_smul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at hmulV
    rw [neg_smul]
    calc toMat2 im x + -((2 * (v ⬝ᵥ x)) • toMat2 im v)
        = toMat2 im x - (2 * (v ⬝ᵥ x)) • toMat2 im v := (sub_eq_add_neg _ _).symm
      _ = toMat2 im x - (toMat2 im v * (toMat2 im x).adjugate * toMat2 im v + toMat2 im x) := by
          rw [← hmulV]
      _ = -(toMat2 im v * (toMat2 im x).adjugate * toMat2 im v) := by abel
  have h2 : ((rho im (toMat2 im v) (toMat2 im v).adjugate * Matrix.diagonal ![1, 1, 1, -1]) *ᵥ
      Pi.single j 1) i =
      (fromMat2 im (-(toMat2 im v * (toMat2 im (Pi.single j 1)).adjugate * toMat2 im v))) i := by
    rw [← Matrix.mulVec_mulVec, rho_mulVec him, hconj, hVadj, Matrix.mul_neg, Matrix.neg_mul]
  simpa [Matrix.mulVec_single] using h1.trans h2.symm

lemma reflMat_det {K : Type*} [Field K] [CharZero K] {im : K} (him : im ^ 2 = -1)
    (v : Fin 4 → K) (hv : v ⬝ᵥ v = 1) : (reflMat v).det = -1 := by
  have hVdet : (toMat2 im v).det = 1 := (det_toMat2 him v).trans hv
  have hVadj_det : (toMat2 im v).adjugate.det = 1 := by
    rw [Matrix.det_adjugate, hVdet, one_pow]
  rw [reflMat_eq_rho_diag him v hv, Matrix.det_mul, rho_det_one him hVdet hVadj_det,
    one_mul, Matrix.det_diagonal, Fin.prod_univ_four]
  simp

lemma adjugate_neg_two {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) :
    (-M).adjugate = -M.adjugate := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.adjugate_fin_two]

lemma reflMat_mul_reflMat {K : Type*} [Field K] [CharZero K] {im : K} (him : im ^ 2 = -1)
    (u v : Fin 4 → K) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    reflMat u * reflMat v =
      rho im (toMat2 im u * (toMat2 im v).adjugate)
        (((toMat2 im v).adjugate * toMat2 im u).adjugate) := by
  have hUdet : (toMat2 im u).det = 1 := (det_toMat2 him u).trans hu
  have hVdet : (toMat2 im v).det = 1 := (det_toMat2 him v).trans hv
  have hUadj : (toMat2 im u).adjugate.adjugate = toMat2 im u := by
    rw [Matrix.adjugate_adjugate', hUdet]; simp
  have hVadj : (toMat2 im v).adjugate.adjugate = toMat2 im v := by
    rw [Matrix.adjugate_adjugate', hVdet]; simp
  have hVUadj : ((toMat2 im v).adjugate * toMat2 im u).adjugate.adjugate =
      (toMat2 im v).adjugate * toMat2 im u := by
    rw [Matrix.adjugate_adjugate', Matrix.det_mul, Matrix.det_adjugate, hUdet, hVdet]; simp
  have hconj : ∀ x : Fin 4 → K,
      toMat2 im (Matrix.diagonal ![1, 1, 1, -1] *ᵥ x) = -(toMat2 im x).adjugate := fun x => by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [toMat2, Matrix.adjugate_fin_two, Matrix.mulVec_diagonal] <;> ring
  ext i j
  have h1 : ((reflMat u * reflMat v) *ᵥ Pi.single j 1) i =
      (fromMat2 im ((toMat2 im u * (toMat2 im v).adjugate) * toMat2 im (Pi.single j 1) *
        ((toMat2 im v).adjugate * toMat2 im u))) i := by
    have hXadj : (toMat2 im (Pi.single j 1)).adjugate.adjugate = toMat2 im (Pi.single j 1) := by
      rw [Matrix.adjugate_adjugate']; simp
    rw [reflMat_eq_rho_diag him u hu, reflMat_eq_rho_diag him v hv,
      Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      rho_mulVec him, hconj, rho_mulVec him, toMat2_fromMat2 him, hconj,
      hVadj, hUadj]
    simp only [Matrix.mul_neg, Matrix.neg_mul, adjugate_neg_two, neg_neg,
      Matrix.adjugate_mul_distrib, hXadj, Matrix.mul_assoc]
  have h2 : (rho im (toMat2 im u * (toMat2 im v).adjugate)
      (((toMat2 im v).adjugate * toMat2 im u).adjugate) *ᵥ Pi.single j 1) i =
      (fromMat2 im ((toMat2 im u * (toMat2 im v).adjugate) * toMat2 im (Pi.single j 1) *
        ((toMat2 im v).adjugate * toMat2 im u))) i := by
    rw [rho_mulVec him, hVUadj]
  simpa [Matrix.mulVec_single] using h1.trans h2.symm

lemma reflMat_mul_reflMat_SO3 {K : Type*} [Field K] [CharZero K] {im : K} (him : im ^ 2 = -1)
    (u v : Fin 4 → K) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hu3 : u 3 = 0) (hv3 : v 3 = 0) :
    reflMat u * reflMat v = rho im (-(toMat2 im u * toMat2 im v)) (-(toMat2 im u * toMat2 im v)) := by
  have hadj_u : (toMat2 im u).adjugate = -toMat2 im u := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [toMat2, Matrix.adjugate_fin_two, hu3]
  have hadj_v : (toMat2 im v).adjugate = -toMat2 im v := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [toMat2, Matrix.adjugate_fin_two, hv3]
  rw [reflMat_mul_reflMat him u v hu hv, hadj_v, Matrix.mul_neg, Matrix.neg_mul,
    adjugate_neg_two, Matrix.adjugate_mul_distrib, hadj_u, hadj_v]
  simp

lemma polyChain_SO4_rho {k : Type} [Field k] [CharZero k] {im : AlgebraicClosure k}
    (him : im ^ 2 = -1) {A B : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k)}
    (hA : A.det = 1) (hB : B.det = 1) :
    Relation.ReflTransGen (PolyStep (SO4 k)) 1 (rho im A B) := by
  have hmul_step : ∀ {X Y Z : Matrix (Fin 4) (Fin 4) (AlgebraicClosure k)},
      X.det = 1 → Xᵀ * X = 1 → PolyStep (SO4 k) Y Z → PolyStep (SO4 k) (X * Y) (X * Z) := by
    rintro X Y Z hXdet hXorth ⟨P, hP0, hP1, hPt⟩
    refine ⟨X.map Polynomial.C * P, ?_, ?_, fun t => ?_⟩
    · rw [mat_map_eval_mul, mat_map_eval_C, hP0]
    · rw [mat_map_eval_mul, mat_map_eval_C, hP1]
    · rcases hPt t with ⟨h, hh, hh_eq⟩
      rcases (mem_SO4_points k h).mp hh with ⟨hdet, horth⟩
      have hdet' : (X * P.map (Polynomial.eval t)).det = 1 := by
        rw [Matrix.det_mul, hXdet, one_mul, ← hh_eq, hdet]
      have horth' : (X * P.map (Polynomial.eval t))ᵀ * (X * P.map (Polynomial.eval t)) = 1 := by
        rw [← hh_eq, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hXorth,
          Matrix.one_mul, horth]
      refine ⟨glOfDetOne _ hdet', (mem_SO4_points k _).mpr ⟨hdet', horth'⟩, ?_⟩
      change X * P.map (Polynomial.eval t) = (X.map Polynomial.C * P).map (Polynomial.eval t)
      rw [mat_map_eval_mul, mat_map_eval_C]
  have hchain_mul : ∀ {X Y : Matrix (Fin 4) (Fin 4) (AlgebraicClosure k)},
      X.det = 1 → Xᵀ * X = 1 →
      Relation.ReflTransGen (PolyStep (SO4 k)) 1 X →
      Relation.ReflTransGen (PolyStep (SO4 k)) 1 Y →
      Relation.ReflTransGen (PolyStep (SO4 k)) 1 (X * Y) := by
    intro X Y hXd hXo hXc hYc
    have hXY : Relation.ReflTransGen (PolyStep (SO4 k)) (X * 1) (X * Y) := by
      induction hYc with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail (hmul_step hXd hXo hstep)
    rw [Matrix.mul_one] at hXY
    exact hXc.trans hXY
  have htrans_left : ∀ (i j : Fin 2) (hij : i ≠ j) (c : AlgebraicClosure k),
      PolyStep (SO4 k) 1 (rho im (Matrix.transvection i j c) 1) := by
    intro i j hij c
    let AP : Matrix (Fin 2) (Fin 2) (Polynomial (AlgebraicClosure k)) :=
      1 + Matrix.single i j (Polynomial.C c * Polynomial.X)
    have hAP : ∀ t, AP.map (Polynomial.eval t) = Matrix.transvection i j (c * t) := fun t => by
      ext r s
      by_cases hr : i = r <;> by_cases hs : j = s <;> by_cases hrs : r = s <;>
        simp_all [AP, Matrix.transvection, Matrix.single]
    have h1P : ∀ t, (1 : Matrix (Fin 2) (Fin 2) (Polynomial (AlgebraicClosure k))).map
        (Polynomial.eval t) = 1 := fun t => by
      ext r s; by_cases h : r = s <;> simp [Matrix.one_apply, h]
    refine ⟨rhoPoly im AP 1, ?_, ?_, fun t => ?_⟩
    · rw [rhoPoly_eval, hAP 0, h1P 0, mul_zero, Matrix.transvection_zero, rho_one him]
    · rw [rhoPoly_eval, hAP 1, h1P 1, mul_one]
    · rw [rhoPoly_eval, hAP t, h1P t]
      have hd := rho_det_one him (Matrix.det_transvection_of_ne i j hij (c * t)) Matrix.det_one
      have ho := rho_orth him (Matrix.det_transvection_of_ne i j hij (c * t)) Matrix.det_one
      exact ⟨glOfDetOne _ hd, (mem_SO4_points k _).mpr ⟨hd, ho⟩, rfl⟩
  have htrans_right : ∀ (i j : Fin 2) (hij : i ≠ j) (c : AlgebraicClosure k),
      PolyStep (SO4 k) 1 (rho im 1 (Matrix.transvection i j c)) := by
    intro i j hij c
    let BP : Matrix (Fin 2) (Fin 2) (Polynomial (AlgebraicClosure k)) :=
      1 + Matrix.single i j (Polynomial.C c * Polynomial.X)
    have hBP : ∀ t, BP.map (Polynomial.eval t) = Matrix.transvection i j (c * t) := fun t => by
      ext r s
      by_cases hr : i = r <;> by_cases hs : j = s <;> by_cases hrs : r = s <;>
        simp_all [BP, Matrix.transvection, Matrix.single]
    have h1P : ∀ t, (1 : Matrix (Fin 2) (Fin 2) (Polynomial (AlgebraicClosure k))).map
        (Polynomial.eval t) = 1 := fun t => by
      ext r s; by_cases h : r = s <;> simp [Matrix.one_apply, h]
    refine ⟨rhoPoly im 1 BP, ?_, ?_, fun t => ?_⟩
    · rw [rhoPoly_eval, hBP 0, h1P 0, mul_zero, Matrix.transvection_zero, rho_one him]
    · rw [rhoPoly_eval, hBP 1, h1P 1, mul_one]
    · rw [rhoPoly_eval, hBP t, h1P t]
      have hd := rho_det_one him Matrix.det_one (Matrix.det_transvection_of_ne i j hij (c * t))
      have ho := rho_orth him Matrix.det_one (Matrix.det_transvection_of_ne i j hij (c * t))
      exact ⟨glOfDetOne _ hd, (mem_SO4_points k _).mpr ⟨hd, ho⟩, rfl⟩
  have hleft : Relation.ReflTransGen (PolyStep (SO4 k)) 1 (rho im A 1) := by
    let P : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k) → Prop :=
      fun M => M.det = 1 ∧ Relation.ReflTransGen (PolyStep (SO4 k)) 1 (rho im M 1)
    suffices hP : P A from hP.2
    apply Matrix.diagonal_transvection_induction P A
    · intro D hD
      rw [hA, Matrix.det_diagonal, Fin.prod_univ_two] at hD
      have h0 : D 0 ≠ 0 := fun h => by simp [h] at hD
      have hD_eq : Matrix.diagonal D = diagPair (0 : Fin 2) 1 (D 0) := by
        ext r s
        fin_cases r <;> fin_cases s <;> simp [diagPair]
        exact eq_inv_of_mul_eq_one_right hD
      rw [hD_eq, diagPair_eq_transvections 0 1 (by decide) (D 0) h0]
      have ht : ∀ (u v : Fin 2) (huv : u ≠ v) (c : AlgebraicClosure k),
          P (Matrix.transvection u v c) := fun u v huv c =>
        ⟨Matrix.det_transvection_of_ne u v huv c,
          Relation.ReflTransGen.single (htrans_left u v huv c)⟩
      have hmul : ∀ X Y, P X → P Y → P (X * Y) := fun X Y hX hY =>
        ⟨by rw [Matrix.det_mul, hX.1, hY.1, mul_one], by
          rw [show (1 : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k)) = 1 * 1 from
            (Matrix.mul_one 1).symm, rho_mul him]
          exact hchain_mul (rho_det_one him hX.1 Matrix.det_one)
            (rho_orth him hX.1 Matrix.det_one) hX.2 hY.2⟩
      exact hmul _ _ (hmul _ _ (hmul _ _ (ht 1 0 (by decide) _) (ht 0 1 (by decide) _))
        (ht 1 0 (by decide) _)) (ht 0 1 (by decide) _)
    · intro t
      exact ⟨Matrix.det_transvection_of_ne t.i t.j t.hij t.c,
        Relation.ReflTransGen.single (htrans_left t.i t.j t.hij t.c)⟩
    · intro X Y hX hY
      exact ⟨by rw [Matrix.det_mul, hX.1, hY.1, mul_one], by
        rw [show (1 : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k)) = 1 * 1 from
          (Matrix.mul_one 1).symm, rho_mul him]
        exact hchain_mul (rho_det_one him hX.1 Matrix.det_one)
          (rho_orth him hX.1 Matrix.det_one) hX.2 hY.2⟩
  have hright : Relation.ReflTransGen (PolyStep (SO4 k)) 1 (rho im 1 B) := by
    let P : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k) → Prop :=
      fun M => M.det = 1 ∧ Relation.ReflTransGen (PolyStep (SO4 k)) 1 (rho im 1 M)
    suffices hP : P B from hP.2
    apply Matrix.diagonal_transvection_induction P B
    · intro D hD
      rw [hB, Matrix.det_diagonal, Fin.prod_univ_two] at hD
      have h0 : D 0 ≠ 0 := fun h => by simp [h] at hD
      have hD_eq : Matrix.diagonal D = diagPair (0 : Fin 2) 1 (D 0) := by
        ext r s
        fin_cases r <;> fin_cases s <;> simp [diagPair]
        exact eq_inv_of_mul_eq_one_right hD
      rw [hD_eq, diagPair_eq_transvections 0 1 (by decide) (D 0) h0]
      have ht : ∀ (u v : Fin 2) (huv : u ≠ v) (c : AlgebraicClosure k),
          P (Matrix.transvection u v c) := fun u v huv c =>
        ⟨Matrix.det_transvection_of_ne u v huv c,
          Relation.ReflTransGen.single (htrans_right u v huv c)⟩
      have hmul : ∀ X Y, P X → P Y → P (X * Y) := fun X Y hX hY =>
        ⟨by rw [Matrix.det_mul, hX.1, hY.1, mul_one], by
          rw [show (1 : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k)) = 1 * 1 from
            (Matrix.mul_one 1).symm, rho_mul him]
          exact hchain_mul (rho_det_one him Matrix.det_one hX.1)
            (rho_orth him Matrix.det_one hX.1) hX.2 hY.2⟩
      exact hmul _ _ (hmul _ _ (hmul _ _ (ht 1 0 (by decide) _) (ht 0 1 (by decide) _))
        (ht 1 0 (by decide) _)) (ht 0 1 (by decide) _)
    · intro t
      exact ⟨Matrix.det_transvection_of_ne t.i t.j t.hij t.c,
        Relation.ReflTransGen.single (htrans_right t.i t.j t.hij t.c)⟩
    · intro X Y hX hY
      exact ⟨by rw [Matrix.det_mul, hX.1, hY.1, mul_one], by
        rw [show (1 : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k)) = 1 * 1 from
          (Matrix.mul_one 1).symm, rho_mul him]
        exact hchain_mul (rho_det_one him Matrix.det_one hX.1)
          (rho_orth him Matrix.det_one hX.1) hX.2 hY.2⟩
  rw [show A = A * 1 from (Matrix.mul_one A).symm,
    show B = 1 * B from (Matrix.one_mul B).symm, rho_mul him]
  exact hchain_mul (rho_det_one him hA Matrix.det_one) (rho_orth him hA Matrix.det_one) hleft hright

lemma SO4_isConnected (k : Type) [Field k] [CharZero k] : (SO4 k).IsConnected := by
  apply isConnected_of_polyChain (SO4 k) (fun g hg => ((mem_SO4_points k g).mp hg).1)
  obtain ⟨im, him⟩ :=
    IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure k) (by norm_num : 0 < 2)
  intro g hg
  rcases (mem_SO4_points k g).mp hg with ⟨hdet, horth⟩
  obtain ⟨l, hl_unit, hl_eq⟩ := orth_eq_prod_refl g.1 horth
  have heven : Even l.length := by
    have hldet : (l.map reflMat).prod.det = (-1 : AlgebraicClosure k) ^ l.length := by
      clear hl_eq hdet
      induction l with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.det_mul, List.length_cons, pow_succ']
        rw [reflMat_det him v (hl_unit v List.mem_cons_self),
          ih (fun u hu => hl_unit u (List.mem_cons_of_mem _ hu))]
    rw [← hl_eq, hdet] at hldet
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hldet
    have : (2 : AlgebraicClosure k) = 0 := by linear_combination hldet
    norm_num at this
  have hrho_surj : ∀ (ls : List (Fin 4 → AlgebraicClosure k)),
      (∀ v ∈ ls, v ⬝ᵥ v = 1) → Even ls.length →
      ∃ A B : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k),
        A.det = 1 ∧ B.det = 1 ∧ (ls.map reflMat).prod = rho im A B := by
    intro ls
    induction hn : ls.length using Nat.strong_induction_on generalizing ls with
    | _ n ih =>
      intro hls hev
      match ls with
      | [] => exact ⟨1, 1, Matrix.det_one, Matrix.det_one, (rho_one him).symm⟩
      | [_] => rcases hev with ⟨r, hr⟩; rw [← hn] at hr; simp only [List.length_singleton] at hr; omega
      | u :: v :: rest =>
        have hlen : rest.length < n := by simp only [List.length_cons] at hn; omega
        have hev' : Even rest.length := by
          rcases hev with ⟨r, hr⟩
          rw [← hn] at hr
          simp only [List.length_cons] at hr
          exact ⟨r - 1, by omega⟩
        obtain ⟨A', B', hA', hB', hrest⟩ :=
          ih rest.length hlen rest rfl (fun w hw => hls w (by simp [hw])) hev'
        have hu := hls u (by simp)
        have hv := hls v (by simp)
        let A0 := toMat2 im u * (toMat2 im v).adjugate
        let B0 := ((toMat2 im v).adjugate * toMat2 im u).adjugate
        have hA0 : A0.det = 1 := by
          simp [A0, Matrix.det_mul, Matrix.det_adjugate, det_toMat2 him, hu, hv]
        have hB0 : B0.det = 1 := by
          simp [B0, Matrix.det_adjugate, Matrix.det_mul, det_toMat2 him, hu, hv]
        refine ⟨A0 * A', B0 * B', by simp [Matrix.det_mul, hA0, hA'],
          by simp [Matrix.det_mul, hB0, hB'], ?_⟩
        simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, hrest]
        rw [reflMat_mul_reflMat him u v hu hv, rho_mul him]
  obtain ⟨A, B, hA, hB, hAB⟩ := hrho_surj l hl_unit heven
  rw [hl_eq, hAB]
  exact polyChain_SO4_rho him hA hB

lemma SO3Emb_isConnected (k : Type) [Field k] [CharZero k] : (SO3Emb k).IsConnected := by
  apply isConnected_of_polyChain (SO3Emb k) (fun g hg => ((mem_SO3Emb_points k g).mp hg).1)
  obtain ⟨im, him⟩ :=
    IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure k) (by norm_num : 0 < 2)
  have hmul_step : ∀ {X Y Z : Matrix (Fin 4) (Fin 4) (AlgebraicClosure k)},
      (∃ hX ∈ (SO3Emb k).points (AlgebraicClosure k), hX.1 = X) →
      PolyStep (SO3Emb k) Y Z → PolyStep (SO3Emb k) (X * Y) (X * Z) := by
    rintro X Y Z ⟨hX, hhX, rfl⟩ ⟨P, hP0, hP1, hPt⟩
    refine ⟨hX.1.map Polynomial.C * P, ?_, ?_, fun t => ?_⟩
    · rw [mat_map_eval_mul, mat_map_eval_C, hP0]
    · rw [mat_map_eval_mul, mat_map_eval_C, hP1]
    · rcases hPt t with ⟨h, hh, hh_eq⟩
      refine ⟨hX * h, ((SO3Emb k).points _).mul_mem hhX hh, ?_⟩
      rw [Units.val_mul, hh_eq, mat_map_eval_mul, mat_map_eval_C]
  have hchain_mul : ∀ {X Y : Matrix (Fin 4) (Fin 4) (AlgebraicClosure k)},
      (∃ hX ∈ (SO3Emb k).points (AlgebraicClosure k), hX.1 = X) →
      Relation.ReflTransGen (PolyStep (SO3Emb k)) 1 X →
      Relation.ReflTransGen (PolyStep (SO3Emb k)) 1 Y →
      Relation.ReflTransGen (PolyStep (SO3Emb k)) 1 (X * Y) := by
    intro X Y hX hXc hYc
    have hXY : Relation.ReflTransGen (PolyStep (SO3Emb k)) (X * 1) (X * Y) := by
      induction hYc with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail (hmul_step hX hstep)
    rw [Matrix.mul_one] at hXY
    exact hXc.trans hXY
  have htrans : ∀ (i j : Fin 2) (hij : i ≠ j) (c : AlgebraicClosure k),
      PolyStep (SO3Emb k) 1 (rho im (Matrix.transvection i j c) (Matrix.transvection i j c)) := by
    intro i j hij c
    let AP : Matrix (Fin 2) (Fin 2) (Polynomial (AlgebraicClosure k)) :=
      1 + Matrix.single i j (Polynomial.C c * Polynomial.X)
    have hAP : ∀ t, AP.map (Polynomial.eval t) = Matrix.transvection i j (c * t) := fun t => by
      ext r s
      by_cases hr : i = r <;> by_cases hs : j = s <;> by_cases hrs : r = s <;>
        simp_all [AP, Matrix.transvection, Matrix.single]
    refine ⟨rhoPoly im AP AP, ?_, ?_, fun t => ?_⟩
    · rw [rhoPoly_eval, hAP 0, mul_zero, Matrix.transvection_zero, rho_one him]
    · rw [rhoPoly_eval, hAP 1, mul_one]
    · rw [rhoPoly_eval, hAP t]
      have ht_det := Matrix.det_transvection_of_ne i j hij (c * t)
      have hd := rho_det_one him ht_det ht_det
      have ho := rho_orth him ht_det ht_det
      have ⟨hcol, hrow⟩ := rho_diag_mem_SO3 him ht_det
      exact ⟨glOfDetOne _ hd, (mem_SO3Emb_points k _).mpr ⟨hd, ho, hcol, hrow⟩, rfl⟩
  have hrho_chain : ∀ A : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k), A.det = 1 →
      Relation.ReflTransGen (PolyStep (SO3Emb k)) 1 (rho im A A) := by
    intro A hA
    let P : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k) → Prop :=
      fun M => M.det = 1 ∧ Relation.ReflTransGen (PolyStep (SO3Emb k)) 1 (rho im M M)
    suffices hP : P A from hP.2
    have hmul : ∀ X Y, P X → P Y → P (X * Y) := fun X Y hX hY => by
      refine ⟨by rw [Matrix.det_mul, hX.1, hY.1, mul_one], ?_⟩
      rw [rho_mul him]
      have hd := rho_det_one him hX.1 hX.1
      have ho := rho_orth him hX.1 hX.1
      have ⟨hcol, hrow⟩ := rho_diag_mem_SO3 him hX.1
      exact hchain_mul ⟨glOfDetOne _ hd, (mem_SO3Emb_points k _).mpr ⟨hd, ho, hcol, hrow⟩, rfl⟩
        hX.2 hY.2
    apply Matrix.diagonal_transvection_induction P A
    · intro D hD
      rw [hA, Matrix.det_diagonal, Fin.prod_univ_two] at hD
      have h0 : D 0 ≠ 0 := fun h => by simp [h] at hD
      have hD_eq : Matrix.diagonal D = diagPair (0 : Fin 2) 1 (D 0) := by
        ext r s
        fin_cases r <;> fin_cases s <;> simp [diagPair]
        exact eq_inv_of_mul_eq_one_right hD
      rw [hD_eq, diagPair_eq_transvections 0 1 (by decide) (D 0) h0]
      have ht : ∀ (u v : Fin 2) (huv : u ≠ v) (c : AlgebraicClosure k),
          P (Matrix.transvection u v c) := fun u v huv c =>
        ⟨Matrix.det_transvection_of_ne u v huv c,
          Relation.ReflTransGen.single (htrans u v huv c)⟩
      exact hmul _ _ (hmul _ _ (hmul _ _ (ht 1 0 (by decide) _) (ht 0 1 (by decide) _))
        (ht 1 0 (by decide) _)) (ht 0 1 (by decide) _)
    · intro t
      exact ⟨Matrix.det_transvection_of_ne t.i t.j t.hij t.c,
        Relation.ReflTransGen.single (htrans t.i t.j t.hij t.c)⟩
    · exact hmul
  intro g hg
  rcases (mem_SO3Emb_points k g).mp hg with ⟨hdet, horth, hcol, hrow⟩
  -- Extract top-left `3 × 3` orthogonal matrix of `g`.
  let G3 : Matrix (Fin 3) (Fin 3) (AlgebraicClosure k) :=
    Matrix.of fun i j => g.1 i.castSucc j.castSucc
  have hG3_orth : G3ᵀ * G3 = 1 := by
    ext i j
    have hij := congrFun (congrFun horth i.castSucc) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hij
    have hlast : Fin.last 3 = (3 : Fin 4) := rfl
    have hne3 : ∀ x : Fin 3, x.castSucc ≠ (3 : Fin 4) := fun x => Fin.castSucc_ne_last x
    simp only [Matrix.transpose_apply, hlast, hrow, hne3, ↓reduceIte,
      mul_zero, add_zero, Matrix.one_apply, Fin.castSucc_inj] at hij
    simpa [G3, Matrix.mul_apply, Matrix.one_apply] using hij
  obtain ⟨l3, hl3_unit, hl3_eq⟩ := orth_eq_prod_refl G3 hG3_orth
  let pad3 : (Fin 3 → AlgebraicClosure k) → (Fin 4 → AlgebraicClosure k) :=
    fun v => Fin.snoc v 0
  have hpad3_unit : ∀ v, v ⬝ᵥ v = 1 → pad3 v ⬝ᵥ pad3 v = 1 := fun v hv => by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [pad3, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    exact hv
  have hpad3_last : ∀ v, pad3 v 3 = 0 := fun v => Fin.snoc_last _ _
  have hg_eq : g.1 = ((l3.map pad3).map reflMat).prod := by
    have hpad_prod : ∀ ls : List (Fin 3 → AlgebraicClosure k),
        let P := ((ls.map pad3).map reflMat).prod
        (∀ i : Fin 4, P i 3 = if i = 3 then 1 else 0) ∧
        (∀ j : Fin 4, P 3 j = if j = 3 then 1 else 0) ∧
        (Matrix.of fun i j : Fin 3 => P i.castSucc j.castSucc) = (ls.map reflMat).prod := by
      intro ls
      induction ls with
      | nil =>
        refine ⟨fun i => by simp [Matrix.one_apply], fun j => by simp [Matrix.one_apply, eq_comm],
          by ext i j; simp [Matrix.one_apply]⟩
      | cons v vs ihv =>
        rcases ihv with ⟨hPcol, hProw, hPsub⟩
        have hr_col : ∀ i : Fin 4, reflMat (pad3 v) i 3 = if i = 3 then 1 else 0 := fun i => by
          simp [reflMat, pad3, Matrix.one_apply, Matrix.vecMulVec_apply, hpad3_last]
        have hr_row : ∀ j : Fin 4, reflMat (pad3 v) 3 j = if j = 3 then 1 else 0 := fun j => by
          simp [reflMat, pad3, Matrix.one_apply, Matrix.vecMulVec_apply, hpad3_last, eq_comm]
        have hr_sub : (Matrix.of fun i j : Fin 3 => reflMat (pad3 v) i.castSucc j.castSucc) =
            reflMat v := by
          ext i j; simp [reflMat, pad3, Matrix.one_apply, Matrix.vecMulVec_apply]
        refine ⟨fun i => ?_, fun j => ?_, ?_⟩
        · simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, hPcol,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hr_col]
        · simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, hr_row,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hProw]
        · ext i j
          simp only [List.map_cons, List.prod_cons, Matrix.of_apply]
          rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          have hlast : Fin.last 3 = (3 : Fin 4) := rfl
          have hne3 : ∀ x : Fin 3, x.castSucc ≠ (3 : Fin 4) := fun x => Fin.castSucc_ne_last x
          simp only [hlast, hr_col, hne3, ↓reduceIte, hProw, mul_zero, add_zero]
          rw [← hPsub, ← hr_sub, Matrix.mul_apply]
          rfl
    rcases hpad_prod l3 with ⟨hPcol, hProw, hPsub⟩
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · change g.1 3 j = ((l3.map pad3).map reflMat).prod 3 j
      rw [hrow j, hProw j]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · change g.1 i'.castSucc 3 = ((l3.map pad3).map reflMat).prod i'.castSucc 3
        rw [hcol i'.castSucc, hPcol i'.castSucc]
      · exact congrFun (congrFun (hl3_eq.trans hPsub.symm) i') j'
  have heven : Even l3.length := by
    have hldet : ((l3.map pad3).map reflMat).prod.det = (-1 : AlgebraicClosure k) ^ l3.length := by
      clear hg_eq hl3_eq hdet
      induction l3 with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.det_mul, List.length_cons, pow_succ']
        rw [reflMat_det him (pad3 v) (hpad3_unit v (hl3_unit v List.mem_cons_self)),
          ih (fun u hu => hl3_unit u (List.mem_cons_of_mem _ hu))]
    rw [← hg_eq, hdet] at hldet
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hldet
    have : (2 : AlgebraicClosure k) = 0 := by linear_combination hldet
    norm_num at this
  have hrho3 : ∀ (ls : List (Fin 3 → AlgebraicClosure k)),
      (∀ v ∈ ls, v ⬝ᵥ v = 1) → Even ls.length →
      ∃ A : Matrix (Fin 2) (Fin 2) (AlgebraicClosure k),
        A.det = 1 ∧ ((ls.map pad3).map reflMat).prod = rho im A A := by
    intro ls
    induction hn : ls.length using Nat.strong_induction_on generalizing ls with
    | _ n ih =>
      intro hls hev
      match ls with
      | [] => exact ⟨1, Matrix.det_one, (rho_one him).symm⟩
      | [_] => rcases hev with ⟨r, hr⟩; rw [← hn] at hr; simp only [List.length_singleton] at hr; omega
      | u :: v :: rest =>
        have hlen : rest.length < n := by simp only [List.length_cons] at hn; omega
        have hev' : Even rest.length := by
          rcases hev with ⟨r, hr⟩
          rw [← hn] at hr
          simp only [List.length_cons] at hr
          exact ⟨r - 1, by omega⟩
        obtain ⟨A', hA', hrest⟩ :=
          ih rest.length hlen rest rfl (fun w hw => hls w (by simp [hw])) hev'
        have hu := hpad3_unit u (hls u (by simp))
        have hv := hpad3_unit v (hls v (by simp))
        let A0 := -(toMat2 im (pad3 u) * toMat2 im (pad3 v))
        have hA0 : A0.det = 1 := by
          simp [A0, Matrix.det_neg, Matrix.det_mul, det_toMat2 him, hu, hv]
        refine ⟨A0 * A', by simp [Matrix.det_mul, hA0, hA'], ?_⟩
        simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, hrest]
        rw [reflMat_mul_reflMat_SO3 him (pad3 u) (pad3 v) hu hv (hpad3_last u) (hpad3_last v),
          rho_mul him]
  obtain ⟨A, hA, hAeq⟩ := hrho3 l3 hl3_unit heven
  rw [hg_eq, hAeq]
  exact hrho_chain A hA

end Connectedness

/-! ## Section 3: Lie Algebras, Semisimplicity, and Cartan Involution -/

section LieAlgebras

lemma dualUnit_apply {k : Type} [CommRing k] {n : ℕ} (X : Matrix (Fin n) (Fin n) k)
    (i j : Fin n) :
    (dualUnit X).1 i j =
      TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) k) i j) + TrivSqZeroExt.inr (X i j) := by
  apply TrivSqZeroExt.ext
  · change ((TrivSqZeroExt.inl (1 : Matrix (Fin n) (Fin n) k) + TrivSqZeroExt.inr X).fst) i j = _
    simp
  · change ((TrivSqZeroExt.inl (1 : Matrix (Fin n) (Fin n) k) + TrivSqZeroExt.inr X).snd) i j = _
    simp

lemma dualUnit_inv_apply {k : Type} [CommRing k] {n : ℕ} (X : Matrix (Fin n) (Fin n) k)
    (i j : Fin n) :
    (dualUnit X)⁻¹.1 i j =
      TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) k) i j) + TrivSqZeroExt.inr (-X i j) := by
  apply TrivSqZeroExt.ext
  · change ((TrivSqZeroExt.inl (1 : Matrix (Fin n) (Fin n) k) + TrivSqZeroExt.inr (-X)).fst) i j = _
    simp
  · change ((TrivSqZeroExt.inl (1 : Matrix (Fin n) (Fin n) k) + TrivSqZeroExt.inr (-X)).snd) i j = _
    simp

lemma dualUnit_det {k : Type} [CommRing k] {n : ℕ} (X : Matrix (Fin n) (Fin n) k) :
    (dualUnit X).1.det = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (Matrix.trace X) := by
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
  have hrest : ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      Equiv.Perm.sign σ • ∏ i : Fin n, (dualUnit X).1 (σ i) i = 0 := by
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hne1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hex : ∃ i : Fin n, σ i ≠ i := by
      by_contra h
      push Not at h
      exact hne1 (Equiv.Perm.ext h)
    rcases hex with ⟨i, hi⟩
    set j : Fin n := σ i
    have hij : j ≠ i := hi
    have hσj : σ j ≠ j := fun h => hij (σ.injective h)
    have hprod_zero : ∏ m : Fin n, (dualUnit X).1 (σ m) m = 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem, ← mul_assoc]
      have h1 : (dualUnit X).1 (σ i) i = TrivSqZeroExt.inr (X (σ i) i) := by
        rw [dualUnit_apply, Matrix.one_apply, if_neg hi, TrivSqZeroExt.inl_zero, zero_add]
      have h2 : (dualUnit X).1 (σ j) j = TrivSqZeroExt.inr (X (σ j) j) := by
        rw [dualUnit_apply, Matrix.one_apply, if_neg hσj, TrivSqZeroExt.inl_zero, zero_add]
      rw [h1, h2, TrivSqZeroExt.inr_mul_inr, zero_mul]
    rw [hprod_zero, smul_zero]
  rw [hrest, add_zero, Equiv.Perm.sign_one, one_smul]
  have hprod : ∀ s : Finset (Fin n),
      ∏ i ∈ s, (dualUnit X).1 i i =
        TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (∑ i ∈ s, X i i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, dualUnit_apply, Matrix.one_apply_eq]
      apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, add_comm]
  simpa [Equiv.Perm.one_apply, Matrix.trace, Matrix.diag_apply] using hprod Finset.univ

lemma dualUnit_transpose_mul {k : Type} [CommRing k] {n : ℕ} (X : Matrix (Fin n) (Fin n) k) :
    (dualUnit X).1ᵀ * (dualUnit X).1 =
      Matrix.dualNumberEquiv.symm (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (Xᵀ + X)) := by
  have hT : (dualUnit X).1ᵀ =
      Matrix.dualNumberEquiv.symm (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr Xᵀ) := by
    ext i j
    · change ((dualUnit X).1 j i).fst = _
      rw [dualUnit_apply]
      change ((1 : Matrix (Fin n) (Fin n) k) j i) + 0 = (1 : Matrix (Fin n) (Fin n) k) i j + 0
      simp [Matrix.one_apply, eq_comm]
    · change ((dualUnit X).1 j i).snd = _
      rw [dualUnit_apply]
      change (0 : k) + X j i = (0 : k) + X j i
      rfl
  rw [hT]
  change Matrix.dualNumberEquiv.symm _ * Matrix.dualNumberEquiv.symm _ = _
  rw [← map_mul]
  congr 1
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, add_comm]

lemma mem_SL4_LieAlg {k : Type} [Field k] (X : Matrix (Fin 4) (Fin 4) k) :
    X ∈ (SL4 k).lieSubmodule ↔ Matrix.trace X = 0 := by
  change dualUnit X ∈ (SL4 k).points (DualNumber k) ↔ Matrix.trace X = 0
  rw [mem_SL4_points, dualUnit_det]
  constructor
  · intro h
    have hsnd := congrArg TrivSqZeroExt.snd h
    simpa using hsnd
  · intro h
    rw [h, TrivSqZeroExt.inr_zero, add_zero]
    rfl

lemma dualUnit_mem_SO4_iff {k : Type} [Field k] [CharZero k] (X : Matrix (Fin 4) (Fin 4) k) :
    ((dualUnit X).1.det = 1 ∧ (dualUnit X).1ᵀ * (dualUnit X).1 = 1) ↔ Xᵀ + X = 0 := by
  rw [dualUnit_det, dualUnit_transpose_mul]
  constructor
  · rintro ⟨_, horth⟩
    have h1 : (1 : Matrix (Fin 4) (Fin 4) (DualNumber k)) =
        Matrix.dualNumberEquiv.symm (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 0) := by
      have : (TrivSqZeroExt.inl (1 : Matrix (Fin 4) (Fin 4) k) + TrivSqZeroExt.inr 0 :
          DualNumber (Matrix (Fin 4) (Fin 4) k)) = 1 := by simp
      rw [this, map_one]
    rw [h1] at horth
    have h2 := Matrix.dualNumberEquiv.symm.injective horth
    have hsnd := congrArg TrivSqZeroExt.snd h2
    simpa using hsnd
  · intro hskew
    have hdiag : ∀ i : Fin 4, X i i = 0 := fun i => by
      have hi := congrFun (congrFun hskew i) i
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hi
      have h2 : (2 : k) * X i i = 0 := by linear_combination hi
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have htr : Matrix.trace X = 0 := by
      simp [Matrix.trace, Matrix.diag_apply, hdiag]
    refine ⟨?_, ?_⟩
    · rw [htr, TrivSqZeroExt.inr_zero, add_zero]; rfl
    · rw [hskew, TrivSqZeroExt.inr_zero, add_zero]
      have : (TrivSqZeroExt.inl (1 : Matrix (Fin 4) (Fin 4) k) :
          DualNumber (Matrix (Fin 4) (Fin 4) k)) = 1 := by ext <;> simp
      rw [this, map_one]

lemma mem_SO4_LieAlg {k : Type} [Field k] [CharZero k] (X : Matrix (Fin 4) (Fin 4) k) :
    X ∈ (SO4 k).lieSubmodule ↔ Xᵀ + X = 0 := by
  change dualUnit X ∈ (SO4 k).points (DualNumber k) ↔ Xᵀ + X = 0
  rw [mem_SO4_points]
  exact dualUnit_mem_SO4_iff X

lemma mem_SO3Emb_LieAlg {k : Type} [Field k] [CharZero k] (X : Matrix (Fin 4) (Fin 4) k) :
    X ∈ (SO3Emb k).lieSubmodule ↔
      Xᵀ + X = 0 ∧ (∀ i : Fin 4, X i 3 = 0) ∧ (∀ j : Fin 4, X 3 j = 0) := by
  change dualUnit X ∈ (SO3Emb k).points (DualNumber k) ↔ _
  rw [mem_SO3Emb_points]
  have hSO4 := dualUnit_mem_SO4_iff X
  constructor
  · rintro ⟨hd, ho, hcol, hrow⟩
    refine ⟨hSO4.mp ⟨hd, ho⟩, fun i => ?_, fun j => ?_⟩
    · have hi := congrArg TrivSqZeroExt.snd (hcol i)
      rw [dualUnit_apply] at hi
      by_cases h : i = 3
      · subst h; simpa using hi
      · simpa [h] using hi
    · have hj := congrArg TrivSqZeroExt.snd (hrow j)
      rw [dualUnit_apply] at hj
      by_cases h : j = 3
      · subst h; simpa using hj
      · simpa [h] using hj
  · rintro ⟨hskew, hcol, hrow⟩
    rcases hSO4.mpr hskew with ⟨hd, ho⟩
    refine ⟨hd, ho, fun i => ?_, fun j => ?_⟩
    · rw [dualUnit_apply, hcol i, TrivSqZeroExt.inr_zero, add_zero]
      by_cases h : i = 3 <;> simp [Matrix.one_apply, h]
    · rw [dualUnit_apply, hrow j, TrivSqZeroExt.inr_zero, add_zero]
      by_cases h : j = 3 <;> simp [Matrix.one_apply, h, eq_comm]

lemma killingForm_eq_sum_of_equiv {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] [DecidableEq ι] (e : L ≃ₗ[k] (ι → k)) (X Y : L) :
    killingForm k L X Y = ∑ i : ι, e ⁅X, ⁅Y, e.symm (Pi.single i 1)⁆⁆ i := by
  let b : Module.Basis ι k L := (Pi.basisFun k ι).map e.symm
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LieAlgebra.ad_apply, b, Module.Basis.map_repr, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Pi.basisFun_repr, Module.Basis.map_apply, Pi.basisFun_apply]

lemma isSemisimple_of_killingForm_nondeg {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [Fintype ι] [DecidableEq ι] (e : L ≃ₗ[k] (ι → k))
    (hnd : ∀ X : L, (∀ Y : L, killingForm k L X Y = 0) → X = 0) :
    LieAlgebra.IsSemisimple k L := by
  have : Module.Finite k L := Module.Finite.of_basis ((Pi.basisFun k ι).map e.symm)
  have : LieAlgebra.IsKilling k L := by
    constructor
    ext X
    simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_bot, LieSubmodule.mem_top,
      forall_true_left]
    exact ⟨fun hX => hnd X fun Y => by rw [LieModule.traceForm_comm]; exact hX Y,
      fun hX Y => by rw [hX]; simp⟩
  exact LieAlgebra.IsKilling.instSemisimple k L

/-- Coordinate equivalence `Lie(SO_3) ≃ₗ[k] (Fin 3 → k)`. -/
noncomputable def equivSO3 (k : Type) [Field k] [CharZero k] :
    (SO3Emb k).LieAlg ≃ₗ[k] (Fin 3 → k) where
  toFun X := ![X.1 0 1, X.1 0 2, X.1 1 2]
  map_add' X Y := by ext i; fin_cases i <;> rfl
  map_smul' c X := by ext i; fin_cases i <;> simp
  invFun v := ⟨!![0, v 0, v 1, 0; -v 0, 0, v 2, 0; -v 1, -v 2, 0, 0; 0, 0, 0, 0],
    (mem_SO3Emb_LieAlg _).mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp,
      fun i => by fin_cases i <;> simp, fun j => by fin_cases j <;> simp⟩⟩
  left_inv X := by
    rcases (mem_SO3Emb_LieAlg X.1).mp X.2 with ⟨hskew, hcol, hrow⟩
    have hij : ∀ i j : Fin 4, X.1 j i = -X.1 i j := fun i j => by
      have h := congrFun (congrFun hskew i) j
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      exact eq_neg_of_add_eq_zero_left h
    have hdiag : ∀ i : Fin 4, X.1 i i = 0 := fun i => by
      have h := congrFun (congrFun hskew i) i
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      have h2 : (2 : k) * X.1 i i = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have h10 := hij 0 1; have h20 := hij 0 2; have h21 := hij 1 2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hdiag, hcol, hrow, h10, h20, h21]
  right_inv v := by ext i; fin_cases i <;> simp

lemma killingForm_SO3Emb {k : Type} [Field k] [CharZero k] (X Y : (SO3Emb k).LieAlg) :
    killingForm k (SO3Emb k).LieAlg X Y =
      -2 * (X.1 0 1 * Y.1 0 1 + X.1 0 2 * Y.1 0 2 + X.1 1 2 * Y.1 1 2) := by
  have hX := (equivSO3 k).left_inv X
  have hY := (equivSO3 k).left_inv Y
  have hXeq : X.1 = !![0, X.1 0 1, X.1 0 2, 0; -X.1 0 1, 0, X.1 1 2, 0;
      -X.1 0 2, -X.1 1 2, 0, 0; 0, 0, 0, 0] := by
    simpa [equivSO3] using (congrArg Subtype.val hX).symm
  have hYeq : Y.1 = !![0, Y.1 0 1, Y.1 0 2, 0; -Y.1 0 1, 0, Y.1 1 2, 0;
      -Y.1 0 2, -Y.1 1 2, 0, 0; 0, 0, 0, 0] := by
    simpa [equivSO3] using (congrArg Subtype.val hY).symm
  rw [killingForm_eq_sum_of_equiv (equivSO3 k), Fin.sum_univ_three]
  change (X.1 * (Y.1 * ((equivSO3 k).symm (Pi.single 0 1)).1 -
        ((equivSO3 k).symm (Pi.single 0 1)).1 * Y.1) -
      (Y.1 * ((equivSO3 k).symm (Pi.single 0 1)).1 -
        ((equivSO3 k).symm (Pi.single 0 1)).1 * Y.1) * X.1) 0 1 +
    (X.1 * (Y.1 * ((equivSO3 k).symm (Pi.single 1 1)).1 -
        ((equivSO3 k).symm (Pi.single 1 1)).1 * Y.1) -
      (Y.1 * ((equivSO3 k).symm (Pi.single 1 1)).1 -
        ((equivSO3 k).symm (Pi.single 1 1)).1 * Y.1) * X.1) 0 2 +
    (X.1 * (Y.1 * ((equivSO3 k).symm (Pi.single 2 1)).1 -
        ((equivSO3 k).symm (Pi.single 2 1)).1 * Y.1) -
      (Y.1 * ((equivSO3 k).symm (Pi.single 2 1)).1 -
        ((equivSO3 k).symm (Pi.single 2 1)).1 * Y.1) * X.1) 1 2 = _
  have hE0 : ((equivSO3 k).symm (Pi.single 0 1)).1 =
      !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [equivSO3]
  have hE1 : ((equivSO3 k).symm (Pi.single 1 1)).1 =
      !![0, 0, 1, 0; 0, 0, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [equivSO3]
  have hE2 : ((equivSO3 k).symm (Pi.single 2 1)).1 =
      !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [equivSO3]
  set x01 := X.1 0 1; set x02 := X.1 0 2; set x12 := X.1 1 2
  set y01 := Y.1 0 1; set y02 := Y.1 0 2; set y12 := Y.1 1 2
  rw [hXeq, hYeq, hE0, hE1, hE2]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val]
  ring

lemma SO3Emb_isSemisimple (k : Type) [Field k] [CharZero k] :
    LieAlgebra.IsSemisimple k (SO3Emb k).LieAlg := by
  apply isSemisimple_of_killingForm_nondeg (equivSO3 k)
  intro X hX
  apply (equivSO3 k).injective
  ext i
  have hY : killingForm k (SO3Emb k).LieAlg X ((equivSO3 k).symm (Pi.single i 1)) = 0 := hX _
  rw [killingForm_SO3Emb] at hY
  fin_cases i <;> simpa [equivSO3, Pi.single_apply] using hY

/-- Coordinate equivalence `Lie(SO_4) ≃ₗ[k] (Fin 6 → k)`. -/
noncomputable def equivSO4 (k : Type) [Field k] [CharZero k] :
    (SO4 k).LieAlg ≃ₗ[k] (Fin 6 → k) where
  toFun X := ![X.1 0 1, X.1 0 2, X.1 0 3, X.1 1 2, X.1 1 3, X.1 2 3]
  map_add' X Y := by ext i; fin_cases i <;> rfl
  map_smul' c X := by ext i; fin_cases i <;> simp
  invFun v := ⟨!![0, v 0, v 1, v 2; -v 0, 0, v 3, v 4; -v 1, -v 3, 0, v 5; -v 2, -v 4, -v 5, 0],
    (mem_SO4_LieAlg _).mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
  left_inv X := by
    have hskew := (mem_SO4_LieAlg X.1).mp X.2
    have hij : ∀ i j : Fin 4, X.1 j i = -X.1 i j := fun i j => by
      have h := congrFun (congrFun hskew i) j
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      exact eq_neg_of_add_eq_zero_left h
    have hdiag : ∀ i : Fin 4, X.1 i i = 0 := fun i => by
      have h := congrFun (congrFun hskew i) i
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      have h2 : (2 : k) * X.1 i i = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have h10 := hij 0 1; have h20 := hij 0 2; have h30 := hij 0 3
    have h21 := hij 1 2; have h31 := hij 1 3; have h32 := hij 2 3
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hdiag, h10, h20, h30, h21, h31, h32]
  right_inv v := by ext i; fin_cases i <;> simp

lemma killingForm_SO4 {k : Type} [Field k] [CharZero k] (X Y : (SO4 k).LieAlg) :
    killingForm k (SO4 k).LieAlg X Y =
      -4 * (X.1 0 1 * Y.1 0 1 + X.1 0 2 * Y.1 0 2 + X.1 0 3 * Y.1 0 3 +
            X.1 1 2 * Y.1 1 2 + X.1 1 3 * Y.1 1 3 + X.1 2 3 * Y.1 2 3) := by
  have hXeq : X.1 = !![0, X.1 0 1, X.1 0 2, X.1 0 3; -X.1 0 1, 0, X.1 1 2, X.1 1 3;
      -X.1 0 2, -X.1 1 2, 0, X.1 2 3; -X.1 0 3, -X.1 1 3, -X.1 2 3, 0] := by
    simpa [equivSO4] using (congrArg Subtype.val ((equivSO4 k).left_inv X)).symm
  have hYeq : Y.1 = !![0, Y.1 0 1, Y.1 0 2, Y.1 0 3; -Y.1 0 1, 0, Y.1 1 2, Y.1 1 3;
      -Y.1 0 2, -Y.1 1 2, 0, Y.1 2 3; -Y.1 0 3, -Y.1 1 3, -Y.1 2 3, 0] := by
    simpa [equivSO4] using (congrArg Subtype.val ((equivSO4 k).left_inv Y)).symm
  rw [killingForm_eq_sum_of_equiv (equivSO4 k), Fin.sum_univ_six]
  change (X.1 * (Y.1 * ((equivSO4 k).symm (Pi.single 0 1)).1 -
        ((equivSO4 k).symm (Pi.single 0 1)).1 * Y.1) -
      (Y.1 * ((equivSO4 k).symm (Pi.single 0 1)).1 -
        ((equivSO4 k).symm (Pi.single 0 1)).1 * Y.1) * X.1) 0 1 +
    (X.1 * (Y.1 * ((equivSO4 k).symm (Pi.single 1 1)).1 -
        ((equivSO4 k).symm (Pi.single 1 1)).1 * Y.1) -
      (Y.1 * ((equivSO4 k).symm (Pi.single 1 1)).1 -
        ((equivSO4 k).symm (Pi.single 1 1)).1 * Y.1) * X.1) 0 2 +
    (X.1 * (Y.1 * ((equivSO4 k).symm (Pi.single 2 1)).1 -
        ((equivSO4 k).symm (Pi.single 2 1)).1 * Y.1) -
      (Y.1 * ((equivSO4 k).symm (Pi.single 2 1)).1 -
        ((equivSO4 k).symm (Pi.single 2 1)).1 * Y.1) * X.1) 0 3 +
    (X.1 * (Y.1 * ((equivSO4 k).symm (Pi.single 3 1)).1 -
        ((equivSO4 k).symm (Pi.single 3 1)).1 * Y.1) -
      (Y.1 * ((equivSO4 k).symm (Pi.single 3 1)).1 -
        ((equivSO4 k).symm (Pi.single 3 1)).1 * Y.1) * X.1) 1 2 +
    (X.1 * (Y.1 * ((equivSO4 k).symm (Pi.single 4 1)).1 -
        ((equivSO4 k).symm (Pi.single 4 1)).1 * Y.1) -
      (Y.1 * ((equivSO4 k).symm (Pi.single 4 1)).1 -
        ((equivSO4 k).symm (Pi.single 4 1)).1 * Y.1) * X.1) 1 3 +
    (X.1 * (Y.1 * ((equivSO4 k).symm (Pi.single 5 1)).1 -
        ((equivSO4 k).symm (Pi.single 5 1)).1 * Y.1) -
      (Y.1 * ((equivSO4 k).symm (Pi.single 5 1)).1 -
        ((equivSO4 k).symm (Pi.single 5 1)).1 * Y.1) * X.1) 2 3 = _
  have hE0 : ((equivSO4 k).symm (Pi.single 0 1)).1 =
      !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [equivSO4]
  have hE1 : ((equivSO4 k).symm (Pi.single 1 1)).1 =
      !![0, 0, 1, 0; 0, 0, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [equivSO4]
  have hE2 : ((equivSO4 k).symm (Pi.single 2 1)).1 =
      !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [equivSO4]
  have hE3 : ((equivSO4 k).symm (Pi.single 3 1)).1 =
      !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [equivSO4]
  have hE4 : ((equivSO4 k).symm (Pi.single 4 1)).1 =
      !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, -1, 0, 0] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [equivSO4]
  have hE5 : ((equivSO4 k).symm (Pi.single 5 1)).1 =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [equivSO4]
  set x01 := X.1 0 1; set x02 := X.1 0 2; set x03 := X.1 0 3
  set x12 := X.1 1 2; set x13 := X.1 1 3; set x23 := X.1 2 3
  set y01 := Y.1 0 1; set y02 := Y.1 0 2; set y03 := Y.1 0 3
  set y12 := Y.1 1 2; set y13 := Y.1 1 3; set y23 := Y.1 2 3
  rw [hXeq, hYeq, hE0, hE1, hE2, hE3, hE4, hE5]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val]
  ring

lemma SO4_isSemisimple (k : Type) [Field k] [CharZero k] :
    LieAlgebra.IsSemisimple k (SO4 k).LieAlg := by
  apply isSemisimple_of_killingForm_nondeg (equivSO4 k)
  intro X hX
  apply (equivSO4 k).injective
  ext i
  have hY : killingForm k (SO4 k).LieAlg X ((equivSO4 k).symm (Pi.single i 1)) = 0 := hX _
  rw [killingForm_SO4] at hY
  fin_cases i <;> simpa [equivSO4, Pi.single_apply] using hY

/-- Index set for the 15 coordinates of `Lie(SL_4)`: all `(i, j) ≠ (3, 3)`. -/
abbrev SL4Idx := {p : Fin 4 × Fin 4 // p ≠ (3, 3)}

/-- Coordinate equivalence `Lie(SL_4) ≃ₗ[k] (SL4Idx → k)`. -/
noncomputable def equivSL4 (k : Type) [Field k] :
    (SL4 k).LieAlg ≃ₗ[k] (SL4Idx → k) where
  toFun X p := X.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨Matrix.of fun i j =>
      if h : (i, j) = (3, 3) then
        -(v ⟨(0, 0), by decide⟩ + v ⟨(1, 1), by decide⟩ + v ⟨(2, 2), by decide⟩)
      else v ⟨(i, j), h⟩,
    (mem_SL4_LieAlg _).mpr (by
      have h0 : ((0 : Fin 4), (0 : Fin 4)) ≠ (3, 3) := by decide
      have h1 : ((1 : Fin 4), (1 : Fin 4)) ≠ (3, 3) := by decide
      have h2 : ((2 : Fin 4), (2 : Fin 4)) ≠ (3, 3) := by decide
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four, Matrix.of_apply,
        dif_neg h0, dif_neg h1, dif_neg h2, ↓reduceDIte]
      ring)⟩
  left_inv X := by
    have htr := (mem_SL4_LieAlg X.1).mp X.2
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four] at htr
    apply Subtype.ext
    ext i j
    by_cases h : (i, j) = (3, 3)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp only [Matrix.of_apply, ↓reduceDIte]
      linear_combination -htr
    · simp only [Matrix.of_apply, dif_neg h]
  right_inv v := by
    ext ⟨⟨i, j⟩, h⟩
    simp only [Matrix.of_apply, dif_neg h]

lemma equivSL4_symm_single {k : Type} [Field k] (p : SL4Idx) :
    ((equivSL4 k).symm (Pi.single p (1 : k))).1 =
      if p.1.1 = p.1.2 then Matrix.single p.1.1 p.1.2 (1 : k) - Matrix.single 3 3 (1 : k)
      else Matrix.single p.1.1 p.1.2 (1 : k) := by
  ext i j
  let v : SL4Idx → k := Pi.single p (1 : k)
  change (if h : (i, j) = (3, 3) then
      -(v ⟨(0, 0), by decide⟩ + v ⟨(1, 1), by decide⟩ + v ⟨(2, 2), by decide⟩)
    else v ⟨(i, j), h⟩) = _
  rcases p with ⟨⟨a, b⟩, hab⟩
  by_cases h : (i, j) = (3, 3)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    have h33 : ¬ (a = 3 ∧ b = 3) := fun ⟨ha, hb⟩ => hab (by rw [ha, hb])
    simp only [↓reduceDIte, v]
    by_cases heq : a = b
    · subst heq
      have ha3 : a ≠ 3 := fun ha => h33 ⟨ha, ha⟩
      fin_cases a
      · simp
      · simp
      · simp
      · exact (ha3 rfl).elim
    · have h0 : (⟨(0, 0), by decide⟩ : SL4Idx) ≠ ⟨(a, b), hab⟩ := fun h =>
        heq (by have := congrArg (fun x => x.1) h; simp at this; rw [← this.1, ← this.2])
      have h1 : (⟨(1, 1), by decide⟩ : SL4Idx) ≠ ⟨(a, b), hab⟩ := fun h =>
        heq (by have := congrArg (fun x => x.1) h; simp at this; rw [← this.1, ← this.2])
      have h2 : (⟨(2, 2), by decide⟩ : SL4Idx) ≠ ⟨(a, b), hab⟩ := fun h =>
        heq (by have := congrArg (fun x => x.1) h; simp at this; rw [← this.1, ← this.2])
      simp [heq, h0, h1, h2, h33]
  · have h33 : ¬ (i = 3 ∧ j = 3) := fun ⟨hi, hj⟩ => h (by rw [hi, hj])
    simp only [h, ↓reduceDIte, v, Pi.single_apply, Subtype.mk.injEq, Prod.mk.injEq]
    by_cases heq : a = b <;> simp [heq, Matrix.single_apply, h33, eq_comm]

lemma double_comm_single_entry {k : Type} [Field k] (X Y : Matrix (Fin 4) (Fin 4) k)
    (a b : Fin 4) :
    (X * (Y * Matrix.single a b (1 : k) - Matrix.single a b (1 : k) * Y) -
      (Y * Matrix.single a b (1 : k) - Matrix.single a b (1 : k) * Y) * X) a b =
      (X * Y) a a - X a a * Y b b - Y a a * X b b + (Y * X) b b := by
  have h1 : (X * (Y * Matrix.single a b (1 : k))) a b = (X * Y) a a := by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    simp [Matrix.single_apply]
  have h2 : (X * (Matrix.single a b (1 : k) * Y)) a b = X a a * Y b b := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  have h3 : (Y * Matrix.single a b (1 : k) * X) a b = Y a a * X b b := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  have h4 : (Matrix.single a b (1 : k) * Y * X) a b = (Y * X) b b := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp [Matrix.single_apply]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, h1, h2, h3, h4]
  ring

lemma killingForm_SL4 {k : Type} [Field k] (X Y : (SL4 k).LieAlg) :
    killingForm k (SL4 k).LieAlg X Y = 8 * Matrix.trace (X.1 * Y.1) := by
  have htrX : Matrix.trace X.1 = 0 := (mem_SL4_LieAlg X.1).mp X.2
  have htrY : Matrix.trace Y.1 = 0 := (mem_SL4_LieAlg Y.1).mp Y.2
  let M : Matrix (Fin 4) (Fin 4) k → Matrix (Fin 4) (Fin 4) k :=
    fun A => X.1 * (Y.1 * A - A * Y.1) - (Y.1 * A - A * Y.1) * X.1
  have hMsub : ∀ A B, M (A - B) = M A - M B := fun A B => by
    simp only [M, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hMtr : Matrix.trace (M (Matrix.single 3 3 1)) = 0 := by
    dsimp only [M]
    rw [Matrix.trace_sub, Matrix.trace_mul_comm X.1, sub_self]
  rw [killingForm_eq_sum_of_equiv (equivSL4 k)]
  have hterm : ∀ p : SL4Idx,
      equivSL4 k ⁅X, ⁅Y, (equivSL4 k).symm (Pi.single p 1)⁆⁆ p =
        M (Matrix.single p.1.1 p.1.2 1) p.1.1 p.1.2 -
          if p.1.1 = p.1.2 then M (Matrix.single 3 3 1) p.1.1 p.1.1 else 0 := by
    intro p
    change M ((equivSL4 k).symm (Pi.single p 1)).1 p.1.1 p.1.2 = _
    rw [equivSL4_symm_single]
    by_cases h : p.1.1 = p.1.2
    · rw [if_pos h, if_pos h, hMsub, Matrix.sub_apply, h]
    · rw [if_neg h, if_neg h, sub_zero]
  simp_rw [hterm, Finset.sum_sub_distrib]
  -- Reindex sums over `SL4Idx` as sums over `Finset.univ.erase (3, 3)`.
  have hsum1 : ∑ p : SL4Idx, M (Matrix.single p.1.1 p.1.2 1) p.1.1 p.1.2 =
      ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)).erase (3, 3),
        M (Matrix.single p.1 p.2 1) p.1 p.2 := by
    refine Finset.sum_nbij (fun p : SL4Idx => p.1) (fun p _ => Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩)
      (fun p₁ _ p₂ _ h => Subtype.ext h)
      (fun q hq => ⟨⟨q, (Finset.mem_erase.mp hq).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hsum2 : ∑ p : SL4Idx, (if p.1.1 = p.1.2 then M (Matrix.single 3 3 1) p.1.1 p.1.1 else 0) =
      ∑ a ∈ (Finset.univ : Finset (Fin 4)).erase 3, M (Matrix.single 3 3 1) a a := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun p : SL4Idx => p.1.1)
      (fun p hp => by
        have heq : p.1.1 = p.1.2 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_erase.mpr ⟨fun ha3 => p.2 ?_, Finset.mem_univ _⟩
        exact Prod.ext ha3 (heq.symm.trans ha3))
      (fun p₁ hp₁ p₂ hp₂ h => by
        have h1 : p₁.1.1 = p₁.1.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1.1 = p₂.1.2 := (Finset.mem_filter.mp hp₂).2
        exact Subtype.ext (Prod.ext h (h1.symm.trans (h.trans h2))))
      (fun a ha => by
        have ha3 : a ≠ 3 := (Finset.mem_erase.mp ha).1
        refine ⟨⟨(a, a), fun h => ha3 (Prod.mk.inj h).1⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have h33 : -(∑ a ∈ (Finset.univ : Finset (Fin 4)).erase 3, M (Matrix.single 3 3 1) a a) =
      M (Matrix.single 3 3 1) 3 3 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun a : Fin 4 => M (Matrix.single 3 3 1) a a)
      (Finset.mem_univ (3 : Fin 4))
    have htr' : ∑ a : Fin 4, M (Matrix.single 3 3 1) a a = 0 := hMtr
    rw [htr'] at hsplit
    linear_combination -hsplit
  rw [hsum1, hsum2, sub_eq_add_neg, h33, add_comm,
    Finset.add_sum_erase Finset.univ (fun p : Fin 4 × Fin 4 => M (Matrix.single p.1 p.2 1) p.1 p.2)
      (Finset.mem_univ ((3, 3) : Fin 4 × Fin 4))]
  rw [Fintype.sum_prod_type]
  have hentry : ∀ a b : Fin 4,
      M (Matrix.single a b 1) a b = (X.1 * Y.1) a a - X.1 a a * Y.1 b b - Y.1 a a * X.1 b b +
        (Y.1 * X.1) b b := fun a b => double_comm_single_entry X.1 Y.1 a b
  simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ a : Fin 4, ∑ _b : Fin 4, (X.1 * Y.1) a a = 4 * Matrix.trace (X.1 * Y.1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    rfl
  have h2 : ∑ a : Fin 4, ∑ b : Fin 4, X.1 a a * Y.1 b b = 0 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    change Matrix.trace X.1 * Matrix.trace Y.1 = 0
    rw [htrX, zero_mul]
  have h3 : ∑ a : Fin 4, ∑ b : Fin 4, Y.1 a a * X.1 b b = 0 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    change Matrix.trace Y.1 * Matrix.trace X.1 = 0
    rw [htrY, zero_mul]
  have h4 : ∑ _a : Fin 4, ∑ b : Fin 4, (Y.1 * X.1) b b = 4 * Matrix.trace (X.1 * Y.1) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change 4 * Matrix.trace (Y.1 * X.1) = 4 * Matrix.trace (X.1 * Y.1)
    rw [Matrix.trace_mul_comm]
  rw [h1, h2, h3, h4]
  ring

lemma SL4_isSemisimple (k : Type) [Field k] [CharZero k] :
    LieAlgebra.IsSemisimple k (SL4 k).LieAlg := by
  apply isSemisimple_of_killingForm_nondeg (equivSL4 k)
  intro X hX
  have htr : ∀ Y : (SL4 k).LieAlg, Matrix.trace (X.1 * Y.1) = 0 := fun Y => by
    have h := hX Y
    rw [killingForm_SL4] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have htr_single : ∀ a b : Fin 4, Matrix.trace (X.1 * Matrix.single a b (1 : k)) = X.1 b a :=
    fun a b => by
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]
  have hoff : ∀ i j : Fin 4, i ≠ j → X.1 i j = 0 := fun i j hij => by
    have hYmem : Matrix.single j i (1 : k) ∈ (SL4 k).lieSubmodule :=
      (mem_SL4_LieAlg _).mpr (by simp [Matrix.trace, hij.symm])
    have h := htr ⟨Matrix.single j i 1, hYmem⟩
    rwa [htr_single j i] at h
  have hdiag_eq : ∀ i : Fin 4, X.1 i i = X.1 3 3 := fun i => by
    have hYmem : Matrix.single i i (1 : k) - Matrix.single 3 3 1 ∈ (SL4 k).lieSubmodule :=
      (mem_SL4_LieAlg _).mpr (by simp [Matrix.trace, Matrix.single_apply])
    have h := htr ⟨Matrix.single i i 1 - Matrix.single 3 3 1, hYmem⟩
    have hcalc : Matrix.trace (X.1 * (Matrix.single i i (1 : k) - Matrix.single 3 3 1)) =
        X.1 i i - X.1 3 3 := by
      rw [Matrix.mul_sub, Matrix.trace_sub, htr_single i i, htr_single 3 3]
    rw [hcalc] at h
    exact sub_eq_zero.mp h
  have hdiag0 : X.1 3 3 = 0 := by
    have htrX := (mem_SL4_LieAlg X.1).mp X.2
    simp only [Matrix.trace, Matrix.diag_apply, hdiag_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at htrX
    exact (mul_eq_zero.mp htrX).resolve_left (by norm_num)
  apply Subtype.ext
  ext i j
  by_cases h : i = j
  · subst h; rw [hdiag_eq, hdiag0]; rfl
  · exact hoff i j h

/-- Standard Cartan involution `g ↦ (g⁻¹)ᵀ = adj(g)ᵀ` on `SL_4(ℝ)`. -/
noncomputable def cartanTheta :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Option (Fin 4 × Fin 4)) ℝ) :=
  (Matrix.adjugate (Matrix.of fun i j : Fin 4 => MvPolynomial.X (R := ℝ) (some (i, j))))ᵀ

lemma evalRegularMatrix_cartanTheta {R : Type} [CommRing R] [Algebra ℝ R]
    (g : Matrix.GeneralLinearGroup (Fin 4) R) (hdet : g.1.det = 1) :
    evalRegularMatrix cartanTheta g = g⁻¹.1ᵀ := by
  let φ : MvPolynomial (Option (Fin 4 × Fin 4)) ℝ →ₐ[ℝ] R :=
    MvPolynomial.aeval (Option.elim' g⁻¹.1.det (fun ij : Fin 4 × Fin 4 => g.1 ij.1 ij.2))
  let Xmat : Matrix (Fin 4) (Fin 4) (MvPolynomial (Option (Fin 4 × Fin 4)) ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (some (i, j))
  have hXmap : Xmat.map φ = g.1 := by
    ext i j; simp [Xmat, φ]
  have hreg : evalRegularMatrix cartanTheta g = (g.1.adjugate)ᵀ := by
    ext i j
    change φ ((Xmat.adjugate) j i) = (g.1.adjugate) j i
    have hadj : (Xmat.adjugate).map φ = (Xmat.map φ).adjugate := by
      simpa using RingHom.map_adjugate φ.toRingHom Xmat
    rw [hXmap] at hadj
    exact congrFun (congrFun hadj j) i
  have hadj_inv : g.1.adjugate = g⁻¹.1 := by
    calc g.1.adjugate
        = (g⁻¹.1 * g.1) * g.1.adjugate := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = g⁻¹.1 * (g.1 * g.1.adjugate) := Matrix.mul_assoc _ _ _
      _ = g⁻¹.1 * (g.1.det • 1) := by rw [Matrix.mul_adjugate]
      _ = g⁻¹.1 := by rw [hdet, one_smul, Matrix.mul_one]
  rw [hreg, hadj_inv]

lemma hasStabilizingCartanInvolution_SO3_SO4_SL4 :
    HasStabilizingCartanInvolution (SO3Emb ℝ) (SO4 ℝ) (SL4 ℝ) := by
  refine ⟨cartanTheta, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Preserves `SL_4`
    intro R _ _ g hg
    have hgdet : g.1.det = 1 := (mem_SL4_points ℝ g).mp hg
    have hg' : g⁻¹ ∈ (SL4 ℝ).points R := ((SL4 ℝ).points R).inv_mem hg
    have hdet : g⁻¹.1ᵀ.det = 1 := by rw [Matrix.det_transpose]; exact (mem_SL4_points ℝ g⁻¹).mp hg'
    exact ⟨glOfDetOne g⁻¹.1ᵀ hdet, (mem_SL4_points ℝ _).mpr hdet,
      (evalRegularMatrix_cartanTheta g hgdet).symm⟩
  · -- Preserves `1`
    intro R _ _
    rw [evalRegularMatrix_cartanTheta 1 Matrix.det_one]
    simp
  · -- Multiplicative on `SL_4`
    intro R _ _ g h hg hh
    have hgdet : g.1.det = 1 := (mem_SL4_points ℝ g).mp hg
    have hhdet : h.1.det = 1 := (mem_SL4_points ℝ h).mp hh
    have hghdet : (g * h).1.det = 1 := by rw [Units.val_mul, Matrix.det_mul, hgdet, hhdet, mul_one]
    rw [evalRegularMatrix_cartanTheta (g * h) hghdet,
      evalRegularMatrix_cartanTheta g hgdet, evalRegularMatrix_cartanTheta h hhdet,
      mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
  · -- Involutive on `SL_4`
    intro R _ _ g g' hg hg' hgg'
    rw [evalRegularMatrix_cartanTheta g ((mem_SL4_points ℝ g).mp hg)] at hgg'
    rw [evalRegularMatrix_cartanTheta g' ((mem_SL4_points ℝ g').mp hg')]
    have hmul : g'.1 * g.1ᵀ = 1 := by
      rw [hgg', ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
    have hinv : g'⁻¹.1 = g.1ᵀ := by
      calc g'⁻¹.1
          = g'⁻¹.1 * (g'.1 * g.1ᵀ) := by rw [hmul, Matrix.mul_one]
        _ = (g'⁻¹.1 * g'.1) * g.1ᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = g.1ᵀ := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [hinv, Matrix.transpose_transpose]
  · -- Stabilizes `SO_3` (fixes it pointwise)
    intro R _ _ g hg
    have hgdet : g.1.det = 1 := ((mem_SO3Emb_points ℝ g).mp hg).1
    have horth : g.1ᵀ * g.1 = 1 := ((mem_SO3Emb_points ℝ g).mp hg).2.1
    have hinv : g⁻¹.1 = g.1ᵀ := by
      calc g⁻¹.1
          = (g.1ᵀ * g.1) * g⁻¹.1 := by rw [horth, Matrix.one_mul]
        _ = g.1ᵀ * (g.1 * g⁻¹.1) := Matrix.mul_assoc _ _ _
        _ = g.1ᵀ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    refine ⟨g, hg, ?_⟩
    rw [evalRegularMatrix_cartanTheta g hgdet, hinv, Matrix.transpose_transpose]
  · -- Stabilizes `SO_4` (fixes it pointwise)
    intro R _ _ g hg
    have hgdet : g.1.det = 1 := ((mem_SO4_points ℝ g).mp hg).1
    have horth : g.1ᵀ * g.1 = 1 := ((mem_SO4_points ℝ g).mp hg).2
    have hinv : g⁻¹.1 = g.1ᵀ := by
      calc g⁻¹.1
          = (g.1ᵀ * g.1) * g⁻¹.1 := by rw [horth, Matrix.one_mul]
        _ = g.1ᵀ * (g.1 * g⁻¹.1) := Matrix.mul_assoc _ _ _
        _ = g.1ᵀ := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    refine ⟨g, hg, ?_⟩
    rw [evalRegularMatrix_cartanTheta g hgdet, hinv, Matrix.transpose_transpose]
  · -- `-B(X, dθ X) > 0` for `X ≠ 0` in `Lie(SL_4)`
    intro X hX
    have htrY : Matrix.trace (-X.1ᵀ) = 0 := by
      rw [Matrix.trace_neg, Matrix.trace_transpose, (mem_SL4_LieAlg X.1).mp X.2, neg_zero]
    let Y : (SL4 ℝ).LieAlg := ⟨-X.1ᵀ, (mem_SL4_LieAlg _).mpr htrY⟩
    refine ⟨Y, ?_, ?_⟩
    · have hXdet : (dualUnit (k := ℝ) (X.1 : Matrix (Fin 4) (Fin 4) ℝ)).1.det = 1 := by
        rw [dualUnit_det, (mem_SL4_LieAlg X.1).mp X.2, TrivSqZeroExt.inr_zero, add_zero]
        rfl
      have hreg : evalRegularMatrix (R := DualNumber ℝ) cartanTheta
            (dualUnit (k := ℝ) (X.1 : Matrix (Fin 4) (Fin 4) ℝ)) =
          (dualUnit (k := ℝ) (X.1 : Matrix (Fin 4) (Fin 4) ℝ))⁻¹.1ᵀ :=
        evalRegularMatrix_cartanTheta (R := DualNumber ℝ)
          (dualUnit (k := ℝ) (X.1 : Matrix (Fin 4) (Fin 4) ℝ)) hXdet
      ext i j
      change (-X.1ᵀ) i j =
        (evalRegularMatrix (R := DualNumber ℝ) cartanTheta
          (dualUnit (k := ℝ) (X.1 : Matrix (Fin 4) (Fin 4) ℝ)) i j).snd
      rw [hreg]
      change (-X.1ᵀ) i j = ((dualUnit (k := ℝ) (X.1 : Matrix (Fin 4) (Fin 4) ℝ))⁻¹.1 j i).snd
      rw [dualUnit_inv_apply]
      simp
    · rw [killingForm_SL4]
      change 0 < -(8 * Matrix.trace (X.1 * (-X.1ᵀ)))
      rw [Matrix.mul_neg, Matrix.trace_neg, mul_neg, neg_neg]
      have hne : ∃ i j : Fin 4, X.1 i j ≠ 0 := by
        by_contra h
        push Not at h
        exact hX (Subtype.ext (by ext i j; exact h i j))
      rcases hne with ⟨i₀, j₀, hij⟩
      have hsum_pos : 0 < Matrix.trace (X.1 * X.1ᵀ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)
          ⟨i₀, Finset.mem_univ i₀,
            Finset.sum_pos' (fun j _ => mul_self_nonneg _)
              ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hij⟩⟩
      linarith

end LieAlgebras

/-! ## Section 4: Centralizers, Compactness, Split Torus, and Final Disproof -/

section Centralizers

def matA1 (k : Type) [Field k] : Matrix (Fin 4) (Fin 4) k := Matrix.diagonal ![1, -1, -1, 1]
def matA2 (k : Type) [Field k] : Matrix (Fin 4) (Fin 4) k := Matrix.diagonal ![-1, 1, -1, 1]
def matA3 (k : Type) [Field k] : Matrix (Fin 4) (Fin 4) k :=
  !![0, 0, 1, 0; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1]
def matB1 (k : Type) [Field k] : Matrix (Fin 4) (Fin 4) k :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

lemma matA1_mem_SO3 (k : Type) [Field k] :
    ∃ g ∈ (SO3Emb k).points k, g.1 = matA1 k := by
  have hdet : (matA1 k).det = 1 := by
    simp [matA1, Matrix.det_diagonal, Fin.prod_univ_four]
  have horth : (matA1 k)ᵀ * matA1 k = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matA1, Matrix.mul_apply, Fin.sum_univ_four]
  have hcol : ∀ i : Fin 4, matA1 k i 3 = if i = 3 then 1 else 0 := fun i => by
    fin_cases i <;> simp [matA1]
  have hrow : ∀ j : Fin 4, matA1 k 3 j = if j = 3 then 1 else 0 := fun j => by
    fin_cases j <;> simp [matA1]
  exact ⟨glOfDetOne (matA1 k) hdet, (mem_SO3Emb_points k _).mpr ⟨hdet, horth, hcol, hrow⟩, rfl⟩

lemma matA2_mem_SO3 (k : Type) [Field k] :
    ∃ g ∈ (SO3Emb k).points k, g.1 = matA2 k := by
  have hdet : (matA2 k).det = 1 := by
    simp [matA2, Matrix.det_diagonal, Fin.prod_univ_four]
  have horth : (matA2 k)ᵀ * matA2 k = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matA2, Matrix.mul_apply, Fin.sum_univ_four]
  have hcol : ∀ i : Fin 4, matA2 k i 3 = if i = 3 then 1 else 0 := fun i => by
    fin_cases i <;> simp [matA2]
  have hrow : ∀ j : Fin 4, matA2 k 3 j = if j = 3 then 1 else 0 := fun j => by
    fin_cases j <;> simp [matA2]
  exact ⟨glOfDetOne (matA2 k) hdet, (mem_SO3Emb_points k _).mpr ⟨hdet, horth, hcol, hrow⟩, rfl⟩

lemma matA3_mem_SO3 (k : Type) [Field k] :
    ∃ g ∈ (SO3Emb k).points k, g.1 = matA3 k := by
  have hdet : (matA3 k).det = 1 := by
    have hs1 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
    have hs2 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
    simp [matA3, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, hs1, hs2]
  have horth : (matA3 k)ᵀ * matA3 k = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matA3, Matrix.mul_apply, Fin.sum_univ_four]
  have hcol : ∀ i : Fin 4, matA3 k i 3 = if i = 3 then 1 else 0 := fun i => by
    fin_cases i <;> simp [matA3]
  have hrow : ∀ j : Fin 4, matA3 k 3 j = if j = 3 then 1 else 0 := fun j => by
    fin_cases j <;> simp [matA3]
  exact ⟨glOfDetOne (matA3 k) hdet, (mem_SO3Emb_points k _).mpr ⟨hdet, horth, hcol, hrow⟩, rfl⟩

lemma matB1_mem_SO4 (k : Type) [Field k] :
    ∃ g ∈ (SO4 k).points k, g.1 = matB1 k := by
  have hdet : (matB1 k).det = 1 := by
    simp [matB1, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two]
  have horth : (matB1 k)ᵀ * matB1 k = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matB1, Matrix.mul_apply, Fin.sum_univ_four]
  exact ⟨glOfDetOne (matB1 k) hdet, (mem_SO4_points k _).mpr ⟨hdet, horth⟩, rfl⟩

lemma centralizer_SO3_diag {k : Type} [Field k] [CharZero k]
    {h : Matrix.GeneralLinearGroup (Fin 4) k}
    (hh : h ∈ centralizerPoints (SO3Emb k) (SL4 k) k) :
    ∃ c d : k, h.1 = Matrix.diagonal ![c, c, c, d] := by
  have hcomm : ∀ l ∈ (SO3Emb k).points k, h.1 * l.1 = l.1 * h.1 := fun l hl => by
    have hc := hh.2 k l hl
    simpa [Matrix.map_id] using hc
  obtain ⟨g1, hg1, hg1eq⟩ := matA1_mem_SO3 k
  obtain ⟨g2, hg2, hg2eq⟩ := matA2_mem_SO3 k
  obtain ⟨g3, hg3, hg3eq⟩ := matA3_mem_SO3 k
  have hc1 : h.1 * Matrix.diagonal ![1, -1, -1, 1] = Matrix.diagonal ![1, -1, -1, 1] * h.1 := by
    change h.1 * matA1 k = matA1 k * h.1; rw [← hg1eq]; exact hcomm g1 hg1
  have hc2 : h.1 * Matrix.diagonal ![-1, 1, -1, 1] = Matrix.diagonal ![-1, 1, -1, 1] * h.1 := by
    change h.1 * matA2 k = matA2 k * h.1; rw [← hg2eq]; exact hcomm g2 hg2
  have hc3 : h.1 * matA3 k = matA3 k * h.1 := by rw [← hg3eq]; exact hcomm g3 hg3
  have kill_from_diag : ∀ {v : Fin 4 → k} (i j : Fin 4),
      h.1 * Matrix.diagonal v = Matrix.diagonal v * h.1 → v i ≠ v j → h.1 i j = 0 := by
    intro v i j hcd hv
    have hij := congrFun (congrFun hcd i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    have : (v i - v j) * h.1 i j = 0 := by linear_combination -hij
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hv)
  have h2ne : (1 : k) ≠ -1 := fun h => by
    have : (2 : k) = 0 := by linear_combination h
    norm_num at this
  have h10 : h.1 1 1 = h.1 0 0 := by
    have e := congrFun (congrFun hc3 1) 0
    simp only [matA3, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at e
    exact e
  have h21 : h.1 2 2 = h.1 1 1 := by
    have e := congrFun (congrFun hc3 2) 1
    simp only [matA3, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
      mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add] at e
    exact e
  refine ⟨h.1 0 0, h.1 3 3, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [kill_from_diag 0 1 hc1 (by simpa using h2ne)]
  · simp [kill_from_diag 0 2 hc1 (by simpa using h2ne)]
  · simp [kill_from_diag 0 3 hc2 (by simpa using h2ne.symm)]
  · simp [kill_from_diag 1 0 hc1 (by simpa using h2ne.symm)]
  · simp [h10]
  · simp [kill_from_diag 1 2 hc2 (by simpa using h2ne)]
  · simp [kill_from_diag 1 3 hc1 (by simpa using h2ne.symm)]
  · simp [kill_from_diag 2 0 hc1 (by simpa using h2ne.symm)]
  · simp [kill_from_diag 2 1 hc2 (by simpa using h2ne.symm)]
  · simp [h21, h10]
  · simp [kill_from_diag 2 3 hc1 (by simpa using h2ne.symm)]
  · simp [kill_from_diag 3 0 hc2 (by simpa using h2ne)]
  · simp [kill_from_diag 3 1 hc1 (by simpa using h2ne)]
  · simp [kill_from_diag 3 2 hc1 (by simpa using h2ne)]
  · simp

lemma centralizer_SO3_SO4_mem {k : Type} [Field k] [CharZero k]
    {h : Matrix.GeneralLinearGroup (Fin 4) k}
    (hh : h ∈ centralizerPoints (SO3Emb k) (SO4 k) k) :
    h.1 = 1 ∨ h.1 = -1 := by
  have hhSL : h ∈ centralizerPoints (SO3Emb k) (SL4 k) k :=
    ⟨SO4_isSubgroup_SL4 k k hh.1, hh.2⟩
  obtain ⟨c, d, hdiag⟩ := centralizer_SO3_diag hhSL
  rcases (mem_SO4_points k h).mp hh.1 with ⟨hdet, horth⟩
  rw [hdiag] at hdet horth
  have hc2 : c * c = 1 := by
    have h00 := congrFun (congrFun horth 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using h00
  have hdet' : c * c * c * d = 1 := by
    simpa [Matrix.det_diagonal, Fin.prod_univ_four, mul_assoc] using hdet
  have hdc : d = c := by
    calc d = 1 * d := (one_mul d).symm
      _ = (c * c) * d := by rw [hc2]
      _ = c * (c * d) := mul_assoc _ _ _
      _ = c * (1 * (c * d)) := by rw [one_mul]
      _ = c * ((c * c) * (c * d)) := by rw [hc2]
      _ = c * (c * c * c * d) := by ring
      _ = c := by rw [hdet', mul_one]
  have hc_pm : c = 1 ∨ c = -1 := by
    have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases hc_pm with rfl | rfl
  · left; rw [hdiag, hdc]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · right; rw [hdiag, hdc]; ext i j; fin_cases i <;> fin_cases j <;> simp

lemma centralizer_SO4_SL4_mem {k : Type} [Field k] [CharZero k]
    {h : Matrix.GeneralLinearGroup (Fin 4) k}
    (hh : h ∈ centralizerPoints (SO4 k) (SL4 k) k) :
    ∃ c : k, c ^ 4 = 1 ∧ h.1 = c • (1 : Matrix (Fin 4) (Fin 4) k) := by
  have hhSO3 : h ∈ centralizerPoints (SO3Emb k) (SL4 k) k :=
    ⟨hh.1, fun S _ inst1 inst2 _ l hl =>
      @hh.2 S _ inst1 inst2 _ l (@SO3Emb_isSubgroup_SO4 k _ S _ inst1 l hl)⟩
  obtain ⟨c, d, hdiag⟩ := centralizer_SO3_diag hhSO3
  obtain ⟨gB, hgB, hgBeq⟩ := matB1_mem_SO4 k
  have hcB : h.1 * matB1 k = matB1 k * h.1 := by
    rw [← hgBeq]
    simpa [Matrix.map_id] using hh.2 k gB hgB
  have hdc : d = c := by
    have e := congrFun (congrFun hcB 3) 2
    rw [hdiag] at e
    simp only [matB1, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, ↓reduceIte, mul_zero, zero_mul, mul_one,
      one_mul, add_zero, zero_add] at e
    exact e
  have hdet := (mem_SL4_points k h).mp hh.1
  rw [hdiag, hdc] at hdet
  simp [Matrix.det_diagonal, Fin.prod_univ_four] at hdet
  refine ⟨c, by linear_combination hdet, ?_⟩
  rw [hdiag, hdc]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma diagTorus_mem_centralizer {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
    (u : Rˣ) :
    ∃ g ∈ centralizerPoints (SO3Emb k) (SL4 k) R,
      g.1 = Matrix.diagonal ![u.val, u.val, u.val, u.inv ^ 3] := by
  let D : Matrix (Fin 4) (Fin 4) R := Matrix.diagonal ![u.val, u.val, u.val, u.inv ^ 3]
  have hdet : D.det = 1 := by
    simp only [D, Matrix.det_diagonal, Fin.prod_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
    calc u.val * u.val * u.val * u.inv ^ 3
        = (u.val * u.inv) ^ 3 := by ring
      _ = 1 := by rw [u.val_inv, one_pow]
  refine ⟨glOfDetOne D hdet, ⟨(mem_SL4_points k _).mpr hdet, ?_⟩, rfl⟩
  intro S _ _ _ _ l hl
  rcases (mem_SO3Emb_points k l).mp hl with ⟨_, _, hcol, hrow⟩
  ext i j
  change ((D.map (algebraMap R S)) * l.1) i j = (l.1 * (D.map (algebraMap R S))) i j
  have hDmap : D.map (algebraMap R S) =
      Matrix.diagonal ![algebraMap R S u.val, algebraMap R S u.val,
        algebraMap R S u.val, algebraMap R S (u.inv ^ 3)] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [D]
  rw [hDmap, Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [hcol, hrow, mul_comm]

lemma isCompact_realCentralizer_SO3_SO4 :
    IsCompact (realCentralizerMatrices (SO3Emb ℝ) (SO4 ℝ)) := by
  have hsub : realCentralizerMatrices (SO3Emb ℝ) (SO4 ℝ) ⊆
      {(1 : Matrix (Fin 4) (Fin 4) ℝ), -1} := by
    rintro M ⟨h, hh, rfl⟩
    exact centralizer_SO3_SO4_mem hh
  exact ((Set.finite_singleton (-1 : Matrix (Fin 4) (Fin 4) ℝ)).insert 1).subset hsub |>.isCompact

lemma isCompact_realCentralizer_SO4_SL4 :
    IsCompact (realCentralizerMatrices (SO4 ℝ) (SL4 ℝ)) := by
  have hsub : realCentralizerMatrices (SO4 ℝ) (SL4 ℝ) ⊆
      {(1 : Matrix (Fin 4) (Fin 4) ℝ), -1} := by
    rintro M ⟨h, hh, rfl⟩
    obtain ⟨c, hc4, hEq⟩ := centralizer_SO4_SL4_mem hh
    have hfac : (c ^ 2 - 1) * (c ^ 2 + 1) = 0 := by linear_combination hc4
    have hpos : c ^ 2 + 1 ≠ 0 := by positivity
    have hc2 : c ^ 2 - 1 = 0 := (mul_eq_zero.mp hfac).resolve_right hpos
    have hfac2 : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp hfac2 with h1 | h2
    · left; rw [hEq, sub_eq_zero.mp h1, one_smul]
    · right; rw [hEq, eq_neg_of_add_eq_zero_left h2, neg_smul, one_smul]; rfl
  exact ((Set.finite_singleton (-1 : Matrix (Fin 4) (Fin 4) ℝ)).insert 1).subset hsub |>.isCompact

lemma not_isCompact_realCentralizer_SO3_SL4 :
    ¬ IsCompact (realCentralizerMatrices (SO3Emb ℝ) (SL4 ℝ)) := by
  intro hc
  let f : Matrix (Fin 4) (Fin 4) ℝ → ℝ := fun M => M 0 0
  have hf : Continuous f := (continuous_apply (0 : Fin 4)).comp (continuous_apply (0 : Fin 4))
  obtain ⟨B, hB⟩ := (hc.image hf).bddAbove
  let u : ℝˣ := Units.mk0 (max B 0 + 1) (by positivity)
  obtain ⟨g, hg, hgeq⟩ := diagTorus_mem_centralizer (k := ℝ) u
  have hmem : f g.1 ∈ f '' realCentralizerMatrices (SO3Emb ℝ) (SL4 ℝ) :=
    ⟨g.1, ⟨g, hg, rfl⟩, rfl⟩
  have hle : f g.1 ≤ B := hB hmem
  have hval : f g.1 = max B 0 + 1 := by simp [f, hgeq, u]
  linarith [le_max_left B 0]

lemma not_containsSplitTorus_SO3_SO4 (k : Type) [Field k] [CharZero k] :
    ¬ ContainsSplitTorus (SO3Emb k) (SO4 k) := by
  rintro ⟨Φ, hmem, hone, hmul, hinj⟩
  let u : kˣ := Units.mk0 (2 : k) (by norm_num)
  obtain ⟨g, hg, hgeq⟩ := hmem k u
  have hg2 : g.1 * g.1 = 1 := by
    rcases centralizer_SO3_SO4_mem hg with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have heq : evalTorusMatrix Φ (u * u) = evalTorusMatrix Φ 1 := by
    rw [hmul k u u, ← hgeq, hg2, hone k]
  have hu2 : u * u = 1 := hinj k (u * u) 1 heq
  have hval := congrArg Units.val hu2
  have h3 : (3 : k) = 0 := by
    change (2 : k) * 2 = 1 at hval
    linear_combination hval
  norm_num at h3

lemma not_containsSplitTorus_SO4_SL4 (k : Type) [Field k] [CharZero k] :
    ¬ ContainsSplitTorus (SO4 k) (SL4 k) := by
  rintro ⟨Φ, hmem, hone, hmul, hinj⟩
  let u : kˣ := Units.mk0 (2 : k) (by norm_num)
  obtain ⟨g, hg, hgeq⟩ := hmem k u
  obtain ⟨c, hc4, hceq⟩ := centralizer_SO4_SL4_mem hg
  have hg4 : g.1 * g.1 * g.1 * g.1 = 1 := by
    rw [hceq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have hc4' : c * (c * (c * c)) = 1 := by linear_combination hc4
    rw [hc4', one_smul]
  have heq : evalTorusMatrix Φ (u * u * u * u) = evalTorusMatrix Φ 1 := by
    rw [hmul k (u * u * u) u, hmul k (u * u) u, hmul k u u, ← hgeq, hg4, hone k]
  have hu4 : u * u * u * u = 1 := hinj k (u * u * u * u) 1 heq
  have hval := congrArg Units.val hu4
  have h15 : (15 : k) = 0 := by
    change (2 : k) * 2 * 2 * 2 = 1 at hval
    linear_combination hval
  norm_num at h15

noncomputable def torusMat (k : Type) [Field k] :
    Matrix (Fin 4) (Fin 4) (MvPolynomial Bool k) :=
  Matrix.diagonal ![MvPolynomial.X true, MvPolynomial.X true, MvPolynomial.X true,
    MvPolynomial.X false ^ 3]

lemma evalTorusMatrix_torusMat {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
    (u : Rˣ) :
    evalTorusMatrix (torusMat k) u = Matrix.diagonal ![u.val, u.val, u.val, u.inv ^ 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalTorusMatrix, torusMat]

lemma containsSplitTorus_SO3_SL4 (k : Type) [Field k] :
    ContainsSplitTorus (SO3Emb k) (SL4 k) := by
  refine ⟨torusMat k, ?_, ?_, ?_, ?_⟩
  · intro R _ _ u
    rw [evalTorusMatrix_torusMat]
    exact diagTorus_mem_centralizer u
  · intro R _ _
    rw [evalTorusMatrix_torusMat]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro R _ _ u v
    rw [evalTorusMatrix_torusMat, evalTorusMatrix_torusMat, evalTorusMatrix_torusMat,
      Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_pow, mul_comm]
  · intro R _ _ u v huv
    rw [evalTorusMatrix_torusMat, evalTorusMatrix_torusMat] at huv
    have h00 := congrFun (congrFun huv 0) 0
    simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero] at h00
    exact Units.ext h00

lemma not_realStatement :
    ¬ (∀ (n : ℕ) (L H G : LinearAlgGroup ℝ n),
      L.IsSubgroup H → H.IsSubgroup G →
      L.IsConnectedSemisimple → H.IsConnectedSemisimple → G.IsConnectedSemisimple →
      HasStabilizingCartanInvolution L H G →
      IsCompact (realCentralizerMatrices L H) →
      IsCompact (realCentralizerMatrices H G) →
      IsCompact (realCentralizerMatrices L G)) := by
  intro hR
  exact not_isCompact_realCentralizer_SO3_SL4 <|
    hR 4 (SO3Emb ℝ) (SO4 ℝ) (SL4 ℝ)
      (SO3Emb_isSubgroup_SO4 ℝ) (SO4_isSubgroup_SL4 ℝ)
      ⟨SO3Emb_isConnected ℝ, SO3Emb_isSemisimple ℝ⟩
      ⟨SO4_isConnected ℝ, SO4_isSemisimple ℝ⟩
      ⟨SL4_isConnected ℝ, SL4_isSemisimple ℝ⟩
      hasStabilizingCartanInvolution_SO3_SO4_SL4
      isCompact_realCentralizer_SO3_SO4
      isCompact_realCentralizer_SO4_SL4

lemma not_algStatement :
    ¬ (∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (L H G : LinearAlgGroup k n),
      L.IsSubgroup H → H.IsSubgroup G →
      L.IsConnectedSemisimple → H.IsConnectedSemisimple → G.IsConnectedSemisimple →
      ¬ ContainsSplitTorus L H →
      ¬ ContainsSplitTorus H G →
      ¬ ContainsSplitTorus L G) := by
  intro hA
  exact hA ℚ 4 (SO3Emb ℚ) (SO4 ℚ) (SL4 ℚ)
    (SO3Emb_isSubgroup_SO4 ℚ) (SO4_isSubgroup_SL4 ℚ)
    ⟨SO3Emb_isConnected ℚ, SO3Emb_isSemisimple ℚ⟩
    ⟨SO4_isConnected ℚ, SO4_isSemisimple ℚ⟩
    ⟨SL4_isConnected ℚ, SL4_isSemisimple ℚ⟩
    (not_containsSplitTorus_SO3_SO4 ℚ)
    (not_containsSplitTorus_SO4_SL4 ℚ)
    (containsSplitTorus_SO3_SL4 ℚ)

end Centralizers

end OMA.P_mo_40325

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_40325.main) :=
  fun ⟨hR, hA⟩ =>
    (And.intro (OMA.P_mo_40325.not_realStatement hR) (OMA.P_mo_40325.not_algStatement hA)).1
