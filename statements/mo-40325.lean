import Mathlib

/-!
# a question about centralizers in semi-simple groups

Source: https://mathoverflow.net/questions/40325 (genshin, 28 September 2010)
Credit: @sobrien032

Question (MathOverflow 40325, genshin, 2010).
"Let $L\subset H\subset G$ be an inclusion chain of connected semi-simple algebraic groups
defined over the real numbers $\mathbb{R}$. Assume that the centralizers $Z(L,H)$ and $Z(H,G)$
are both compact, can one show that $Z(L,G)$ is also compact? Here one may add the condition
that $L$, $H$ are bth stable under a Cartan involution $\theta$ of $G$.

Or more algebraically, if the groups above are defined over a perfect field $k$ (say of
characteristic zero), and that $Z(L,H)$ and $Z(H,G)$ are both $k$-anisotropic, in the sense
that they do not contain split $k$-torus of dimension $>0$, then can one show that $Z(L,G)$
is also $k$-anisotropic?"

`main` states the affirmative answer to both parts (the real compactness claim with the
Cartan involution stability condition, and the algebraic anisotropy claim over a field of
characteristic zero).

Definitions and conventions:
* A linear algebraic group embedded in `GL_n` over a field `k` (`LinearAlgGroup k n`) is given
  by a set of defining polynomials in the `n × n` matrix entries whose zero locus in `GL(n, R)`
  forms a subgroup for every commutative `k`-algebra `R`. Over a field of characteristic zero,
  every linear algebraic group admits a faithful embedding into `GL_n` for some `n`, and by
  Cartier's theorem any closed subgroup scheme of `GL_n` is smooth and geometrically reduced.
* An inclusion chain `L ⊂ H ⊂ G` is represented inside a common `GL_n` via `IsSubgroup`,
  requiring `L(R) ≤ H(R) ≤ G(R)` for every commutative `k`-algebra `R`.
* Connectedness (`IsConnected`) is Zariski connectedness of the affine scheme `Spec k[G]`,
  where `k[G]` is the coordinate ring `k[X_{ij}, D] / (det(X) * D - 1, eqns)`; for a group
  scheme over a field (which has the `k`-point `1`), connectedness is equivalent to geometric
  connectedness.
* The Lie algebra `G.LieAlg` is defined via dual numbers `k[ε]/(ε²)` as the Lie algebra of
  `n × n` matrices `X` over `k` with `I + ε X ∈ G(k[ε]/(ε²))` under the matrix commutator
  `[X, Y] = X * Y - Y * X`. Over a field of characteristic zero, a connected linear algebraic
  group is semisimple if and only if its Lie algebra is semisimple
  (`LieAlgebra.IsSemisimple k G.LieAlg`).
* The centralizer `Z(L, H)` is given by its functor of points `centralizerPoints L H R`:
  elements `h ∈ H(R)` commuting with `L(S)` for every commutative `R`-algebra `S`. For `k = ℝ`,
  compactness of `Z(L, H)(ℝ)` is compactness as a subset of `Matrix (Fin n) (Fin n) ℝ` with
  its Euclidean topology.
* A Cartan involution (`HasStabilizingCartanInvolution`) of a real connected semisimple group
  `G` is an involutive algebraic `ℝ`-automorphism `θ` of `G` (given by regular functions on
  `GL_n`, i.e., polynomials in `X_{ij}` and `det(X)⁻¹`) whose differential `dθ` on `Lie(G)`
  makes the symmetric bilinear form `(X, Y) ↦ -B(X, dθ Y)` positive definite, where `B` is the
  Killing form of `Lie(G)`, and which stabilizes `L` and `H`. We include this optional
  `θ`-stability condition permitted by the question.
* For the algebraic part, we work over a field `k` of characteristic zero (which is
  automatically perfect), matching "a perfect field `k` (say of characteristic zero)".
  A centralizer `Z(L, H)` is `k`-anisotropic (`¬ ContainsSplitTorus L H`) when it admits no
  injective algebraic `k`-group homomorphism from the multiplicative group `G_m` (whose
  coordinate ring is `k[t, t⁻¹]`, represented by polynomials in `(t, s)` evaluated at `(u, u⁻¹)`).
* Requests for references, examples, and counterexamples cannot be formalized and are omitted.
-/

namespace OMA.S_mo_40325

/-- A linear algebraic group embedded in `GL(n)` over a field `k`, specified by a set of
defining polynomials in the `n × n` matrix entries whose common zero locus in `GL(n, R)`
is a subgroup for every commutative `k`-algebra `R`. -/
structure LinearAlgGroup (k : Type) [Field k] (n : ℕ) where
  eqns : Set (MvPolynomial (Fin n × Fin n) k)
  one_mem : ∀ {R : Type} [CommRing R] [Algebra k R],
    ∀ p ∈ eqns,
      MvPolynomial.aeval
        (fun ij : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) R) ij.1 ij.2) p = 0
  mul_mem : ∀ {R : Type} [CommRing R] [Algebra k R] (g h : Matrix.GeneralLinearGroup (Fin n) R),
    (∀ p ∈ eqns, MvPolynomial.aeval (fun ij : Fin n × Fin n => g.1 ij.1 ij.2) p = 0) →
    (∀ p ∈ eqns, MvPolynomial.aeval (fun ij : Fin n × Fin n => h.1 ij.1 ij.2) p = 0) →
    ∀ p ∈ eqns, MvPolynomial.aeval (fun ij : Fin n × Fin n => (g * h).1 ij.1 ij.2) p = 0
  inv_mem : ∀ {R : Type} [CommRing R] [Algebra k R] (g : Matrix.GeneralLinearGroup (Fin n) R),
    (∀ p ∈ eqns, MvPolynomial.aeval (fun ij : Fin n × Fin n => g.1 ij.1 ij.2) p = 0) →
    ∀ p ∈ eqns, MvPolynomial.aeval (fun ij : Fin n × Fin n => g⁻¹.1 ij.1 ij.2) p = 0

/-- The subgroup `G(R) ≤ GL(n, R)` of `R`-rational points of `G`. -/
def LinearAlgGroup.points {k : Type} [Field k] {n : ℕ} (G : LinearAlgGroup k n)
    (R : Type) [CommRing R] [Algebra k R] : Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier :=
    {g | ∀ p ∈ G.eqns, MvPolynomial.aeval (fun ij : Fin n × Fin n => g.1 ij.1 ij.2) p = 0}
  one_mem' := G.one_mem
  mul_mem' := fun hg hh => G.mul_mem _ _ hg hh
  inv_mem' := fun hg => G.inv_mem _ hg

/-- `L` is an algebraic `k`-subgroup of `H` if `L(R) ≤ H(R)` for every commutative `k`-algebra `R`. -/
def LinearAlgGroup.IsSubgroup {k : Type} [Field k] {n : ℕ} (L H : LinearAlgGroup k n) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R], L.points R ≤ H.points R

/-- The generic determinant polynomial `det(X)` in `k[X_{ij}, D]`, where `some (i, j)` represents
the `(i, j)` matrix entry and `none` represents `det(X)⁻¹`. -/
noncomputable def detPoly (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Option (Fin n × Fin n)) k :=
  Matrix.det (Matrix.of fun i j => MvPolynomial.X (some (i, j)))

/-- The defining ideal of `G ⊆ GL_n` in `k[X_{ij}, D]`. -/
noncomputable def LinearAlgGroup.coordIdeal {k : Type} [Field k] {n : ℕ}
    (G : LinearAlgGroup k n) : Ideal (MvPolynomial (Option (Fin n × Fin n)) k) :=
  Ideal.span
    (insert (detPoly k n * MvPolynomial.X none - 1) (MvPolynomial.rename some '' G.eqns))

/-- The coordinate ring `k[G]` of `G ⊆ GL_n`. -/
abbrev LinearAlgGroup.coordRing {k : Type} [Field k] {n : ℕ}
    (G : LinearAlgGroup k n) : Type :=
  MvPolynomial (Option (Fin n × Fin n)) k ⧸ G.coordIdeal

/-- A linear algebraic group `G` over `k` is connected if `Spec k[G]` is connected. -/
def LinearAlgGroup.IsConnected {k : Type} [Field k] {n : ℕ} (G : LinearAlgGroup k n) : Prop :=
  ConnectedSpace (PrimeSpectrum G.coordRing)

/-- The invertible matrix `I + ε X` over the dual numbers `k[ε]/(ε²)`. -/
def dualUnit {k : Type} [CommRing k] {n : ℕ} (X : Matrix (Fin n) (Fin n) k) :
    Matrix.GeneralLinearGroup (Fin n) (DualNumber k) where
  val := Matrix.dualNumberEquiv.symm (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr X)
  inv := Matrix.dualNumberEquiv.symm (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-X))
  val_inv := by
    rw [← map_mul]
    have h : (TrivSqZeroExt.inl (1 : Matrix (Fin n) (Fin n) k) + TrivSqZeroExt.inr X) *
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-X)) = 1 := by
      ext <;> simp [TrivSqZeroExt.snd_mul]
    rw [h, map_one]
  inv_val := by
    rw [← map_mul]
    have h : (TrivSqZeroExt.inl (1 : Matrix (Fin n) (Fin n) k) + TrivSqZeroExt.inr (-X)) *
        (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr X) = 1 := by
      ext <;> simp [TrivSqZeroExt.snd_mul]
    rw [h, map_one]

/-- Underlying `k`-submodule of `Lie(G)` inside `Matrix (Fin n) (Fin n) k`: matrices `X`
such that `I + ε X ∈ G(k[ε]/(ε²))`. -/
noncomputable def LinearAlgGroup.lieSubmodule {k : Type} [Field k] {n : ℕ}
    (G : LinearAlgGroup k n) : Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := {X | dualUnit X ∈ G.points (DualNumber k)}
  zero_mem' := by
    have h0 : dualUnit (0 : Matrix (Fin n) (Fin n) k) = 1 := by
      apply Units.ext
      change Matrix.dualNumberEquiv.symm
        (TrivSqZeroExt.inl (1 : Matrix (Fin n) (Fin n) k) + TrivSqZeroExt.inr 0) = 1
      have h1 : (TrivSqZeroExt.inl (1 : Matrix (Fin n) (Fin n) k) + TrivSqZeroExt.inr 0 :
          DualNumber (Matrix (Fin n) (Fin n) k)) = 1 := by simp
      rw [h1, map_one]
    change dualUnit 0 ∈ G.points (DualNumber k)
    rw [h0]
    exact (G.points (DualNumber k)).one_mem
  add_mem' := fun {X Y} hX hY => by
    have hadd : dualUnit (X + Y) = dualUnit X * dualUnit Y := by
      apply Units.ext
      change Matrix.dualNumberEquiv.symm (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (X + Y)) =
        Matrix.dualNumberEquiv.symm (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr X) *
        Matrix.dualNumberEquiv.symm (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr Y)
      rw [← map_mul]
      congr 1
      ext <;> simp [TrivSqZeroExt.snd_mul, add_comm]
    change dualUnit (X + Y) ∈ G.points (DualNumber k)
    rw [hadd]
    exact (G.points (DualNumber k)).mul_mem hX hY
  smul_mem' := fun c {X} hX => by
    let φ : DualNumber k →ₐ[k] DualNumber k :=
      DualNumber.lift ⟨(Algebra.ofId k (DualNumber k), c • DualNumber.eps),
        by simp, fun _ => by change _ * _ = _ * _; exact mul_comm _ _⟩
    intro p hp
    have hcomp :
        (fun ij : Fin n × Fin n => (dualUnit (c • X)).1 ij.1 ij.2) =
        fun ij => φ ((dualUnit X).1 ij.1 ij.2) := by
      funext ⟨i, j⟩
      change TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) k) i j) +
          TrivSqZeroExt.inr ((c • X) i j) =
        φ (TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) k) i j) +
          TrivSqZeroExt.inr (X i j))
      rw [DualNumber.lift_apply_apply]
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    rw [hcomp, ← MvPolynomial.comp_aeval_apply, hX p hp, map_zero]

/-- The Lie algebra `Lie(G)` of a linear algebraic group `G ⊆ GL_n` over `k`. -/
abbrev LinearAlgGroup.LieAlg {k : Type} [Field k] {n : ℕ} (G : LinearAlgGroup k n) : Type :=
  G.lieSubmodule

/-- First embedding `k[ε₁] → k[ε₁][ε₂]`, sending `a + b ε ↦ a + b ε₁`. -/
def dualMap₁ (k : Type) [CommRing k] : DualNumber k →ₐ[k] DualNumber (DualNumber k) where
  toFun x := TrivSqZeroExt.inl x
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply k (DualNumber k) (DualNumber (DualNumber k)),
      TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.algebraMap_eq_inl]

/-- Second embedding `k[ε] → k[ε₁][ε₂]`, sending `a + b ε ↦ a + b ε₂`. -/
def dualMap₂ (k : Type) [CommRing k] : DualNumber k →ₐ[k] DualNumber (DualNumber k) where
  toFun x :=
    TrivSqZeroExt.inl (TrivSqZeroExt.inl x.fst) +
    TrivSqZeroExt.inr (TrivSqZeroExt.inl x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, add_comm, mul_comm]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply k (DualNumber k) (DualNumber (DualNumber k))]
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- Product-epsilon embedding `k[ε] → k[ε₁][ε₂]`, sending `a + b ε ↦ a + b ε₁ ε₂`. -/
def dualMap₁₂ (k : Type) [CommRing k] : DualNumber k →ₐ[k] DualNumber (DualNumber k) where
  toFun x :=
    TrivSqZeroExt.inl (TrivSqZeroExt.inl x.fst) +
    TrivSqZeroExt.inr (TrivSqZeroExt.inr x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, add_comm, mul_comm]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply k (DualNumber k) (DualNumber (DualNumber k))]
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

noncomputable instance {k : Type} [Field k] {n : ℕ} (G : LinearAlgGroup k n) :
    Bracket G.LieAlg G.LieAlg where
  bracket X Y := ⟨X.1 * Y.1 - Y.1 * X.1, by
    let mapGL : (DualNumber k →ₐ[k] DualNumber (DualNumber k)) →
        Matrix.GeneralLinearGroup (Fin n) (DualNumber k) →
        Matrix.GeneralLinearGroup (Fin n) (DualNumber (DualNumber k)) :=
      fun φ g => Units.map (RingHom.mapMatrix φ.toRingHom).toMonoidHom g
    have hmap_mem : ∀ (φ : DualNumber k →ₐ[k] DualNumber (DualNumber k))
        (g : Matrix.GeneralLinearGroup (Fin n) (DualNumber k)),
        g ∈ G.points (DualNumber k) → mapGL φ g ∈ G.points (DualNumber (DualNumber k)) := by
      intro φ g hg p hp
      have heq : (fun ij : Fin n × Fin n => (mapGL φ g).1 ij.1 ij.2) =
          fun ij => φ (g.1 ij.1 ij.2) := rfl
      rw [heq, ← MvPolynomial.comp_aeval_apply, hg p hp, map_zero]
    let g1 := mapGL (dualMap₁ k) (dualUnit X.1)
    let g2 := mapGL (dualMap₂ k) (dualUnit Y.1)
    have hcomm_mem : g1 * g2 * g1⁻¹ * g2⁻¹ ∈ G.points (DualNumber (DualNumber k)) :=
      (G.points (DualNumber (DualNumber k))).mul_mem
        ((G.points (DualNumber (DualNumber k))).mul_mem
          ((G.points (DualNumber (DualNumber k))).mul_mem
            (hmap_mem (dualMap₁ k) _ X.2) (hmap_mem (dualMap₂ k) _ Y.2))
          ((G.points (DualNumber (DualNumber k))).inv_mem (hmap_mem (dualMap₁ k) _ X.2)))
        ((G.points (DualNumber (DualNumber k))).inv_mem (hmap_mem (dualMap₂ k) _ Y.2))
    let e1 := (Matrix.dualNumberEquiv (R := DualNumber k) (n := Fin n)).symm
    let e2 := (Matrix.dualNumberEquiv (R := k) (n := Fin n)).symm
    let a : Matrix (Fin n) (Fin n) (DualNumber k) :=
      e2 (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr X.1)
    let ai : Matrix (Fin n) (Fin n) (DualNumber k) :=
      e2 (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-X.1))
    let b : Matrix (Fin n) (Fin n) (DualNumber k) := e2 (TrivSqZeroExt.inl Y.1)
    let bi : Matrix (Fin n) (Fin n) (DualNumber k) := e2 (TrivSqZeroExt.inl (-Y.1))
    let c : Matrix (Fin n) (Fin n) (DualNumber k) :=
      e2 (TrivSqZeroExt.inr (X.1 * Y.1 - Y.1 * X.1))
    let idD : Matrix (Fin n) (Fin n) (DualNumber k) := e2 (TrivSqZeroExt.inl 1)
    have h1 : g1.1 = e1 (TrivSqZeroExt.inl a) := by ext i j <;> rfl
    have h1i : g1⁻¹.1 = e1 (TrivSqZeroExt.inl ai) := by ext i j <;> rfl
    have h2 : g2.1 = e1 (TrivSqZeroExt.inl idD + TrivSqZeroExt.inr b) := by
      ext i j
      · change ((1 : Matrix (Fin n) (Fin n) k) i j + 0) + 0 = (1 : Matrix (Fin n) (Fin n) k) i j + 0
        exact congrArg (· + 0) (add_zero _)
      · change (0 : k) + 0 = (0 : k) + 0; rfl
      · change (0 : k) + (0 + Y.1 i j) = (0 : k) + Y.1 i j
        exact congrArg (0 + ·) (zero_add _)
      · change (0 : k) + 0 = (0 : k) + 0; rfl
    have h2i : g2⁻¹.1 = e1 (TrivSqZeroExt.inl idD + TrivSqZeroExt.inr bi) := by
      ext i j
      · change ((1 : Matrix (Fin n) (Fin n) k) i j + 0) + 0 = (1 : Matrix (Fin n) (Fin n) k) i j + 0
        exact congrArg (· + 0) (add_zero _)
      · change (0 : k) + 0 = (0 : k) + 0; rfl
      · change (0 : k) + (0 + (-Y.1) i j) = (0 : k) + (-Y.1) i j
        exact congrArg (0 + ·) (zero_add _)
      · change (0 : k) + 0 = (0 : k) + 0; rfl
    have h12 : (mapGL (dualMap₁₂ k) (dualUnit (X.1 * Y.1 - Y.1 * X.1))).1 =
        e1 (TrivSqZeroExt.inl idD + TrivSqZeroExt.inr c) := by
      ext i j
      · change ((1 : Matrix (Fin n) (Fin n) k) i j + 0) + 0 = (1 : Matrix (Fin n) (Fin n) k) i j + 0
        exact congrArg (· + 0) (add_zero _)
      · change (0 : k) + 0 = (0 : k) + 0; rfl
      · change (0 : k) + 0 = (0 : k) + 0; rfl
      · change (0 : k) + (0 + (X.1 * Y.1 - Y.1 * X.1) i j) = (0 : k) + (X.1 * Y.1 - Y.1 * X.1) i j
        exact congrArg (0 + ·) (zero_add _)
    have hidD : idD = 1 := by
      have h : (TrivSqZeroExt.inl (1 : Matrix (Fin n) (Fin n) k) :
          DualNumber (Matrix (Fin n) (Fin n) k)) = 1 := by ext <;> simp
      change e2 (TrivSqZeroExt.inl 1) = 1
      rw [h, map_one]
    have haai : a * ai = 1 := by
      change e2 _ * e2 _ = 1
      rw [← map_mul]
      have h : (TrivSqZeroExt.inl (1 : Matrix (Fin n) (Fin n) k) + TrivSqZeroExt.inr X.1) *
          (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-X.1)) = 1 := by
        ext <;> simp [TrivSqZeroExt.snd_mul]
      rw [h, map_one]
    have habai : a * b * ai + bi = c := by
      change e2 _ * e2 _ * e2 _ + e2 _ = e2 _
      rw [← map_mul, ← map_mul, ← map_add]
      congr 1
      ext
      · simp [TrivSqZeroExt.fst_mul]
      · simp [TrivSqZeroExt.snd_mul, sub_eq_add_neg]; abel
    have hcomm_eq : (g1 * g2 * g1⁻¹ * g2⁻¹).1 =
        (mapGL (dualMap₁₂ k) (dualUnit (X.1 * Y.1 - Y.1 * X.1))).1 := by
      simp only [Units.val_mul, h1, h2, h1i, h2i, h12, hidD]
      rw [← map_mul e1, ← map_mul e1, ← map_mul e1]
      congr 1
      apply TrivSqZeroExt.ext
      · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, mul_one, haai]
      · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, smul_eq_mul, op_smul_eq_mul,
          mul_zero, add_zero, zero_add, mul_one, haai, one_mul]
        rw [add_comm, habai]
    intro p hp
    have h0 := hcomm_mem p hp
    rw [hcomm_eq] at h0
    have heq : (fun ij : Fin n × Fin n =>
        (mapGL (dualMap₁₂ k) (dualUnit (X.1 * Y.1 - Y.1 * X.1))).1 ij.1 ij.2) =
        fun ij => dualMap₁₂ k ((dualUnit (X.1 * Y.1 - Y.1 * X.1)).1 ij.1 ij.2) := rfl
    rw [heq, ← MvPolynomial.comp_aeval_apply] at h0
    have hinj : Function.Injective (dualMap₁₂ k) := by
      intro x y hxy
      have h1' := congr_arg (fun z : DualNumber (DualNumber k) => z.fst.fst) hxy
      have h2' := congr_arg (fun z : DualNumber (DualNumber k) => z.snd.snd) hxy
      simp [dualMap₁₂] at h1' h2'
      exact TrivSqZeroExt.ext h1' h2'
    exact hinj (h0.trans (map_zero (dualMap₁₂ k)).symm)⟩

noncomputable instance {k : Type} [Field k] {n : ℕ} (G : LinearAlgGroup k n) :
    LieRing G.LieAlg where
  add_lie X Y Z := by
    apply Subtype.ext
    change (X.1 + Y.1) * Z.1 - Z.1 * (X.1 + Y.1) =
      (X.1 * Z.1 - Z.1 * X.1) + (Y.1 * Z.1 - Z.1 * Y.1)
    simp only [add_mul, mul_add]
    abel
  lie_add X Y Z := by
    apply Subtype.ext
    change X.1 * (Y.1 + Z.1) - (Y.1 + Z.1) * X.1 =
      (X.1 * Y.1 - Y.1 * X.1) + (X.1 * Z.1 - Z.1 * X.1)
    simp only [add_mul, mul_add]
    abel
  lie_self X := by
    apply Subtype.ext
    change X.1 * X.1 - X.1 * X.1 = 0
    exact sub_self _
  leibniz_lie X Y Z := by
    apply Subtype.ext
    change X.1 * (Y.1 * Z.1 - Z.1 * Y.1) - (Y.1 * Z.1 - Z.1 * Y.1) * X.1 =
      ((X.1 * Y.1 - Y.1 * X.1) * Z.1 - Z.1 * (X.1 * Y.1 - Y.1 * X.1)) +
      (Y.1 * (X.1 * Z.1 - Z.1 * X.1) - (X.1 * Z.1 - Z.1 * X.1) * Y.1)
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

noncomputable instance {k : Type} [Field k] {n : ℕ} (G : LinearAlgGroup k n) :
    LieAlgebra k G.LieAlg where
  lie_smul c X Y := by
    apply Subtype.ext
    change X.1 * (c • Y.1) - (c • Y.1) * X.1 = c • (X.1 * Y.1 - Y.1 * X.1)
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- A linear algebraic group `G` over a field `k` of characteristic zero is connected and
semisimple if `Spec k[G]` is connected and its Lie algebra `Lie(G)` is semisimple. -/
def LinearAlgGroup.IsConnectedSemisimple {k : Type} [Field k] {n : ℕ}
    (G : LinearAlgGroup k n) : Prop :=
  G.IsConnected ∧ LieAlgebra.IsSemisimple k G.LieAlg

/-- The `R`-points of the scheme-theoretic centralizer `Z_H(L)`: elements `h ∈ H(R)` commuting
with `L(S)` for every commutative `R`-algebra `S`. -/
def centralizerPoints {k : Type} [Field k] {n : ℕ} (L H : LinearAlgGroup k n)
    (R : Type) [CommRing R] [Algebra k R] : Set (Matrix.GeneralLinearGroup (Fin n) R) :=
  {h | h ∈ H.points R ∧
    ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
      (l : Matrix.GeneralLinearGroup (Fin n) S),
      l ∈ L.points S →
        h.1.map (algebraMap R S) * l.1 = l.1 * h.1.map (algebraMap R S)}

/-- The real points `Z(L, H)(ℝ)` viewed as a subset of `Matrix (Fin n) (Fin n) ℝ`
(with the standard Euclidean topology). -/
def realCentralizerMatrices {n : ℕ} (L H : LinearAlgGroup ℝ n) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | ∃ h ∈ centralizerPoints L H ℝ, h.1 = M}

/-- Evaluation of a matrix of regular functions on `GL_n` (polynomials in `X_{ij}` and `D = det⁻¹`)
at a point `g ∈ GL(n, R)`. -/
noncomputable def evalRegularMatrix {k : Type} [Field k] {n : ℕ}
    (Θ : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n × Fin n)) k))
    {R : Type} [CommRing R] [Algebra k R] (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    MvPolynomial.aeval
      (Option.elim' g⁻¹.1.det (fun ij : Fin n × Fin n => g.1 ij.1 ij.2)) (Θ i j)

/-- A Cartan involution `θ` of a real linear algebraic group `G ⊆ GL_n` that stabilizes
algebraic subgroups `L` and `H`: an involutive algebraic `ℝ`-automorphism `θ : G → G`
whose differential `dθ` on `Lie(G)` makes `(X, Y) ↦ -B(X, dθ Y)` positive definite, where `B`
is the Killing form of `Lie(G)`, and which maps `L(R)` into `L(R)` and `H(R)` into `H(R)`. -/
def HasStabilizingCartanInvolution {n : ℕ} (L H G : LinearAlgGroup ℝ n) : Prop :=
  ∃ Θ : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n × Fin n)) ℝ),
    (∀ (R : Type) [CommRing R] [Algebra ℝ R] (g : Matrix.GeneralLinearGroup (Fin n) R),
      g ∈ G.points R → ∃ g' ∈ G.points R, g'.1 = evalRegularMatrix Θ g) ∧
    (∀ (R : Type) [CommRing R] [Algebra ℝ R],
      evalRegularMatrix Θ (1 : Matrix.GeneralLinearGroup (Fin n) R) = 1) ∧
    (∀ (R : Type) [CommRing R] [Algebra ℝ R] (g h : Matrix.GeneralLinearGroup (Fin n) R),
      g ∈ G.points R → h ∈ G.points R →
        evalRegularMatrix Θ (g * h) = evalRegularMatrix Θ g * evalRegularMatrix Θ h) ∧
    (∀ (R : Type) [CommRing R] [Algebra ℝ R] (g g' : Matrix.GeneralLinearGroup (Fin n) R),
      g ∈ G.points R → g' ∈ G.points R → g'.1 = evalRegularMatrix Θ g →
        evalRegularMatrix Θ g' = g.1) ∧
    (∀ (R : Type) [CommRing R] [Algebra ℝ R] (g : Matrix.GeneralLinearGroup (Fin n) R),
      g ∈ L.points R → ∃ g' ∈ L.points R, g'.1 = evalRegularMatrix Θ g) ∧
    (∀ (R : Type) [CommRing R] [Algebra ℝ R] (g : Matrix.GeneralLinearGroup (Fin n) R),
      g ∈ H.points R → ∃ g' ∈ H.points R, g'.1 = evalRegularMatrix Θ g) ∧
    (∀ X : G.LieAlg, X ≠ 0 →
      ∃ Y : G.LieAlg,
        Y.1 = Matrix.of (fun i j =>
          (evalRegularMatrix (R := DualNumber ℝ) Θ
            (dualUnit (k := ℝ) (X.1 : Matrix (Fin n) (Fin n) ℝ)) i j).snd) ∧
        0 < -killingForm ℝ G.LieAlg X Y)

/-- Evaluation of a matrix of Laurent polynomials (represented by polynomials in `t` and `s`,
indexed by `true` and `false`) at a unit `u ∈ Rˣ` via `t ↦ u`, `s ↦ u⁻¹`. -/
noncomputable def evalTorusMatrix {k : Type} [Field k] {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (MvPolynomial Bool k))
    {R : Type} [CommRing R] [Algebra k R] (u : Rˣ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    MvPolynomial.aeval (fun b : Bool => if b then u.val else u.inv) (Φ i j)

/-- `Z(L, H)` contains a split `k`-torus of dimension `> 0` if there exists an injective
algebraic `k`-group homomorphism `G_m → Z(L, H)` (a closed immersion of the 1-dimensional
split `k`-torus). -/
def ContainsSplitTorus {k : Type} [Field k] {n : ℕ} (L H : LinearAlgGroup k n) : Prop :=
  ∃ Φ : Matrix (Fin n) (Fin n) (MvPolynomial Bool k),
    (∀ (R : Type) [CommRing R] [Algebra k R] (u : Rˣ),
      ∃ g ∈ centralizerPoints L H R, g.1 = evalTorusMatrix Φ u) ∧
    (∀ (R : Type) [CommRing R] [Algebra k R],
      evalTorusMatrix Φ (1 : Rˣ) = 1) ∧
    (∀ (R : Type) [CommRing R] [Algebra k R] (u v : Rˣ),
      evalTorusMatrix Φ (u * v) = evalTorusMatrix Φ u * evalTorusMatrix Φ v) ∧
    (∀ (R : Type) [CommRing R] [Algebra k R] (u v : Rˣ),
      evalTorusMatrix Φ u = evalTorusMatrix Φ v → u = v)

/-- Affirmative answer to MathOverflow 40325: both the real compactness statement (with
Cartan involution stability) and the algebraic `k`-anisotropy statement over fields of
characteristic zero. -/
theorem main :
    (∀ (n : ℕ) (L H G : LinearAlgGroup ℝ n),
      L.IsSubgroup H → H.IsSubgroup G →
      L.IsConnectedSemisimple → H.IsConnectedSemisimple → G.IsConnectedSemisimple →
      HasStabilizingCartanInvolution L H G →
      IsCompact (realCentralizerMatrices L H) →
      IsCompact (realCentralizerMatrices H G) →
      IsCompact (realCentralizerMatrices L G)) ∧
    (∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (L H G : LinearAlgGroup k n),
      L.IsSubgroup H → H.IsSubgroup G →
      L.IsConnectedSemisimple → H.IsConnectedSemisimple → G.IsConnectedSemisimple →
      ¬ ContainsSplitTorus L H →
      ¬ ContainsSplitTorus H G →
      ¬ ContainsSplitTorus L G) := by
  sorry

end OMA.S_mo_40325
