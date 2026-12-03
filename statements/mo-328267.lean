import Mathlib

/-!
# Covariant derivative of the Monge-Ampere equation on Kähler manifolds

Source: https://mathoverflow.net/questions/328267 (BenjaminRaj, 17 April 2019)
Credit: @sobrien032

"My question is: Where is my mistake? Have I understood something wrong?"

`main` states Joyce's antiholomorphic covariant derivative identity and its agreement
with the questioner's ordinary partial derivative expression.
The mathematical identity is credited to Dominic Joyce, *Compact Manifolds with Special
Holonomy*, p. 111, first line of the proof of Proposition 5.4.6.

* `M` is a compact Hausdorff second-countable complex manifold of arbitrary complex
  dimension `n` (including zero) with its maximal holomorphic atlas. The atlas gives `J`.
* `KahlerMetric` is a coordinate definition of the Kähler structure. In each holomorphic
  chart, its matrix `G` has row index alpha and column index barred beta. Positive
  definiteness includes Hermitian symmetry. On a change of coordinates with Jacobian
  `D` the matrices transform by `D.transpose * G * conj(D)`. The two symmetries of
  coordinate partials are precisely closedness of the associated form
  `i Σ G[α,β] dz^α ∧ d(conj z^β)`. The associated real metric is obtained by adding
  the transposed tensor to `Σ G[α,β] dz^α ⊗ d(conj z^β)`, as in the question.
* The potential and right-hand side are smooth real functions on `M` and are read in
  each chart. The operators are the Wirtinger partials built from the real Fréchet
  derivative in the real and imaginary coordinate directions. `mixedHessian` has entries
  `∂_α ∂_{bar β} φ`. On a Kähler manifold these are the mixed Levi-Civita Hessian
  entries because the mixed Christoffel symbols vanish.
* For antiholomorphic direction `λ`, the antiholomorphic connection matrix (output index
  first) is `B = G⁻¹ * ∂_{bar λ} G`, from metric compatibility
  `∂_{bar λ} G = G * B`. The connection has no action on the holomorphic coordinate
  frame in that direction. Thus the mixed component of the covariant derivative of the
  Hessian `H` is `∂_{bar λ} H - H * B`, with the connection acting on the barred
  covariant slot. The scalar covariant derivative is the ordinary Wirtinger partial.
* Contraction with the upper-index coefficients of the inverse is `trace (G'⁻¹ * T)`,
  so the entry of the usual matrix inverse paired with `T[μ,ν]` is `G'⁻¹[ν,μ]`.
  The equation guarantees invertibility of `G' = G + H` since `G` has positive determinant
  and the real exponential is positive. The equality in determinants is assumed
  throughout the manifold. Taking its real logarithm gives the scalar equation in the
  question.
* The explanatory wording about the mistake is represented by equality of the two
  expressions. The other Hessian components and the book's surrounding estimates
  provide context for the differentiated equation.
-/

namespace OMA.S_mo_328267

open scoped ContDiff Manifold ComplexOrder Matrix.Norms.Elementwise

abbrev Coord (n : ℕ) := Fin n → ℂ
abbrev Coeff (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The real coordinate basis vector in slot `i`. -/
noncomputable def coordVector {n : ℕ} (i : Fin n) : Coord n :=
  Pi.single i 1

/-- The holomorphic coordinate partial. -/
noncomputable def partialZ {n : ℕ} (u : Coord n → ℂ) (i : Fin n) (x : Coord n) : ℂ :=
  (1 / 2 : ℂ) • (fderiv ℝ u x (coordVector i) -
    Complex.I • fderiv ℝ u x (Complex.I • coordVector i))

/-- The antiholomorphic coordinate partial, for scalar or matrix coefficients. -/
noncomputable def partialBar {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] (u : Coord n → F)
    (i : Fin n) (x : Coord n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ u x (coordVector i) +
    Complex.I • fderiv ℝ u x (Complex.I • coordVector i))

noncomputable def mixedHessian {n : ℕ} (u : Coord n → ℂ) (x : Coord n) : Coeff n :=
  Matrix.of fun i j => partialZ (partialBar u j) i x

abbrev HolChart (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coord n) M] :=
  {e : OpenPartialHomeomorph M (Coord n) // e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coord n) ∞ M}

/-- The complex Jacobian of the transition from chart `e` to chart `e'`. -/
noncomputable def chartJacobian {n : ℕ} {M : Type*} [TopologicalSpace M]
    (e e' : OpenPartialHomeomorph M (Coord n)) (x : Coord n) : Coeff n :=
  Matrix.of fun i j => (fderiv ℂ (e' ∘ e.symm) x (coordVector j)) i

/-- A Kähler metric given by its smooth covariant mixed coefficients in the holomorphic atlas. -/
structure KahlerMetric (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coord n) M] where
  coeff : HolChart n M → Coord n → Coeff n
  smooth : ∀ e, ContDiffOn ℝ ∞ (coeff e) e.1.target
  posDef : ∀ e x, x ∈ e.1.target → (coeff e x).PosDef
  changeChart : ∀ (e e' : HolChart n M) (p : M), p ∈ e.1.source → p ∈ e'.1.source →
    let D := chartJacobian e.1 e'.1 (e.1 p)
    coeff e (e.1 p) = D.transpose * coeff e' (e'.1 p) * D.map star
  closedZ : ∀ e x, x ∈ e.1.target → ∀ i j k,
    partialZ (fun y => coeff e y i j) k x = partialZ (fun y => coeff e y k j) i x
  closedBar : ∀ e x, x ∈ e.1.target → ∀ i j k,
    partialBar (fun y => coeff e y i j) k x = partialBar (fun y => coeff e y i k) j x

/-- Real smoothness in every holomorphic chart. -/
def SmoothScalar {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord n) M]
    (f : M → ℝ) : Prop :=
  ∀ e : HolChart n M, ContDiffOn ℝ ∞ (f ∘ e.1.symm) e.1.target

/-- The mixed component of the original metric's Levi-Civita derivative of a mixed tensor. -/
noncomputable def covariantBar {n : ℕ} (G H : Coord n → Coeff n)
    (i : Fin n) (x : Coord n) : Coeff n :=
  partialBar H i x - H x * ((G x)⁻¹ * partialBar G i x)

/-- The result of applying the ordinary partial derivative to the determinant logarithms. -/
noncomputable def ordinaryExpression {n : ℕ} (G H : Coord n → Coeff n)
    (i : Fin n) (x : Coord n) : ℂ :=
  Matrix.trace ((G x + H x)⁻¹ * (partialBar G i x + partialBar H i x)) -
    Matrix.trace ((G x)⁻¹ * partialBar G i x)

theorem main : ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Coord n) M]
    [IsManifold 𝓘(ℂ, Coord n) ∞ M] (g : KahlerMetric n M) (φ f : M → ℝ),
    SmoothScalar (n := n) φ → SmoothScalar (n := n) f →
    (∀ (e : HolChart n M) (x : Coord n), x ∈ e.1.target →
      (g.coeff e x + mixedHessian (fun y => (φ (e.1.symm y) : ℂ)) x).det =
        (Real.exp (f (e.1.symm x)) : ℂ) * (g.coeff e x).det) →
    ∀ (e : HolChart n M) (x : Coord n), x ∈ e.1.target → ∀ i : Fin n,
      let G := g.coeff e
      let H := mixedHessian (fun y => (φ (e.1.symm y) : ℂ))
      let joyce := Matrix.trace ((G x + H x)⁻¹ * covariantBar G H i x)
      partialBar (fun y => (f (e.1.symm y) : ℂ)) i x = joyce ∧
        ordinaryExpression G H i x = joyce := by
  sorry

end OMA.S_mo_328267
