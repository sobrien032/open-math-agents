import Mathlib

/-!
# Extensions of holomorphic line bundles

Source: https://mathoverflow.net/questions/328613 (Yuri Zarhin, 21 April 2019)
Credit: @sobrien032

"I wonder if any holomorphic line bundle on $U$ can be extended to a holomorphic line bundle on $X$."

Here $X$ is a complex manifold, $Z$ is an analytic subset of complex codimension
at least two, and $U = X \ Z$. `main` states the affirmative answer.

Conventions:
* A complex manifold is a Hausdorff, second-countable manifold without boundary
  with a holomorphic atlas on a finite-dimensional complex vector space. The
  model and manifold are taken in Lean’s base type universe, which has
  representatives of all such manifolds up to biholomorphism. The
  index `ω` means analytic over `ℂ`. Functions are holomorphic on open sets
  when they are complex analytic there, equivalently complex manifold
  differentiable on the open set.
* Analytic subsets are closed and locally cut out by finitely many holomorphic
  functions. The complex codimension bound is imposed locally at every point of
  the subset, including for components of different dimensions. In complex
  charts the Hausdorff dimension of an analytic set is twice its complex
  dimension, by the decomposition into smooth complex strata. The empty set
  satisfies the bound vacuously.
* A holomorphic line bundle is specified by nonvanishing holomorphic transition
  functions of an open trivializing cover, with the multiplicative cocycle
  identity. Second countability allows a countable trivializing cover, so the
  indices are natural numbers and empty or repeated members are allowed.
  Transition functions are represented by total functions whose values matter
  only on their overlap. The cocycle identity gives the identity and inverse
  relations on the relevant overlaps. An extension consists of a holomorphic
  line bundle on the whole manifold together with an isomorphism to the given
  bundle over the complement, expressed in their local frames.
* The complex torus is an example of a complex manifold. The request for a
  reference and the historical note about codimension at least three are
  omitted because neither is an additional claim to settle.
-/

namespace OMA.S_mo_328613

open Set
open scoped Manifold ContDiff ENNReal

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- A closed locally holomorphic zero set. -/
def IsComplexAnalyticSet (Z : Set X) : Prop :=
  IsClosed Z ∧ ∀ z ∈ Z, ∃ (W : Set X) (k : ℕ) (f : Fin k → X → ℂ),
    IsOpen W ∧ z ∈ W ∧
    (∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (f i) W) ∧
    ∀ x ∈ W, x ∈ Z ↔ ∀ i, f i x = 0

/-- The local complex codimension bound, using Hausdorff dimension in complex coordinates. -/
def HasComplexCodimensionAtLeastTwo (Z : Set X) : Prop :=
  ∀ z ∈ Z, ∃ W : Set X, IsOpen W ∧ z ∈ W ∧ W ⊆ (chartAt E z).source ∧
    dimH ((chartAt E z) '' (Z ∩ W)) + 4 ≤
      (2 * (Module.finrank ℂ E : ℝ≥0∞))

/-- Open-cover presentation of a holomorphic line bundle on `U`. -/
structure HolomorphicLineBundle (U : Set X) where
  domain : ℕ → Set X
  open_domain : ∀ i, IsOpen (domain i)
  covers : (⋃ i, domain i) = U
  transition : ℕ → ℕ → X → ℂ
  holomorphic : ∀ i j,
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (transition i j) (domain i ∩ domain j)
  nonvanishing : ∀ i j x, x ∈ domain i → x ∈ domain j → transition i j x ≠ 0
  cocycle : ∀ i j k x, x ∈ domain i → x ∈ domain j → x ∈ domain k →
    transition i j x * transition j k x = transition i k x

/-- Local scalar matrices for an isomorphism from the restriction of `B` to `A`. -/
structure RestrictionIso {U : Set X} (A : HolomorphicLineBundle E U)
    (B : HolomorphicLineBundle E (univ : Set X)) where
  scalar : ℕ → ℕ → X → ℂ
  holomorphic : ∀ i j,
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (scalar i j) (A.domain i ∩ B.domain j)
  nonvanishing : ∀ i j x, x ∈ A.domain i → x ∈ B.domain j → scalar i j x ≠ 0
  compat_left : ∀ i i' j x, x ∈ A.domain i → x ∈ A.domain i' → x ∈ B.domain j →
    A.transition i i' x * scalar i' j x = scalar i j x
  compat_right : ∀ i j j' x, x ∈ A.domain i → x ∈ B.domain j → x ∈ B.domain j' →
    scalar i j x * B.transition j j' x = scalar i j' x

/-- Every holomorphic line bundle on the complement of a analytic subset of codimension at least two extends. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] (Z : Set X),
      IsComplexAnalyticSet E Z → HasComplexCodimensionAtLeastTwo E Z →
      ∀ A : HolomorphicLineBundle E Zᶜ,
        ∃ B : HolomorphicLineBundle E (univ : Set X), Nonempty (RestrictionIso E A B) := by
  sorry

end OMA.S_mo_328613
