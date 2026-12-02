import Mathlib

/-!
# About Frobenius's theorem for differential forms

Source: https://mathoverflow.net/questions/249971 (jacaboul, 15 September 2016)
Credit: @sobrien032

“Chose coordinates $(x^1,...,x^n)$ such that $(v,dx^2,...,dx^n)$ is a basis of 1-forms.
Then we have $v=\sum_{i=1}^n v_i dx^i=v_1\omega$, where
$\omega=dx^1-\sum_{i=2}^n\beta_i dx^i, \beta_i=-v_i/v_1$.
Using (ii) prove, algebraically, that $\omega$ is closed (i.e. $d\omega=0$), hence locally exact.”

`main` states that condition (ii) implies closedness and local exactness of the normalized
form in the chosen coordinates.

* We work on an arbitrary open coordinate domain, with vectors in \(\mathbb R^{n+1}\) indexed by
  `Fin (n + 1)`. The same coordinate statement applies in a chart on a smooth manifold.
  The dimension is positive because the construction singles out a first coordinate.
* A 1-form is represented by its continuous linear covector at each point. Smoothness is
  `ContDiffOn ℝ ∞`. Values outside the open domain are irrelevant. Mathlib's exterior derivative
  on the domain uses the equivalent alternating-map representation of a 1-form.
* The first coefficient is the value of the covector on the first coordinate vector. Its
  nonvanishing throughout the chosen domain is exactly the stated basis condition there and
  implies that the 1-form is nowhere zero. Dividing the form by this coefficient gives
  precisely the displayed normalized form. The coordinates are already chosen subject to
  this basis condition, as in the thread's counterexample and the asker's confirmation.
* Condition (ii) supplies a smooth 1-form on an open neighborhood of each point in the
  domain. The wedge of two covectors is the usual alternating product
  \((a\wedge b)(u,w)=a(u)b(w)-a(w)b(u)\).
* Local exactness means equality with the differential of a smooth real-valued function on
  an open neighborhood of each point. The request for an algebraic method is about the
  proof and is omitted. The Frobenius equivalence is background to the proposed normalization.
-/

namespace OMA.S_mo_249971

open scoped ContDiff

/-- The coordinate vector for the first coordinate. -/
noncomputable def firstVector (n : ℕ) : Fin (n + 1) → ℝ :=
  Pi.single 0 1

/-- Represent a covector as a continuous alternating map of degree one. -/
noncomputable def asOneForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] ℝ) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) a

/-- The wedge of two covectors. -/
noncomputable def wedgeOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E →L[ℝ] ℝ) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight (asOneForm b))

/-- The coefficient of the first coordinate covector. -/
noncomputable def firstCoeff {n : ℕ} (a : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) : ℝ :=
  a (firstVector n)

/-- Divide by the first coefficient to normalize a 1-form in the chosen coordinates. -/
noncomputable def normalize {n : ℕ} (a : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  (firstCoeff a)⁻¹ • a

/-- Condition (ii) forces the normalized 1-form to be closed and locally exact. -/
theorem main : ∀ (n : ℕ) (U : Set (Fin (n + 1) → ℝ))
    (v : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ),
    IsOpen U → ContDiffOn ℝ ∞ v U →
    (∀ x ∈ U, firstCoeff (v x) ≠ 0) →
    (∀ x ∈ U, ∃ (V : Set (Fin (n + 1) → ℝ))
      (σ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ σ V ∧
      ∀ y ∈ V, extDerivWithin (fun z ↦ asOneForm (v z)) U y = wedgeOne (v y) (σ y)) →
    (∀ x ∈ U, extDerivWithin (fun z ↦ asOneForm (normalize (v z))) U x = 0) ∧
    (∀ x ∈ U, ∃ (V : Set (Fin (n + 1) → ℝ)) (f : (Fin (n + 1) → ℝ) → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ f V ∧
      ∀ y ∈ V, fderivWithin ℝ f V y = normalize (v y)) := by
  sorry

end OMA.S_mo_249971
