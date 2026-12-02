import Mathlib

/-!
# Solutions to $\Delta u\ge u^2$

Source: https://mathoverflow.net/questions/314092 (Jeremy, 29 October 2018)
Credit: @sobrien032

> Let $(M,g)$ be a complete Riemannian manifold. Suppose that $u$ is a nonnegative solution to $\Delta_gu\ge u^2$. Does it follow that $u$ must be identically 0?
>
> I wonder if this is true in general, with no additional assumptions?

`main` states the affirmative answer.

Conventions

* The manifold is smooth, finite-dimensional, Hausdorff, second countable and without
  boundary. `Model n` is Mathlib's Euclidean space of dimension `n`. The statement
  quantifies over all dimensions, including zero, and all manifolds with this model.
* `MetricData` is Mathlib's smooth Riemannian metric on the tangent bundle.
  `IsComplete` is completeness for Mathlib's Riemannian length distance associated
  to this metric. The extended distance allows different connected components.
* `chartMetric` pulls the metric back by the inverse chart and evaluates it on the
  standard coordinate vectors. `volumeFactor` is the square root of the determinant
  of this matrix. `laplacian` is the coordinate formula for div(grad u), with the
  sign of the sum of second partial derivatives in the Euclidean metric. The formula
  uses the volume factor and inverse metric locally on the open chart target, where
  the metric matrix is positive definite.
* A solution is interpreted classically as a real-valued C² function. Nonnegativity,
  the inequality and vanishing are all pointwise on the whole manifold.
* The sentence about a Ricci lower bound describes a known special case and serves as
  background for the unrestricted question.
-/

open Manifold
open Bundle (ContMDiffRiemannianMetric RiemannianBundle)
open scoped Manifold ContDiff

namespace OMA.S_mo_314092

universe u

abbrev Model (n : ℕ) : Type u := EuclideanSpace ℝ (ULift.{u} (Fin n))

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model.{u} n) M]
  [IsManifold 𝓘(ℝ, Model.{u} n) ∞ M]

abbrev MetricData :=
  ContMDiffRiemannianMetric 𝓘(ℝ, Model.{u} n) ∞ (Model.{u} n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, Model.{u} n) x)

noncomputable def chartMetric (g : MetricData (n := n) (M := M)) (x : M)
    (z : Model.{u} n) : Matrix (Fin n) (Fin n) ℝ :=
  let e := extChartAt 𝓘(ℝ, Model.{u} n) x
  let D := mfderivWithin 𝓘(ℝ, Model.{u} n) 𝓘(ℝ, Model.{u} n) e.symm e.target z
  fun i j ↦ g.inner (e.symm z) (D (EuclideanSpace.single (ULift.up i) 1))
    (D (EuclideanSpace.single (ULift.up j) 1))

noncomputable def volumeFactor (g : MetricData (n := n) (M := M)) (x : M)
    (z : Model.{u} n) : ℝ :=
  Real.sqrt (chartMetric g x z).det

noncomputable def laplacian (g : MetricData (n := n) (M := M)) (u : M → ℝ) (x : M) : ℝ :=
  let e := extChartAt 𝓘(ℝ, Model.{u} n) x
  let partialDeriv := fun (i : Fin n) (f : Model.{u} n → ℝ) (z : Model.{u} n) ↦
    fderiv ℝ f z (EuclideanSpace.single (ULift.up i) 1)
  let flux := fun (i : Fin n) z ↦ volumeFactor g x z *
    ∑ j : Fin n, ((chartMetric g x z)⁻¹) i j * partialDeriv j (u ∘ e.symm) z
  (∑ i : Fin n, partialDeriv i (flux i) (e x)) / volumeFactor g x (e x)

open scoped Bundle in
noncomputable def IsComplete [T2Space M]
    (g : MetricData (n := n) (M := M)) : Prop :=
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model.{u} n) M
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Model.{u} n) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Model.{u} n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Model.{u} n) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, Model.{u} n) M
  CompleteSpace M

theorem main : ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (Model.{u} n) M] [IsManifold 𝓘(ℝ, Model.{u} n) ∞ M]
    (g : MetricData (n := n) (M := M)), IsComplete g →
      ∀ u : M → ℝ, ContMDiff 𝓘(ℝ, Model.{u} n) 𝓘(ℝ, ℝ) 2 u →
        (∀ x, 0 ≤ u x) → (∀ x, u x ^ 2 ≤ laplacian g u x) → ∀ x, u x = 0 := by
  sorry

end OMA.S_mo_314092
