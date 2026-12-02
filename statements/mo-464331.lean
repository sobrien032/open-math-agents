import Mathlib

/-!
# When is the closure of a manifold a manifold with boundary?

Source: https://mathoverflow.net/questions/464331 (Brian Seguin, 17 February 2024)
Credit: @sobrien032

"Consider an oriented $C^1$ surface ${\cal S}$ in $\Bbb R^3$ such that its closure is known
to be a $C^0$ surface with boundary. Moreover, suppose we know that the normal to
${\cal S}$ has a continuous extension to the closure. Does this imply that the
closure is a $C^1$ manifold with boundary?"

`main` states the affirmative implication for every such surface and choice of normal.

Conventions and definitions:
* Surfaces are two-dimensional subsets of Euclidean three-space with the subspace topology.
  The closure is taken in that ambient space. The conclusion concerns C¹ regularity of
  the closure with its given inclusion in Euclidean space, as in the question about embedded
  manifolds. The initial surface has no boundary, as is usual for an unqualified embedded
  surface. Manifolds with boundary may have empty boundary.
* A local parametrization embeds the restriction of a map to an open part of the model
  into the ambient space, with image relatively open in the surface. The model is the full
  coordinate plane for a surface without boundary and the closed upper half-plane for a
  surface with boundary. The latter model also includes charts at interior points.
* A topological surface with boundary has such a local parametrization at every point.
  A C¹ embedded surface has C¹ local parametrizations of rank two everywhere on their
  domains, including at boundary points. We use Mathlib's `ContDiffOn` and the derivative
  within the domain. The full plane and half-plane have locally full-dimensional chart
  domains, so the derivative there is determined by the parametrization.
* The orientation is specified by a continuous unit normal on the initial surface. At
  each point the normal is orthogonal to the image of the derivative of a regular local
  parametrization, which is the tangent plane. A continuous extension is a map on the
  closure agreeing with that normal on the surface.
* The opening sentence provides motivation. The comments' separate question assuming a
  C¹ boundary curve is outside the claim in the question body.
-/

namespace OMA.S_mo_464331

open Set Topology
open scoped ContDiff

abbrev Plane := ℝ × ℝ
abbrev Space := EuclideanSpace ℝ (Fin 3)

def halfPlane : Set Plane := {a | 0 ≤ a.2}

/-- A parametrization of a relatively open surface patch. -/
structure SurfaceChart (model : Set Plane) (S : Set Space) where
  source : Set Plane
  source_open : IsOpen source
  param : Plane → Space
  mapsTo : MapsTo param (source ∩ model) S
  embedding : IsEmbedding (fun a : ↥(source ∩ model) => param a.1)
  image_open : IsOpen ((Subtype.val : S → Space) ⁻¹' (param '' (source ∩ model)))

/-- The chart is C¹ and its derivative has rank two throughout its domain. -/
def SurfaceChart.Regular {model : Set Plane} {S : Set Space} (c : SurfaceChart model S) : Prop :=
  ContDiffOn ℝ 1 c.param (c.source ∩ model) ∧
    ∀ a ∈ c.source ∩ model, Function.Injective (fderivWithin ℝ c.param (c.source ∩ model) a)

/-- A C¹ embedded surface without boundary, oriented by its continuous unit normal. -/
def IsOrientedC1Surface (S : Set Space) (normal : S → Space) : Prop :=
  Continuous normal ∧
    ∀ p : S, ‖normal p‖ = 1 ∧
      ∃ (c : SurfaceChart univ S) (a : Plane), a ∈ c.source ∩ univ ∧ c.param a = p.1 ∧
        c.Regular ∧
        ∀ v : Plane, inner ℝ (normal p) (fderivWithin ℝ c.param (c.source ∩ univ) a v) = 0

def IsTopologicalSurfaceWithBoundary (S : Set Space) : Prop :=
  ∀ p ∈ S, ∃ (c : SurfaceChart halfPlane S) (a : Plane),
    a ∈ c.source ∩ halfPlane ∧ c.param a = p

def IsC1SurfaceWithBoundary (S : Set Space) : Prop :=
  ∀ p ∈ S, ∃ (c : SurfaceChart halfPlane S) (a : Plane),
    a ∈ c.source ∩ halfPlane ∧ c.param a = p ∧ c.Regular

/-- An extending unit normal and a topological boundary imply a C¹ embedded closure. -/
theorem main : ∀ (S : Set Space) (normal : S → Space),
    IsOrientedC1Surface S normal →
    IsTopologicalSurfaceWithBoundary (closure S) →
    (∃ extension : closure S → Space, Continuous extension ∧
      ∀ p : S, extension ⟨p.1, subset_closure p.2⟩ = normal p) →
    IsC1SurfaceWithBoundary (closure S) := by
  sorry

end OMA.S_mo_464331
