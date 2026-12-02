import Mathlib

/-!
# Flag spheres, h-polynomials and log-concavity

Source: https://mathoverflow.net/questions/496440 (Luis Ferroni, 19 June 2025)
Credit: @sobrien032

> Does anyone know an example of a flag sphere whose $h$-polynomial does not have log-concave coefficients?

`main` states that such a flag sphere exists.

The finite vertex set is `A` and the faces are the cliques of the simple graph `G`
on that set, including the empty clique. Every finite flag simplicial complex has this
description via its one-skeleton. Natural numbers are vertex labels. The graph outside
`A` has no effect.

`Realization` is the usual geometric realization in barycentric coordinates. Its
points are nonnegative weights that vanish outside `A`, sum to one, and have a clique
as their positive support. It carries the subspace topology from the product of the
real coordinate lines. The homeomorphism in `main` is to the unit sphere in
`d + 1` real Euclidean dimensions, so `d` is the topological dimension of the sphere.

Write `D = maxFaceCard A G` for the maximum face cardinality. The standard h-polynomial
is the sum of `f_j X^j (1 - X)^(D-j)` over `0 ≤ j ≤ D`, where `f_j` counts
faces of cardinality `j` and `f_0 = 1`. Here `D` is one plus the dimension of the
complex. The background paragraph uses the same `d` for both dimensions. For a
`d`-sphere the standard h-polynomial has degree `d + 1`, recorded separately as `D`.
Failure of log-concavity is a strict inequality `h_i^2 < h_(i-1) h_(i+1)` at some
interior index `0 < i < D`. The coefficients are integers.

The words “Does anyone know” are expressed as mathematical existence. The discussion
of Gal's conjecture, gamma-positivity, and real-rootedness is background.
-/

namespace OMA.S_mo_496440

open Set Finset

/-- The barycentric coordinate vectors of the flag complex on the active vertices. -/
def carrier (A : Finset ℕ) (G : SimpleGraph ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∀ v ∉ A, x v = 0) ∧
    (∑ v ∈ A, x v) = 1 ∧ G.IsClique {v | 0 < x v}}

/-- The flag complex's realization, with the subspace topology. -/
abbrev Realization (A : Finset ℕ) (G : SimpleGraph ℕ) := ↥(carrier A G)

open Classical in
/-- Faces of cardinality `k`, including the empty face for `k = 0`. -/
noncomputable def faces (A : Finset ℕ) (G : SimpleGraph ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  (A.powersetCard k).filter fun s => G.IsClique (s : Set ℕ)

open Classical in
/-- The greatest cardinality of a face. -/
noncomputable def maxFaceCard (A : Finset ℕ) (G : SimpleGraph ℕ) : ℕ :=
  (A.powerset.filter fun (s : Finset ℕ) => G.IsClique (s : Set ℕ)).sup Finset.card

/-- The h-polynomial obtained from the face counts by cardinality. -/
noncomputable def hPolynomial (A : Finset ℕ) (G : SimpleGraph ℕ) : Polynomial ℤ :=
  let D := maxFaceCard A G
  ∑ j ∈ Finset.range (D + 1),
    Polynomial.C ((faces A G j).card : ℤ) * Polynomial.X ^ j * (1 - Polynomial.X) ^ (D - j)

/-- Some finite flag sphere has a strict failure of log-concavity of its h-polynomial. -/
theorem main : ∃ (A : Finset ℕ) (G : SimpleGraph ℕ) (d : ℕ),
    Nonempty (Realization A G ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
    ∃ i : ℕ, 0 < i ∧ i < maxFaceCard A G ∧
      (hPolynomial A G).coeff i ^ 2 <
        (hPolynomial A G).coeff (i - 1) * (hPolynomial A G).coeff (i + 1) := by
  sorry

end OMA.S_mo_496440
