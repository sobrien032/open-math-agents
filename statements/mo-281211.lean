import Mathlib

/-!
# Singular hypersurface containing subvariety of the same degree

Source: https://mathoverflow.net/questions/281211 (user46071, 15 September 2017)
Credit: @sobrien032

When $X$ is a singular hypersurface of prime degree $p$, can it have a subavariety $Y$ of codimension 1 in $X$, i.e., $\dim Y=\dim X-1$ of the same degree $p$ and such that $Y$ is not a linear section of $X$?

`main` states the affirmative existence claim.

The ambient space is projective space of arbitrary finite dimension over an
algebraically closed field. The source asks whether such a pair can occur
and does not fix the field, the ambient dimension or a particular prime.
The closed integral subvarieties are represented by their relevant homogeneous
prime ideals, the points of the projective spectrum of the polynomial ring.
Inclusion of varieties reverses inclusion of their ideals.

The form defining the hypersurface is nonzero, homogeneous of degree `p`,
and generates its ideal. A singular point is a nonzero homogeneous coordinate
vector at which the form and all its first partial derivatives vanish, by the
Jacobian criterion for projective hypersurfaces over an algebraically closed
field.

The Hilbert function is the dimension of the image of the degree-`m` forms in
the homogeneous coordinate ring. The degree of its eventual polynomial is the
projective dimension, and its leading coefficient multiplied by the factorial
of the dimension is the projective degree. Dimensions `d + 1` and `d` give
codimension one. A linear section is the intersection with the common zero
locus of a vector subspace of degree-one forms, with equality as closed
subvarieties expressed by the radical ideal. The statement includes the entire mathematical question.
-/

namespace OMA.S_mo_281211

open MvPolynomial Filter

/-- The homogeneous prime ideal of a nonempty integral projective subvariety. -/
abbrev ProjectiveVariety (K : Type*) [Field K] (n : ℕ) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := K)
  ProjectiveSpectrum (homogeneousSubmodule (Fin (n + 1)) K)

/-- The degree-`m` part of the coordinate ring, measured over the base field. -/
noncomputable def hilbertFunction {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (m : ℕ) : ℕ :=
  Module.finrank K ((homogeneousSubmodule (Fin (n + 1)) K m).map
    (Ideal.Quotient.mkₐ K I).toLinearMap)

/-- Projective dimension and degree from the eventual Hilbert polynomial. -/
def HasDimensionAndDegree {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (d p : ℕ) : Prop :=
  ∃ H : Polynomial ℚ, H.natDegree = d ∧ H.leadingCoeff * (d.factorial : ℚ) = p ∧
    ∀ᶠ m : ℕ in atTop, H.eval (m : ℚ) = (hilbertFunction I m : ℚ)

/-- The projective hypersurface has a point where its gradient vanishes. -/
def HasSingularPoint {K : Type*} [Field K] {n : ℕ}
    (F : MvPolynomial (Fin (n + 1)) K) : Prop :=
  ∃ x : Fin (n + 1) → K, x ≠ 0 ∧ eval x F = 0 ∧ ∀ i, eval x (pderiv i F) = 0

/-- The variety with ideal `J` is the intersection of the one with ideal `I`
and a projective linear subspace. -/
def IsLinearSection {K : Type*} [Field K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin (n + 1)) K)) : Prop :=
  ∃ L : Submodule K (MvPolynomial (Fin (n + 1)) K),
    L ≤ homogeneousSubmodule (Fin (n + 1)) K 1 ∧
      (I ⊔ Ideal.span (L : Set (MvPolynomial (Fin (n + 1)) K))).radical = J

/-- Some singular hypersurface of prime degree contains a codimension-one
subvariety of the same degree which is not a linear section. -/
theorem main : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (n p d : ℕ),
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := K)
    p.Prime ∧ ∃ X Y : ProjectiveVariety K n,
      let I := X.asHomogeneousIdeal.toIdeal
      let J := Y.asHomogeneousIdeal.toIdeal
      (∃ F : MvPolynomial (Fin (n + 1)) K,
        F ≠ 0 ∧ F.IsHomogeneous p ∧ I = Ideal.span {F} ∧ HasSingularPoint F) ∧
      I ≤ J ∧ HasDimensionAndDegree I (d + 1) p ∧ HasDimensionAndDegree J d p ∧
      ¬ IsLinearSection I J := by
  sorry

end OMA.S_mo_281211
