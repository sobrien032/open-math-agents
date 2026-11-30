import Mathlib

/-!
# Singularity of a hypersurface

Source: https://mathoverflow.net/questions/326200 (user130022, 24 March 2019)
Credit: @sobrien032

"In other words, there does not exist any degree $5$ hypersurface in $\mathbb{P}^3$ which is
singular along $15$ general points. Please correct me if i have made any mistake in understanding
the statement of the Theorem."

`main` states that no quintic surface in complex projective three-space is singular at all of
15 general points.

Conventions:
* The implicit field is ℂ, the usual setting of the stated Alexander–Hirschowitz theorem.
  A quintic hypersurface is given by a nonzero homogeneous degree-five form in four projective
  coordinates. The conclusion `F = 0` says that the vector space of such singular forms is zero.
* On the standard dense affine chart of projective three-space, `chartPoint q` is the unique
  representative with first coordinate 1 and remaining coordinates `q`. Distinct projective
  points in this chart are distinct affine triples. Ordering the points labels the
  15 locations where singularity is imposed.
* General means on a nonempty Zariski-open subset of the space of ordered distinct tuples.
  On the product of the standard affine charts, principal opens defined by a polynomial `D`
  form a basis. Intersecting such an open with the distinct-tuple locus gives a Zariski-open
  subset of the projective configuration space. A distinct tuple with `D ≠ 0` witnesses
  nonemptiness.
* A point of the hypersurface is singular when the form and its four first partial
  derivatives all vanish there. These conditions are independent of representative by
  homogeneity.
* The quoted general Alexander–Hirschowitz theorem is background for the specific inference
  the question asks to check. The expected-dimension calculation motivates the stated
  nonexistence claim, which is the mathematical conclusion being formalized.
-/

namespace OMA.S_mo_326200

/-- The representative of an affine-chart point in homogeneous coordinates. -/
def chartPoint (q : Fin 3 → ℂ) : Fin 4 → ℂ :=
  Fin.cons 1 q

/-- A general ordered configuration of 15 distinct points imposes enough conditions to rule
out a quintic hypersurface singular at every point of the configuration. -/
theorem main :
    ∃ D : MvPolynomial (Fin 15 × Fin 3) ℂ,
      (∃ q : Fin 15 → Fin 3 → ℂ, Function.Injective q ∧
        MvPolynomial.eval (fun ij => q ij.1 ij.2) D ≠ 0) ∧
      ∀ q : Fin 15 → Fin 3 → ℂ, Function.Injective q →
        MvPolynomial.eval (fun ij => q ij.1 ij.2) D ≠ 0 →
        ∀ F : MvPolynomial (Fin 4) ℂ, F.IsHomogeneous 5 →
          (∀ a : Fin 15, MvPolynomial.eval (chartPoint (q a)) F = 0 ∧
            ∀ b : Fin 4, MvPolynomial.eval (chartPoint (q a)) (F.pderiv b) = 0) →
          F = 0 := by
  sorry

end OMA.S_mo_326200
