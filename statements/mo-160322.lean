import Mathlib

/-!
# Cylinder isotopy relative to its bases

Source: https://mathoverflow.net/questions/160322 (Dmitry Ivankov, 14 March 2014)
Credit: @sobrien032

Question. "Is n-times twisted cylinder isotopic to 0-times twisted cylinder relative to its bases?"
The formal edit asks, "Is $f_n$ isotopic to $f_0$ relative to $K$?"

`main` gives the yes-or-no answer for every twist count: the isotopy exists exactly for even counts.

Conventions:
* The introductory discussion distinguishes even counts and asks about the one-turn case. We
  read the question as asking for the answer at each count `n : ℕ`, including zero.
* `Cylinder` is `Circle × unitInterval` with its product topology. Mathlib's `Circle` is the
  unit circle in `ℂ`. `Ambient` is `ℂ × ℝ`, identified with `ℝ³` by real part, imaginary
  part and height. Multiplying the circle coordinate by `Circle.exp (2 * π * n * t)`
  adds `2πnt` to its angle and keeps the height unchanged.
* `Bases` is the union of the two boundary circles at heights zero and one. The isotopy is
  a jointly continuous family of topological embeddings and fixes each point on both circles
  throughout. As clarified in the comments, the condition is imposed only on the circles
  themselves, with no collar or derivative constraints.
* The request for hints and the sketch of the two-turn motion are informal material. The
  formal edit specifies the cylindrical surface, so the separate comment about a solid
  cylinder introduces no extra claim here.
-/

namespace OMA.S_mo_160322

abbrev Ambient := ℂ × ℝ

abbrev Cylinder := Circle × unitInterval

def Bases : Set Cylinder := {p | p.2 = 0 ∨ p.2 = 1}

noncomputable def twist (n : ℕ) (p : Cylinder) : Ambient :=
  ((Circle.exp (2 * Real.pi * (n : ℝ) * (p.2 : ℝ)) : ℂ) * (p.1 : ℂ), p.2)

def IsotopicRel (f g : Cylinder → Ambient) : Prop :=
  ∃ H : C(unitInterval × Cylinder, Ambient),
    (∀ s, Topology.IsEmbedding fun x => H (s, x)) ∧
    (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) ∧
    ∀ s x, x ∈ Bases → H (s, x) = f x

/-- The two parametrized cylinders are isotopic relative to their bases exactly for even counts. -/
theorem main : ∀ n : ℕ, IsotopicRel (twist n) (twist 0) ↔ Even n := by
  sorry

end OMA.S_mo_160322
