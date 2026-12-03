import Mathlib

/-!
# Littlewood-Richardson sequences and Littlewood-Richardson coefficients

Source: https://mathoverflow.net/questions/270075 (Maffred, 18 May 2017)
Credit: @sobrien032

> There exists a Littlewood-Richardson sequence of type $(\alpha, \beta, \lambda)$ if and only if $c_{\alpha, \beta}^{\lambda}\not = 0$.

`main` states this equivalence for every triple of partitions.

* Partitions are Mathlib's finite `YoungDiagram`s in English notation, with row and column
  indices starting at zero. The row lengths of the conjugate of `β` are `β.colLen h`.
* A sequence `A` has stages zero through `r`. Only those stages of the function are used.
  For `h < r`, containment gives nonnegative growth in every row, and the row length bound
  limits the growth to one box. The number of new cells in rows with index at least `k` is the
  question's tail sum. Its comparison between successive steps is imposed for `h + 1 < r`.
  The step sizes are differences of diagram cardinalities, extended by zeros beyond the last
  step. The empty partition, a chain with no steps, and extra final zero steps are allowed.
* The coefficient is the usual Littlewood–Richardson coefficient, defined by the classical
  rule counting semistandard lattice tableaux, using the simultaneous conjugation identity
  `c(α, β; λ) = c(αᵗ, βᵗ; λᵗ)`. A tableau of the transposed skew shape is stored on the
  original skew cells by swapping its coordinates. Thus entries strictly increase across rows
  and weakly increase down columns in storage. The top-to-bottom, rightmost-column-first
  reading on the transposed shape reads each original row from left to right, starting at the
  bottom. All prefixes must have at least as many entries `h + 1` as entries `h + 2`.
  The multiplicity of `h + 1` is `β.colLen h`. The alphabet of positive labels ends at
  `β.rowLen 0`, the length of the conjugate partition. Containment of the inner shape
  is required, so the coefficient is zero for an invalid skew shape.
* The request for a reference is bibliographic. darij grinberg's comment points to the
  tableau bijection in T. Klein, *The Hall Polynomial* (1969).
-/

namespace OMA.S_mo_270075

/-- The cells of an outer partition outside an inner partition. -/
def skewCells (inner outer : YoungDiagram) : Finset (ℕ × ℕ) :=
  outer.cells \ inner.cells

/-- The new boxes at step `h + 1`. -/
def addedCells (A : ℕ → YoungDiagram) (h : ℕ) : Finset (ℕ × ℕ) :=
  skewCells (A h) (A (h + 1))

/-- The number of cells in rows with index at least `k`. -/
def tailCount (cells : Finset (ℕ × ℕ)) (k : ℕ) : ℕ :=
  (cells.filter fun c => k ≤ c.1).card

/-- The conditions for the stages `A 0, …, A r` to have the prescribed type. -/
structure IsLRSequence (α β lam : YoungDiagram) (r : ℕ) (A : ℕ → YoungDiagram) : Prop where
  first : A 0 = α
  last : A r = lam
  nested : ∀ h < r, A h ≤ A (h + 1)
  vertical : ∀ h < r, ∀ i, (A (h + 1)).rowLen i ≤ (A h).rowLen i + 1
  tail : ∀ h, h + 1 < r → ∀ k, tailCount (addedCells A (h + 1)) k ≤ tailCount (addedCells A h) k
  content : ∀ h, (if h < r then (A (h + 1)).card - (A h).card else 0) = β.colLen h

/-- An assignment of bounded labels on the finite skew shape. -/
abbrev SkewFilling (α β lam : YoungDiagram) :=
  ↥(skewCells α lam) → Fin (β.rowLen 0 + 1)

/-- Read a filling at a cell, with a dummy zero outside the skew shape. -/
def entry {α β lam : YoungDiagram} (f : SkewFilling α β lam) (c : ℕ × ℕ) : ℕ :=
  if hc : c ∈ skewCells α lam then (f ⟨c, hc⟩).val else 0

/-- The cells with label `h + 1`. -/
def labelCells {α β lam : YoungDiagram} (f : SkewFilling α β lam) (h : ℕ) :
    Finset (ℕ × ℕ) :=
  (skewCells α lam).filter fun c => entry f c = h + 1

/-- Count the cells before column `j` of row `i` in the reading order. -/
def prefixCount (cells : Finset (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  (cells.filter fun c => i < c.1 ∨ (i = c.1 ∧ c.2 < j)).card

/-- A Littlewood–Richardson tableau of conjugate shape and content, in swapped coordinates. -/
structure IsDualLRTableau (α β lam : YoungDiagram) (f : SkewFilling α β lam) : Prop where
  nested : α ≤ lam
  positive : ∀ c ∈ skewCells α lam, 0 < entry f c
  row : ∀ i j k, j < k → (i, j) ∈ skewCells α lam → (i, k) ∈ skewCells α lam →
    entry f (i, j) < entry f (i, k)
  col : ∀ i j k, i < j → (i, k) ∈ skewCells α lam → (j, k) ∈ skewCells α lam →
    entry f (i, k) ≤ entry f (j, k)
  content : ∀ h, (labelCells f h).card = β.colLen h
  lattice : ∀ h i j, prefixCount (labelCells f (h + 1)) i j ≤ prefixCount (labelCells f h) i j

/-- The Littlewood–Richardson coefficient by the conjugate tableau rule. -/
noncomputable def lrCoefficient (α β lam : YoungDiagram) : ℕ :=
  Nat.card {f : SkewFilling α β lam // IsDualLRTableau α β lam f}

/-- Existence of a sequence of the given type is equivalent to a nonzero coefficient. -/
theorem main : ∀ α β lam : YoungDiagram,
    (∃ r A, IsLRSequence α β lam r A) ↔ lrCoefficient α β lam ≠ 0 := by
  sorry

end OMA.S_mo_270075
