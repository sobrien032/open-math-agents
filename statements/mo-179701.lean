import Mathlib

/-!
# Helmholtz equation Poynting vector integral

Source: https://mathoverflow.net/questions/179701 (Hans, 30 August 2014)
Credit: @sobrien032

"Define Poynting vector $S = E\times B^*$, where $^*$ denotes complex conjugation.
Is the following true, and if it is, what is the proof?
\[
\int_\Omega SdV=0.
\]"

`main` states that the full complex Poynting vector has zero volume integral
for every cavity, frequency and pair of fields satisfying the question's conditions.

* Cartesian space is `ℝ × ℝ × ℝ` in its standard coordinate order, with
  product Lebesgue volume. Field values are `Fin 3 → ℂ`. The Cartesian
  partials use the real Fréchet derivative on the three coordinate vectors.
  Curl has the standard right-handed orientation. The componentwise Laplacian
  is Mathlib's Laplacian on Euclidean space in these same coordinates.
* A compact domain is the closure of its nonempty connected interior.
  Simple connectedness is that of the compact region with its subspace topology.
  A piecewise smooth boundary is covered by the closures of finitely many
  relatively open smooth faces. At each point of a face the region is locally
  a regular smooth superlevel set. Each face closure lies locally in a regular
  smooth surface, allowing edges and corners where faces meet.
* The inward unit normal is the Euclidean unit vector whose inward closed
  half-space is the positive tangent cone of the region at the boundary point.
  At a regular boundary point this is the usual inward unit normal. At a corner
  with distinct incident normals there is no single such vector. Conditions on
  a face extend to that face's limiting normals by continuity of the field traces.
  The boundary dot and cross products are complex bilinear after casting the
  real normal to complex coordinates.
* The equations are classical in the interior and boundary values are continuous
  traces on the compact domain. The frequency ranges over all reals. Both
  Maxwell curl equations, both divergence equations and their Helmholtz
  consequences are included. The stated complex vector is integrated with
  componentwise conjugation on the magnetic field.
* The request for a proof is addressed by settling the proposition. The rectangular
  motivation, time-domain remarks and the section labeled Possible Approach are
  background and suggested methods for the displayed conjecture.
-/

open Set MeasureTheory
open scoped ContDiff Matrix

namespace OMA.S_mo_179701

abbrev Space := ℝ × ℝ × ℝ
abbrev Field := Space → Fin 3 → ℂ

def coords (p : Space) : Fin 3 → ℝ := ![p.1, p.2.1, p.2.2]

def axis : Fin 3 → Space := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

noncomputable def cartesianPartial (i : Fin 3) (f : Space → ℂ) : Space → ℂ :=
  fun p => fderiv ℝ f p (axis i)

noncomputable def curl (F : Field) : Field := fun p =>
  ![cartesianPartial 1 (fun q => F q 2) p - cartesianPartial 2 (fun q => F q 1) p,
    cartesianPartial 2 (fun q => F q 0) p - cartesianPartial 0 (fun q => F q 2) p,
    cartesianPartial 0 (fun q => F q 1) p - cartesianPartial 1 (fun q => F q 0) p]

noncomputable def divergence (F : Field) : Space → ℂ := fun p =>
  ∑ i : Fin 3, cartesianPartial i (fun q => F q i) p

abbrev EuclideanCoordinates := EuclideanSpace ℝ (Fin 3)

def fromEuclidean : EuclideanCoordinates →L[ℝ] Space :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 0).prod
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 1).prod
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℝ) 2))

noncomputable def laplace (F : Field) : Field := fun p j =>
  Laplacian.laplacian (fun q : EuclideanCoordinates => F (fromEuclidean q) j)
    (WithLp.toLp 2 (coords p))

def SmoothBoundaryPoint (Ω : Set Space) (p : Space) : Prop :=
  ∃ (U : Set Space) (φ : Space → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ φ U ∧ φ p = 0 ∧
    fderiv ℝ φ p ≠ 0 ∧ ∀ q ∈ U, q ∈ Ω ↔ 0 ≤ φ q

def SmoothFaceClosure (F : Set Space) : Prop :=
  ∀ p ∈ F, ∃ (U : Set Space) (φ : Space → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ φ U ∧
    ∀ q ∈ F ∩ U, φ q = 0 ∧ fderiv ℝ φ q ≠ 0

def PiecewiseSmoothBoundary (Ω : Set Space) : Prop :=
  ∃ (k : ℕ) (faces : Fin k → Set Space),
    frontier Ω = ⋃ j, closure (faces j) ∧
    ∀ j, faces j ⊆ frontier Ω ∧ IsOpen ((↑) ⁻¹' faces j : Set (frontier Ω)) ∧
      (∀ p ∈ faces j, SmoothBoundaryPoint Ω p) ∧ SmoothFaceClosure (closure (faces j))

def InwardUnitNormal (Ω : Set Space) (p n : Space) : Prop :=
  p ∈ frontier Ω ∧ (coords n ⬝ᵥ coords n) = 1 ∧
    posTangentConeAt Ω p = {v | 0 ≤ coords n ⬝ᵥ coords v}

def asComplex (n : Space) : Fin 3 → ℂ := fun j => (coords n j : ℂ)

noncomputable def Poynting (E B : Field) : Field := fun p =>
  E p ⨯₃ (fun j => star (B p j))

theorem main : ∀ (Ω : Set Space) (freq : ℝ) (E B : Field),
    IsCompact Ω → Ω = closure (interior Ω) → IsConnected (interior Ω) →
    SimplyConnectedSpace Ω → PiecewiseSmoothBoundary Ω →
    ContinuousOn E Ω → ContinuousOn B Ω →
    ContDiffOn ℝ 2 E (interior Ω) → ContDiffOn ℝ 2 B (interior Ω) →
    (∀ p ∈ interior Ω,
      curl B p + (Complex.I * (freq : ℂ)) • E p = 0 ∧
      curl E p - (Complex.I * (freq : ℂ)) • B p = 0 ∧
      divergence B p = 0 ∧ divergence E p = 0 ∧
      laplace E p + ((freq : ℂ) ^ 2) • E p = 0 ∧
      laplace B p + ((freq : ℂ) ^ 2) • B p = 0) →
    (∀ p n, InwardUnitNormal Ω p n →
      asComplex n ⨯₃ E p = 0 ∧ (asComplex n ⬝ᵥ B p) = 0) →
    (∫ p in Ω, Poynting E B p) = 0 := by
  sorry

end OMA.S_mo_179701
