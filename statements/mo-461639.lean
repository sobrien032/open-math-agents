import Mathlib

/-!
# Existence of solution to Cauchy boundary value problem in Lipschitz class of functions

Source: https://mathoverflow.net/questions/461639 (Bobby Nik, 5 January 2024)
Credit: @sobrien032

"Now the question is whether $g$ can be extended to the inside of $\Omega$ such that all
of its gradients inside $\Omega$ lie in $\bar{\mathcal{H}}$."

`main` states the affirmative answer.

* The real Euclidean plane is Mathlib's `ℂ` with its real inner product. The domain is
  open and simply connected. A boundary walk is a closed piecewise smooth circuit with
  image the frontier, traversed with winding number of absolute value one about an
  interior point. A piecewise smooth parametrization has a finite partition into
  smooth regular arcs, with joins allowed to be corners or cusps.
* A turn is measured by a continuous lift of the polar angle, whose endpoint change
  has absolute value $2\pi$. The exterior gradient trace along the walk lies in and
  covers the frontier of the convex region and takes one turn about an interior point
  of the region. This uses the winding interpretation of "one turn" in either orientation.
* The function and its gradient field are represented by total functions. The data
  constrain them on the complement only. On the open exterior the field is the real
  gradient of the given function. At the boundary their values are the continuous
  exterior traces.
* An extension agrees with the exterior data including the boundary values and is
  continuous across the boundary. The Lipschitz class in the title is represented
  by local Lipschitz regularity on the open domain. A gradient must belong to the
  closure of the convex region wherever the extension is differentiable in the
  interior. The extension sentence leaves boundary-gradient matching unspecified.
* The request for references and the suggestions about PDEs and a mean value property
  are omitted as motivation.
-/

open Set
open scoped ContDiff

namespace OMA.S_mo_461639

/-- One full turn around `center`, measured by a continuous polar angle. -/
def OneTurnAround (walk : ℝ → ℂ) (center : ℂ) : Prop :=
  ∃ angle : ℝ → ℝ,
    ContinuousOn angle (Icc 0 (2 * Real.pi)) ∧
    |angle (2 * Real.pi) - angle 0| = 2 * Real.pi ∧
    ∀ t ∈ Icc 0 (2 * Real.pi),
      walk t ≠ center ∧ circleMap center ‖walk t - center‖ (angle t) = walk t

/-- Smooth regular arcs joined at the points of a finite partition. -/
def PiecewiseSmoothCircuit (walk : ℝ → ℂ) : Prop :=
  ContinuousOn walk (Icc 0 (2 * Real.pi)) ∧ walk 0 = walk (2 * Real.pi) ∧
  ∃ (n : ℕ) (cuts : Fin (n + 1) → ℝ),
    0 < n ∧ StrictMono cuts ∧ cuts 0 = 0 ∧ cuts (Fin.last n) = 2 * Real.pi ∧
    ∀ i : Fin n,
      ContDiffOn ℝ ∞ walk (Icc (cuts i.castSucc) (cuts i.succ)) ∧
      ∀ t ∈ Ioo (cuts i.castSucc) (cuts i.succ), deriv walk t ≠ 0

/-- The Cauchy data admit an interior extension with gradients in the closed region. -/
theorem main : ∀ (Ω H : Set ℂ) (g : ℂ → ℝ) (exteriorGradient : ℂ → ℂ),
    IsOpen Ω → IsSimplyConnected Ω → Convex ℝ H →
    (∀ z ∈ interior (Ωᶜ), HasGradientAt g (exteriorGradient z) z) →
    (∀ z ∈ frontier Ω,
      ContinuousWithinAt g (Ωᶜ) z ∧ ContinuousWithinAt exteriorGradient (Ωᶜ) z) →
    (∃ walk : ℝ → ℂ,
      PiecewiseSmoothCircuit walk ∧
      walk '' Icc 0 (2 * Real.pi) = frontier Ω ∧
      (∃ center ∈ Ω, OneTurnAround walk center) ∧
      (exteriorGradient ∘ walk) '' Icc 0 (2 * Real.pi) = frontier H ∧
      (∃ center ∈ interior H, OneTurnAround (exteriorGradient ∘ walk) center)) →
    ∃ f : ℂ → ℝ, EqOn f g (Ωᶜ) ∧ Continuous f ∧ LocallyLipschitzOn Ω f ∧
      ∀ z ∈ Ω, ∀ p, HasGradientAt f p z → p ∈ closure H := by
  sorry

end OMA.S_mo_461639
