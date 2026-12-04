import Mathlib

/-!
# Hurewicz fibration among categories

Source: https://mathoverflow.net/questions/269749 (Kunu, 14 May 2017)
Credit: @sobrien032

“My request is: an example of a Hurewicz fibration in $CG$ that is not a Hurewicz fibration in $Top$.”

`main` states that such a continuous map between compactly generated spaces exists.

Conventions:
* `Top` means all topological spaces and continuous maps. `CG` means the full subcategory
  of compactly generated spaces, using Mathlib's test maps from compact Hausdorff spaces.
  This is the convention without a separation requirement on objects. The witness can also
  be taken Hausdorff, and the construction works for the compactly generated weak Hausdorff
  convention. All spaces and compact Hausdorff probes use Lean’s universe `Type`.
* The interval is Mathlib's closed real unit interval `I`. A Hurewicz fibration lifts
  every homotopy from a given lift at time zero, over every parameter space in the category.
  The cylinder uses the ordinary product topology in `Top` and its compactly generated
  refinement in `CG`, the categorical product topology there. Both lift equations are
  pointwise, with the parameter coordinate first.
* The opening sentence motivates the request. Its assertion about restriction to
  subcategories is background, with compactly generated spaces the subcategory in the
  actual existence question.
-/

namespace OMA.S_mo_269749

open scoped unitInterval Topology

/-- The product topology for the cylinder in the category of compactly generated spaces. -/
abbrev cgCylinder (X : Type) [TopologicalSpace X] : TopologicalSpace (X × I) :=
  TopologicalSpace.compactlyGenerated.{0} (X × I)

/-- Hurewicz's homotopy lifting property in the category of all topological spaces. -/
def IsHurewiczFibration {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (g : C(X, E)) (h : C(X × I, B)),
    (∀ x, h (x, 0) = p (g x)) →
    ∃ l : C(X × I, E), (∀ x, l (x, 0) = g x) ∧ (∀ z, p (l z) = h z)

/-- Hurewicz's homotopy lifting property with compactly generated spaces and cylinders. -/
def IsCGHurewiczFibration {E B : Type} [tE : TopologicalSpace E] [tB : TopologicalSpace B]
    (p : C(E, B)) : Prop :=
  ∀ (X : Type) [TopologicalSpace X], CompactlyGeneratedSpace X →
    ∀ (g : C(X, E)) (h : @ContinuousMap (X × I) B (cgCylinder X) tB),
      (∀ x, h (x, 0) = p (g x)) →
      ∃ l : @ContinuousMap (X × I) E (cgCylinder X) tE,
        (∀ x, l (x, 0) = g x) ∧ (∀ z, p (l z) = h z)

/-- A Hurewicz fibration in compactly generated spaces can fail to be one in all spaces. -/
theorem main :
    ∃ (E B : Type) (_ : TopologicalSpace E) (_ : TopologicalSpace B),
      CompactlyGeneratedSpace E ∧ CompactlyGeneratedSpace B ∧
        ∃ p : C(E, B), IsCGHurewiczFibration p ∧ ¬ IsHurewiczFibration p := by
  sorry

end OMA.S_mo_269749
