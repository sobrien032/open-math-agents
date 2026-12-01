import Mathlib

/-!
# Complete reducibility, in linear algebra and in topology

Source: https://mathoverflow.net/questions/405127 (Michael_1812, 29 September 2021)
Credit: @sobrien032

"Do topological Definitions 1' and 2' coincide also in infinite dimensions?"

"In case they don't, will the situation be mended by making the group $G$ topological?"

"If not, will the equivalence be warranted by making the TVS $\;\mathbb V $ a Hilbert space?"

`main` states the three affirmative equivalences, in the general, topological-group,
and Hilbert-space settings respectively.

* The scalar field is real or complex (`RCLike`), and the vector space is Hausdorff,
  as in the source discussion of complements. Infinite dimension is algebraic
  infinite dimension over the scalar field. A representation acts by continuous
  linear automorphisms. In the second and third settings the group is topological
  and the action is jointly continuous. A Hilbert space is a complete inner-product
  space with its norm topology. The carriers and index sets in `main` live in
  the same Lean universe `Type`.
* A topological subrepresentation is a closed invariant linear subspace.
  It is topologically irreducible when it is nonzero and its only closed
  subrepresentations are zero and itself.
* The direct sum in Definition 1' is read as an internal topological decomposition:
  the summands have continuous coordinate projections, and the net of finite sums
  of the coordinates of each vector converges to that vector. The projections
  restrict to the identity on their own summand and vanish on the others.
  This includes finite sums and the usual Hilbert direct sum.
* Two subspaces are topological complements if addition gives a continuous linear
  equivalence from their product onto the ambient space. The standing assumption
  in the question is imposed for each closed invariant subspace, with a closed linear
  complement that may fail to be invariant. Definition 2' requires an invariant
  closed complement instead.
* The finite-dimensional and algebraic comparisons in the source are background.
  The comment about finding invariant complements alone is a separate follow-up.
  The statement follows the equivalence questions in the posted text.
-/

namespace OMA.S_mo_405127

universe v

variable {𝕜 G : Type*} {V : Type v} [RCLike 𝕜] [Group G] [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V] (ρ : Representation 𝕜 G V)

/-- A nonzero closed subrepresentation with no proper nonzero closed subrepresentation. -/
def TopologicallyIrreducible (W : Subrepresentation ρ) : Prop :=
  IsClosed (W : Set V) ∧ W ≠ ⊥ ∧
    ∀ U : Subrepresentation ρ, IsClosed (U : Set V) → U ≤ W → U = ⊥ ∨ U = W

/-- Definition 1': a finite or infinite internal topological direct sum of irreducibles. -/
def SplitsIntoIrreducibles : Prop :=
  ∃ (ι : Type v) (W : ι → Subrepresentation ρ) (P : ι → V →L[𝕜] V),
    (∀ i, TopologicallyIrreducible ρ (W i)) ∧
    (∀ i x, P i x ∈ W i) ∧
    (∀ i x, x ∈ W i → P i x = x) ∧
    (∀ i j x, i ≠ j → x ∈ W j → P i x = 0) ∧
    ∀ x, HasSum (fun i => P i x) x

/-- Each closed invariant subspace has a closed linear topological complement. -/
def AmbientComplements : Prop :=
  ∀ W : Subrepresentation ρ, IsClosed (W : Set V) →
    ∃ U : Submodule 𝕜 V, IsClosed (U : Set V) ∧ W.toSubmodule.IsTopCompl U

/-- Definition 2': each closed invariant subspace has a closed invariant topological complement. -/
def InvariantComplements : Prop :=
  ∀ W : Subrepresentation ρ, IsClosed (W : Set V) →
    ∃ U : Subrepresentation ρ, IsClosed (U : Set V) ∧
      W.toSubmodule.IsTopCompl U.toSubmodule

/-- The equivalence under the standing complementability assumption. -/
def Coincide : Prop :=
  AmbientComplements ρ → (SplitsIntoIrreducibles ρ ↔ InvariantComplements ρ)

/-- The two definitions coincide in each of the three settings asked about. -/
theorem main :
    (∀ (𝕜 G V : Type) [RCLike 𝕜] [Group G] [AddCommGroup V] [Module 𝕜 V]
      [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
      (ρ : Representation 𝕜 G V), (∀ g, Continuous (ρ g)) →
      ¬ FiniteDimensional 𝕜 V → Coincide ρ) ∧
    (∀ (𝕜 G V : Type) [RCLike 𝕜] [Group G] [AddCommGroup V] [Module 𝕜 V]
      [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]
      [TopologicalSpace G] [IsTopologicalGroup G]
      (ρ : Representation 𝕜 G V), Continuous (fun p : G × V => ρ p.1 p.2) →
      ¬ FiniteDimensional 𝕜 V → Coincide ρ) ∧
    (∀ (𝕜 G V : Type) [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
      [CompleteSpace V] [TopologicalSpace G] [IsTopologicalGroup G]
      (ρ : Representation 𝕜 G V), Continuous (fun p : G × V => ρ p.1 p.2) →
      ¬ FiniteDimensional 𝕜 V → Coincide ρ) := by
  sorry

end OMA.S_mo_405127
