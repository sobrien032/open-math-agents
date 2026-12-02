import Mathlib

/-!
# $\mathrm{Ext}$ group in representation theory

Source: https://mathoverflow.net/questions/277378 (Homa81, 27 July 2017)
Credit: @sobrien032

Can I show that if $\mathrm{Ext}^{>0}_{\mathrm{rep}}(\mathcal{X},R\mathcal{Q})=0$, then $\mathrm{Ext}^{>0}_{\mathrm{rep}}(\mathcal{X}',R\mathcal{Q})=0$?

`main` states the affirmative answer.

The first occurrence of `𝒳` in the setup denotes the quiver `𝒬`. The quiver type has
finitely many vertices and finitely many arrows between each pair of vertices. Acyclicity
means that a path from a vertex to itself has length zero. A source has no incoming arrows.

Representations are covariant functors from Mathlib's free path category to the category
of all modules over the commutative noetherian ring `R`. The regular path algebra
representation has a copy of `R` at vertex `v` for each path ending at `v`, including the
trivial path. Arrow maps append the arrow to the path. With path multiplication given by
composition, this is the representation of the regular left module over `R𝒬`.

The replacement `X'` is zero at the source and comes with its inclusion in `X`, which is
an isomorphism at each other vertex. Naturality identifies the arrow maps away from the
source under those isomorphisms. Arrows from the source have zero domain in `X'`.
Every literal replacement has such an inclusion, and every such inclusion identifies
`X'` up to isomorphism with the literal replacement. Vanishing means that Mathlib's Ext
group is trivial for each positive natural degree. All mathematical conditions are retained.
-/

namespace OMA.S_mo_277378

open CategoryTheory Limits Abelian

universe u

/-- The category of representations of the quiver in `R`-modules. -/
abbrev Representations (R V : Type u) [CommRing R] [Quiver.{u} V] :=
  Paths V ⥤ ModuleCat.{u} R

/-- The regular representation, as the coproduct of free path representations from each vertex. -/
noncomputable def regular (R V : Type u) [CommRing R] [Quiver.{u} V] :
    Representations R V :=
  ∐ fun v : Paths V => (evaluationLeftAdjoint (ModuleCat.{u} R) v).obj (ModuleCat.of R R)

/-- All Ext groups in strictly positive degrees are trivial. -/
def PositiveExtVanishes {R V : Type u} [CommRing R] [Quiver.{u} V]
    (X Y : Representations R V) : Prop :=
  letI := HasDerivedCategory.standard (Representations R V)
  letI : HasExt.{u + 1} (Representations R V) := hasExt_of_hasDerivedCategory _
  ∀ n : ℕ, 0 < n → Subsingleton (Ext.{u + 1} X Y n)

theorem main : ∀ (R V : Type u) [CommRing R] [IsNoetherianRing R]
    [Quiver.{u} V] [Finite V] [∀ v w : V, Finite (v ⟶ w)],
    (∀ (v : V) (p : Quiver.Path v v), p.length = 0) →
    ∀ (s : Paths V), (∀ v : V, IsEmpty (v ⟶ (s : V))) →
    ∀ (X X' : Representations R V) (i : X' ⟶ X),
    IsZero (X'.obj s) →
    (∀ v : Paths V, v ≠ s → IsIso (i.app v)) →
    PositiveExtVanishes X (regular R V) → PositiveExtVanishes X' (regular R V) := by
  sorry

end OMA.S_mo_277378
