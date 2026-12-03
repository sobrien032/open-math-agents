import Mathlib

/-!
# Subrings of invariants in divided power algebras

Source: https://mathoverflow.net/questions/79087 (B. Cais, 25 October 2011)
Credit: @sobrien032

Question. “Is this inclusion an equality?”

`main` states the affirmative answer: the image of the canonical comparison map is
the subring of elements fixed by the induced action on the divided power envelope.

Conventions:
* `R` is a unital commutative ring, `G` is any group, and `MulSemiringAction G R`
  makes each group element act by a ring automorphism. Stability of `I` is expressed
  by the image containment for every group element, which gives equality
  by applying the condition to the inverse group element.
* `S` is Mathlib's fixed subring, and `J` is the comap of `I` along `S → R`.
  The phrase “contraction of J” is read using the displayed formula `J = I ∩ S`.
* An `Envelope R I` is a ring with a divided power ideal and a map from `R`
  sending `I` into that ideal, initial among such objects. Its morphisms preserve
  divided powers in the sense of Mathlib. The universal property is taken in
  the universe of `R`. The two envelopes are presented existentially, using
  their uniqueness up to unique isomorphism over their input rings.
* The comparison is the unique lift of `S → R → D(R,I)`. Each group element
  acts by the unique lift of `R → R → D(R,I)` using its action on the first arrow.
  The quoted inclusion compares the image with the fixed subring inside
  `D(R,I)`; there is no injectivity assumption about the comparison map.
* These are the ordinary absolute, uncompleted envelopes. The noetherian,
  adic, profinite, continuity and completion clauses are optional in the source.
  The counterexample B. Cais gives in the comments also admits the discrete
  adic topology and a continuous action of a finite profinite group.
-/

namespace OMA.S_mo_79087

universe u v

/-- A divided power envelope, specified by its universal property. -/
structure Envelope (R : Type u) [CommRing R] (I : Ideal R) where
  Carrier : Type u
  ring : CommRing Carrier
  ideal : @Ideal Carrier ring.toSemiring
  pd : DividedPowers ideal
  ι : R →+* Carrier
  intoIdeal : I.map ι ≤ ideal
  universal :
    ∀ {A : Type u} [CommRing A] {K : Ideal A} (δ : DividedPowers K)
      (f : R →+* A), I.map f ≤ K →
      ∃! h : Carrier →+* A, DividedPowers.IsDPMorphism pd δ h ∧ h.comp ι = f

instance {R : Type u} [CommRing R] {I : Ideal R} (D : Envelope R I) :
    CommRing D.Carrier := D.ring

/-- The map supplied by the universal property. -/
noncomputable def Envelope.lift {R A : Type u} [CommRing R] [CommRing A]
    {I : Ideal R} {K : Ideal A} (D : Envelope R I) (δ : DividedPowers K)
    (f : R →+* A) (h : I.map f ≤ K) : D.Carrier →+* A :=
  (D.universal δ f h).exists.choose

/-- Stability under every ring homomorphism in the group action. -/
def Stable {R : Type u} [CommRing R] (G : Type v) [Group G] [MulSemiringAction G R]
    (I : Ideal R) : Prop :=
  ∀ g : G, I.map (MulSemiringAction.toRingHom G R g) ≤ I

/-- The extension of an element of the group action to the envelope. -/
noncomputable def Envelope.act {R : Type u} [CommRing R] {G : Type v} [Group G]
    [MulSemiringAction G R] {I : Ideal R} (D : Envelope R I) (hI : Stable G I) (g : G) :
    D.Carrier →+* D.Carrier :=
  D.lift D.pd (D.ι.comp (MulSemiringAction.toRingHom G R g))
    (by rw [← Ideal.map_map]; exact (Ideal.map_mono (hI g)).trans D.intoIdeal)

/-- The map on envelopes of the fixed subring inclusion. -/
noncomputable def comparison {R : Type u} [CommRing R] {I : Ideal R} (S : Subring R)
    (D : Envelope S (I.comap S.subtype)) (E : Envelope R I) : D.Carrier →+* E.Carrier :=
  D.lift E.pd (E.ι.comp S.subtype)
    (by
      rw [← Ideal.map_map]
      exact (Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr le_rfl)).trans E.intoIdeal)

/-- The image of the comparison equals the fixed subring of the ambient envelope. -/
theorem main : ∀ (R : Type u) [CommRing R] (G : Type v) [Group G]
    [MulSemiringAction G R] (I : Ideal R) (hI : Stable G I),
    let S := FixedPoints.subring R G
    ∃ (D : Envelope S (I.comap S.subtype)) (E : Envelope R I),
      Set.range (comparison S D E) = {x | ∀ g : G, E.act hI g x = x} := by
  sorry

end OMA.S_mo_79087
