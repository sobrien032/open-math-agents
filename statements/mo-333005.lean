import Mathlib

/-!
# Hilbert class fields and transfer

Source: https://mathoverflow.net/questions/333005 (Emmanuel Halberstadt, 1 June 2019)
Credit: @sobrien032

Question. Let $K/k$ be an extension of number fields and $H_k$, $H_K$ their respective
Hilbert class fields. Is there a transfer map from $\text{Gal}(H_k/k)$ to $\text{Gal}(H_K/K)$?

`main` states that the group-theoretic transfer (Verlagerung) descends to a homomorphism
from `Gal(Hk/k)` to `Gal(HK/K)`, as the asker clarifies in the question's comments.

Conventions:
* The Hilbert class field is the ordinary one. It is abelian and unramified at all finite
  and infinite places. Finite unramifiedness means ramification index one at every maximal
  ideal of the ring of integers. Infinite unramifiedness uses Mathlib's real-place
  condition that a real place cannot become complex.
* Maximality is expressed by the existence of an embedding over the base of every
  everywhere unramified abelian number field extension into the Hilbert class field.
  The question gives the two Hilbert class fields as data.
* In a common finite Galois extension `L/k`, `K` and `Hk` are intermediate fields
  over `k` and `HK` is an intermediate field over `K`. Such a common ambient field
  is obtained by taking a normal closure of the compositum. The statement allows every
  such ambient field and every `K/k`, including non-Galois extensions.
* `ambientTransfer K HK` is the transfer from `Gal(L/k)` to the abelianization of
  the subgroup fixing `K`, followed by restriction to `HK`. Mathlib's transfer
  composes these two maps directly. The equality in `main` says that this composite
  factors through restriction to `Hk`. No part of the mathematical question is omitted.
-/

namespace OMA.S_mo_333005

open NumberField

universe u

/-- An ordinary Hilbert class field, characterized by unramifiedness and maximality. -/
class IsHilbertClassField (F E : Type u) [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] : Prop extends IsAbelianGalois F E where
  unramifiedFinite : ∀ (P : Ideal (𝓞 E)) [P.IsMaximal], P.ramificationIdx (𝓞 F) = 1
  unramifiedInfinite : IsUnramifiedAtInfinitePlaces F E
  maximal : ∀ (T : Type u) [Field T] [NumberField T] [Algebra F T],
    IsAbelianGalois F T →
    (∀ (P : Ideal (𝓞 T)) [P.IsMaximal], P.ramificationIdx (𝓞 F) = 1) →
    IsUnramifiedAtInfinitePlaces F T → Nonempty (T →ₐ[F] E)

open scoped IsMulCommutative in
/-- Transfer to the subgroup fixing `K`, followed by restriction to `HK`. -/
noncomputable def ambientTransfer {k L : Type u} [Field k] [Field L]
    [NumberField k] [NumberField L] [Algebra k L] (K : IntermediateField k L)
    (HK : IntermediateField K L) [IsHilbertClassField K HK] : Gal(L/k) →* Gal(HK/K) :=
  MonoidHom.transfer ((AlgEquiv.restrictNormalHom HK).comp K.fixingSubgroupEquiv.toMonoidHom)

/-- Verlagerung descends to the Galois groups of the two Hilbert class fields. -/
theorem main :
    ∀ (k L : Type u) [Field k] [Field L] [NumberField k] [NumberField L]
      [Algebra k L] [IsGalois k L]
      (K Hk : IntermediateField k L) (HK : IntermediateField K L)
      [IsHilbertClassField k Hk] [IsHilbertClassField K HK],
      ∃ transfer : Gal(Hk/k) →* Gal(HK/K),
        transfer.comp (AlgEquiv.restrictNormalHom Hk) = ambientTransfer K HK := by
  sorry

end OMA.S_mo_333005
