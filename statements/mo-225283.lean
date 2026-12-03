import Mathlib

/-!
# The existence of zero-divisors in the universal enveloping algebra of an infinite-dimensional Lie algebra

Source: https://mathoverflow.net/questions/225283 (Stella Sue Gastineau, 4 December 2015)
Credit: @sobrien032

Question (MathOverflow 225283).
> Why does Humphreys impose the condition that $L$ be finite-dimensional? My original guess was the problem arrises because of the ambiguity of the an polynomial ring with infinite variables. Is this correct?

> Does he imposes finite dimensional only because he only really talked about PBW for finite-dimensional Lie algebras? Or is there something more sinister that happen when we move to infinite-dimension Lie algebras?

`main` states the proposed existence of zero divisors in the infinite-dimensional case.

Conventions:
* `K` ranges over fields of arbitrary characteristic, and `L` is a Lie algebra over `K`.
  Infinite dimension is `¬ Module.Finite K L`, since a vector space has finite dimension
  exactly when it is finitely generated.
* `UniversalEnvelopingAlgebra K L` is Mathlib's unital associative algebra defined
  by the tensor-algebra quotient imposing the Lie commutator relations. Zero divisors
  are expressed by two nonzero elements of this algebra whose ordered product is zero.
* The title and the last question are read as asking whether such a pair can occur
  when `L` is infinite-dimensional. Humphreys's reasons for the textbook restriction
  and the proposed explanation involving infinitely many polynomial variables were
  dropped because they ask for historical and mathematical explanation.
-/

namespace OMA.S_mo_225283

theorem main : ∃ (K : Type*) (_ : Field K) (L : Type*) (_ : LieRing L) (_ : LieAlgebra K L),
    ¬ Module.Finite K L ∧
      ∃ x y : UniversalEnvelopingAlgebra K L, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 := by
  sorry

end OMA.S_mo_225283
