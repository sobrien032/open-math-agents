import Mathlib

/-!
# Is anything known about $\Delta_n$ bounding?

Source: https://mathoverflow.net/questions/390130 (Jordan Barrett, 13 April 2021)
Credit: @sobrien032

Question: Is anything known about $\mathsf{B}\Delta_n$?

`main` states that Δₙ-bounding belongs to the Σₙ-bounding class: over
PA⁻ + IΣ₀, BΔₙ is equivalent to BΣₙ and, for positive n, to BΠₙ₋₁.
This is the answer in François G. Dorais's comment on the question
(13 April 2021, comment 994024). In particular it also locates BΔₙ in the
class identified by the quoted Slaman equivalence over the stronger base.

Conventions:
* The base is the nonnegative discretely ordered commutative semiring
  PA⁻ with induction for bounded arithmetic formulas, including parameters.
  Satisfaction is in arbitrary models, including nonstandard models.
* Arithmetic terms are Mathlib first-order terms for 0, 1, addition and
  multiplication. Formulas have equality and strict order as atomic
  predicates. `ArithmeticClass` generates their realizations in negation
  normal form. At level zero both sides give the bounded formulas. At
  each successor level the Σ side allows unbounded existential
  quantification and the Π side unbounded universal quantification,
  and either side includes the preceding opposite class. Conjunction,
  disjunction and both bounded quantifiers preserve each class.
  Variable contexts index free variables, and each formula uses only
  finitely many of them.
* Δₙ means Σₙ with an equivalent Πₙ formula, with equivalence interpreted
  in the model on all assignments of the free variables. The inclusions
  used for the equivalence also apply if equivalence is required over
  the base theory. `Bounding` asserts the exact scheme with strict bounds
  and arbitrary parameters. The Πₙ₋₁ comparison is written at n + 1 to
  avoid a predecessor convention at level zero.
* The request for information is represented by the mathematical
  placement of BΔₙ. The background induction and least-number
  equivalences and their references are cited by the question and are
  outside the requested classification of BΔₙ.
-/

namespace OMA.S_mo_390130

/-- Presburger's function symbols extended by binary multiplication and strict order. -/
def arithmeticLanguage : FirstOrder.Language where
  Functions n := FirstOrder.presburgerFunc n ⊕ PLift (n = 2)
  Relations n := PLift (n = 2)

abbrev ArithmeticTerm (α : Type) := arithmeticLanguage.Term α

abbrev arithmeticStructure (M : Type*) [CommSemiring M] [LinearOrder M] :
    arithmeticLanguage.Structure M where
  funMap f v :=
    match f with
    | .inl p => FirstOrder.Language.Structure.funMap (L := .presburger) p v
    | .inr ⟨h⟩ => v (Fin.cast h.symm 0) * v (Fin.cast h.symm 1)
  RelMap r v := v (Fin.cast r.down.symm 0) < v (Fin.cast r.down.symm 1)

def termValue {M : Type*} [CommSemiring M] [LinearOrder M] {α : Type}
    (t : ArithmeticTerm α) (v : α → M) : M :=
  letI := arithmeticStructure M
  t.realize v

/-- Add one innermost variable to an assignment. -/
def extend {M : Type*} {α : Type} (a : α → M) (x : M) : Option α → M
  | none => x
  | some i => a i

/-- The realizations of first-order arithmetic formulas in the indicated class.
The Boolean polarity is true for Σ and false for Π. -/
inductive ArithmeticClass (M : Type*) [CommSemiring M] [LinearOrder M] :
    Bool → ℕ → {α : Type} → ((α → M) → Prop) → Prop
  | eq {s n α} (negative : Bool) (t r : ArithmeticTerm α) :
      ArithmeticClass M s n
        (fun a => if negative then termValue t a ≠ termValue r a
          else termValue t a = termValue r a)
  | lt {s n α} (negative : Bool) (t r : ArithmeticTerm α) :
      ArithmeticClass M s n
        (fun a => if negative then ¬ termValue t a < termValue r a
          else termValue t a < termValue r a)
  | conj {s n α} {p q : (α → M) → Prop} :
      ArithmeticClass M s n p → ArithmeticClass M s n q →
        ArithmeticClass M s n (fun a => p a ∧ q a)
  | disj {s n α} {p q : (α → M) → Prop} :
      ArithmeticClass M s n p → ArithmeticClass M s n q →
        ArithmeticClass M s n (fun a => p a ∨ q a)
  | boundedExists {s n α} {p : (Option α → M) → Prop} (t : ArithmeticTerm α) :
      ArithmeticClass M s n p →
        ArithmeticClass M s n (fun a => ∃ x < termValue t a, p (extend a x))
  | boundedForall {s n α} {p : (Option α → M) → Prop} (t : ArithmeticTerm α) :
      ArithmeticClass M s n p →
        ArithmeticClass M s n (fun a => ∀ x < termValue t a, p (extend a x))
  | existsQ {n α} {p : (Option α → M) → Prop} :
      ArithmeticClass M true (n + 1) p →
        ArithmeticClass M true (n + 1) (fun a => ∃ x, p (extend a x))
  | forallQ {n α} {p : (Option α → M) → Prop} :
      ArithmeticClass M false (n + 1) p →
        ArithmeticClass M false (n + 1) (fun a => ∀ x, p (extend a x))
  | previous {s n α} {p : (α → M) → Prop} :
      ArithmeticClass M (!s) n p → ArithmeticClass M s (n + 1) p
  | rename {s n α β} {p : (α → M) → Prop} (f : α → β) :
      ArithmeticClass M s n p → ArithmeticClass M s n (fun a => p (a ∘ f))

abbrev Sigma {M : Type*} [CommSemiring M] [LinearOrder M] (n : ℕ)
    {α : Type} (p : (α → M) → Prop) :=
  ArithmeticClass M true n p

abbrev Pi {M : Type*} [CommSemiring M] [LinearOrder M] (n : ℕ)
    {α : Type} (p : (α → M) → Prop) :=
  ArithmeticClass M false n p

def Delta {M : Type*} [CommSemiring M] [LinearOrder M] (n : ℕ)
    {α : Type} (p : (α → M) → Prop) : Prop :=
  Sigma n p ∧ Pi n p

def PAminus (M : Type*) [CommSemiring M] [LinearOrder M] : Prop :=
  (∀ a : M, 0 ≤ a) ∧ (∀ a b : M, a < b ↔ ∃ c : M, a + c + 1 = b)

def BoundedInduction (M : Type*) [CommSemiring M] [LinearOrder M] : Prop :=
  ∀ {α : Type} {p : (Option α → M) → Prop}, Sigma 0 p →
    ∀ (a : α → M), p (extend a 0) →
      (∀ x : M, p (extend a x) → p (extend a (x + 1))) →
      ∀ x : M, p (extend a x)

def Bounding {M : Type*} [LT M]
    (Γ : ∀ {α : Type}, ((α → M) → Prop) → Prop) : Prop :=
  ∀ {α : Type} {p : (Option (Option α) → M) → Prop}, Γ p →
    ∀ (a : α → M) (u : M),
      (∀ x < u, ∃ y, p (extend (extend a x) y)) →
      ∃ v : M, ∀ x < u, ∃ y < v, p (extend (extend a x) y)

theorem main : ∀ (M : Type*) [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M],
    PAminus M → BoundedInduction M →
    (∀ n : ℕ, Bounding (M := M) (Delta n) ↔ Bounding (M := M) (Sigma n)) ∧
    (∀ n : ℕ, Bounding (M := M) (Delta (n + 1)) ↔ Bounding (M := M) (Pi n)) := by
  sorry

end OMA.S_mo_390130
