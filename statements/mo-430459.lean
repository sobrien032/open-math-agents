import Mathlib

/-!
# The "absolute" version of the Axiom Schema of Replacement in ZFC

Source: https://mathoverflow.net/questions/430459 (Taras Banakh, 14 September 2022)
Credit: @sobrien032

> Does this "absolute" version of the Axiom Schema of Replacement lead to an essentially different Set Theory comparing to the standard ZFC?

`main` states the affirmative claim that there is a model of absolute ZFC which fails
standard ZFC. Every standard ZFC model also satisfies the absolute theory, since standard
ZFC is an extension of Zermelo set theory with Choice that is closed under the rule below.

Conventions:
* Structures are nonempty first-order structures for equality and a single binary relation
  `∈`. Their carriers need not be transitive, well-founded externally, or composed of actual
  sets. Satisfaction and semantic consequence are those of first-order logic. Semantic
  consequence gives the same rule as provability by first-order completeness.
* For each natural number `n`, a Replacement formula can mention any of the variables
  `w₁, …, wₙ, A, x, y`. Mathlib's bounded formulas put these in slots `0` through `n+2`
  in that order. A Replacement instance universally quantifies the parameters and `A`.
  If there is exactly one output in the whole domain for each `x ∈ A`, there is a set
  `B` containing an output for every such `x`. The newly bound `B` is fresh for the
  formula. This is the bounding-set form of Replacement in the question.
* `zc` contains Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Foundation,
  all instances of Separation with parameters, and Choice in the disjoint-family selector
  form. Separation splits a set by a first-order formula. Infinity asks for a set containing
  an empty set and closed under the set successor `x ∪ {x}`. Choice asks for a set meeting
  each member of a pairwise disjoint family of nonempty sets in exactly one element.
* `absoluteZFC` takes the least extension of `zc` closed under the replacement rule, the
  reading Banakh favored in the discussion. If all models of the extension satisfy the
  universally closed uniqueness premise of an instance, that instance belongs to the
  extension. A formula that gives a unique output for every input in every structure
  qualifies for this rule. Models may give different values to such a formula.
* The cardinal-arithmetic example motivates the question. It is not an additional claim
  asked in it. The discussion of possible minimal classes of models is not a separate
  constructibility principle in the question, and no existence assumption on those classes
  is used.
-/

namespace OMA.S_mo_430459

open FirstOrder Language

universe u

/-- The first-order language of set theory. -/
def memLang : Language where
  Functions := fun _ => Empty
  Relations
    | 2 => Unit
    | _ => Empty

/-- The sole relation symbol, for membership. -/
def memSymbol : memLang.Relations 2 := ()

abbrev FormulaAt (k : ℕ) := memLang.BoundedFormula Empty k

/-- The variable in slot `i`. -/
def slot {k : ℕ} (i : Fin k) : memLang.Term (Empty ⊕ Fin k) :=
  .var (.inr i)

def memAt {k : ℕ} (i j : Fin k) : FormulaAt k :=
  Relations.boundedFormula₂ memSymbol (slot i) (slot j)

def eqAt {k : ℕ} (i j : Fin k) : FormulaAt k :=
  (slot i).bdEqual (slot j)

/-- The value at the last slot is exactly the unique output of `φ`. -/
def isOutput {k : ℕ} (φ : FormulaAt (k + 1)) : FormulaAt (k + 1) :=
  ((φ.liftAt 1 k).iff (eqAt (Fin.last (k + 1)) (Fin.last k).castSucc)).all

/-- There is exactly one value of the last variable satisfying `φ`. -/
def oneOutput {k : ℕ} (φ : FormulaAt (k + 1)) : FormulaAt k :=
  (isOutput φ).ex

/-- The Replacement premise, with just the parameters and `A` in scope. -/
def domainPremise {n : ℕ} (φ : FormulaAt (n + 3)) : FormulaAt (n + 1) :=
  ((memAt (Fin.last (n + 1)) (Fin.last n).castSucc).imp (oneOutput φ)).all

/-- The Replacement conclusion with the fresh bounding set `B` inserted after `A`. -/
def boundingConclusion {n : ℕ} (φ : FormulaAt (n + 3)) : FormulaAt (n + 1) :=
  ((memAt (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc).imp
    ((memAt (Fin.last (n + 3)) (Fin.last (n + 1)).castSucc.castSucc) ⊓ φ.liftAt 1 (n + 1)).ex).all.ex

def replacement {n : ℕ} (φ : FormulaAt (n + 3)) : memLang.Sentence :=
  ((domainPremise φ).imp (boundingConclusion φ)).alls

def functionalOn {n : ℕ} (φ : FormulaAt (n + 3)) : memLang.Sentence :=
  (domainPremise φ).alls

def separation {n : ℕ} (φ : FormulaAt (n + 2)) : memLang.Sentence :=
  ((memAt (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc).iff
    (memAt (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc ⊓ φ.liftAt 1 (n + 1))).all.ex.alls

def extensionality : memLang.Sentence :=
  (((memAt (k := 3) 2 0).iff (memAt 2 1)).all.imp (eqAt 0 1)).alls

def emptySet : memLang.Sentence :=
  ((memAt (k := 2) 1 0).not.all).ex

def pairing : memLang.Sentence :=
  ((memAt (k := 4) 3 2).iff (eqAt 3 0 ⊔ eqAt 3 1)).all.ex.alls

def unionSet : memLang.Sentence :=
  ((memAt (k := 3) 2 1).iff ((memAt (k := 4) 3 0) ⊓ memAt 2 3).ex).all.ex.alls

def powerSet : memLang.Sentence :=
  ((memAt (k := 3) 2 1).iff ((memAt (k := 4) 3 2).imp (memAt 3 0)).all).all.ex.alls

def infinity : memLang.Sentence :=
  let hasEmpty : FormulaAt 1 := ((memAt 1 0) ⊓ (memAt (k := 3) 2 1).not.all).ex
  let hasSuccessors : FormulaAt 1 :=
    ((memAt 1 0).imp ((memAt 2 0) ⊓
      ((memAt (k := 4) 3 2).iff (memAt 3 1 ⊔ eqAt 3 1)).all).ex).all
  (hasEmpty ⊓ hasSuccessors).ex

def foundation : memLang.Sentence :=
  ((memAt (k := 2) 1 0).ex.imp
    ((memAt 1 0) ⊓ ((memAt (k := 3) 2 0) ⊓ memAt 2 1).ex.not).ex).all

def choice : memLang.Sentence :=
  let nonemptyMembers : FormulaAt 1 :=
    ((memAt 1 0).imp (memAt (k := 3) 2 1).ex).all
  let disjointMembers : FormulaAt 1 :=
    ((memAt 1 0 ⊓ memAt 2 0 ⊓ (eqAt 1 2).not).imp
      ((memAt (k := 4) 3 1) ⊓ memAt 3 2).ex.not).all.all
  let hasSelector : FormulaAt 1 :=
    ((memAt 2 0).imp (oneOutput ((memAt (k := 4) 3 2) ⊓ memAt 3 1))).all.ex
  ((nonemptyMembers ⊓ disjointMembers).imp hasSelector).all

def zc : memLang.Theory :=
  {extensionality, emptySet, pairing, unionSet, powerSet, infinity, foundation, choice} ∪
    {σ | ∃ (n : ℕ) (φ : FormulaAt (n + 2)), σ = separation φ}

def replacementSchema : memLang.Theory :=
  {σ | ∃ (n : ℕ) (φ : FormulaAt (n + 3)), σ = replacement φ}

def zfc : memLang.Theory := zc ∪ replacementSchema

def closedUnderReplacement (T : memLang.Theory) : Prop :=
  ∀ (n : ℕ) (φ : FormulaAt (n + 3)), (T ⊨ᵇ functionalOn φ) → replacement φ ∈ T

def absoluteZFC : memLang.Theory :=
  {σ | ∀ T : memLang.Theory, zc ⊆ T → closedUnderReplacement T → σ ∈ T}

theorem main : ∃ M : absoluteZFC.ModelType.{0, 0, u}, ¬ (M ⊨ zfc) := by
  sorry

end OMA.S_mo_430459
