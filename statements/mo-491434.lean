import Mathlib

/-!
# Modular forms of weight 24 and level one

Source: https://mathoverflow.net/questions/491434 (Zakariae.B, 21 April 2025)
Credit: @sobrien032

Question. Consider the $\mathbb{Z}$-lattice consisting of modular forms
$f=\sum_{n\geq0}a_n q^n$ of weight $24$ and level $1$ such that $a_n$ is an integer for
$n\geq1$. This is a full rank lattice of the space $M_{24}(\Gamma_0(1))$. I need a basis of
this lattice whose elements are in terms of the modular forms $R$ and $Q$ (Ramanujan notations).

`main` states that the three displayed forms are a basis over the integers of the requested lattice.

* `M24` is the space of complex holomorphic modular forms of weight 24 for the full modular
  group, which equals Gamma₀(1). The integer test uses Mathlib's q-expansion at infinity with
  period 1, so that q = exp(2πiz). Only the coefficients of positive index must be integers.
* As clarified by the asker, `R` is the normalized Eisenstein series E₆ and `Q` is E₄,
  both with constant coefficient 1. The polynomial `D = (Q³ - R²)/1728` is the discriminant.
* The forms are D², DR², and (309D² + DR² + R⁴/2016)/65, as proposed by Henri Cohen for
  the first five positive coefficients at https://mathoverflow.net/a/506935.
* `combination` takes a triple of integer coordinates, viewed as complex scalars.
  Unique representability characterizes the entire lattice. The closing thanks is omitted.
-/

open UpperHalfPlane MatrixGroups ModularForm

namespace OMA.S_mo_491434

abbrev M24 := ModularForm 𝒮ℒ 24

noncomputable abbrev Q : ModularForm 𝒮ℒ 4 := E₄

noncomputable abbrev R : ModularForm 𝒮ℒ 6 := E₆

/-- The discriminant written as a polynomial in the two Eisenstein series. -/
noncomputable def D : ModularForm 𝒮ℒ 12 :=
  (1 / 1728 : ℂ) • (ModularForm.mcast (by decide) (Q.pow 3) -
    ModularForm.mcast (by decide) (R.pow 2))

noncomputable def basisA : M24 := ModularForm.mcast (by decide) (D.pow 2)

noncomputable def basisB : M24 :=
  ModularForm.mcast (by decide) (D.mul (R.pow 2))

noncomputable def basisS : M24 :=
  (1 / 65 : ℂ) • ((309 : ℂ) • basisA + basisB +
    (1 / 2016 : ℂ) • ModularForm.mcast (by decide) (R.pow 4))

noncomputable def combination (z : ℤ × ℤ × ℤ) : M24 :=
  (z.1 : ℂ) • basisA + (z.2.1 : ℂ) • basisB + (z.2.2 : ℂ) • basisS

theorem main : ∀ f : M24,
    (∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, (qExpansion 1 f).coeff n = (z : ℂ)) ↔
      ∃! z : ℤ × ℤ × ℤ, f = combination z := by
  sorry

end OMA.S_mo_491434
