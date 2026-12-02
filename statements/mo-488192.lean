import Mathlib

/-!
# Factorisation through Hilbert space

Source: https://mathoverflow.net/questions/488192 (A beginner mathmatician, 20 February 2025)
Credit: @sobrien032

> Does every bounded linear map from $L^1(\mathbb{T})/H_0^1(\mathbb{T})$ to $H^\infty(\mathbb{T})$ factor through Hilbert space?

`main` states the affirmative answer.

The circle is the additive circle of period `2 * Real.pi`, identified with the complex
unit circle by the exponential parametrization, with normalized Haar measure.
All vector spaces and maps are complex. The generators of `HOneZero` are the
positive-frequency monomials, and their closed linear span is the closed span of
all analytic polynomials of zero constant coefficient in `L1`. The ambient `H¹`
is unnecessary as a separate definition since this is the same closure in its
inherited `L¹` norm. `HardyInfinity` is the boundary Hardy space: its elements
are essentially bounded equivalence classes with all strictly negative Fourier
coefficients zero, with the inherited essential supremum norm.
Factorization means equality with a composition of two bounded linear maps through
some complete complex inner product space. The question's claim is stated in full.
-/

open MeasureTheory

namespace OMA.S_mo_488192

universe u

noncomputable abbrev T := AddCircle (2 * Real.pi)

instance periodPositive : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable abbrev haar : Measure T := AddCircle.haarAddCircle

noncomputable abbrev L1T := MeasureTheory.Lp ℂ 1 haar

noncomputable abbrev LInfT := MeasureTheory.Lp ℂ ⊤ haar

noncomputable def positiveMonomial (n : ℕ) : L1T :=
  ContinuousMap.toLp 1 haar ℂ (fourier (n + 1 : ℤ))

noncomputable def HOneZero : Submodule ℂ L1T :=
  (Submodule.span ℂ (Set.range positiveMonomial)).topologicalClosure

noncomputable def HardyInfinity : Submodule ℂ LInfT where
  carrier := {f | ∀ n : ℤ, n < 0 → fourierCoeff f n = 0}
  zero_mem' := by
    intro n _
    exact (congrFun (fourierCoeff_congr_ae (Lp.coeFn_zero ℂ ⊤ haar)) n).trans
      (by simp [fourierCoeff])
  add_mem' := by
    intro f g hf hg n hn
    have fi := MemLp.integrable (by simp) (Lp.memLp f)
    have gi := MemLp.integrable (by simp) (Lp.memLp g)
    exact (congrFun (fourierCoeff_congr_ae (Lp.coeFn_add f g)) n).trans <|
      (congrFun (fourierCoeff.add fi gi) n).trans (by
        change fourierCoeff f n + fourierCoeff g n = 0
        rw [hf n hn, hg n hn, add_zero])
  smul_mem' := by
    intro c f hf n hn
    exact (congrFun (fourierCoeff_congr_ae (Lp.coeFn_smul c f)) n).trans <|
      (fourierCoeff.const_smul _ c n).trans (by rw [hf n hn, smul_zero])

theorem main : ∀ F : (L1T ⧸ HOneZero) →L[ℂ] HardyInfinity,
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (A : (L1T ⧸ HOneZero) →L[ℂ] H)
      (B : H →L[ℂ] HardyInfinity), B.comp A = F := by
  sorry

end OMA.S_mo_488192
