import Mathlib

/-!
# A somewhat simple looking question in complex geometry: Levi Civita vs. Chern connection

Source: https://mathoverflow.net/questions/486686 (Mathematics enthusiast, 27 January 2025)
Credit: @sobrien032

The question asks whether
`g(∇_X Y,Z) = g(∇^g_X Y,Z) - (1/2)dω(JX,Y,Z)`.
“(1) Does the above equation hold on any complex manifold and how does one prove it?”
“(2) It is well known that $g_{jk} = g_{\overline j\overline k} = 0$. Suppose $X$ is a Kähler
manifold. Then it is also well-known that that
$\nabla^g_Y(\Gamma(T^{1,0}X))\subseteq \Gamma(T^{1,0}X)$ for any complex or real vector field $Y$.
Now, this would mean that the right-hand side of the above equation would vanish altogether,
and $\nabla = 0$. Clearly, the Chern connection to every Kähler manifold cannot be trivial!
How can I resolve this contradiction and make more sense of the above equation?”

`main` states the identity and the Kähler comparison, with the same-type vanishing and the
nondegenerate pairing with the opposite type that explain the apparent contradiction.

* `M` is a finite-dimensional complex manifold, with the standard Hausdorff and second-countable
  conventions. `HermitianMetric` is a smooth Hermitian metric in its holomorphic atlas. Its
  matrices are positive definite and obey the Hermitian pullback law on chart overlaps. The metric
  is smooth over `ℝ`; the chart changes are holomorphic. All dimensions, including zero, are allowed.
* In each chart `ComplexTangent` is the complexified real tangent fiber in the basis
  `(∂/∂z_j, ∂/∂bar z_j)`, indexed by `false` and `true`, respectively. `J` acts by `i` and `-i`.
  In the identity `g` is the complex-bilinear extension of the real metric, consistent with
  `g_{jk} = g_{bar j bar k} = 0`. The mixed coefficients are `H_jk = g(∂/∂z_j,∂/∂bar z_k)`.
* `wirtinger` uses the ordinary Wirtinger normalization. The complexified exterior derivative of
  `ω(U,V) = g(JU,V)` is evaluated by its cyclic coordinate formula on the commuting frame.
  `leviCivita` uses the Koszul formula. `chern` uses metric compatibility and the Dolbeault
  `(0,1)` part: on the holomorphic frame its mixed lowered coefficients in direction `∂/∂z_j`
  are `∂_j H`, and its coefficients in direction `∂/∂bar z_j` are zero. Its extension on the
  conjugate frame is given by conjugation. Both include the derivative of the section coefficients.
* `Y` is an arbitrary smooth section of `T^{1,0}` in local coordinates and need not be holomorphic.
  `X` and `Z` range over complexified tangent vectors at the point, including real vectors under
  the canonical inclusion. The expressions depend only on their values there. This includes the
  all-`(1,0)` evaluations and uses real or mixed tests to recover the connection, as in
  Shiv Yajnik’s answer (https://mathoverflow.net/a/486707).
* `IsKahler` says `dω = 0` on every chart. In that case the restriction of the Levi-Civita
  connection to `T^{1,0}` agrees with the Chern connection. Pairing a `(1,0)` output with all
  `(1,0)` tests gives zero, while pairing with all `(0,1)` tests gives zero exactly for zero output.
  The request for a mode of explanation and the book remark do not add mathematical claims.
-/

namespace OMA.S_mo_486686

open scoped Manifold ContDiff ComplexOrder
open Matrix

abbrev Model (n : ℕ) := Fin n → ℂ
abbrev FrameIndex (n : ℕ) := Bool × Fin n
abbrev ComplexTangent (n : ℕ) := FrameIndex n → ℂ
abbrev Coefficients (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The Hermitian pairing on chart components, linear in the first argument. -/
def hermitianPairing {n : ℕ} (H : Coefficients n) (u v : Model n) : ℂ :=
  (u ᵥ* H) ⬝ᵥ (fun j ↦ star (v j))

/-- The coefficients of a global smooth Hermitian metric in the chosen holomorphic atlas. -/
structure HermitianMetric (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] where
  coefficients : OpenPartialHomeomorph M (Model n) → Model n → Coefficients n
  positive : ∀ e ∈ atlas (Model n) M, ∀ p ∈ e.target, (coefficients e p).PosDef
  smooth : ∀ e ∈ atlas (Model n) M, ∀ j k,
    ContDiffOn ℝ ∞ (fun p ↦ coefficients e p j k) e.target
  overlap : ∀ e ∈ atlas (Model n) M, ∀ f ∈ atlas (Model n) M,
    ∀ p ∈ e.target, e.symm p ∈ f.source → ∀ u v,
      let D := fderivWithin ℂ (fun q ↦ f (e.symm q)) (e.target ∩ e.symm ⁻¹' f.source) p
      hermitianPairing (coefficients e p) u v =
        hermitianPairing (coefficients f (f (e.symm p))) (D u) (D v)

def ofPlus {n : ℕ} (u : Model n) : ComplexTangent n :=
  fun a ↦ if a.1 then 0 else u a.2

def ofMinus {n : ℕ} (u : Model n) : ComplexTangent n :=
  fun a ↦ if a.1 then u a.2 else 0

noncomputable def eigenvalue {n : ℕ} (a : FrameIndex n) : ℂ :=
  if a.1 then -Complex.I else Complex.I

noncomputable def J {n : ℕ} (u : ComplexTangent n) : ComplexTangent n :=
  fun a ↦ eigenvalue a * u a

/-- The bilinear metric coefficients on the two types of coordinate vectors. -/
def metricEntry {n : ℕ} (H : Coefficients n) (a b : FrameIndex n) : ℂ :=
  if a.1 = b.1 then 0 else if a.1 then H b.2 a.2 else H a.2 b.2

/-- Lower an index with the complex-bilinear extension of the real metric. -/
def lower {n : ℕ} (H : Coefficients n) (u : ComplexTangent n) : ComplexTangent n :=
  fun c ↦ if c.1 then ((fun b ↦ u (false, b)) ᵥ* H) c.2
    else (H *ᵥ (fun b ↦ u (true, b))) c.2

def pairing {n : ℕ} (H : Coefficients n) (u v : ComplexTangent n) : ℂ :=
  lower H u ⬝ᵥ v

/-- Raise an index. The metric matrices are invertible at all points used in `main`. -/
noncomputable def raise {n : ℕ} (H : Coefficients n) (u : ComplexTangent n) : ComplexTangent n :=
  fun c ↦ if c.1 then (H⁻¹ *ᵥ (fun b ↦ u (false, b))) c.2
    else ((fun b ↦ u (true, b)) ᵥ* H⁻¹) c.2

/-- The Wirtinger derivative along a coordinate vector of either type. -/
noncomputable def wirtinger {n : ℕ} (s : Set (Model n)) (f : Model n → ℂ)
    (p : Model n) (a : FrameIndex n) : ℂ :=
  let e := Pi.single a.2 (1 : ℂ)
  let D := fderivWithin ℝ f s p
  (D e - eigenvalue a * D (Complex.I • e)) / 2

noncomputable def metricPartial {n : ℕ} (s : Set (Model n)) (H : Model n → Coefficients n)
    (p : Model n) (a b c : FrameIndex n) : ℂ :=
  wirtinger s (fun q ↦ metricEntry (H q) b c) p a

/-- The components of the exterior derivative of the fundamental form. -/
noncomputable def dOmegaEntry {n : ℕ} (s : Set (Model n)) (H : Model n → Coefficients n)
    (p : Model n) (a b c : FrameIndex n) : ℂ :=
  eigenvalue b * metricPartial s H p a b c + eigenvalue c * metricPartial s H p b c a +
    eigenvalue a * metricPartial s H p c a b

/-- The Koszul formula on the commuting coordinate frame, with the output index lowered. -/
noncomputable def leviCivitaEntry {n : ℕ} (s : Set (Model n)) (H : Model n → Coefficients n)
    (p : Model n) (a b c : FrameIndex n) : ℂ :=
  (metricPartial s H p a b c + metricPartial s H p b a c - metricPartial s H p c a b) / 2

/-- Lowered Chern coefficients on the holomorphic frame and its conjugate frame. -/
noncomputable def chernEntry {n : ℕ} (s : Set (Model n)) (H : Model n → Coefficients n)
    (p : Model n) (a b c : FrameIndex n) : ℂ :=
  if a.1 = b.1 then metricPartial s H p a b c else 0

/-- Contract the first two indices with coordinate vectors, leaving a covector. -/
def contract {n : ℕ} (T : FrameIndex n → FrameIndex n → FrameIndex n → ℂ)
    (u v : ComplexTangent n) : ComplexTangent n :=
  fun c ↦ ∑ a, ∑ b, u a * (v b * T a b c)

noncomputable def dOmega {n : ℕ} (s : Set (Model n)) (H : Model n → Coefficients n)
    (p : Model n) (u v w : ComplexTangent n) : ℂ :=
  contract (dOmegaEntry s H p) u v ⬝ᵥ w

noncomputable def coordinateDerivative {n : ℕ} (s : Set (Model n)) (p : Model n)
    (u : ComplexTangent n) (Y : Model n → ComplexTangent n) : ComplexTangent n :=
  fun c ↦ ∑ a, u a * wirtinger s (fun q ↦ Y q c) p a

noncomputable def leviCivita {n : ℕ} (s : Set (Model n)) (H : Model n → Coefficients n)
    (p : Model n) (u : ComplexTangent n) (Y : Model n → ComplexTangent n) : ComplexTangent n :=
  coordinateDerivative s p u Y + raise (H p) (contract (leviCivitaEntry s H p) u (Y p))

noncomputable def chern {n : ℕ} (s : Set (Model n)) (H : Model n → Coefficients n)
    (p : Model n) (u : ComplexTangent n) (Y : Model n → ComplexTangent n) : ComplexTangent n :=
  coordinateDerivative s p u Y + raise (H p) (contract (chernEntry s H p) u (Y p))

def IsKahler {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (g : HermitianMetric n M) : Prop :=
  ∀ e ∈ atlas (Model n) M, ∀ p ∈ e.target, ∀ a b c,
    dOmegaEntry e.target (g.coefficients e) p a b c = 0

theorem main : ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℂ, Model n) ∞ M]
    (g : HermitianMetric n M),
    (∀ e ∈ atlas (Model n) M, ∀ p ∈ e.target,
      ∀ (X Z : ComplexTangent n) (Y : Model n → Model n), ContDiffOn ℝ ∞ Y e.target →
        let H := g.coefficients e
        let Y' := fun q ↦ ofPlus (Y q)
        pairing (H p) (chern e.target H p X Y') Z =
          pairing (H p) (leviCivita e.target H p X Y') Z -
            (1 / 2 : ℂ) * dOmega e.target H p (J X) (Y' p) Z) ∧
    (IsKahler g → ∀ e ∈ atlas (Model n) M, ∀ p ∈ e.target,
      ∀ (X : ComplexTangent n) (Y : Model n → Model n), ContDiffOn ℝ ∞ Y e.target →
        let H := g.coefficients e
        let Y' := fun q ↦ ofPlus (Y q)
        let V := leviCivita e.target H p X Y'
        V = chern e.target H p X Y' ∧
        (∀ j, V (true, j) = 0) ∧
        (∀ Z, pairing (H p) V (ofPlus Z) = 0) ∧
        ((∀ Z, pairing (H p) V (ofMinus Z) = 0) ↔ V = 0)) := by
  sorry

end OMA.S_mo_486686
