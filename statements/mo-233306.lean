import Mathlib

/-!
# kernel of the mod $2$ Bockstein on the first cohomology group

Source: https://mathoverflow.net/questions/233306 (Shiquan Ren, 10 March 2016)
Credit: @sobrien032

"Let $M$ be a path-connected finite $CW$-complex.  Suppose the first integral homology
group is $H_1(M;\mathbb{Z})= \mathbb{Z}_2^{\oplus r}\oplus A$ where $r\geq 1$ and
$A$ is a finite abelian group of odd order. Does $M$ necessarily satisfy the property
(1) For any nonzero element $x\in H^1(M;\mathbb{Z}_2)$, $x^2\neq 0$?"

"Why $\text{Ker} \beta=0$, which is equivalent to say that the image of $f$ is zero?"

`main` states the affirmative answer to (1). The final question asks for a proof of
the same assertion via its equivalent Bockstein formulation.

Conventions:
* The CW structure is on the entire Hausdorff space. `CWComplex.Finite` means finitely many cells
  in total, and `PathConnectedSpace` supplies path connectedness.
* Integral homology is Mathlib's singular homology with coefficient object the
  rank-one ℤ-module ℤ, lifted to the universe of the space. The homology hypothesis is an additive group isomorphism.
  `Fin r → ZMod 2` is the direct sum of the finitely many order-two summands, and
  `Odd (Nat.card A)` is the odd-order condition on the finite abelian group `A`.
* Cochains are all functions from singular simplices to ℤ/2, with the usual
  alternating face coboundary. Cohomology is cocycles modulo coboundaries.
* The square is the degree-(1,1) Alexander–Whitney cup square. On a singular
  2-simplex with ordered vertices 0, 1, 2 it evaluates the cocycle on edges 01
  and 12 and multiplies the values. The definition descends to classes.
* The identities involving Steenrod squares, the Bockstein and its coefficient
  sequence explain the proposed proof of (1). They are used in the question
  as background rather than additional claims to prove.
-/

namespace OMA.S_mo_233306

open CategoryTheory Topology
open scoped Simplicial

/-- Cochains on the simplicial set of singular simplices, with values in ℤ/2. -/
abbrev Cochain (S : SSet) (n : ℕ) := S _⦋n⦌ → ZMod 2

/-- The alternating face coboundary. -/
def coboundary (S : SSet) (n : ℕ) : Cochain S n →ₗ[ZMod 2] Cochain S (n + 1) where
  toFun c t := ∑ i : Fin (n + 2), (-1 : ZMod 2) ^ i.val * c (S.δ i t)
  map_add' c d := by
    funext t
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1
    funext i
    ring

/-- Cocycles in degree `n`. -/
abbrev Cocycles (S : SSet) (n : ℕ) := LinearMap.ker (coboundary S n)

/-- Coboundaries viewed as a submodule of cocycles. -/
abbrev Coboundaries (S : SSet) (n : ℕ) :=
  (LinearMap.range (coboundary S n)).comap (Cocycles S (n + 1)).subtype

/-- Degree `n + 1` cohomology, given by the quotient of cocycles by coboundaries. -/
abbrev CohomologySucc (S : SSet) (n : ℕ) :=
  Cocycles S (n + 1) ⧸ Coboundaries S n

/-- The Alexander–Whitney square of a degree-one cochain. -/
def squareCochain (S : SSet) (c : Cochain S 1) : Cochain S 2 :=
  fun t ↦ c (S.δ 2 t) * c (S.δ 0 t)

/-- The square of a degree-one cocycle is a degree-two cocycle. -/
def squareCocycle (S : SSet) (c : Cocycles S 1) : Cocycles S 2 := by
  refine ⟨squareCochain S c.val, LinearMap.mem_ker.mpr ?_⟩
  funext t
  have face (i j : Fin 3) (h : i ≤ j) :
      S.δ i (S.δ j.succ t) = S.δ j (S.δ i.castSucc t) :=
    S.δ_comp_δ_apply h t
  have e23 : S.δ 0 (S.δ 1 t) = S.δ 0 (S.δ 0 t) := face 0 0 (by decide)
  have e12 : S.δ 0 (S.δ 3 t) = S.δ 2 (S.δ 0 t) := face 0 2 (by decide)
  have e02 : S.δ 1 (S.δ 3 t) = S.δ 2 (S.δ 1 t) := face 1 2 (by decide)
  have e01 : S.δ 2 (S.δ 3 t) = S.δ 2 (S.δ 2 t) := face 2 2 (by decide)
  have e13 : S.δ 0 (S.δ 2 t) = S.δ 1 (S.δ 0 t) := face 0 1 (by decide)
  have hc (s : S _⦋2⦌) :
      c.val (S.δ 1 s) = c.val (S.δ 2 s) + c.val (S.δ 0 s) := by
    have h := congrFun (LinearMap.mem_ker.mp c.property) s
    simp [coboundary, Fin.sum_univ_succ, -ZMod.neg_eq_self_mod_two] at h
    linear_combination -h
  have h02 := hc (S.δ 3 t)
  rw [e02, e01, e12] at h02
  have h13 := hc (S.δ 0 t)
  simp [coboundary, Fin.sum_univ_succ, squareCochain, -ZMod.neg_eq_self_mod_two, e23, e12, e01, e13, h02, h13]
  ring

/-- The cup square on degree-one cohomology. -/
def cupSquare (S : SSet) : CohomologySucc S 0 → CohomologySucc S 1 :=
  Quotient.lift (fun (c : Cocycles S 1) ↦ Submodule.Quotient.mk (squareCocycle S c)) (by
    intro c d h
    have h' : c - d ∈ Coboundaries S 0 := (Submodule.quotientRel_def _).mp h
    rcases (show (c.val - d.val) ∈ LinearMap.range (coboundary S 0) from h') with ⟨b, hb⟩
    apply (Submodule.Quotient.eq _).mpr
    show (squareCochain S c.val - squareCochain S d.val) ∈ LinearMap.range (coboundary S 1)
    refine ⟨fun s ↦ b (S.δ 1 s) * c.val s - d.val s * b (S.δ 0 s), ?_⟩
    funext t
    have face (i j : Fin 2) (h : i ≤ j) :
        S.δ i (S.δ j.succ t) = S.δ j (S.δ i.castSucc t) :=
      S.δ_comp_δ_apply h t
    have v2 : S.δ 0 (S.δ 1 t) = S.δ 0 (S.δ 0 t) := face 0 0 (by decide)
    have v1 : S.δ 0 (S.δ 2 t) = S.δ 1 (S.δ 0 t) := face 0 1 (by decide)
    have v0 : S.δ 1 (S.δ 2 t) = S.δ 1 (S.δ 1 t) := face 1 1 (by decide)
    have hb' (s : S _⦋1⦌) :
        c.val s = d.val s + (b (S.δ 0 s) - b (S.δ 1 s)) := by
      have he := congrFun hb s
      simp [coboundary, Fin.sum_univ_succ, -ZMod.neg_eq_self_mod_two] at he
      linear_combination -he
    have hc := congrFun (LinearMap.mem_ker.mp c.property) t
    have hd := congrFun (LinearMap.mem_ker.mp d.property) t
    simp [coboundary, Fin.sum_univ_succ, -ZMod.neg_eq_self_mod_two] at hc hd
    have hc' : c.val (S.δ 1 t) = c.val (S.δ 0 t) + c.val (S.δ 2 t) := by
      linear_combination -hc
    have hd' : d.val (S.δ 1 t) = d.val (S.δ 0 t) + d.val (S.δ 2 t) := by
      linear_combination -hd
    simp [coboundary, Fin.sum_univ_succ, squareCochain, -ZMod.neg_eq_self_mod_two, v2, v1, v0, hc', hd']
    rw [hb' (S.δ 0 t), hb' (S.δ 2 t), v1, v0]
    ring)

universe u

/-- Integral chains, with a universe lift of the rank-one coefficient module. -/
noncomputable abbrev IntegralChains (S : SSet.{u}) :=
  S.chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))

/-- Integral singular homology in degree one. -/
noncomputable abbrev IntegralH1 (M : Type*) [TopologicalSpace M] :=
  (IntegralChains (TopCat.toSSet.obj (TopCat.of M))).homology 1

/-- Every nonzero degree-one mod-two class has nonzero cup square. -/
theorem main :
    ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
      [CWComplex (Set.univ : Set M)] [CWComplex.Finite (Set.univ : Set M)]
      (r : ℕ) (A : Type*) [AddCommGroup A] [Finite A],
      1 ≤ r → Odd (Nat.card A) →
      Nonempty (IntegralH1 M ≃+ (Fin r → ZMod 2) × A) →
      ∀ x : CohomologySucc (TopCat.toSSet.obj (TopCat.of M)) 0,
        x ≠ 0 → cupSquare _ x ≠ 0 := by
  sorry

end OMA.S_mo_233306
