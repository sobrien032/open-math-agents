import OMAStatements.S_mo_194732

open OMA.S_mo_194732

namespace OMA.S_mo_194732_Proof

section Basics

variable {S : Type*}

private lemma action_length_pos (G : Game S) (s : S) : 0 < (G.moves s).length :=
  List.length_pos_of_ne_nil (G.moves_nonempty s)

private lemma action_nonempty (G : Game S) (s : S) : Nonempty (Fin (G.moves s).length) :=
  ⟨⟨0, action_length_pos G s⟩⟩

/-- Equivalence between `Outcome S` and `S ⊕ Bool`, used to establish finiteness and split sums. -/
private def outcomeEquiv (S : Type*) : Outcome S ≃ S ⊕ Bool where
  toFun
    | .state s => .inl s
    | .minusOne => .inr false
    | .plusOne => .inr true
  invFun
    | .inl s => .state s
    | .inr false => .minusOne
    | .inr true => .plusOne
  left_inv x := by cases x <;> rfl
  right_inv
    | .inl _ => rfl
    | .inr false => rfl
    | .inr true => rfl

private lemma pmf_outcome_sum_ennreal [Fintype S] (p : PMF (Outcome S)) :
    (∑ s : S, p (.state s)) + p .minusOne + p .plusOne = 1 := by
  have htsum : ∑' x : Outcome S, p x = 1 := p.tsum_coe
  have heq : ∑' x : Outcome S, p x = ∑' y : S ⊕ Bool, p ((outcomeEquiv S).symm y) :=
    ((outcomeEquiv S).symm.tsum_eq p).symm
  rw [heq, tsum_fintype, Fintype.sum_sum_type, Fintype.sum_bool] at htsum
  simp only [outcomeEquiv, Equiv.coe_fn_symm_mk] at htsum
  rw [add_comm (p .plusOne), ← add_assoc] at htsum
  exact htsum

private lemma pmf_ne_top {α : Type*} (p : PMF α) (x : α) : p x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (p.coe_le_one x)

private lemma pmf_outcome_sum_toReal [Fintype S] (p : PMF (Outcome S)) :
    (∑ s : S, (p (.state s)).toReal) + (p .minusOne).toReal + (p .plusOne).toReal = 1 := by
  have h := congrArg ENNReal.toReal (pmf_outcome_sum_ennreal p)
  rw [ENNReal.toReal_one] at h
  have hsum_ne : (∑ s : S, p (.state s)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun s _ => pmf_ne_top p (.state s)
  have hadd_ne : (∑ s : S, p (.state s)) + p .minusOne ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hsum_ne, pmf_ne_top p .minusOne⟩
  rw [ENNReal.toReal_add hadd_ne (pmf_ne_top p .plusOne),
      ENNReal.toReal_add hsum_ne (pmf_ne_top p .minusOne),
      ENNReal.toReal_sum (fun s _ => pmf_ne_top p (.state s))] at h
  exact h

private lemma pmf_fintype_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have h : ∑ a : α, p a = 1 := by
    have ht := p.tsum_coe
    rwa [tsum_fintype] at ht
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun a _ => pmf_ne_top p a)] at h2
  exact h2

/-- Immediate expected score for Player 1 from taking move `a` at state `s`. -/
private noncomputable def immReward (G : Game S) (s : S) (a : Fin (G.moves s).length) : ℝ :=
  match G.owner s with
  | .p1 => ((G.moves s)[a] .plusOne).toReal - ((G.moves s)[a] .minusOne).toReal
  | .p2 => ((G.moves s)[a] .minusOne).toReal - ((G.moves s)[a] .plusOne).toReal

/-- Transition probability from state `s` to state `s'` under move `a`. -/
private noncomputable def transProb (G : Game S) (s : S) (a : Fin (G.moves s).length) (s' : S) : ℝ :=
  ((G.moves s)[a] (.state s')).toReal

private lemma transProb_nonneg (G : Game S) (s : S) (a : Fin (G.moves s).length) (s' : S) :
    0 ≤ transProb G s a s' := ENNReal.toReal_nonneg

private lemma abs_immReward_add_sum_transProb_le_one [Fintype S]
    (G : Game S) (s : S) (a : Fin (G.moves s).length) :
    |immReward G s a| + ∑ s' : S, transProb G s a s' ≤ 1 := by
  have hsum := pmf_outcome_sum_toReal (G.moves s)[a]
  have hp : 0 ≤ ((G.moves s)[a] .plusOne).toReal := ENNReal.toReal_nonneg
  have hm : 0 ≤ ((G.moves s)[a] .minusOne).toReal := ENNReal.toReal_nonneg
  have habs : |immReward G s a| ≤
      ((G.moves s)[a] .plusOne).toReal + ((G.moves s)[a] .minusOne).toReal := by
    unfold immReward
    cases G.owner s <;> rw [abs_le] <;> constructor <;> linarith
  change |immReward G s a| + ∑ s' : S, ((G.moves s)[a] (.state s')).toReal ≤ 1
  linarith

private lemma sum_transProb_le_one [Fintype S]
    (G : Game S) (s : S) (a : Fin (G.moves s).length) :
    ∑ s' : S, transProb G s a s' ≤ 1 := by
  have h := abs_immReward_add_sum_transProb_le_one G s a
  have ha : 0 ≤ |immReward G s a| := abs_nonneg _
  linarith

/-- One-step discounted Q-value for value function `v` and discount factor `lam`. -/
private noncomputable def qVal [Fintype S] (G : Game S) (lam : ℝ) (v : S → ℝ) (s : S)
    (a : Fin (G.moves s).length) : ℝ :=
  immReward G s a + lam * ∑ s' : S, transProb G s a s' * v s'

/-- Bellman operator for the `lam`-discounted turn-based stochastic game. -/
private noncomputable def bellmanOp [Fintype S] (G : Game S) (lam : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  match G.owner s with
  | .p1 => Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (action_nonempty G s)) (qVal G lam v s)
  | .p2 => Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (action_nonempty G s)) (qVal G lam v s)

private lemma abs_qVal_sub_le [Fintype S] (G : Game S) {lam : ℝ} (hlam : 0 ≤ lam)
    (u v : S → ℝ) (s : S) (a : Fin (G.moves s).length) :
    |qVal G lam u s a - qVal G lam v s a| ≤ lam * ‖u - v‖ := by
  have hdiff : qVal G lam u s a - qVal G lam v s a =
      lam * ∑ s' : S, transProb G s a s' * (u s' - v s') := by
    unfold qVal
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s' _ => ?_
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hlam]
  have h1 : |∑ s' : S, transProb G s a s' * (u s' - v s')| ≤
      ∑ s' : S, transProb G s a s' * ‖u - v‖ := by
    calc |∑ s' : S, transProb G s a s' * (u s' - v s')|
        ≤ ∑ s' : S, |transProb G s a s' * (u s' - v s')| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, transProb G s a s' * |u s' - v s'| := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [abs_mul, abs_of_nonneg (transProb_nonneg G s a s')]
      _ ≤ ∑ s' : S, transProb G s a s' * ‖u - v‖ := by
          refine Finset.sum_le_sum fun s' _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (transProb_nonneg G s a s')
          have hpi := norm_le_pi_norm (u - v) s'
          simpa [Real.norm_eq_abs] using hpi
  rw [← Finset.sum_mul] at h1
  have h2 : (∑ s' : S, transProb G s a s') * ‖u - v‖ ≤ ‖u - v‖ := by
    calc (∑ s' : S, transProb G s a s') * ‖u - v‖
        ≤ 1 * ‖u - v‖ := mul_le_mul_of_nonneg_right (sum_transProb_le_one G s a) (norm_nonneg _)
      _ = ‖u - v‖ := one_mul _
  exact mul_le_mul_of_nonneg_left (h1.trans h2) hlam

private lemma bellmanOp_contracting [Fintype S] (G : Game S) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ContractingWith ⟨lam, hlam0⟩ (bellmanOp G lam) := by
  refine ⟨by exact_mod_cast hlam1, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖bellmanOp G lam u - bellmanOp G lam v‖ ≤ lam * ‖u - v‖
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hlam0 (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs]
  unfold bellmanOp
  set ne := Finset.univ_nonempty_iff.mpr (action_nonempty G s)
  cases G.owner s with
  | p1 =>
    rw [abs_le]
    constructor
    · have h : Finset.univ.sup' ne (qVal G lam v s) ≤
          Finset.univ.sup' ne (qVal G lam u s) + lam * ‖u - v‖ := by
        refine Finset.sup'_le ne _ fun a _ => ?_
        have hq := (abs_le.mp (abs_qVal_sub_le G hlam0 u v s a)).1
        have hle : qVal G lam u s a ≤ Finset.univ.sup' ne (qVal G lam u s) :=
          Finset.le_sup' (qVal G lam u s) (Finset.mem_univ a)
        linarith
      linarith
    · have h : Finset.univ.sup' ne (qVal G lam u s) ≤
          Finset.univ.sup' ne (qVal G lam v s) + lam * ‖u - v‖ := by
        refine Finset.sup'_le ne _ fun a _ => ?_
        have hq := (abs_le.mp (abs_qVal_sub_le G hlam0 u v s a)).2
        have hle : qVal G lam v s a ≤ Finset.univ.sup' ne (qVal G lam v s) :=
          Finset.le_sup' (qVal G lam v s) (Finset.mem_univ a)
        linarith
      linarith
  | p2 =>
    rw [abs_le]
    constructor
    · have h : Finset.univ.inf' ne (qVal G lam v s) - lam * ‖u - v‖ ≤
          Finset.univ.inf' ne (qVal G lam u s) := by
        refine Finset.le_inf' ne _ fun a _ => ?_
        have hq := (abs_le.mp (abs_qVal_sub_le G hlam0 u v s a)).1
        have hle : Finset.univ.inf' ne (qVal G lam v s) ≤ qVal G lam v s a :=
          Finset.inf'_le (qVal G lam v s) (Finset.mem_univ a)
        linarith
      linarith
    · have h : Finset.univ.inf' ne (qVal G lam u s) - lam * ‖u - v‖ ≤
          Finset.univ.inf' ne (qVal G lam v s) := by
        refine Finset.le_inf' ne _ fun a _ => ?_
        have hq := (abs_le.mp (abs_qVal_sub_le G hlam0 u v s a)).2
        have hle : Finset.univ.inf' ne (qVal G lam u s) ≤ qVal G lam u s a :=
          Finset.inf'_le (qVal G lam u s) (Finset.mem_univ a)
        linarith
      linarith

/-- A joint positional strategy chooses one action at every state. -/
private abbrev JointPos (G : Game S) := ∀ s : S, Fin (G.moves s).length

private lemma exists_discounted_bellman_opt [Fintype S] (G : Game S) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∃ (v : S → ℝ) (π : JointPos G),
      (∀ s, qVal G lam v s (π s) = v s) ∧
      (∀ s, G.owner s = .p1 → ∀ a, qVal G lam v s a ≤ v s) ∧
      (∀ s, G.owner s = .p2 → ∀ a, v s ≤ qVal G lam v s a) := by
  have hcontr := bellmanOp_contracting G hlam0 hlam1
  obtain ⟨v, hv, _, _⟩ := hcontr.exists_fixedPoint (0 : S → ℝ) (edist_ne_top _ _)
  have hchoice : ∀ s : S, ∃ a : Fin (G.moves s).length, qVal G lam v s a = v s := by
    intro s
    have hvs : bellmanOp G lam v s = v s := congrFun hv s
    unfold bellmanOp at hvs
    set ne := Finset.univ_nonempty_iff.mpr (action_nonempty G s)
    cases hown : G.owner s with
    | p1 =>
      simp only [hown] at hvs
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' ne (qVal G lam v s)
      exact ⟨a, by rw [← ha, hvs]⟩
    | p2 =>
      simp only [hown] at hvs
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' ne (qVal G lam v s)
      exact ⟨a, by rw [← ha, hvs]⟩
  choose π hπ using hchoice
  refine ⟨v, π, hπ, ?_, ?_⟩
  · intro s hown a
    have hvs : bellmanOp G lam v s = v s := congrFun hv s
    unfold bellmanOp at hvs
    simp only [hown] at hvs
    rw [← hvs]
    exact Finset.le_sup' (qVal G lam v s) (Finset.mem_univ a)
  · intro s hown a
    have hvs : bellmanOp G lam v s = v s := congrFun hv s
    unfold bellmanOp at hvs
    simp only [hown] at hvs
    rw [← hvs]
    exact Finset.inf'_le (qVal G lam v s) (Finset.mem_univ a)

end Basics

section Blackwell

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
private lemma linear_system_unique (G : Game S) (π : JointPos G) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {w : S → ℝ}
    (hw : ∀ s, w s = lam * ∑ s' : S, transProb G s (π s) s' * w s') :
    w = 0 := by
  have hnorm : ‖w‖ ≤ lam * ‖w‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hlam0 (norm_nonneg _))]
    intro s
    rw [Real.norm_eq_abs, hw s, abs_mul, abs_of_nonneg hlam0]
    have h1 : |∑ s' : S, transProb G s (π s) s' * w s'| ≤
        (∑ s' : S, transProb G s (π s) s') * ‖w‖ := by
      rw [Finset.sum_mul]
      calc |∑ s' : S, transProb G s (π s) s' * w s'|
          ≤ ∑ s' : S, |transProb G s (π s) s' * w s'| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s' : S, transProb G s (π s) s' * |w s'| := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            rw [abs_mul, abs_of_nonneg (transProb_nonneg G s (π s) s')]
        _ ≤ ∑ s' : S, transProb G s (π s) s' * ‖w‖ := by
            refine Finset.sum_le_sum fun s' _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (transProb_nonneg G s (π s) s')
            simpa [Real.norm_eq_abs] using norm_le_pi_norm w s'
    have h2 : (∑ s' : S, transProb G s (π s) s') * ‖w‖ ≤ ‖w‖ := by
      calc (∑ s' : S, transProb G s (π s) s') * ‖w‖
          ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (sum_transProb_le_one G s (π s)) (norm_nonneg _)
        _ = ‖w‖ := one_mul _
    exact mul_le_mul_of_nonneg_left (h1.trans h2) hlam0
  have hzero : ‖w‖ = 0 := by
    have hnn : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  exact norm_eq_zero.mp hzero

omit [DecidableEq S] in
private lemma solution_norm_le_one (G : Game S) (π : JointPos G) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {v : S → ℝ}
    (hv : ∀ s, v s = qVal G lam v s (π s)) :
    ∀ s, |v s| ≤ 1 := by
  have hnorm : ‖v‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hbound : ‖v‖ ≤ 1 + lam * (‖v‖ - 1) := by
      rw [pi_norm_le_iff_of_nonneg (by nlinarith)]
      intro s
      rw [Real.norm_eq_abs, hv s]
      unfold qVal
      have htri : |immReward G s (π s) + lam * ∑ s' : S, transProb G s (π s) s' * v s'| ≤
          |immReward G s (π s)| + lam * (∑ s' : S, transProb G s (π s) s') * ‖v‖ := by
        calc |immReward G s (π s) + lam * ∑ s' : S, transProb G s (π s) s' * v s'|
            ≤ |immReward G s (π s)| + |lam * ∑ s' : S, transProb G s (π s) s' * v s'| :=
              abs_add_le _ _
          _ = |immReward G s (π s)| + lam * |∑ s' : S, transProb G s (π s) s' * v s'| := by
              rw [abs_mul, abs_of_nonneg hlam0]
          _ ≤ |immReward G s (π s)| + lam * ((∑ s' : S, transProb G s (π s) s') * ‖v‖) := by
              gcongr
              rw [Finset.sum_mul]
              calc |∑ s' : S, transProb G s (π s) s' * v s'|
                  ≤ ∑ s' : S, |transProb G s (π s) s' * v s'| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ s' : S, transProb G s (π s) s' * |v s'| := by
                    refine Finset.sum_congr rfl fun s' _ => ?_
                    rw [abs_mul, abs_of_nonneg (transProb_nonneg G s (π s) s')]
                _ ≤ ∑ s' : S, transProb G s (π s) s' * ‖v‖ := by
                    refine Finset.sum_le_sum fun s' _ => ?_
                    refine mul_le_mul_of_nonneg_left ?_ (transProb_nonneg G s (π s) s')
                    simpa [Real.norm_eq_abs] using norm_le_pi_norm v s'
          _ = |immReward G s (π s)| + lam * (∑ s' : S, transProb G s (π s) s') * ‖v‖ := by ring
      have hcp := abs_immReward_add_sum_transProb_le_one G s (π s)
      have hc0 : 0 ≤ |immReward G s (π s)| := abs_nonneg _
      have hp0 : 0 ≤ ∑ s' : S, transProb G s (π s) s' :=
        Finset.sum_nonneg fun s' _ => transProb_nonneg G s (π s) s'
      have hp1 : ∑ s' : S, transProb G s (π s) s' ≤ 1 := by linarith
      have hlp : lam * (∑ s' : S, transProb G s (π s) s') ≤ ∑ s' : S, transProb G s (π s) s' := by
        nlinarith
      have hlpv : lam * (∑ s' : S, transProb G s (π s) s') * (‖v‖ - 1) ≤ lam * (‖v‖ - 1) := by
        have h1 : lam * (∑ s' : S, transProb G s (π s) s') ≤ lam := by nlinarith
        nlinarith
      linarith
    nlinarith
  intro s
  have := norm_le_pi_norm v s
  rw [Real.norm_eq_abs] at this
  linarith

/-- Polynomial system matrix `I - X * P_π`. -/
private noncomputable def sysMatPoly (G : Game S) (π : JointPos G) :
    Matrix S S (Polynomial ℝ) :=
  Matrix.of fun s s' =>
    (if s = s' then (1 : Polynomial ℝ) else 0) - Polynomial.C (transProb G s (π s) s') * Polynomial.X

private noncomputable def detPoly (G : Game S) (π : JointPos G) : Polynomial ℝ :=
  (sysMatPoly G π).det

private noncomputable def numPoly (G : Game S) (π : JointPos G) : S → Polynomial ℝ :=
  (sysMatPoly G π).adjugate.mulVec fun s => Polynomial.C (immReward G s (π s))

private lemma sysMatPoly_mulVec_numPoly (G : Game S) (π : JointPos G) :
    (sysMatPoly G π).mulVec (numPoly G π) =
      fun s => detPoly G π * Polynomial.C (immReward G s (π s)) := by
  unfold numPoly detPoly
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate]
  ext s
  simp [Matrix.smul_mulVec, Matrix.one_mulVec]

omit [Fintype S] in
private lemma sysMatPoly_eval_entry (G : Game S) (π : JointPos G) (lam : ℝ) (s s' : S) :
    ((sysMatPoly G π).map (Polynomial.evalRingHom lam)) s s' =
      (if s = s' then (1 : ℝ) else 0) - transProb G s (π s) s' * lam := by
  simp [sysMatPoly]
  split_ifs <;> simp

private lemma detPoly_eval_ne_zero (G : Game S) (π : JointPos G) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    (detPoly G π).eval lam ≠ 0 := by
  have hdet : (detPoly G π).eval lam = ((sysMatPoly G π).map (Polynomial.evalRingHom lam)).det := by
    unfold detPoly
    simpa [Polynomial.coe_evalRingHom] using
      (RingHom.map_det (Polynomial.evalRingHom lam) (sysMatPoly G π))
  rw [hdet]
  intro hzero
  obtain ⟨w, hw_ne, hw_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  have hw : ∀ s, w s = lam * ∑ s' : S, transProb G s (π s) s' * w s' := by
    intro s
    have hs := congrFun hw_eq s
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hs
    have hrewrite :
        ∑ s' : S, ((sysMatPoly G π).map (Polynomial.evalRingHom lam)) s s' * w s' =
          w s - lam * ∑ s' : S, transProb G s (π s) s' * w s' := by
      have h1 : ∀ s' : S,
          ((sysMatPoly G π).map (Polynomial.evalRingHom lam)) s s' * w s' =
            (if s = s' then w s' else 0) - lam * (transProb G s (π s) s' * w s') := by
        intro s'
        rw [sysMatPoly_eval_entry]
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        ← Finset.mul_sum]
    rw [hrewrite] at hs
    linarith
  exact hw_ne (linear_system_unique G π hlam0 hlam1 hw)

private lemma detPoly_eval_pos (G : Game S) (π : JointPos G) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    0 < (detPoly G π).eval lam := by
  have h0 : (detPoly G π).eval 0 = 1 := by
    have hdet : (detPoly G π).eval 0 = ((sysMatPoly G π).map (Polynomial.evalRingHom 0)).det := by
      unfold detPoly
      simpa [Polynomial.coe_evalRingHom] using
        (RingHom.map_det (Polynomial.evalRingHom 0) (sysMatPoly G π))
    rw [hdet]
    have hmat : (sysMatPoly G π).map (Polynomial.evalRingHom 0) = 1 := by
      ext s s'
      rw [sysMatPoly_eval_entry, Matrix.one_apply]
      ring_nf
    rw [hmat, Matrix.det_one]
  by_contra hle
  push Not at hle
  have hne : (detPoly G π).eval lam ≠ 0 := detPoly_eval_ne_zero G π hlam0 hlam1
  have hlt : (detPoly G π).eval lam < 0 := lt_of_le_of_ne hle hne
  have hcont : ContinuousOn (fun x => (detPoly G π).eval x) (Set.Icc 0 lam) :=
    (detPoly G π).continuous.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((detPoly G π).eval lam) ((detPoly G π).eval 0) :=
    ⟨le_of_lt hlt, by linarith⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hlam0 hcont h0_mem
  have hc0 : 0 ≤ c := hc_mem.1
  have hc1 : c < 1 := lt_of_le_of_lt hc_mem.2 hlam1
  exact detPoly_eval_ne_zero G π hc0 hc1 hc_eq

/-- The rational value vector of joint positional strategy `π` at discount factor `lam`. -/
private noncomputable def stratVal (G : Game S) (π : JointPos G) (lam : ℝ) (s : S) : ℝ :=
  (numPoly G π s).eval lam / (detPoly G π).eval lam

private lemma stratVal_eq_qVal (G : Game S) (π : JointPos G) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (s : S) :
    stratVal G π lam s = qVal G lam (stratVal G π lam) s (π s) := by
  have hpos : 0 < (detPoly G π).eval lam := detPoly_eval_pos G π hlam0 hlam1
  have hne : (detPoly G π).eval lam ≠ 0 := ne_of_gt hpos
  have hmv := congrFun (sysMatPoly_mulVec_numPoly G π) s
  have heval := congrArg (Polynomial.eval lam) hmv
  simp only [Matrix.mulVec, dotProduct, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] at heval
  have hsys : ∀ s' : S,
      (sysMatPoly G π s s').eval lam = (if s = s' then (1 : ℝ) else 0) - transProb G s (π s) s' * lam := by
    intro s'
    simpa [Polynomial.coe_evalRingHom] using sysMatPoly_eval_entry G π lam s s'
  simp_rw [hsys] at heval
  have hlhs :
      ∑ s' : S, ((if s = s' then (1 : ℝ) else 0) - transProb G s (π s) s' * lam) * (numPoly G π s').eval lam =
        (numPoly G π s).eval lam - lam * ∑ s' : S, transProb G s (π s) s' * (numPoly G π s').eval lam := by
    have h1 : ∀ s' : S,
        ((if s = s' then (1 : ℝ) else 0) - transProb G s (π s) s' * lam) * (numPoly G π s').eval lam =
          (if s = s' then (numPoly G π s').eval lam else 0) -
            lam * (transProb G s (π s) s' * (numPoly G π s').eval lam) := by
      intro s'
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum]
  rw [hlhs] at heval
  unfold stratVal qVal
  have hsum : ∑ s' : S, transProb G s (π s) s' * ((numPoly G π s').eval lam / (detPoly G π).eval lam) =
      (∑ s' : S, transProb G s (π s) s' * (numPoly G π s').eval lam) / (detPoly G π).eval lam := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s' _ => ?_
    ring
  rw [hsum]
  field_simp [hne]
  linarith

private lemma eq_stratVal_of_eq_qVal (G : Game S) (π : JointPos G) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {v : S → ℝ}
    (hv : ∀ s, qVal G lam v s (π s) = v s) :
    v = stratVal G π lam := by
  have hdiff : ∀ s, (v - stratVal G π lam) s =
      lam * ∑ s' : S, transProb G s (π s) s' * (v - stratVal G π lam) s' := by
    intro s
    simp only [Pi.sub_apply]
    have h1 := hv s
    have h2 := stratVal_eq_qVal G π hlam0 hlam1 s
    unfold qVal at h1 h2
    have hsum : ∑ s' : S, transProb G s (π s) s' * (v s' - stratVal G π lam s') =
        (∑ s' : S, transProb G s (π s) s' * v s') -
        (∑ s' : S, transProb G s (π s) s' * stratVal G π lam s') := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s' _ => by ring
    rw [hsum]
    linarith
  exact sub_eq_zero.mp (linear_system_unique G π hlam0 hlam1 hdiff)

/-- Polynomial whose nonnegativity on `(0, 1)` encodes Bellman optimality of `π` at `(s, a)`. -/
private noncomputable def bellmanPoly (G : Game S) (π : JointPos G)
    (s : S) (a : Fin (G.moves s).length) : Polynomial ℝ :=
  let diff := numPoly G π s
    - detPoly G π * Polynomial.C (immReward G s a)
    - Polynomial.X * ∑ s' : S, Polynomial.C (transProb G s a s') * numPoly G π s'
  match G.owner s with
  | .p1 => diff
  | .p2 => -diff

private lemma bellmanPoly_eval_eq (G : Game S) (π : JointPos G) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (s : S) (a : Fin (G.moves s).length) :
    (bellmanPoly G π s a).eval lam =
      (detPoly G π).eval lam *
        match G.owner s with
        | .p1 => stratVal G π lam s - qVal G lam (stratVal G π lam) s a
        | .p2 => qVal G lam (stratVal G π lam) s a - stratVal G π lam s := by
  have hne : (detPoly G π).eval lam ≠ 0 := detPoly_eval_ne_zero G π hlam0 hlam1
  unfold bellmanPoly stratVal qVal
  have hsum : ∑ s' : S, transProb G s a s' * ((numPoly G π s').eval lam / (detPoly G π).eval lam) =
      (∑ s' : S, transProb G s a s' * (numPoly G π s').eval lam) / (detPoly G π).eval lam := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s' _ => by ring
  cases G.owner s with
  | p1 =>
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_finsetSum]
    rw [hsum]
    field_simp [hne]
    ring
  | p2 =>
    simp only [Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_finsetSum]
    rw [hsum]
    field_simp [hne]
    ring

private lemma poly_no_roots_near_one (p : Polynomial ℝ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ (p = 0 ∨ ∀ x ∈ Set.Ioo δ 1, p.eval x ≠ 0) := by
  classical
  by_cases hp : p = 0
  · exact ⟨0, le_rfl, zero_lt_one, Or.inl hp⟩
  · let R : Finset ℝ := p.roots.toFinset.filter (fun r => r < 1)
    by_cases hR : R.Nonempty
    · refine ⟨max 0 (R.max' hR), le_max_left _ _, ?_, Or.inr ?_⟩
      · exact max_lt zero_lt_one ((Finset.mem_filter.mp (Finset.max'_mem R hR)).2)
      · intro x hx hev
        have hx_root : x ∈ p.roots := (Polynomial.mem_roots hp).mpr hev
        have hx_R : x ∈ R := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx_root, hx.2⟩
        have hle : x ≤ R.max' hR := Finset.le_max' R x hx_R
        have hgt : R.max' hR < x := lt_of_le_of_lt (le_max_right _ _) hx.1
        linarith
    · refine ⟨0, le_rfl, zero_lt_one, Or.inr ?_⟩
      intro x hx hev
      have hx_root : x ∈ p.roots := (Polynomial.mem_roots hp).mpr hev
      have hx_R : x ∈ R := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx_root, hx.2⟩
      exact hR ⟨x, hx_R⟩

private lemma poly_nonneg_on_Ioo_of_point {p : Polynomial ℝ} {δ x₀ : ℝ}
    (hno : p = 0 ∨ ∀ x ∈ Set.Ioo δ 1, p.eval x ≠ 0)
    (hx₀ : x₀ ∈ Set.Ioo δ 1) (hge : 0 ≤ p.eval x₀) :
    ∀ x ∈ Set.Ioo δ 1, 0 ≤ p.eval x := by
  rcases hno with rfl | hne
  · intro x _; simp
  · intro x hx
    by_contra hlt
    push Not at hlt
    have hx₀_pos : 0 < p.eval x₀ := lt_of_le_of_ne hge (Ne.symm (hne x₀ hx₀))
    rcases le_total x x₀ with hle | hle
    · have hcont : ContinuousOn (fun t => p.eval t) (Set.Icc x x₀) := p.continuous.continuousOn
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hle hcont ⟨le_of_lt hlt, le_of_lt hx₀_pos⟩
      have hc_mem : c ∈ Set.Ioo δ 1 :=
        ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hx₀.2⟩
      exact hne c hc_mem hce
    · have hcont : ContinuousOn (fun t => p.eval t) (Set.Icc x₀ x) := p.continuous.continuousOn
      obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hle hcont ⟨le_of_lt hlt, le_of_lt hx₀_pos⟩
      have hc_mem : c ∈ Set.Ioo δ 1 :=
        ⟨lt_of_lt_of_le hx₀.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩
      exact hne c hc_mem hce

/-- Existence of a Blackwell-optimal joint positional strategy `πStar`: optimal for all discount
factors `lam ∈ (lam₀, 1)`. -/
private lemma exists_blackwell_optimal (G : Game S) :
    ∃ (lam₀ : ℝ) (πStar : JointPos G),
      0 ≤ lam₀ ∧ lam₀ < 1 ∧
      ∀ lam ∈ Set.Ioo lam₀ 1,
        (∀ s, stratVal G πStar lam s = qVal G lam (stratVal G πStar lam) s (πStar s)) ∧
        (∀ s, G.owner s = .p1 → ∀ a, qVal G lam (stratVal G πStar lam) s a ≤ stratVal G πStar lam s) ∧
        (∀ s, G.owner s = .p2 → ∀ a, stratVal G πStar lam s ≤ qVal G lam (stratVal G πStar lam) s a) := by
  classical
  let Idx := Σ (_ : JointPos G) (s : S), Fin (G.moves s).length
  have hfin : Fintype Idx := inferInstance
  have hpoly : ∀ i : Idx, ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      (bellmanPoly G i.1 i.2.1 i.2.2 = 0 ∨
        ∀ x ∈ Set.Ioo δ 1, (bellmanPoly G i.1 i.2.1 i.2.2).eval x ≠ 0) :=
    fun i => poly_no_roots_near_one (bellmanPoly G i.1 i.2.1 i.2.2)
  choose δ hδ0 hδ1 hδno using hpoly
  let lam₀ : ℝ := Finset.univ.sup' (by
    have hπ : JointPos G := fun s => ⟨0, action_length_pos G s⟩
    exact ⟨⟨hπ, G.init, ⟨0, action_length_pos G G.init⟩⟩, Finset.mem_univ _⟩) δ
  have hlam₀0 : 0 ≤ lam₀ := by
    have hπ : JointPos G := fun s => ⟨0, action_length_pos G s⟩
    let i0 : Idx := ⟨hπ, G.init, ⟨0, action_length_pos G G.init⟩⟩
    exact le_trans (hδ0 i0) (Finset.le_sup' δ (Finset.mem_univ i0))
  have hlam₀1 : lam₀ < 1 := by
    refine (Finset.sup'_lt_iff _).mpr fun i _ => hδ1 i
  let lam₁ : ℝ := (lam₀ + 1) / 2
  have hlam₁_mem : lam₁ ∈ Set.Ioo lam₀ 1 := ⟨by dsimp [lam₁]; linarith, by dsimp [lam₁]; linarith⟩
  have hlam₁0 : 0 ≤ lam₁ := le_of_lt (lt_of_le_of_lt hlam₀0 hlam₁_mem.1)
  have hlam₁1 : lam₁ < 1 := hlam₁_mem.2
  obtain ⟨v₁, πStar, hv₁_eq, hv₁_p1, hv₁_p2⟩ := exists_discounted_bellman_opt G hlam₁0 hlam₁1
  have hv₁_str : v₁ = stratVal G πStar lam₁ := eq_stratVal_of_eq_qVal G πStar hlam₁0 hlam₁1 hv₁_eq
  refine ⟨lam₀, πStar, hlam₀0, hlam₀1, ?_⟩
  intro lam hlam_mem
  have hlam0 : 0 ≤ lam := le_of_lt (lt_of_le_of_lt hlam₀0 hlam_mem.1)
  have hlam1 : lam < 1 := hlam_mem.2
  have hbell_nonneg : ∀ (s : S) (a : Fin (G.moves s).length),
      0 ≤ (bellmanPoly G πStar s a).eval lam := by
    intro s a
    let i : Idx := ⟨πStar, s, a⟩
    have hδ_le : δ i ≤ lam₀ := Finset.le_sup' δ (Finset.mem_univ i)
    have hlam₁_i : lam₁ ∈ Set.Ioo (δ i) 1 := ⟨lt_of_le_of_lt hδ_le hlam₁_mem.1, hlam₁_mem.2⟩
    have hlam_i : lam ∈ Set.Ioo (δ i) 1 := ⟨lt_of_le_of_lt hδ_le hlam_mem.1, hlam_mem.2⟩
    have hge₁ : 0 ≤ (bellmanPoly G πStar s a).eval lam₁ := by
      rw [bellmanPoly_eval_eq G πStar hlam₁0 hlam₁1 s a]
      have hpos₁ : 0 < (detPoly G πStar).eval lam₁ := detPoly_eval_pos G πStar hlam₁0 hlam₁1
      refine mul_nonneg (le_of_lt hpos₁) ?_
      cases hown : G.owner s with
      | p1 =>
        have := hv₁_p1 s hown a
        rw [hv₁_str] at this
        linarith
      | p2 =>
        have := hv₁_p2 s hown a
        rw [hv₁_str] at this
        linarith
    exact poly_nonneg_on_Ioo_of_point (hδno i) hlam₁_i hge₁ lam hlam_i
  refine ⟨fun s => stratVal_eq_qVal G πStar hlam0 hlam1 s, ?_, ?_⟩
  · intro s hown a
    have hge := hbell_nonneg s a
    rw [bellmanPoly_eval_eq G πStar hlam0 hlam1 s a, hown] at hge
    have hpos : 0 < (detPoly G πStar).eval lam := detPoly_eval_pos G πStar hlam0 hlam1
    have hsub : 0 ≤ stratVal G πStar lam s - qVal G lam (stratVal G πStar lam) s a :=
      nonneg_of_mul_nonneg_right hge hpos
    linarith
  · intro s hown a
    have hge := hbell_nonneg s a
    rw [bellmanPoly_eval_eq G πStar hlam0 hlam1 s a, hown] at hge
    have hpos : 0 < (detPoly G πStar).eval lam := detPoly_eval_pos G πStar hlam0 hlam1
    have hsub : 0 ≤ qVal G lam (stratVal G πStar lam) s a - stratVal G πStar lam s :=
      nonneg_of_mul_nonneg_right hge hpos
    linarith

end Blackwell

section PlayEvaluation

variable {S : Type*} [Fintype S]

/-- Extract the P1 positional strategy from a joint positional strategy. -/
private def toPosP1 {G : Game S} (π : JointPos G) : PositionalStrategy G .p1 :=
  fun {s} _ => π s

/-- Extract the P2 positional strategy from a joint positional strategy. -/
private def toPosP2 {G : Game S} (π : JointPos G) : PositionalStrategy G .p2 :=
  fun {s} _ => π s

private lemma pmf_bind_support_finite {α β : Type*} {p : PMF α} {q : α → PMF β}
    (hp : p.support.Finite) (hq : ∀ a ∈ p.support, (q a).support.Finite) :
    (p.bind q).support.Finite := by
  have hsub : (p.bind q).support ⊆ ⋃ a ∈ p.support, (q a).support := by
    intro b hb
    rw [PMF.mem_support_iff, PMF.bind_apply] at hb
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    apply hb
    refine ENNReal.tsum_eq_zero.mpr fun a => ?_
    by_cases ha : a ∈ p.support
    · have hqb : q a b = 0 := by
        by_contra hne
        exact hnot a ha (by rwa [PMF.mem_support_iff])
      simp [hqb]
    · have hpa : p a = 0 := by
        by_contra hne
        exact ha (by rwa [PMF.mem_support_iff])
      simp [hpa]
  exact (hp.biUnion hq).subset hsub

private lemma stepDist_support_finite (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    (x : PlayState G) : (stepDist G σ τ x).support.Finite := by
  cases x with
  | p1Win =>
    simp [stepDist]
  | p2Win =>
    simp [stepDist]
  | active s h =>
    have hout : Finite (Outcome S) := Finite.of_equiv _ (outcomeEquiv S).symm
    dsimp only [stepDist]
    split
    · refine pmf_bind_support_finite (Set.toFinite _) fun a _ => ?_
      refine pmf_bind_support_finite (Set.toFinite _) fun o _ => ?_
      cases o <;> simp
    · refine pmf_bind_support_finite (Set.toFinite _) fun a _ => ?_
      refine pmf_bind_support_finite (Set.toFinite _) fun o _ => ?_
      cases o <;> simp

private lemma playDist_support_finite (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2) :
    ∀ n : ℕ, (playDist G σ τ n).support.Finite
  | 0 => by simp [playDist]
  | n + 1 =>
    pmf_bind_support_finite (playDist_support_finite G σ τ n)
      fun x _ => stepDist_support_finite G σ τ x

private lemma pmf_tsum_toReal_mul_eq_finset {α : Type*} (p : PMF α) (f : α → ℝ)
    (F : Finset α) (hF : p.support ⊆ (F : Set α)) :
    ∑' x : α, (p x).toReal * f x = ∑ x ∈ F, (p x).toReal * f x := by
  refine tsum_eq_sum fun x hx => ?_
  have hpx : p x = 0 := by
    by_contra hne
    exact hx (hF (by rwa [PMF.mem_support_iff]))
  simp [hpx]

private lemma pmf_bind_apply_toReal {α β : Type*} (p : PMF α) (q : α → PMF β)
    (hp : p.support.Finite) (b : β) :
    ((p.bind q) b).toReal = ∑' a : α, (p a).toReal * (q a b).toReal := by
  rw [PMF.bind_apply]
  have hF : p.support ⊆ (hp.toFinset : Set α) := by intro a ha; exact hp.mem_toFinset.mpr ha
  have h1 : (∑' a : α, p a * q a b) = ∑ a ∈ hp.toFinset, p a * q a b := by
    refine tsum_eq_sum fun a ha => ?_
    have hpa : p a = 0 := by
      by_contra hne
      exact ha (hF (by rwa [PMF.mem_support_iff]))
    simp [hpa]
  have h2 : (∑' a : α, (p a).toReal * (q a b).toReal) =
      ∑ a ∈ hp.toFinset, (p a).toReal * (q a b).toReal := by
    refine tsum_eq_sum fun a ha => ?_
    have hpa : p a = 0 := by
      by_contra hne
      exact ha (hF (by rwa [PMF.mem_support_iff]))
    simp [hpa]
  rw [h1, h2, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
  · intro a _
    exact ENNReal.mul_ne_top (pmf_ne_top p a) (pmf_ne_top (q a) b)

private lemma pmf_bind_expectation {α β : Type*} (p : PMF α) (q : α → PMF β)
    (hp : p.support.Finite) (hq : ∀ a ∈ p.support, (q a).support.Finite) (f : β → ℝ) :
    ∑' b : β, ((p.bind q) b).toReal * f b =
      ∑' a : α, (p a).toReal * ∑' b : β, (q a b).toReal * f b := by
  classical
  have hpb := pmf_bind_support_finite hp hq
  let A : Finset α := hp.toFinset
  let B : Finset β := hpb.toFinset ∪ A.biUnion (fun a => if ha : a ∈ p.support then (hq a ha).toFinset else ∅)
  have hA : p.support ⊆ (A : Set α) := fun a ha => hp.mem_toFinset.mpr ha
  have hB : (p.bind q).support ⊆ (B : Set β) := fun b hb =>
    Finset.mem_union_left _ (hpb.mem_toFinset.mpr hb)
  have hBq : ∀ a ∈ A, (q a).support ⊆ (B : Set β) := by
    intro a ha b hb
    have hap : a ∈ p.support := hp.mem_toFinset.mp ha
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩)
    simp [hap, (hq a hap).mem_toFinset.mpr hb]
  rw [pmf_tsum_toReal_mul_eq_finset (p.bind q) f B hB]
  rw [pmf_tsum_toReal_mul_eq_finset p (fun a => ∑' b : β, (q a b).toReal * f b) A hA]
  calc ∑ b ∈ B, ((p.bind q) b).toReal * f b
      = ∑ b ∈ B, (∑ a ∈ A, (p a).toReal * (q a b).toReal) * f b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [pmf_bind_apply_toReal p q hp b]
        congr 1
        refine tsum_eq_sum fun a ha => ?_
        have hpa : p a = 0 := by
          by_contra hne
          exact ha (hA (by rwa [PMF.mem_support_iff]))
        simp [hpa]
    _ = ∑ b ∈ B, ∑ a ∈ A, (p a).toReal * ((q a b).toReal * f b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a ∈ A, ∑ b ∈ B, (p a).toReal * ((q a b).toReal * f b) := Finset.sum_comm
    _ = ∑ a ∈ A, (p a).toReal * ∑ b ∈ B, (q a b).toReal * f b := by
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ a ∈ A, (p a).toReal * ∑' b : β, (q a b).toReal * f b := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [pmf_tsum_toReal_mul_eq_finset (q a) f B (hBq a ha)]

private lemma pmf_pure_expectation {α : Type*} (a : α) (f : α → ℝ) :
    ∑' x : α, ((PMF.pure a) x).toReal * f x = f a := by
  classical
  have hsub : (PMF.pure a).support ⊆ ({a} : Finset α) := by simp
  rw [pmf_tsum_toReal_mul_eq_finset (PMF.pure a) f {a} hsub]
  simp

private lemma pmf_pure_finset_expectation {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    ∑ x : α, ((PMF.pure a) x).toReal * f x = f a := by
  have h := pmf_pure_expectation a f
  rwa [tsum_fintype] at h

private def scoreFun {G : Game S} : PlayState G → ℝ
  | .p1Win => 1
  | .p2Win => -1
  | .active _ _ => 0

private def activePot {G : Game S} (v : S → ℝ) : PlayState G → ℝ
  | .p1Win => 0
  | .p2Win => 0
  | .active s _ => v s

omit [Fintype S] in
private lemma playDist_score_expectation (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    (n : ℕ) :
    ∑' x : PlayState G, (playDist G σ τ n x).toReal * scoreFun x =
      (playDist G σ τ n .p1Win).toReal - (playDist G σ τ n .p2Win).toReal := by
  classical
  let F : Finset (PlayState G) := {.p1Win, .p2Win}
  have h : ∑' x : PlayState G, (playDist G σ τ n x).toReal * scoreFun x =
      ∑ x ∈ F, (playDist G σ τ n x).toReal * scoreFun x := by
    refine tsum_eq_sum fun x hx => ?_
    cases x with
    | p1Win => exact absurd (by simp [F]) hx
    | p2Win => exact absurd (by simp [F]) hx
    | active _ _ => simp [scoreFun]
  rw [h]
  simp [F, scoreFun]
  ring

omit [Fintype S] in
private lemma stepDist_p1Win_ge (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2) (n : ℕ) :
    playDist G σ τ n .p1Win ≤ playDist G σ τ (n + 1) .p1Win := by
  change playDist G σ τ n .p1Win ≤ ((playDist G σ τ n).bind (stepDist G σ τ)) .p1Win
  rw [PMF.bind_apply]
  calc playDist G σ τ n .p1Win
      = playDist G σ τ n .p1Win * stepDist G σ τ .p1Win .p1Win := by simp [stepDist]
    _ ≤ ∑' x : PlayState G, playDist G σ τ n x * stepDist G σ τ x .p1Win :=
        ENNReal.le_tsum PlayState.p1Win

omit [Fintype S] in
private lemma stepDist_p2Win_ge (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2) (n : ℕ) :
    playDist G σ τ n .p2Win ≤ playDist G σ τ (n + 1) .p2Win := by
  change playDist G σ τ n .p2Win ≤ ((playDist G σ τ n).bind (stepDist G σ τ)) .p2Win
  rw [PMF.bind_apply]
  calc playDist G σ τ n .p2Win
      = playDist G σ τ n .p2Win * stepDist G σ τ .p2Win .p2Win := by simp [stepDist]
    _ ≤ ∑' x : PlayState G, playDist G σ τ n x * stepDist G σ τ x .p2Win :=
        ENNReal.le_tsum PlayState.p2Win

private lemma outcome_bind_expectation (G : Game S) (lam : ℝ) (v : S → ℝ)
    (s : S) (h : History G s) (a : Fin (G.moves s).length) :
    (G.owner s = .p1 →
      ∑' y : PlayState G,
        (((G.moves s)[a].bind fun
          | .state s' => PMF.pure (PlayState.active s' (.step h a s'))
          | .plusOne => PMF.pure PlayState.p1Win
          | .minusOne => PMF.pure PlayState.p2Win) y).toReal * (scoreFun y + lam * activePot v y) =
        qVal G lam v s a) ∧
    (G.owner s = .p2 →
      ∑' y : PlayState G,
        (((G.moves s)[a].bind fun
          | .state s' => PMF.pure (PlayState.active s' (.step h a s'))
          | .plusOne => PMF.pure PlayState.p2Win
          | .minusOne => PMF.pure PlayState.p1Win) y).toReal * (scoreFun y + lam * activePot v y) =
        qVal G lam v s a) := by
  have hout : Finite (Outcome S) := Finite.of_equiv _ (outcomeEquiv S).symm
  constructor
  · intro hown
    rw [pmf_bind_expectation _ _ (Set.toFinite _) (fun o _ => by cases o <;> simp)]
    have hinner : ∀ o : Outcome S,
        ∑' y : PlayState G,
          ((match o with
            | .state s' => PMF.pure (PlayState.active s' (.step h a s'))
            | .plusOne => PMF.pure PlayState.p1Win
            | .minusOne => PMF.pure PlayState.p2Win) y).toReal * (scoreFun y + lam * activePot v y) =
          match o with
          | .state s' => lam * v s'
          | .plusOne => 1
          | .minusOne => -1 := by
      intro o
      cases o with
      | state s' =>
        rw [pmf_pure_expectation]
        simp [scoreFun, activePot]
      | plusOne =>
        rw [pmf_pure_expectation]
        simp [scoreFun, activePot]
      | minusOne =>
        rw [pmf_pure_expectation]
        simp [scoreFun, activePot]
    simp_rw [hinner]
    have heq := ((outcomeEquiv S).symm.tsum_eq (fun o : Outcome S =>
      ((G.moves s)[a] o).toReal *
        match o with
        | .state s' => lam * v s'
        | .plusOne => 1
        | .minusOne => -1)).symm
    rw [heq, tsum_fintype, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [outcomeEquiv, Equiv.coe_fn_symm_mk]
    unfold qVal immReward transProb
    rw [hown, Finset.mul_sum]
    have hsum : ∑ s' : S, ((G.moves s)[a] (.state s')).toReal * (lam * v s') =
        ∑ s' : S, lam * (((G.moves s)[a] (.state s')).toReal * v s') :=
      Finset.sum_congr rfl fun s' _ => by ring
    rw [hsum]
    ring
  · intro hown
    rw [pmf_bind_expectation _ _ (Set.toFinite _) (fun o _ => by cases o <;> simp)]
    have hinner : ∀ o : Outcome S,
        ∑' y : PlayState G,
          ((match o with
            | .state s' => PMF.pure (PlayState.active s' (.step h a s'))
            | .plusOne => PMF.pure PlayState.p2Win
            | .minusOne => PMF.pure PlayState.p1Win) y).toReal * (scoreFun y + lam * activePot v y) =
          match o with
          | .state s' => lam * v s'
          | .plusOne => -1
          | .minusOne => 1 := by
      intro o
      cases o with
      | state s' =>
        rw [pmf_pure_expectation]
        simp [scoreFun, activePot]
      | plusOne =>
        rw [pmf_pure_expectation]
        simp [scoreFun, activePot]
      | minusOne =>
        rw [pmf_pure_expectation]
        simp [scoreFun, activePot]
    simp_rw [hinner]
    have heq := ((outcomeEquiv S).symm.tsum_eq (fun o : Outcome S =>
      ((G.moves s)[a] o).toReal *
        match o with
        | .state s' => lam * v s'
        | .plusOne => -1
        | .minusOne => 1)).symm
    rw [heq, tsum_fintype, Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [outcomeEquiv, Equiv.coe_fn_symm_mk]
    unfold qVal immReward transProb
    rw [hown, Finset.mul_sum]
    have hsum : ∑ s' : S, ((G.moves s)[a] (.state s')).toReal * (lam * v s') =
        ∑ s' : S, lam * (((G.moves s)[a] (.state s')).toReal * v s') :=
      Finset.sum_congr rfl fun s' _ => by ring
    rw [hsum]
    ring

private lemma stepDist_potential_ge (G : Game S) (lam : ℝ) (v : S → ℝ)
    (σ : Strategy G .p1) (τ : Strategy G .p2)
    (h1 : ∀ (s : S) (hown : G.owner s = .p1) (h : History G s),
      v s ≤ ∑ a : Fin (G.moves s).length, (σ hown h a).toReal * qVal G lam v s a)
    (h2 : ∀ (s : S) (hown : G.owner s = .p2) (h : History G s),
      v s ≤ ∑ a : Fin (G.moves s).length, (τ hown h a).toReal * qVal G lam v s a)
    (x : PlayState G) :
    scoreFun x + activePot v x ≤
      ∑' y : PlayState G, (stepDist G σ τ x y).toReal * (scoreFun y + lam * activePot v y) := by
  have hout : Finite (Outcome S) := Finite.of_equiv _ (outcomeEquiv S).symm
  cases x with
  | p1Win =>
    simp only [stepDist, scoreFun, activePot, add_zero]
    rw [pmf_pure_expectation]
    simp
  | p2Win =>
    simp only [stepDist, scoreFun, activePot, add_zero]
    rw [pmf_pure_expectation]
    simp
  | active s h =>
    simp only [scoreFun, activePot, zero_add]
    dsimp only [stepDist]
    split
    · rename_i hown
      rw [pmf_bind_expectation _ _ (Set.toFinite _)
        (fun a _ => pmf_bind_support_finite (Set.toFinite _) (fun o _ => by cases o <;> simp))]
      rw [tsum_fintype]
      refine le_trans (h1 s hown h) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      exact ((outcome_bind_expectation G lam v s h a).1 hown).symm
    · rename_i hown
      rw [pmf_bind_expectation _ _ (Set.toFinite _)
        (fun a _ => pmf_bind_support_finite (Set.toFinite _) (fun o _ => by cases o <;> simp))]
      rw [tsum_fintype]
      refine le_trans (h2 s hown h) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      exact ((outcome_bind_expectation G lam v s h a).2 hown).symm

private lemma stepDist_potential_le (G : Game S) (lam : ℝ) (v : S → ℝ)
    (σ : Strategy G .p1) (τ : Strategy G .p2)
    (h1 : ∀ (s : S) (hown : G.owner s = .p1) (h : History G s),
      ∑ a : Fin (G.moves s).length, (σ hown h a).toReal * qVal G lam v s a ≤ v s)
    (h2 : ∀ (s : S) (hown : G.owner s = .p2) (h : History G s),
      ∑ a : Fin (G.moves s).length, (τ hown h a).toReal * qVal G lam v s a ≤ v s)
    (x : PlayState G) :
    ∑' y : PlayState G, (stepDist G σ τ x y).toReal * (scoreFun y + lam * activePot v y) ≤
      scoreFun x + activePot v x := by
  have hout : Finite (Outcome S) := Finite.of_equiv _ (outcomeEquiv S).symm
  cases x with
  | p1Win =>
    simp only [stepDist, scoreFun, activePot, add_zero]
    rw [pmf_pure_expectation]
    simp
  | p2Win =>
    simp only [stepDist, scoreFun, activePot, add_zero]
    rw [pmf_pure_expectation]
    simp
  | active s h =>
    simp only [scoreFun, activePot, zero_add]
    dsimp only [stepDist]
    split
    · rename_i hown
      rw [pmf_bind_expectation _ _ (Set.toFinite _)
        (fun a _ => pmf_bind_support_finite (Set.toFinite _) (fun o _ => by cases o <;> simp))]
      rw [tsum_fintype]
      refine le_trans (le_of_eq ?_) (h1 s hown h)
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      exact (outcome_bind_expectation G lam v s h a).1 hown
    · rename_i hown
      rw [pmf_bind_expectation _ _ (Set.toFinite _)
        (fun a _ => pmf_bind_support_finite (Set.toFinite _) (fun o _ => by cases o <;> simp))]
      rw [tsum_fintype]
      refine le_trans (le_of_eq ?_) (h2 s hown h)
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      exact (outcome_bind_expectation G lam v s h a).2 hown

/-- Expected value of `activePot v` after `n` steps of play. -/
private noncomputable def activeVal (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    (v : S → ℝ) (n : ℕ) : ℝ :=
  ∑' x : PlayState G, (playDist G σ τ n x).toReal * activePot v x

/-- Net score increment at step `n`: `P(P1 wins at step n) - P(P2 wins at step n)`. -/
private noncomputable def stepScore (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    (n : ℕ) : ℝ :=
  ((playDist G σ τ (n + 1) .p1Win).toReal - (playDist G σ τ n .p1Win).toReal) -
  ((playDist G σ τ (n + 1) .p2Win).toReal - (playDist G σ τ n .p2Win).toReal)

omit [Fintype S] in
private lemma activeVal_zero (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2) (v : S → ℝ) :
    activeVal G σ τ v 0 = v G.init := by
  unfold activeVal playDist
  rw [pmf_pure_expectation]
  rfl

private lemma abs_activeVal_le_one (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    (v : S → ℝ) (hv : ∀ s, |v s| ≤ 1) (n : ℕ) :
    |activeVal G σ τ v n| ≤ 1 := by
  classical
  have hfin := playDist_support_finite G σ τ n
  let F := hfin.toFinset
  have hF : (playDist G σ τ n).support ⊆ (F : Set (PlayState G)) :=
    fun x hx => hfin.mem_toFinset.mpr hx
  unfold activeVal
  rw [pmf_tsum_toReal_mul_eq_finset (playDist G σ τ n) (activePot v) F hF]
  calc |∑ x ∈ F, (playDist G σ τ n x).toReal * activePot v x|
      ≤ ∑ x ∈ F, |(playDist G σ τ n x).toReal * activePot v x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ F, (playDist G σ τ n x).toReal * |activePot v x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x ∈ F, (playDist G σ τ n x).toReal * 1 := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        cases x with
        | p1Win => simp [activePot]
        | p2Win => simp [activePot]
        | active s _ => exact hv s
    _ = ∑ x ∈ F, (playDist G σ τ n x).toReal := by simp
    _ = 1 := by
        have h1 : (∑ x ∈ F, playDist G σ τ n x) = 1 := by
          rw [← (playDist G σ τ n).tsum_coe]
          symm
          refine tsum_eq_sum fun x hx => ?_
          by_contra hne
          exact hx (hF (by rwa [PMF.mem_support_iff]))
        have h2 := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun x _ => pmf_ne_top _ x)] at h2
        exact h2

private lemma playDist_step_expectation_decomp (G : Game S) (σ : Strategy G .p1)
    (τ : Strategy G .p2) (lam : ℝ) (v : S → ℝ) (n : ℕ) :
    ∑' y : PlayState G, (playDist G σ τ (n + 1) y).toReal * (scoreFun y + lam * activePot v y) =
      ((playDist G σ τ (n + 1) .p1Win).toReal - (playDist G σ τ (n + 1) .p2Win).toReal) +
        lam * activeVal G σ τ v (n + 1) := by
  classical
  have hfin := playDist_support_finite G σ τ (n + 1)
  let F := hfin.toFinset
  have hF : (playDist G σ τ (n + 1)).support ⊆ (F : Set (PlayState G)) :=
    fun x hx => hfin.mem_toFinset.mpr hx
  rw [pmf_tsum_toReal_mul_eq_finset _ _ F hF]
  have hsplit : ∑ y ∈ F, (playDist G σ τ (n + 1) y).toReal * (scoreFun y + lam * activePot v y) =
      (∑ y ∈ F, (playDist G σ τ (n + 1) y).toReal * scoreFun y) +
      lam * (∑ y ∈ F, (playDist G σ τ (n + 1) y).toReal * activePot v y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hsplit]
  rw [← pmf_tsum_toReal_mul_eq_finset _ scoreFun F hF, playDist_score_expectation]
  rw [← pmf_tsum_toReal_mul_eq_finset _ (activePot v) F hF]
  rfl

private lemma step_ineq_ge (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    (lam : ℝ) (v : S → ℝ)
    (hstep : ∀ x : PlayState G, scoreFun x + activePot v x ≤
      ∑' y : PlayState G, (stepDist G σ τ x y).toReal * (scoreFun y + lam * activePot v y))
    (n : ℕ) :
    activeVal G σ τ v n ≤ stepScore G σ τ n + lam * activeVal G σ τ v (n + 1) := by
  classical
  have hfin := playDist_support_finite G σ τ n
  let F := hfin.toFinset
  have hF : (playDist G σ τ n).support ⊆ (F : Set (PlayState G)) :=
    fun x hx => hfin.mem_toFinset.mpr hx
  have hbind := pmf_bind_expectation (playDist G σ τ n) (stepDist G σ τ) hfin
    (fun x _ => stepDist_support_finite G σ τ x) (fun y => scoreFun y + lam * activePot v y)
  change ∑' y : PlayState G, (playDist G σ τ (n + 1) y).toReal * (scoreFun y + lam * activePot v y) =
      ∑' x : PlayState G, (playDist G σ τ n x).toReal *
        ∑' y : PlayState G, (stepDist G σ τ x y).toReal * (scoreFun y + lam * activePot v y) at hbind
  rw [playDist_step_expectation_decomp] at hbind
  have hle : ∑' x : PlayState G, (playDist G σ τ n x).toReal * (scoreFun x + activePot v x) ≤
      ∑' x : PlayState G, (playDist G σ τ n x).toReal *
        ∑' y : PlayState G, (stepDist G σ τ x y).toReal * (scoreFun y + lam * activePot v y) := by
    rw [pmf_tsum_toReal_mul_eq_finset _ _ F hF, pmf_tsum_toReal_mul_eq_finset _ _ F hF]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) ENNReal.toReal_nonneg
  have hlhs : ∑' x : PlayState G, (playDist G σ τ n x).toReal * (scoreFun x + activePot v x) =
      ((playDist G σ τ n .p1Win).toReal - (playDist G σ τ n .p2Win).toReal) +
        activeVal G σ τ v n := by
    rw [pmf_tsum_toReal_mul_eq_finset _ _ F hF]
    have hsp : ∑ x ∈ F, (playDist G σ τ n x).toReal * (scoreFun x + activePot v x) =
        (∑ x ∈ F, (playDist G σ τ n x).toReal * scoreFun x) +
        (∑ x ∈ F, (playDist G σ τ n x).toReal * activePot v x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsp, ← pmf_tsum_toReal_mul_eq_finset _ scoreFun F hF, playDist_score_expectation,
      ← pmf_tsum_toReal_mul_eq_finset _ (activePot v) F hF]
    rfl
  rw [hlhs, ← hbind] at hle
  unfold stepScore
  linarith

private lemma step_ineq_le (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    (lam : ℝ) (v : S → ℝ)
    (hstep : ∀ x : PlayState G,
      ∑' y : PlayState G, (stepDist G σ τ x y).toReal * (scoreFun y + lam * activePot v y) ≤
      scoreFun x + activePot v x)
    (n : ℕ) :
    stepScore G σ τ n + lam * activeVal G σ τ v (n + 1) ≤ activeVal G σ τ v n := by
  classical
  have hfin := playDist_support_finite G σ τ n
  let F := hfin.toFinset
  have hF : (playDist G σ τ n).support ⊆ (F : Set (PlayState G)) :=
    fun x hx => hfin.mem_toFinset.mpr hx
  have hbind := pmf_bind_expectation (playDist G σ τ n) (stepDist G σ τ) hfin
    (fun x _ => stepDist_support_finite G σ τ x) (fun y => scoreFun y + lam * activePot v y)
  change ∑' y : PlayState G, (playDist G σ τ (n + 1) y).toReal * (scoreFun y + lam * activePot v y) =
      ∑' x : PlayState G, (playDist G σ τ n x).toReal *
        ∑' y : PlayState G, (stepDist G σ τ x y).toReal * (scoreFun y + lam * activePot v y) at hbind
  rw [playDist_step_expectation_decomp] at hbind
  have hle : ∑' x : PlayState G, (playDist G σ τ n x).toReal *
        ∑' y : PlayState G, (stepDist G σ τ x y).toReal * (scoreFun y + lam * activePot v y) ≤
      ∑' x : PlayState G, (playDist G σ τ n x).toReal * (scoreFun x + activePot v x) := by
    rw [pmf_tsum_toReal_mul_eq_finset _ _ F hF, pmf_tsum_toReal_mul_eq_finset _ _ F hF]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) ENNReal.toReal_nonneg
  have hrhs : ∑' x : PlayState G, (playDist G σ τ n x).toReal * (scoreFun x + activePot v x) =
      ((playDist G σ τ n .p1Win).toReal - (playDist G σ τ n .p2Win).toReal) +
        activeVal G σ τ v n := by
    rw [pmf_tsum_toReal_mul_eq_finset _ _ F hF]
    have hsp : ∑ x ∈ F, (playDist G σ τ n x).toReal * (scoreFun x + activePot v x) =
        (∑ x ∈ F, (playDist G σ τ n x).toReal * scoreFun x) +
        (∑ x ∈ F, (playDist G σ τ n x).toReal * activePot v x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsp, ← pmf_tsum_toReal_mul_eq_finset _ scoreFun F hF, playDist_score_expectation,
      ← pmf_tsum_toReal_mul_eq_finset _ (activePot v) F hF]
    rfl
  rw [hrhs, ← hbind] at hle
  unfold stepScore
  linarith

omit [Fintype S] in
private lemma finite_horizon_ge (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (v : S → ℝ)
    (hstep : ∀ n, activeVal G σ τ v n ≤ stepScore G σ τ n + lam * activeVal G σ τ v (n + 1)) :
    ∀ N : ℕ, v G.init ≤
      (∑ n ∈ Finset.range N, lam ^ n * stepScore G σ τ n) + lam ^ N * activeVal G σ τ v N
  | 0 => by simp [activeVal_zero]
  | N + 1 => by
    have ih := finite_horizon_ge G σ τ hlam0 v hstep N
    have hN := mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg hlam0 N)
    rw [Finset.sum_range_succ, pow_succ']
    linarith

omit [Fintype S] in
private lemma finite_horizon_le (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (v : S → ℝ)
    (hstep : ∀ n, stepScore G σ τ n + lam * activeVal G σ τ v (n + 1) ≤ activeVal G σ τ v n) :
    ∀ N : ℕ,
      (∑ n ∈ Finset.range N, lam ^ n * stepScore G σ τ n) + lam ^ N * activeVal G σ τ v N ≤
        v G.init
  | 0 => by simp [activeVal_zero]
  | N + 1 => by
    have ih := finite_horizon_le G σ τ hlam0 v hstep N
    have hN := mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg hlam0 N)
    rw [Finset.sum_range_succ, pow_succ']
    linarith

omit [Fintype S] in
private lemma winStep_nonneg (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2) (n : ℕ) :
    0 ≤ (playDist G σ τ (n + 1) .p1Win).toReal - (playDist G σ τ n .p1Win).toReal := by
  have h := ENNReal.toReal_mono (pmf_ne_top _ _) (stepDist_p1Win_ge G σ τ n)
  linarith

omit [Fintype S] in
private lemma loseStep_nonneg (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2) (n : ℕ) :
    0 ≤ (playDist G σ τ (n + 1) .p2Win).toReal - (playDist G σ τ n .p2Win).toReal := by
  have h := ENNReal.toReal_mono (pmf_ne_top _ _) (stepDist_p2Win_ge G σ τ n)
  linarith

omit [Fintype S] in
private lemma winStep_hasSum (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2) :
    HasSum (fun n => (playDist G σ τ (n + 1) .p1Win).toReal - (playDist G σ τ n .p1Win).toReal)
      (p1WinProb G σ τ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (winStep_nonneg G σ τ)]
  have htel : ∀ N : ℕ,
      ∑ n ∈ Finset.range N,
        ((playDist G σ τ (n + 1) .p1Win).toReal - (playDist G σ τ n .p1Win).toReal) =
      (playDist G σ τ N .p1Win).toReal := by
    intro N
    induction N with
    | zero => simp [playDist]
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  simp_rw [htel]
  have hmono : Monotone (fun N => playDist G σ τ N .p1Win) :=
    monotone_nat_of_le_succ (stepDist_p1Win_ge G σ τ)
  have htend_e : Filter.Tendsto (fun N => playDist G σ τ N .p1Win) Filter.atTop
      (nhds (⨆ N : ℕ, playDist G σ τ N .p1Win)) :=
    tendsto_atTop_iSup hmono
  have hsup_ne_top : (⨆ N : ℕ, playDist G σ τ N .p1Win) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun N => (playDist G σ τ N).coe_le_one _)
  exact (ENNReal.continuousAt_toReal hsup_ne_top).tendsto.comp htend_e

omit [Fintype S] in
private lemma loseStep_hasSum (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2) :
    HasSum (fun n => (playDist G σ τ (n + 1) .p2Win).toReal - (playDist G σ τ n .p2Win).toReal)
      (p2WinProb G σ τ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (loseStep_nonneg G σ τ)]
  have htel : ∀ N : ℕ,
      ∑ n ∈ Finset.range N,
        ((playDist G σ τ (n + 1) .p2Win).toReal - (playDist G σ τ n .p2Win).toReal) =
      (playDist G σ τ N .p2Win).toReal := by
    intro N
    induction N with
    | zero => simp [playDist]
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  simp_rw [htel]
  have hmono : Monotone (fun N => playDist G σ τ N .p2Win) :=
    monotone_nat_of_le_succ (stepDist_p2Win_ge G σ τ)
  have htend_e : Filter.Tendsto (fun N => playDist G σ τ N .p2Win) Filter.atTop
      (nhds (⨆ N : ℕ, playDist G σ τ N .p2Win)) :=
    tendsto_atTop_iSup hmono
  have hsup_ne_top : (⨆ N : ℕ, playDist G σ τ N .p2Win) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun N => (playDist G σ τ N).coe_le_one _)
  exact (ENNReal.continuousAt_toReal hsup_ne_top).tendsto.comp htend_e

omit [Fintype S] in
private lemma stepScore_hasSum (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2) :
    HasSum (stepScore G σ τ) (expectedScore G σ τ) :=
  (winStep_hasSum G σ τ).sub (loseStep_hasSum G σ τ)

omit [Fintype S] in
private lemma abs_stepScore_le_bound (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    (n : ℕ) :
    |stepScore G σ τ n| ≤
      ((playDist G σ τ (n + 1) .p1Win).toReal - (playDist G σ τ n .p1Win).toReal) +
      ((playDist G σ τ (n + 1) .p2Win).toReal - (playDist G σ τ n .p2Win).toReal) := by
  have hw := winStep_nonneg G σ τ n
  have hl := loseStep_nonneg G σ τ n
  unfold stepScore
  rw [abs_le]
  constructor <;> linarith

omit [Fintype S] in
private lemma stepScore_bound_summable (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2) :
    Summable fun n =>
      ((playDist G σ τ (n + 1) .p1Win).toReal - (playDist G σ τ n .p1Win).toReal) +
      ((playDist G σ τ (n + 1) .p2Win).toReal - (playDist G σ τ n .p2Win).toReal) :=
  (winStep_hasSum G σ τ).summable.add (loseStep_hasSum G σ τ).summable

omit [Fintype S] in
private lemma discounted_stepScore_summable (G : Game S) (σ : Strategy G .p1)
    (τ : Strategy G .p2) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Summable fun n => lam ^ n * stepScore G σ τ n := by
  refine Summable.of_norm_bounded (stepScore_bound_summable G σ τ) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam0 n)]
  calc lam ^ n * |stepScore G σ τ n|
      ≤ 1 * |stepScore G σ τ n| :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hlam0 hlam1) (abs_nonneg _)
    _ = |stepScore G σ τ n| := one_mul _
    _ ≤ _ := abs_stepScore_le_bound G σ τ n

/-- The discounted expected score of Player 1 under `(σ, τ)` with discount factor `lam`. -/
private noncomputable def discScore (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    (lam : ℝ) : ℝ :=
  ∑' n : ℕ, lam ^ n * stepScore G σ τ n

private lemma discScore_ge_of_horizon (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (v : S → ℝ) (hv : ∀ s, |v s| ≤ 1)
    (hhor : ∀ N, v G.init ≤
      (∑ n ∈ Finset.range N, lam ^ n * stepScore G σ τ n) + lam ^ N * activeVal G σ τ v N) :
    v G.init ≤ discScore G σ τ lam := by
  have hsum := (discounted_stepScore_summable G σ τ hlam0 (le_of_lt hlam1)).hasSum.tendsto_sum_nat
  have htail : Filter.Tendsto (fun N => lam ^ N * activeVal G σ τ v N) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam0 N)]
    calc lam ^ N * |activeVal G σ τ v N|
        ≤ lam ^ N * 1 := mul_le_mul_of_nonneg_left (abs_activeVal_le_one G σ τ v hv N)
          (pow_nonneg hlam0 N)
      _ = lam ^ N := mul_one _
  have hadd := hsum.add htail
  rw [add_zero] at hadd
  exact ge_of_tendsto hadd (Filter.Eventually.of_forall hhor)

private lemma discScore_le_of_horizon (G : Game S) (σ : Strategy G .p1) (τ : Strategy G .p2)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (v : S → ℝ) (hv : ∀ s, |v s| ≤ 1)
    (hhor : ∀ N,
      (∑ n ∈ Finset.range N, lam ^ n * stepScore G σ τ n) + lam ^ N * activeVal G σ τ v N ≤
        v G.init) :
    discScore G σ τ lam ≤ v G.init := by
  have hsum := (discounted_stepScore_summable G σ τ hlam0 (le_of_lt hlam1)).hasSum.tendsto_sum_nat
  have htail : Filter.Tendsto (fun N => lam ^ N * activeVal G σ τ v N) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun N => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlam0 N)]
    calc lam ^ N * |activeVal G σ τ v N|
        ≤ lam ^ N * 1 := mul_le_mul_of_nonneg_left (abs_activeVal_le_one G σ τ v hv N)
          (pow_nonneg hlam0 N)
      _ = lam ^ N := mul_one _
  have hadd := hsum.add htail
  rw [add_zero] at hadd
  exact le_of_tendsto hadd (Filter.Eventually.of_forall hhor)

omit [Fintype S] in
private lemma discScore_tendsto_expectedScore (G : Game S) (σ : Strategy G .p1)
    (τ : Strategy G .p2) {lamSeq : ℕ → ℝ}
    (h0 : ∀ k, 0 ≤ lamSeq k) (h1 : ∀ k, lamSeq k ≤ 1)
    (htend : Filter.Tendsto lamSeq Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun k => discScore G σ τ (lamSeq k)) Filter.atTop
      (nhds (expectedScore G σ τ)) := by
  have htsum : ∑' n : ℕ, stepScore G σ τ n = expectedScore G σ τ :=
    (stepScore_hasSum G σ τ).tsum_eq
  rw [← htsum]
  refine tendsto_tsum_of_dominated_convergence (stepScore_bound_summable G σ τ) ?_ ?_
  · intro n
    have hpow : Filter.Tendsto (fun k => lamSeq k ^ n) Filter.atTop (nhds (1 ^ n)) :=
      htend.pow n
    rw [one_pow] at hpow
    simpa [one_mul] using hpow.mul_const (stepScore G σ τ n)
  · refine Filter.Eventually.of_forall fun k n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (h0 k) n)]
    calc lamSeq k ^ n * |stepScore G σ τ n|
        ≤ 1 * |stepScore G σ τ n| :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (h0 k) (h1 k)) (abs_nonneg _)
      _ = |stepScore G σ τ n| := one_mul _
      _ ≤ _ := abs_stepScore_le_bound G σ τ n

private lemma blackwell_solution (G : Game S) :
    ∃ (σStar : PositionalStrategy G .p1) (τStar : PositionalStrategy G .p2),
      (∀ σ : Strategy G .p1,
        expectedScore G σ τStar.toStrategy ≤
          expectedScore G σStar.toStrategy τStar.toStrategy) ∧
      (∀ τ : Strategy G .p2,
        expectedScore G σStar.toStrategy τStar.toStrategy ≤
          expectedScore G σStar.toStrategy τ) := by
  classical
  obtain ⟨lam₀, πStar, hlam₀0, hlam₀1, hblack⟩ := exists_blackwell_optimal G
  let σStar : PositionalStrategy G .p1 := toPosP1 πStar
  let τStar : PositionalStrategy G .p2 := toPosP2 πStar
  let σS : Strategy G .p1 := PositionalStrategy.toStrategy σStar
  let τS : Strategy G .p2 := PositionalStrategy.toStrategy τStar
  let lamSeq : ℕ → ℝ := fun k => 1 - (1 - lam₀) / ((k : ℝ) + 2)
  have hmem : ∀ k, lamSeq k ∈ Set.Ioo lam₀ 1 := by
    intro k
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
    constructor
    · have hdiv : (1 - lam₀) / ((k : ℝ) + 2) < 1 - lam₀ := by
        rw [div_lt_iff₀ hkpos]
        nlinarith
      dsimp [lamSeq]; linarith
    · have hdiv : 0 < (1 - lam₀) / ((k : ℝ) + 2) := div_pos (by linarith) hkpos
      dsimp [lamSeq]; linarith
  have h0 : ∀ k, 0 ≤ lamSeq k := fun k => le_of_lt (lt_of_le_of_lt hlam₀0 (hmem k).1)
  have h1 : ∀ k, lamSeq k ≤ 1 := fun k => le_of_lt (hmem k).2
  have htend : Filter.Tendsto lamSeq Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun k : ℕ => (1 - lam₀) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
    simpa [lamSeq] using tendsto_const_nhds.sub hdiv
  refine ⟨σStar, τStar, ?_, ?_⟩
  · -- For every P1 strategy `σ`, `expectedScore G σ τS ≤ expectedScore G σS τS`.
    intro σ
    have hle_k : ∀ k, discScore G σ τS (lamSeq k) ≤ discScore G σS τS (lamSeq k) := by
      intro k
      obtain ⟨heq, hp1, _⟩ := hblack (lamSeq k) (hmem k)
      set v := stratVal G πStar (lamSeq k)
      have hv_norm : ∀ s, |v s| ≤ 1 :=
        solution_norm_le_one G πStar (h0 k) (hmem k).2 heq
      have h_upper : discScore G σ τS (lamSeq k) ≤ v G.init := by
        refine discScore_le_of_horizon G σ τS (h0 k) (hmem k).2 v hv_norm ?_
        refine finite_horizon_le G σ τS (h0 k) v ?_
        refine step_ineq_le G σ τS (lamSeq k) v ?_
        refine stepDist_potential_le G (lamSeq k) v σ τS ?_ ?_
        · intro s hown h
          calc ∑ a : Fin (G.moves s).length, (σ hown h a).toReal * qVal G (lamSeq k) v s a
              ≤ ∑ a : Fin (G.moves s).length, (σ hown h a).toReal * v s :=
                Finset.sum_le_sum fun a _ =>
                  mul_le_mul_of_nonneg_left (hp1 s hown a) ENNReal.toReal_nonneg
            _ = (∑ a : Fin (G.moves s).length, (σ hown h a).toReal) * v s :=
                (Finset.sum_mul _ _ _).symm
            _ = v s := by rw [pmf_fintype_sum_toReal, one_mul]
        · intro s hown h
          dsimp only [τS, PositionalStrategy.toStrategy, τStar, toPosP2]
          rw [pmf_pure_finset_expectation]
          exact le_of_eq (heq s).symm
      have h_lower : v G.init ≤ discScore G σS τS (lamSeq k) := by
        refine discScore_ge_of_horizon G σS τS (h0 k) (hmem k).2 v hv_norm ?_
        refine finite_horizon_ge G σS τS (h0 k) v ?_
        refine step_ineq_ge G σS τS (lamSeq k) v ?_
        refine stepDist_potential_ge G (lamSeq k) v σS τS ?_ ?_
        · intro s hown h
          dsimp only [σS, PositionalStrategy.toStrategy, σStar, toPosP1]
          rw [pmf_pure_finset_expectation]
          exact le_of_eq (heq s)
        · intro s hown h
          dsimp only [τS, PositionalStrategy.toStrategy, τStar, toPosP2]
          rw [pmf_pure_finset_expectation]
          exact le_of_eq (heq s)
      exact le_trans h_upper h_lower
    exact le_of_tendsto_of_tendsto
      (discScore_tendsto_expectedScore G σ τS h0 h1 htend)
      (discScore_tendsto_expectedScore G σS τS h0 h1 htend)
      (Filter.Eventually.of_forall hle_k)
  · -- For every P2 strategy `τ`, `expectedScore G σS τS ≤ expectedScore G σS τ`.
    intro τ
    have hle_k : ∀ k, discScore G σS τS (lamSeq k) ≤ discScore G σS τ (lamSeq k) := by
      intro k
      obtain ⟨heq, _, hp2⟩ := hblack (lamSeq k) (hmem k)
      set v := stratVal G πStar (lamSeq k)
      have hv_norm : ∀ s, |v s| ≤ 1 :=
        solution_norm_le_one G πStar (h0 k) (hmem k).2 heq
      have h_upper : discScore G σS τS (lamSeq k) ≤ v G.init := by
        refine discScore_le_of_horizon G σS τS (h0 k) (hmem k).2 v hv_norm ?_
        refine finite_horizon_le G σS τS (h0 k) v ?_
        refine step_ineq_le G σS τS (lamSeq k) v ?_
        refine stepDist_potential_le G (lamSeq k) v σS τS ?_ ?_
        · intro s hown h
          dsimp only [σS, PositionalStrategy.toStrategy, σStar, toPosP1]
          rw [pmf_pure_finset_expectation]
          exact le_of_eq (heq s).symm
        · intro s hown h
          dsimp only [τS, PositionalStrategy.toStrategy, τStar, toPosP2]
          rw [pmf_pure_finset_expectation]
          exact le_of_eq (heq s).symm
      have h_lower : v G.init ≤ discScore G σS τ (lamSeq k) := by
        refine discScore_ge_of_horizon G σS τ (h0 k) (hmem k).2 v hv_norm ?_
        refine finite_horizon_ge G σS τ (h0 k) v ?_
        refine step_ineq_ge G σS τ (lamSeq k) v ?_
        refine stepDist_potential_ge G (lamSeq k) v σS τ ?_ ?_
        · intro s hown h
          dsimp only [σS, PositionalStrategy.toStrategy, σStar, toPosP1]
          rw [pmf_pure_finset_expectation]
          exact le_of_eq (heq s)
        · intro s hown h
          calc v s = (∑ a : Fin (G.moves s).length, (τ hown h a).toReal) * v s := by
                rw [pmf_fintype_sum_toReal, one_mul]
            _ = ∑ a : Fin (G.moves s).length, (τ hown h a).toReal * v s := Finset.sum_mul _ _ _
            _ ≤ ∑ a : Fin (G.moves s).length, (τ hown h a).toReal * qVal G (lamSeq k) v s a :=
                Finset.sum_le_sum fun a _ =>
                  mul_le_mul_of_nonneg_left (hp2 s hown a) ENNReal.toReal_nonneg
      exact le_trans h_upper h_lower
    exact le_of_tendsto_of_tendsto
      (discScore_tendsto_expectedScore G σS τS h0 h1 htend)
      (discScore_tendsto_expectedScore G σS τ h0 h1 htend)
      (Filter.Eventually.of_forall hle_k)

end PlayEvaluation

end OMA.S_mo_194732_Proof

theorem OMA.solution : type_of% @OMA.S_mo_194732.main := by
  intro S _ G
  exact OMA.S_mo_194732_Proof.blackwell_solution G
