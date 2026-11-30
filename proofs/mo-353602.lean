import OMAStatements.S_mo_353602

/-!
Proof of MathOverflow 353602 (statement `OMA.S_mo_353602.main`).

Write `c = 1/2 + 1/k`, `b = 1 + 1/k = c + 1/2`, `z = (1-w)/(1+w) ∈ (0,1)`, `q = 1 + 1/(2c)`,
and let `dₙ` be the coefficients of `D = ₂F₁(1/2, b; c; z)`. Since `(3/2)ₙ = (2n+1)(1/2)ₙ`, the
numerator is `N = ∑ (2n+1) dₙ zⁿ`. The ratio `d_{n+1}/dₙ = (n+1/2)(c+1/2+n)/((c+n)(n+1))` gives
`2(n+1) d_{n+1} ≤ q (2n+1) dₙ`, and summing (after a shift of index) gives `N - D ≤ q z N`,
that is `(1 - q z) N ≤ D`, whenever `q z < 1` (which also makes both series converge).

The factor `X = (k/(k-1) + w(1-w))/(1+w)` satisfies `X < ((1-w)/2) (1 - q z)` identically.
If `X ≤ 0`, then `(N/D) X ≤ 0 < (1-w)/2`. If `X > 0`, then `q z < 1`, and
`N X < N ((1-w)/2)(1 - q z) ≤ ((1-w)/2) D`, so `(N/D) X < (1-w)/2`. Finally
`h_k(w) = (N/D) X - 1 < (1-w)/2 - 1 < 0`.
-/

namespace OMA.Aux353602

/-- The `n`-th coefficient of the real Gauss series `₂F₁(a, b; c; ·)`, as in Mathlib. -/
noncomputable def cf (a b c : ℝ) (n : ℕ) : ℝ :=
  ((Nat.factorial n : ℝ))⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
    ((ascPochhammer ℝ n).eval c)⁻¹

lemma F_eq (a b c x : ℝ) : ordinaryHypergeometric a b c x = ∑' n : ℕ, cf a b c n * x ^ n := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  simp only [smul_eq_mul, cf]

lemma cf_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) : 0 < cf a b c n := by
  unfold cf
  have h0 : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact mul_pos (mul_pos (mul_pos (inv_pos.2 h0) (ascPochhammer_pos n a ha))
    (ascPochhammer_pos n b hb)) (inv_pos.2 (ascPochhammer_pos n c hc))

lemma cf_zero (a b c : ℝ) : cf a b c 0 = 1 := by
  simp [cf]

lemma cf_succ (a b c : ℝ) (n : ℕ) :
    cf a b c (n + 1) = cf a b c n * ((a + n) * (b + n) / ((c + n) * (n + 1))) := by
  unfold cf
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    Nat.factorial_succ]
  simp only [Nat.cast_mul, mul_inv, div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
  ring

lemma poch_three_halves (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 2 : ℝ) = (2 * n + 1) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

lemma cf_three_halves (b c : ℝ) (n : ℕ) : cf (3 / 2) b c n = (2 * n + 1) * cf (1 / 2) b c n := by
  unfold cf
  rw [poch_three_halves]
  ring

lemma key_step {c : ℝ} (hc : 0 < c) (n : ℕ) :
    2 * ((n : ℝ) + 1) * cf (1 / 2) (c + 1 / 2) c (n + 1) ≤
      (1 + 1 / (2 * c)) * ((2 * n + 1) * cf (1 / 2) (c + 1 / 2) c n) := by
  rw [cf_succ]
  have hd : 0 < cf (1 / 2) (c + 1 / 2) c n := cf_pos (by norm_num) (by linarith) hc n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcn : 0 < c + n := by linarith
  have hc' : c ≠ 0 := hc.ne'
  have hcn' : c + n ≠ 0 := hcn.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have e : (1 + 1 / (2 * c)) * ((2 * n + 1) * cf (1 / 2) (c + 1 / 2) c n) -
      2 * ((n : ℝ) + 1) * (cf (1 / 2) (c + 1 / 2) c n *
        ((1 / 2 + n) * (c + 1 / 2 + n) / ((c + n) * (n + 1)))) =
      (2 * n + 1) * cf (1 / 2) (c + 1 / 2) c n * n / (2 * c * (c + n)) := by
    field_simp
    ring
  have h2 : 0 ≤ (2 * n + 1) * cf (1 / 2) (c + 1 / 2) c n * n / (2 * c * (c + n)) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by positivity) hd.le) hn
    · exact (mul_pos (mul_pos two_pos hc) hcn).le
  linarith

lemma cf_le_pow {c : ℝ} (hc : 0 < c) (n : ℕ) :
    cf (1 / 2) (c + 1 / 2) c n ≤ (1 + 1 / (2 * c)) ^ n := by
  induction n with
  | zero => rw [cf_zero]; simp
  | succ n ih =>
    have h1 := key_step hc n
    have hd : 0 < cf (1 / 2) (c + 1 / 2) c n := cf_pos (by norm_num) (by linarith) hc n
    have hq : 0 < 1 + 1 / (2 * c) := by positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : (1 + 1 / (2 * c)) * ((2 * n + 1) * cf (1 / 2) (c + 1 / 2) c n) ≤
        2 * ((n : ℝ) + 1) * ((1 + 1 / (2 * c)) * cf (1 / 2) (c + 1 / 2) c n) := by
      nlinarith [mul_pos hq hd]
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    have h3 : cf (1 / 2) (c + 1 / 2) c (n + 1) ≤ (1 + 1 / (2 * c)) * cf (1 / 2) (c + 1 / 2) c n :=
      le_of_mul_le_mul_left (h1.trans h2) hpos
    calc cf (1 / 2) (c + 1 / 2) c (n + 1) ≤ (1 + 1 / (2 * c)) * cf (1 / 2) (c + 1 / 2) c n := h3
      _ ≤ (1 + 1 / (2 * c)) * (1 + 1 / (2 * c)) ^ n := mul_le_mul_of_nonneg_left ih hq.le
      _ = (1 + 1 / (2 * c)) ^ (n + 1) := by ring

/-- The shifted series `∑ 2 n dₙ zⁿ`, equal to `N - D`. -/
noncomputable def ff (c z : ℝ) (n : ℕ) : ℝ := 2 * (n : ℝ) * cf (1 / 2) (c + 1 / 2) c n * z ^ n

lemma series_facts {c z : ℝ} (hc : 0 < c) (hz : 0 < z) (hqz : (1 + 1 / (2 * c)) * z < 1) :
    0 < ∑' n : ℕ, cf (1 / 2) (c + 1 / 2) c n * z ^ n ∧
    0 < ∑' n : ℕ, cf (3 / 2) (c + 1 / 2) c n * z ^ n ∧
    (1 - (1 + 1 / (2 * c)) * z) * ∑' n : ℕ, cf (3 / 2) (c + 1 / 2) c n * z ^ n ≤
      ∑' n : ℕ, cf (1 / 2) (c + 1 / 2) c n * z ^ n := by
  have hq0 : 0 < 1 + 1 / (2 * c) := by positivity
  have hdpos : ∀ n, 0 < cf (1 / 2) (c + 1 / 2) c n :=
    fun n => cf_pos (by norm_num) (by linarith) hc n
  have hr0 : 0 ≤ (1 + 1 / (2 * c)) * z := (mul_pos hq0 hz).le
  have hgeo : Summable (fun n : ℕ => ((1 + 1 / (2 * c)) * z) ^ n) :=
    summable_geometric_of_lt_one hr0 hqz
  have hgeo1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * ((1 + 1 / (2 * c)) * z) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
  have hv : Summable (fun n : ℕ => cf (1 / 2) (c + 1 / 2) c n * z ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hdpos n).le (pow_nonneg hz.le n))
      (fun n => ?_) hgeo
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (cf_le_pow hc n) (pow_nonneg hz.le n)
  have hu : Summable (fun n : ℕ => (2 * (n : ℝ) + 1) * cf (1 / 2) (c + 1 / 2) c n * z ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) ((hgeo1.mul_left 2).add hgeo)
    · exact mul_nonneg (mul_nonneg (by positivity) (hdpos n).le) (pow_nonneg hz.le n)
    · have h1 := cf_le_pow hc n
      have h2 : 0 ≤ z ^ n := pow_nonneg hz.le n
      have h3 : (0 : ℝ) ≤ 2 * n + 1 := by positivity
      calc (2 * (n : ℝ) + 1) * cf (1 / 2) (c + 1 / 2) c n * z ^ n
          ≤ (2 * n + 1) * (1 + 1 / (2 * c)) ^ n * z ^ n := by gcongr
        _ = 2 * ((n : ℝ) ^ 1 * ((1 + 1 / (2 * c)) * z) ^ n) + ((1 + 1 / (2 * c)) * z) ^ n := by
          rw [mul_pow]; ring
  have hNeq : ∑' n : ℕ, cf (3 / 2) (c + 1 / 2) c n * z ^ n =
      ∑' n : ℕ, (2 * (n : ℝ) + 1) * cf (1 / 2) (c + 1 / 2) c n * z ^ n := by
    apply tsum_congr
    intro n
    rw [cf_three_halves]
  rw [hNeq]
  have hf : Summable (ff c z) := by
    refine (hu.sub hv).congr (fun n => ?_)
    unfold ff
    ring
  have hf' : Summable (fun n : ℕ => ff c z (n + 1)) := (summable_nat_add_iff 1).mpr hf
  have hsplit : ∑' n : ℕ, ff c z n = ff c z 0 + ∑' n : ℕ, ff c z (n + 1) := hf.tsum_eq_zero_add
  have hf0 : ff c z 0 = 0 := by simp [ff]
  have hle : ∑' n : ℕ, ff c z (n + 1) ≤
      ∑' n : ℕ, ((1 + 1 / (2 * c)) * z) * ((2 * (n : ℝ) + 1) * cf (1 / 2) (c + 1 / 2) c n * z ^ n) := by
    refine Summable.tsum_le_tsum (fun n => ?_) hf' (hu.mul_left _)
    have h1 := key_step hc n
    have h2 : 0 ≤ z ^ (n + 1) := pow_nonneg hz.le _
    unfold ff
    push_cast
    calc 2 * ((n : ℝ) + 1) * cf (1 / 2) (c + 1 / 2) c (n + 1) * z ^ (n + 1)
        ≤ (1 + 1 / (2 * c)) * ((2 * n + 1) * cf (1 / 2) (c + 1 / 2) c n) * z ^ (n + 1) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = ((1 + 1 / (2 * c)) * z) * ((2 * (n : ℝ) + 1) * cf (1 / 2) (c + 1 / 2) c n * z ^ n) := by
          ring
  rw [tsum_mul_left] at hle
  have hdiff : ∑' n : ℕ, ff c z n =
      ∑' n : ℕ, (2 * (n : ℝ) + 1) * cf (1 / 2) (c + 1 / 2) c n * z ^ n -
        ∑' n : ℕ, cf (1 / 2) (c + 1 / 2) c n * z ^ n := by
    rw [← hu.tsum_sub hv]
    apply tsum_congr
    intro n
    unfold ff
    ring
  have hDpos : 0 < ∑' n : ℕ, cf (1 / 2) (c + 1 / 2) c n * z ^ n :=
    hv.tsum_pos (fun n => mul_nonneg (hdpos n).le (pow_nonneg hz.le n)) 0 (by simp [cf_zero])
  have hNpos : 0 < ∑' n : ℕ, (2 * (n : ℝ) + 1) * cf (1 / 2) (c + 1 / 2) c n * z ^ n :=
    hu.tsum_pos (fun n => mul_nonneg (mul_nonneg (by positivity) (hdpos n).le)
      (pow_nonneg hz.le n)) 0 (by simp [cf_zero])
  refine ⟨hDpos, hNpos, ?_⟩
  rw [hf0, zero_add] at hsplit
  nlinarith

lemma factor_lt {k w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hk0 : 0 < k) (hk1 : k < 1 / 5) :
    1 / (1 + w) * (k / (k - 1) + w * (1 - w)) <
      (1 - w) / 2 * (1 - (1 + 1 / (2 * (1 / 2 + 1 / k))) * ((1 - w) / (1 + w))) := by
  have hk1' : 0 < 1 - k := by linarith
  have hw' : 0 < 1 + w := by linarith
  have hkm : k - 1 ≠ 0 := by linarith
  have hk2 : k + 2 ≠ 0 := by linarith
  have hk0' : k ≠ 0 := hk0.ne'
  have hw'' : 1 + w ≠ 0 := hw'.ne'
  have hkk : 1 - k ≠ 0 := hk1'.ne'
  have e : (1 - w) / 2 * (1 - (1 + 1 / (2 * (1 / 2 + 1 / k))) * ((1 - w) / (1 + w))) -
      1 / (1 + w) * (k / (k - 1) + w * (1 - w)) =
      k * (2 * (k + 2) - (1 - k) * (1 - w) ^ 2) / (2 * (1 - k) * (k + 2) * (1 + w)) := by
    field_simp
    ring
  have hsq : (1 - w) ^ 2 < 1 := by nlinarith
  have hnum : 0 < 2 * (k + 2) - (1 - k) * (1 - w) ^ 2 := by nlinarith
  have hpos : 0 < k * (2 * (k + 2) - (1 - k) * (1 - w) ^ 2) / (2 * (1 - k) * (k + 2) * (1 + w)) := by
    apply div_pos (mul_pos hk0 hnum)
    have : 0 < k + 2 := by linarith
    exact mul_pos (mul_pos (mul_pos two_pos hk1') this) hw'
  linarith

lemma final_pos {N D X Y R : ℝ} (hN : 0 < N) (hD : 0 < D) (hkey : X < Y * (1 - R))
    (hineq : (1 - R) * N ≤ D) (hY : 0 < Y) : N / D * X < Y := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
  calc N * X < N * (Y * (1 - R)) := mul_lt_mul_of_pos_left hkey hN
    _ = Y * ((1 - R) * N) := by ring
    _ ≤ Y * D := mul_le_mul_of_nonneg_left hineq hY.le

lemma final_nonpos {N D X Y : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D) (hX : X ≤ 0) (hY : 0 < Y) :
    N / D * X < Y := by
  have := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hN hD) hX
  linarith

lemma lt_one_of_pos {X Y R : ℝ} (hX : 0 < X) (hkey : X < Y * (1 - R)) (hY : 0 < Y) : R < 1 := by
  by_contra hcon
  have hR : 1 ≤ R := not_lt.mp hcon
  have : Y * (1 - R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hY.le (by linarith)
  linarith

lemma bracket_lt {k w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hk0 : 0 < k) (hk1 : k < 1 / 5) :
    ordinaryHypergeometric (3 / 2 : ℝ) (1 + 1 / k) (1 / 2 + 1 / k) ((1 - w) / (1 + w)) /
        ordinaryHypergeometric (1 / 2 : ℝ) (1 + 1 / k) (1 / 2 + 1 / k) ((1 - w) / (1 + w)) *
      (1 / (1 + w) * (k / (k - 1) + w * (1 - w))) < (1 - w) / 2 := by
  have hc : 0 < (1 / 2 : ℝ) + 1 / k := by positivity
  have hb : (1 : ℝ) + 1 / k = 1 / 2 + 1 / k + 1 / 2 := by ring
  have hz0 : 0 < (1 - w) / (1 + w) := div_pos (by linarith) (by linarith)
  have hY : 0 < (1 - w) / 2 := by linarith
  have hkey := factor_lt hw0 hw1 hk0 hk1
  rw [F_eq, F_eq, hb]
  rcases le_or_gt (1 / (1 + w) * (k / (k - 1) + w * (1 - w))) 0 with hX | hX
  · exact final_nonpos
      (tsum_nonneg (fun n => mul_nonneg (cf_pos (by norm_num) (by linarith) hc n).le
        (pow_nonneg hz0.le n)))
      (tsum_nonneg (fun n => mul_nonneg (cf_pos (by norm_num) (by linarith) hc n).le
        (pow_nonneg hz0.le n))) hX hY
  · have hqz := lt_one_of_pos hX hkey hY
    obtain ⟨hDpos, hNpos, hineq⟩ := series_facts hc hz0 hqz
    exact final_pos hNpos hDpos hkey hineq hY

end OMA.Aux353602

theorem OMA.solution : type_of% @OMA.S_mo_353602.main := by
  intro w hw k hk
  have hb := OMA.Aux353602.bracket_lt hw.1 hw.2 hk.1 hk.2
  have e : OMA.S_mo_353602.h k w + 1 =
      ordinaryHypergeometric (3 / 2 : ℝ) (1 + 1 / k) (1 / 2 + 1 / k) ((1 - w) / (1 + w)) /
          ordinaryHypergeometric (1 / 2 : ℝ) (1 + 1 / k) (1 / 2 + 1 / k) ((1 - w) / (1 + w)) *
        (1 / (1 + w) * (k / (k - 1) + w * (1 - w))) := by
    unfold OMA.S_mo_353602.h
    ring
  have hw0 : 0 < w := hw.1
  refine ⟨by linarith, by linarith, by linarith⟩
