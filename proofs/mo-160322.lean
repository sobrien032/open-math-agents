import OMAStatements.S_mo_160322

open Set
open scoped Quaternion unitInterval

namespace OMA.S_mo_160322

/-- Embed the ambient three-space as the pure imaginary quaternions. -/
def vec (p : Ambient) : ℍ := ⟨0, p.2, p.1.re, p.1.im⟩

def coords (q : ℍ) : Ambient := (⟨q.imJ, q.imK⟩, q.imI)

theorem coordinates (p : Ambient) : coords (vec p) = p := by
  rcases p with ⟨⟨x, y⟩, z⟩
  rfl

theorem vec_coords {q : ℍ} (h : q.re = 0) : vec (coords q) = q :=
  Quaternion.ext _ _ h.symm rfl rfl rfl

theorem vec_injective : Function.Injective vec := fun a b h =>
  (coordinates a).symm.trans ((congrArg coords h).trans (coordinates b))

theorem cont_vec : Continuous vec := by
  have h := Quaternion.linearIsometryEquivTuple.symm.continuous
  apply h.comp (show Continuous fun p : Ambient =>
    WithLp.toLp 2 (![0, p.2, p.1.re, p.1.im] : Fin 4 → ℝ) from ?_)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_snd
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst

theorem cont_coords : Continuous coords := by
  have h : (fun q : ℍ => (⟨q.imJ, q.imK⟩ : ℂ)) =
      fun q => (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I := by
    funext q
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  unfold coords
  apply Continuous.prodMk _ Quaternion.continuous_imI
  rw [h]
  exact (Complex.continuous_ofReal.comp Quaternion.continuous_imJ).add
    ((Complex.continuous_ofReal.comp Quaternion.continuous_imK).mul continuous_const)

def axis (z : ℂ) : ℍ := vec (z, 0)

noncomputable def spin (a : ℝ) : ℍ := ((Circle.exp a : ℂ) : ℍ)

theorem cont_spin : Continuous spin := by
  change Continuous (Quaternion.ofComplex ∘ (Subtype.val : Circle → ℂ) ∘ Circle.exp)
  exact (Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional).comp
    (continuous_subtype_val.comp Circle.exp.continuous)

theorem spin_zero : spin 0 = 1 := by simp [spin]

theorem spin_normSq (a : ℝ) : Quaternion.normSq (spin a) = 1 := by
  rw [Quaternion.normSq_def']
  have hz := Circle.norm_coe (Circle.exp a)
  have hn := Complex.normSq_eq_norm_sq (Circle.exp a : ℂ)
  rw [hz, one_pow] at hn
  simpa [spin, Complex.normSq_apply, pow_two] using hn

theorem spin_star (a : ℝ) : spin a * star (spin a) = 1 := by
  simp [Quaternion.self_mul_star, spin_normSq]

theorem spin_ne_zero (a : ℝ) : spin a ≠ 0 := by
  intro h
  simpa [h] using spin_star a

theorem spin_nat_pi (n : ℕ) : spin ((n : ℝ) * Real.pi) = (-1 : ℍ) ^ n := by
  have h : Circle.exp Real.pi = -1 := by
    apply Subtype.ext
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  change Quaternion.ofComplex ((Circle.exp ((n : ℝ) * Real.pi) : Circle) : ℂ) = _
  rw [Circle.exp_natCast_mul, h, Circle.coe_pow]
  change Quaternion.ofComplex ((-1 : ℂ) ^ n) = _
  calc
    Quaternion.ofComplex ((-1 : ℂ) ^ n) = (Quaternion.ofComplex (-1)) ^ n :=
      map_pow Quaternion.ofComplex.toRingHom (-1) n
    _ = _ := by rw [map_neg, map_one]

theorem vec_spin (z : ℂ) (t a : ℝ) :
    spin a * vec (z, t) * star (spin a) = vec ((Circle.exp (2 * a) : ℂ) * z, t) := by
  let c : ℂ := Circle.exp a
  have h₂ : (Circle.exp (2 * a) : ℂ) = c * c := by
    rw [two_mul, Circle.exp_add, Circle.coe_mul]
  have hu : (Circle.exp a : ℂ).re ^ 2 + (Circle.exp a : ℂ).im ^ 2 = 1 := by
    have h := spin_normSq a
    simpa only [Quaternion.normSq_def', spin, Quaternion.re_coeComplex,
      Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex,
      zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using h
  rw [h₂]
  apply Quaternion.ext
  all_goals
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, spin, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
      Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex]
    simp only [vec, Complex.mul_re, Complex.mul_im]
    first | (ring; done) | linear_combination t * hu

theorem pure_square (q : ℍ) (h : q.re = 0) (hn : ‖q‖ = 1) : q * q = -1 := by
  have hs : star q = -q := Quaternion.star_eq_neg.mpr h
  have hh := Quaternion.self_mul_star q
  rw [hs, mul_neg, Quaternion.normSq_eq_norm_mul_self, hn, mul_one] at hh
  simpa using congrArg Neg.neg hh

/-! ## Uniform subdivision of a compact family -/

noncomputable def grid (N j : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((j : ℝ) / (N : ℝ))

theorem grid_zero (N : ℕ) : grid N 0 = 0 := by
  ext
  simp [grid]

theorem grid_top {N : ℕ} (h : 0 < N) : grid N N = 1 := by
  ext
  simp [grid, Nat.ne_of_gt h]

theorem grid_dist {N j : ℕ} (hN : 0 < N) (hj : j < N) :
    dist (grid N (j+1)) (grid N j) = 1 / (N : ℝ) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have h₁ : (j : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast hj.le)⟩
  have h₂ : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast hj)⟩
  change dist (((grid N (j+1)) : unitInterval) : ℝ) ((grid N j : unitInterval) : ℝ) = _
  rw [grid, Set.projIcc_of_mem zero_le_one h₂, grid, Set.projIcc_of_mem zero_le_one h₁]
  change |((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)| = _
  rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
    abs_of_nonneg (by positivity)]

theorem fine_grid {X E : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace E]
    (f : unitInterval × X → E) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ j < N, ∀ x : X, dist (f (grid N (j+1), x)) (f (grid N j, x)) < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hpos : 0 < N := by
    by_contra! hh
    have heq : N = 0 := by omega
    simp [heq] at hN
    linarith [div_pos one_pos hδ]
  have hpos' : 0 < (N : ℝ) := by exact_mod_cast hpos
  refine ⟨N, hpos, fun j hj x => h ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, grid_dist hpos hj]
  exact (div_lt_iff₀ hpos').2 (by
    have := (div_lt_iff₀ hδ).1 hN
    simpa [mul_comm] using this)


noncomputable def unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E) : E :=
  ‖p‖⁻¹ • p

theorem unitDir_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E} (h : q ≠ 0) :
    ‖unitDir q‖ = 1 := by
  rw [unitDir, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem unitDir_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : E) :
    unitDir (-q) = -unitDir q := by simp [unitDir]

theorem unitDir_cont {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Continuous f) (h : ∀ x, f x ≠ 0) :
    Continuous fun x => unitDir (f x) :=
  (hf.norm.inv₀ fun x => norm_ne_zero_iff.mpr (h x)).smul hf

theorem unitDir_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E} (h : ‖q‖ = 1) :
    unitDir (q + q) = q := by
  rw [← two_smul ℝ q, unitDir, norm_smul, h, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
    mul_one, smul_smul]
  norm_num

theorem unitDir_of_norm_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E} (h : ‖q‖ = 1) : unitDir q = q := by simp [unitDir, h]

theorem dist_neg_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E} (h : ‖q‖ = 1) : dist (-q) q = 2 := by
  rw [dist_eq_norm, sub_eq_add_neg, ← neg_add, norm_neg, ← two_smul ℝ q, norm_smul, h]
  norm_num

/-- For nearby imaginary units, this quaternion intertwines right multiplication
by the old direction and left multiplication by the new one. -/
noncomputable def align (v u : ℍ) : ℍ := (2⁻¹ : ℝ) • (1 - v * u)

theorem align_neg (v u : ℍ) : align (-v) (-u) = align v u := by simp [align]

theorem align_self {u : ℍ} (hu : u * u = -1) : align u u = 1 := by
  rw [align, hu, sub_neg_eq_add, ← two_smul ℝ (1 : ℍ), smul_smul]
  norm_num

theorem align_action {v u : ℍ} (hv : v * v = -1) (hu : u * u = -1) :
    align v u * u = v * align v u := by
  simp only [align, smul_mul_assoc, mul_smul_comm]
  congr 1
  calc
    (1 - v * u) * u = u + v := by rw [sub_mul, one_mul, mul_assoc, hu]; simp
    _ = v * (1 - v * u) := by rw [mul_sub, mul_one, ← mul_assoc, hv]; simp [add_comm]

theorem align_ne_zero {v u : ℍ} (hu : u * u = -1) (hn : ‖u‖ = 1) (hd : dist v u < 1) :
    align v u ≠ 0 := by
  intro h
  have heq : 1 = v * u := by
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hneg : u = -v := calc
    u = 1 * u := (one_mul _).symm
    _ = -v := by rw [heq, mul_assoc, hu]; simp
  have hv : v = -u := by rw [hneg, neg_neg]
  rw [hv, dist_neg_unit hn] at hd
  norm_num at hd

noncomputable def flip (p : Cylinder) : Cylinder := (-p.1, p.2)

theorem cont_neg_circle : Continuous fun z : Circle => -z := by
  exact (continuous_subtype_val.neg).subtype_mk _

theorem cont_flip : Continuous flip :=
  (cont_neg_circle.comp continuous_fst).prodMk continuous_snd

/-- Transport the directions along the isotopy by a finite product. Each factor is
unchanged when both directions are negated, and equals one at a fixed base. -/
theorem transport (F : unitInterval × Cylinder → ℍ) (hF : Continuous F)
    (hunit : ∀ sp, ‖F sp‖ = 1) (hsq : ∀ sp, F sp * F sp = -1)
    (hflip : ∀ s p, F (s, flip p) = -F (s, p))
    (hbase : ∀ s p, p ∈ Bases → F (s, p) = F (0, p)) :
    ∃ Q : Cylinder → ℍ, Continuous Q ∧
      (∀ p, Q p ≠ 0) ∧ (∀ p, Q (flip p) = Q p) ∧
      (∀ p ∈ Bases, Q p = 1) ∧ (∀ p, Q p * F (0, p) = F (1, p) * Q p) := by
  obtain ⟨N, hN, hfine⟩ := fine_grid F hF zero_lt_one
  have aux (j : ℕ) (hj : j ≤ N) :
      ∃ Q : Cylinder → ℍ, Continuous Q ∧
        (∀ p, Q p ≠ 0) ∧ (∀ p, Q (flip p) = Q p) ∧
        (∀ p ∈ Bases, Q p = 1) ∧ (∀ p, Q p * F (0, p) = F (grid N j, p) * Q p) := by
    induction j with
    | zero => exact ⟨fun _ => 1, continuous_const, fun _ => one_ne_zero,
        fun _ => rfl, fun _ _ => rfl, fun _ => by simp [grid_zero]⟩
    | succ j ih =>
      obtain ⟨Q, hQ, hnQ, hfQ, hbQ, haQ⟩ := ih (by omega)
      let v (p : Cylinder) := F (grid N (j+1), p)
      let u (p : Cylinder) := F (grid N j, p)
      have hv : Continuous v := hF.comp (continuous_const.prodMk continuous_id)
      have hu : Continuous u := hF.comp (continuous_const.prodMk continuous_id)
      refine ⟨fun p => align (v p) (u p) * Q p, ?_, ?_, ?_, ?_, ?_⟩
      · exact ((continuous_const (y := (2⁻¹ : ℝ))).smul (continuous_const.sub (hv.mul hu))).mul hQ
      · intro p
        exact mul_ne_zero (align_ne_zero (hsq _) (hunit _) (hfine j (by omega) p)) (hnQ p)
      · intro p
        simp only [v, u, hflip, align_neg, hfQ]
      · intro p hp
        simp only [v, u, hbase _ _ hp, align_self (hsq _), hbQ _ hp, mul_one]
      · intro p
        calc
          (align (v p) (u p) * Q p) * F (0, p) =
              align (v p) (u p) * (u p * Q p) := by rw [mul_assoc, haQ]
          _ = v p * (align (v p) (u p) * Q p) := by
            rw [← mul_assoc, align_action (hsq _) (hsq _), mul_assoc]
  simpa only [grid_top hN] using aux N le_rfl

def phaseStep (v u : ℂ) : ℂ := 1 + v * star u

theorem complex_mul_star_unit {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

theorem phaseStep_star (v u : ℂ) : phaseStep (star v) (star u) = star (phaseStep v u) := by
  simp [phaseStep, mul_comm]

theorem phaseStep_action {v u : ℂ} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    phaseStep v u * u = v * star (phaseStep v u) := by
  simp only [phaseStep, add_mul, mul_add, star_add, star_one, star_mul, star_star, mul_one,
    one_mul]
  rw [mul_assoc v (star u) u, mul_comm (star u) u, complex_mul_star_unit hu, mul_one,
    mul_comm u (star v), ← mul_assoc v (star v) u, complex_mul_star_unit hv, one_mul, add_comm]

theorem phaseStep_ne_zero {v u : ℂ} (hu : ‖u‖ = 1) (hd : dist v u < 1) : phaseStep v u ≠ 0 := by
  intro h
  have heq : phaseStep v u * u = u + v := by
    simp only [phaseStep, add_mul, one_mul, mul_assoc v (star u) u, mul_comm (star u) u,
      complex_mul_star_unit hu, mul_one]
  rw [h, zero_mul] at heq
  have hv : v = -u := by linear_combination -heq
  rw [hv, dist_neg_unit hu] at hd
  norm_num at hd

/-- A family of unit complex phases cannot join the constants one and minus one
if the phases at opposite points are conjugate. Multiplying the short steps
constructs a nonzero terminal function which is purely imaginary and conjugates
at opposite points. Connectedness of the circle then forces a zero. -/
theorem no_phase (W : unitInterval × Circle → ℂ) (hW : Continuous W)
    (hunit : ∀ tz, ‖W tz‖ = 1) (hflip : ∀ t z, W (t, -z) = star (W (t, z)))
    (hstart : ∀ z, W (0, z) = 1) (hend : ∀ z, W (1, z) = -1) : False := by
  obtain ⟨N, hN, hfine⟩ := fine_grid W hW zero_lt_one
  have aux (j : ℕ) (hj : j ≤ N) :
      ∃ P : Circle → ℂ, Continuous P ∧ (∀ z, P z ≠ 0) ∧
        (∀ z, P (-z) = star (P z)) ∧ (∀ z, P z = W (grid N j, z) * star (P z)) := by
    induction j with
    | zero => exact ⟨fun _ => 1, continuous_const, fun _ => one_ne_zero,
        fun _ => by simp, fun _ => by simp [grid_zero, hstart]⟩
    | succ j ih =>
      obtain ⟨P, hP, hnP, hfP, haP⟩ := ih (by omega)
      let v (z : Circle) := W (grid N (j+1), z)
      let u (z : Circle) := W (grid N j, z)
      have hv : Continuous v := hW.comp (continuous_const.prodMk continuous_id)
      have hu : Continuous u := hW.comp (continuous_const.prodMk continuous_id)
      refine ⟨fun z => phaseStep (v z) (u z) * P z, ?_, ?_, ?_, ?_⟩
      · exact (continuous_const.add (hv.mul hu.star)).mul hP
      · intro z
        exact mul_ne_zero (phaseStep_ne_zero (hunit _) (hfine j (by omega) z)) (hnP z)
      · intro z
        simp only [u, v, hflip, phaseStep_star, hfP, star_mul, mul_comm]
      · intro z
        change phaseStep (v z) (u z) * P z = v z * star (phaseStep (v z) (u z) * P z)
        calc
          phaseStep (v z) (u z) * P z = phaseStep (v z) (u z) * (u z * star (P z)) :=
            congrArg (phaseStep (v z) (u z) * ·) (haP z)
          _ = v z * star (phaseStep (v z) (u z) * P z) := by
            rw [← mul_assoc, phaseStep_action (hunit _) (hunit _)]
            simp [u, v, mul_comm, mul_left_comm]
  obtain ⟨P, hP, hnP, hfP, haP⟩ := aux N le_rfl
  have hpure (z : Circle) : (P z).re = 0 := by
    have heq := congrArg Complex.re (haP z)
    rw [grid_top hN, hend, neg_mul, one_mul, Complex.neg_re, Complex.star_def, Complex.conj_re] at heq
    linarith
  have hneg : (P (-1)).im = -(P 1).im := by
    have h := hfP 1
    rw [h, Complex.star_def, Complex.conj_im]
  have hsign : (P 1).im ≤ 0 ∨ 0 ≤ (P 1).im := le_total _ _
  obtain ⟨a, ha, b, hb⟩ : ∃ a : Circle, (P a).im ≤ 0 ∧ ∃ b : Circle, 0 ≤ (P b).im := by
    rcases hsign with h | h
    · exact ⟨1, h, -1, by rw [hneg]; linarith⟩
    · exact ⟨-1, by rw [hneg]; linarith, 1, h⟩
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge
    (Complex.continuous_im.comp hP) ⟨a, ha⟩ ⟨b, hb⟩
  exact hnP z (Complex.ext (hpure z) hz)


/-! ## Obstruction from antipodal secants -/

noncomputable def angle (n : ℕ) (t : unitInterval) : ℝ := (n : ℝ) * Real.pi * (t : ℝ)

theorem cont_angle (n : ℕ) : Continuous (angle n) :=
  continuous_const.mul continuous_subtype_val

theorem angle_zero (n : ℕ) : angle n 0 = 0 := by simp [angle]

theorem angle_one (n : ℕ) : angle n 1 = (n : ℝ) * Real.pi := by simp [angle]

theorem twist_eq (n : ℕ) (p : Cylinder) :
    twist n p = ((Circle.exp (2 * angle n p.2) : ℂ) * (p.1 : ℂ), (p.2 : ℝ)) := by
  have h : 2 * Real.pi * (n : ℝ) * (p.2 : ℝ) = 2 * angle n p.2 := by
    unfold angle
    ring
  unfold twist
  rw [h]

theorem twist_zero (p : Cylinder) : twist 0 p = ((p.1 : ℂ), (p.2 : ℝ)) := by simp [twist]

theorem normSq_vec (z : Circle) (t : ℝ) :
    Quaternion.normSq (vec ((z : ℂ), t)) = 1 + t ^ 2 := by
  have h : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two, Circle.norm_coe, one_mul, one_pow]
      using Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Quaternion.normSq_def']
  change (0 : ℝ) ^ 2 + t ^ 2 + (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 + t ^ 2
  linarith

theorem norm_axis (z : Circle) : ‖axis (z : ℂ)‖ = 1 := by
  have h := normSq_vec z 0
  change Quaternion.normSq (axis (z : ℂ)) = 1 + (0 : ℝ) ^ 2 at h
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (axis (z : ℂ))]

theorem axis_neg (z : Circle) : axis ((-z : Circle) : ℂ) = -axis (z : ℂ) := by
  apply Quaternion.ext
  · change (0 : ℝ) = -0
    simp
  · change (0 : ℝ) = -0
    simp
  · simp only [axis, vec, Circle.coe_neg]
    rfl
  · simp only [axis, vec, Circle.coe_neg]
    rfl

theorem axis_ne_zero (z : Circle) : axis (z : ℂ) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_axis]
  exact one_ne_zero

theorem spin_axis (n : ℕ) (p : Cylinder) :
    spin (angle n p.2) * axis (p.1 : ℂ) * star (spin (angle n p.2)) =
      axis ((Circle.exp (2 * angle n p.2) : ℂ) * (p.1 : ℂ)) :=
  vec_spin (p.1 : ℂ) 0 (angle n p.2)

noncomputable def difference (H : C(unitInterval × Cylinder, Ambient)) (sp : unitInterval × Cylinder) :
    ℍ := vec (H sp) - vec (H (sp.1, flip sp.2))

theorem cont_difference (H : C(unitInterval × Cylinder, Ambient)) : Continuous (difference H) :=
  (cont_vec.comp H.continuous).sub
    ((cont_vec.comp H.continuous).comp (continuous_fst.prodMk (cont_flip.comp continuous_snd)))

theorem flip_flip (p : Cylinder) : flip (flip p) = p := by simp [flip]

theorem difference_ne_zero {H : C(unitInterval × Cylinder, Ambient)}
    (hH : ∀ s, Topology.IsEmbedding fun p => H (s, p)) (sp : unitInterval × Cylinder) :
    difference H sp ≠ 0 := by
  intro h
  have hh : sp.2 = flip sp.2 := (hH sp.1).injective (vec_injective (sub_eq_zero.mp h))
  exact sp.2.1.neg_ne_self (congrArg Prod.fst hh).symm

noncomputable def secant (H : C(unitInterval × Cylinder, Ambient)) (sp : unitInterval × Cylinder) :
    ℍ := unitDir (difference H sp)

theorem secant_norm {H : C(unitInterval × Cylinder, Ambient)}
    (hH : ∀ s, Topology.IsEmbedding fun p => H (s, p)) (sp : unitInterval × Cylinder) :
    ‖secant H sp‖ = 1 :=
  unitDir_norm (difference_ne_zero hH sp)

theorem secant_square {H : C(unitInterval × Cylinder, Ambient)}
    (hH : ∀ s, Topology.IsEmbedding fun p => H (s, p)) (sp : unitInterval × Cylinder) :
    secant H sp * secant H sp = -1 := by
  refine pure_square _ ?_ (secant_norm hH sp)
  simp only [secant, unitDir, Quaternion.re_smul, difference, Quaternion.re_sub]
  change ‖difference H sp‖⁻¹ • ((0 : ℝ) - 0) = 0
  simp

theorem secant_flip (H : C(unitInterval × Cylinder, Ambient)) (s : unitInterval) (p : Cylinder) :
    secant H (s, flip p) = -secant H (s, p) := by
  unfold secant difference
  rw [flip_flip, ← unitDir_neg, neg_sub]

theorem secant_base {H : C(unitInterval × Cylinder, Ambient)} {f : Cylinder → Ambient}
    (h0 : ∀ p, H (0, p) = f p) (hb : ∀ s p, p ∈ Bases → H (s, p) = f p)
    (s : unitInterval) (p : Cylinder) (hp : p ∈ Bases) :
    secant H (s, p) = secant H (0, p) := by
  have hflip : flip p ∈ Bases := hp
  simp only [secant, difference, hb s p hp, hb s (flip p) hflip, h0]

theorem secant_twist {H : C(unitInterval × Cylinder, Ambient)} {s : unitInterval} {n : ℕ}
    (hH : ∀ p, H (s, p) = twist n p) (p : Cylinder) :
    secant H (s, p) = axis ((Circle.exp (2 * angle n p.2) : ℂ) * (p.1 : ℂ)) := by
  let z : Circle := Circle.exp (2 * angle n p.2) * p.1
  have hz : (z : ℂ) = (Circle.exp (2 * angle n p.2) : ℂ) * (p.1 : ℂ) := rfl
  change unitDir (difference H (s, p)) = axis (z : ℂ)
  have ha : H (s, p) = ((z : ℂ), (p.2 : ℝ)) := (hH p).trans (twist_eq n p)
  have hb : H (s, flip p) = (-(z : ℂ), (p.2 : ℝ)) := by
    rw [hH, twist_eq]
    change ((Circle.exp (2 * angle n p.2) : ℂ) * ((-p.1 : Circle) : ℂ), (p.2 : ℝ)) = _
    rw [Circle.coe_neg, mul_neg, ← hz]
  have hdiff : difference H (s, p) = axis (z : ℂ) + axis (z : ℂ) := by
    unfold difference
    change vec (H (s, p)) - vec (H (s, flip p)) = _
    rw [ha, hb]
    apply Quaternion.ext
    · change (0 : ℝ) - 0 = 0 + 0
      ring
    · change (p.2 : ℝ) - (p.2 : ℝ) = 0 + 0
      ring
    · change (z : ℂ).re - (-(z : ℂ)).re = (z : ℂ).re + (z : ℂ).re
      simp [sub_neg_eq_add]
    · change (z : ℂ).im - (-(z : ℂ)).im = (z : ℂ).im + (z : ℂ).im
      simp [sub_neg_eq_add]
  rw [hdiff, unitDir_two (norm_axis z)]

/-- The real component and signed axial component of a quaternion commuting with
the imaginary axis x. Together they determine whether that quaternion is zero. -/
noncomputable def phase (q x : ℍ) : ℂ := ⟨q.re, -(q * x).re⟩

theorem phase_conj (q x : ℍ) : phase q (-x) = star (phase q x) := by
  apply Complex.ext
  · rfl
  · simp [phase]

theorem phase_ne_zero {q x : ℍ} (hq : q ≠ 0) (hx : x ≠ 0) (hpure : x.re = 0)
    (hc : q * x = x * q) : phase q x ≠ 0 := by
  intro h
  have hq0 : q.re = 0 := congrArg Complex.re h
  have hm : -(q*x).re = 0 := congrArg Complex.im h
  have hm0 := neg_eq_zero.mp hm
  have hs : star (q * x) = q * x := by
    rw [star_mul, Quaternion.star_eq_neg.mpr hpure, Quaternion.star_eq_neg.mpr hq0, neg_mul_neg, hc]
  have hmul := Quaternion.star_eq_self.mp hs
  rw [hm0] at hmul
  exact mul_ne_zero hq hx (by simpa using hmul)

theorem phase_real (a : ℝ) (x : ℍ) (hx : x.re = 0) :
    phase (a : ℍ) x = (a : ℂ) := by
  apply Complex.ext
  · exact Quaternion.re_coe a
  · change -((a : ℍ) * x).re = (a : ℂ).im
    simp [Quaternion.coe_mul_eq_smul, hx]

theorem cont_phase {A : Type*} [TopologicalSpace A] {q x : A → ℍ}
    (hq : Continuous q) (hx : Continuous x) : Continuous fun a => phase (q a) (x a) := by
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((Quaternion.continuous_re.comp hq).prodMk ((Quaternion.continuous_re.comp (hq.mul hx)).neg))

theorem isotopy_requires_even (n : ℕ) (h : IsotopicRel (twist n) (twist 0)) : Even n := by
  by_contra hn
  have hodd := Nat.not_even_iff_odd.mp hn
  obtain ⟨H, hH, h0, h1, hb⟩ := h
  obtain ⟨Q, hQ, hnQ, hfQ, hbQ, haQ⟩ :=
    transport (secant H) (unitDir_cont (cont_difference H) (difference_ne_zero hH))
      (secant_norm hH) (secant_square hH) (secant_flip H) (secant_base h0 hb)
  let q (p : Cylinder) := Q p * spin (angle n p.2)
  let x (p : Cylinder) := axis (p.1 : ℂ)
  have hq : Continuous q := hQ.mul (cont_spin.comp ((cont_angle n).comp continuous_snd))
  have hx : Continuous x :=
    cont_vec.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
  have heq (p : Cylinder) : q p * x p = x p * q p := by
    have hbeg := secant_twist h0 p
    have hend : secant H (1, p) = x p := by
      simpa [angle, x] using secant_twist h1 p
    have hh := haQ p
    rw [hbeg, ← spin_axis, hend] at hh
    apply mul_right_cancel₀ (b := star (spin (angle n p.2))) (by
      exact star_ne_zero.mpr (spin_ne_zero _))
    simpa only [q, x, mul_assoc, spin_star, mul_one] using hh
  have hphase (p : Cylinder) : phase (q p) (x p) ≠ 0 :=
    phase_ne_zero (mul_ne_zero (hnQ p) (spin_ne_zero _)) (axis_ne_zero p.1) rfl (heq p)
  let W (tz : unitInterval × Circle) := unitDir (phase (q (tz.2, tz.1)) (x (tz.2, tz.1)))
  refine no_phase W ?_ (fun tz => unitDir_norm (hphase _)) ?_ ?_ ?_
  · exact unitDir_cont ((cont_phase hq hx).comp (continuous_snd.prodMk continuous_fst))
      (fun tz => hphase (tz.2, tz.1))
  · intro t z
    have hqf : q (-z, t) = q (z, t) := by
      change Q (flip (z, t)) * spin (angle n t) = Q (z, t) * spin (angle n t)
      rw [hfQ]
    have hxf : x (-z, t) = -x (z, t) := axis_neg z
    simp only [W, hqf, hxf, phase_conj]
    unfold unitDir
    simp
  · intro z
    have hbase : (z, (0 : unitInterval)) ∈ Bases := Or.inl rfl
    have hq0 : q (z, 0) = 1 := by simp [q, hbQ _ hbase, angle_zero, spin_zero]
    change unitDir (phase (q (z, 0)) (x (z, 0))) = 1
    rw [hq0, ← Quaternion.coe_one, phase_real 1 _ rfl]
    simp [unitDir]
  · intro z
    have hbase : (z, (1 : unitInterval)) ∈ Bases := Or.inr rfl
    have hq1 : q (z, 1) = -1 := by
      simp [q, hbQ _ hbase, angle_one, spin_nat_pi, hodd.neg_one_pow]
    change unitDir (phase (q (z, 1)) (x (z, 1))) = -1
    rw [hq1, ← Quaternion.coe_one, ← Quaternion.coe_neg, phase_real (-1) _ rfl]
    simp [unitDir]


theorem quaternion_star_mul_unit {q : ℍ} (h : ‖q‖ = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h, mul_one,
    Quaternion.coe_one]

/-! ## Isotopy for an even number of turns -/

def basisJ : ℍ := ⟨0, 0, 1, 0⟩

theorem norm_basisJ : ‖basisJ‖ = 1 := by
  have h : Quaternion.normSq basisJ = 1 := by
    rw [Quaternion.normSq_def']
    norm_num [basisJ]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg basisJ]

theorem norm_spin (a : ℝ) : ‖spin a‖ = 1 := by
  have h := spin_normSq a
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (spin a)]

noncomputable def blend (n : ℕ) (st : unitInterval × unitInterval) : ℍ :=
  (1 - (st.1 : ℝ)) • spin (angle n st.2) + (st.1 : ℝ) • basisJ

theorem cont_blend (n : ℕ) : Continuous (blend n) := by
  have h := continuous_subtype_val.comp (continuous_fst (X := unitInterval) (Y := unitInterval))
  exact ((continuous_const.sub h).smul (cont_spin.comp ((cont_angle n).comp continuous_snd))).add
    (h.smul continuous_const)

theorem blend_start (n : ℕ) (t : unitInterval) : blend n (0, t) = spin (angle n t) := by
  simp [blend]

theorem blend_end (n : ℕ) (t : unitInterval) : blend n (1, t) = basisJ := by
  simp [blend]

theorem blend_ne_zero (n : ℕ) (st : unitInterval × unitInterval) : blend n st ≠ 0 := by
  rcases st with ⟨s, t⟩
  intro h
  have hs : (s : ℝ) = 0 := by
    have hh := congrArg (fun q : ℍ => q.imJ) h
    simp only [blend, Quaternion.imJ_add, Quaternion.imJ_smul,
      spin, Quaternion.imJ_coeComplex, smul_zero, zero_add] at hh
    change (s : ℝ) • (1 : ℝ) = 0 at hh
    simpa using hh
  have hs' : s = 0 := Subtype.ext hs
  rw [hs', blend_start] at h
  exact spin_ne_zero _ h

/-- The blend avoids zero by using a direction orthogonal to the spin plane.
Normalizing and dividing by the value at height zero keeps the rotation based. -/
noncomputable def rotor (n : ℕ) (st : unitInterval × unitInterval) : ℍ :=
  star (unitDir (blend n (st.1, 0))) * unitDir (blend n st)

theorem cont_rotor (n : ℕ) : Continuous (rotor n) := by
  have h := unitDir_cont (cont_blend n) (blend_ne_zero n)
  exact (h.comp (continuous_fst.prodMk continuous_const)).star.mul h

theorem norm_rotor (n : ℕ) (st : unitInterval × unitInterval) : ‖rotor n st‖ = 1 := by
  simp [rotor, norm_mul, unitDir_norm (blend_ne_zero n _)]

theorem rotor_start (n : ℕ) (t : unitInterval) : rotor n (0, t) = spin (angle n t) := by
  simp [rotor, blend_start, angle_zero, spin_zero, unitDir_of_norm_one (norm_spin (angle n t)),
    unitDir_of_norm_one (norm_one : ‖(1 : ℍ)‖ = 1)]

theorem rotor_end (n : ℕ) (t : unitInterval) : rotor n (1, t) = 1 := by
  simp only [rotor, blend_end, unitDir_of_norm_one norm_basisJ, quaternion_star_mul_unit norm_basisJ]

theorem rotor_bottom (n : ℕ) (s : unitInterval) : rotor n (s, 0) = 1 :=
  quaternion_star_mul_unit (unitDir_norm (blend_ne_zero n _))

theorem rotor_top {n : ℕ} (hn : Even n) (s : unitInterval) : rotor n (s, 1) = 1 := by
  have h : blend n (s, 1) = blend n (s, 0) := by
    simp [blend, angle_one, angle_zero, spin_zero, spin_nat_pi, hn.neg_one_pow]
  unfold rotor
  change star (unitDir (blend n (s, 0))) * unitDir (blend n (s, 1)) = 1
  rw [h]
  exact quaternion_star_mul_unit (unitDir_norm (blend_ne_zero n _))

noncomputable def action (q v : ℍ) : ℍ := q * v * star q

theorem action_pure (q : ℍ) {v : ℍ} (hv : v.re = 0) : (action q v).re = 0 := by
  apply Quaternion.star_eq_neg.mp
  rw [action, star_mul, star_mul, star_star, Quaternion.star_eq_neg.mpr hv]
  simp [mul_assoc]

theorem norm_action {q : ℍ} (hq : ‖q‖ = 1) (v : ℍ) : ‖action q v‖ = ‖v‖ := by
  simp [action, norm_mul, hq]

theorem action_left_cancel {q v w : ℍ} (hq : ‖q‖ = 1) (h : action q v = action q w) : v = w := by
  have hq0 : q ≠ 0 := by
    rw [← norm_ne_zero_iff, hq]
    exact one_ne_zero
  exact mul_left_cancel₀ hq0 (mul_right_cancel₀ (star_ne_zero.mpr hq0) h)

/-- Conjugation preserves the distance to the origin. On the starting cylinder
that distance distinguishes all heights, so each slice of the deformation
remains injective even while its horizontal circles tilt. -/
theorem even_gives_isotopy (n : ℕ) (hn : Even n) : IsotopicRel (twist n) (twist 0) := by
  let v (p : Cylinder) := vec (p.1, p.2)
  have hv : Continuous v := cont_vec.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  let q (sp : unitInterval × Cylinder) := rotor n (sp.1, sp.2.2)
  have hq : Continuous q := (cont_rotor n).comp (continuous_fst.prodMk
    (continuous_snd.comp continuous_snd))
  let H (sp : unitInterval × Cylinder) := coords (action (q sp) (v sp.2))
  have hH : Continuous H := cont_coords.comp
    ((hq.mul (hv.comp continuous_snd)).mul hq.star)
  have hvH (sp : unitInterval × Cylinder) : vec (H sp) = action (q sp) (v sp.2) :=
    vec_coords (action_pure _ rfl)
  have hnorm (sp : unitInterval × Cylinder) :
      Quaternion.normSq (vec (H sp)) = 1 + (sp.2.2 : ℝ) ^ 2 := by
    have h : ‖vec (H sp)‖ = ‖v sp.2‖ := (congrArg norm (hvH sp)).trans
      (norm_action (norm_rotor n (sp.1, sp.2.2)) _)
    rw [Quaternion.normSq_eq_norm_mul_self, h, ← Quaternion.normSq_eq_norm_mul_self]
    exact normSq_vec _ _
  have h0 (p : Cylinder) : H (0, p) = twist n p := by
    apply vec_injective
    rw [hvH, twist_eq]
    change action (rotor n (0, p.2)) (vec (p.1, p.2)) = _
    rw [rotor_start]
    exact vec_spin _ _ _
  have hfix (s : unitInterval) (p : Cylinder) (h : q (s, p) = 1) :
      H (s, p) = twist 0 p := by
    apply vec_injective
    rw [hvH, h, twist_zero]
    simp [action, v]
  refine ⟨⟨H, hH⟩, ?_, h0, fun p => hfix 1 p (rotor_end _ _), ?_⟩
  · intro s
    apply ((hH.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding ?_).isEmbedding
    intro p p' hp
    change H (s, p) = H (s, p') at hp
    have hpow := (hnorm (s, p)).symm.trans
      ((congrArg (fun a => Quaternion.normSq (vec a)) hp).trans (hnorm (s, p')))
    have ht : p.2 = p'.2 := Subtype.ext
      ((sq_eq_sq₀ p.2.property.1 p'.2.property.1).1 (add_left_cancel hpow))
    have hqp : q (s, p) = q (s, p') := congrArg (fun t => rotor n (s, t)) ht
    have he := (hvH (s, p)).symm.trans ((congrArg vec hp).trans (hvH (s, p')))
    rw [← hqp] at he
    have hz := vec_injective (action_left_cancel (norm_rotor n (s, p.2)) he)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hz)) ht
  · intro s p hp
    have h (u : unitInterval) : q (u, p) = 1 := by
      change p.2 = 0 ∨ p.2 = 1 at hp
      change rotor n (u, p.2) = 1
      rcases hp with hp | hp
      · rw [hp, rotor_bottom]
      · rw [hp, rotor_top hn]
    exact (hfix s p (h s)).trans ((hfix 0 p (h 0)).symm.trans (h0 p))

end OMA.S_mo_160322

theorem OMA.solution : type_of% @OMA.S_mo_160322.main := by
  intro n
  exact ⟨OMA.S_mo_160322.isotopy_requires_even n, OMA.S_mo_160322.even_gives_isotopy n⟩
