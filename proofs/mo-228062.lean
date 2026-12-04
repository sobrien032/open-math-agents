import OMAStatements.S_mo_228062

namespace OMA.S_mo_228062

open MeasureTheory Filter Set
open scoped MeasureTheory Topology ENNReal NNReal RealInnerProductSpace

private def point (u v : ℝ) : E 2 := WithLp.toLp 2 ![u, v]

@[simp] private theorem point_zero (u v : ℝ) : point u v 0 = u := rfl
@[simp] private theorem point_one (u v : ℝ) : point u v 1 = v := rfl

private theorem isometry_point (u : ℝ) : Isometry (point u) := by
  apply Isometry.of_dist_eq
  intro v w
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem calibration_one : μH[(1 : ℝ)] (unitCube 1) = 1 := by
  let f : ℝ → E 1 := fun t => WithLp.toLp 2 (fun _ => t)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro a b
    simp [f, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have himage : f '' Icc (0 : ℝ) 1 = unitCube 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact fun _ => ht
    · intro hy
      refine ⟨y 0, hy 0, ?_⟩
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  rw [← himage, hf.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
    Real.volume_Icc]
  norm_num

private theorem hausdorff_plane : hausdorff 1 2 = μH[(1 : ℝ)] := by
  simp [hausdorff, calibration_one]

/-- The reciprocal abscissae in the MathOverflow comment by rozu. -/
private noncomputable def a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private noncomputable def length (n : ℕ) : ℝ := a n - a (n + 1)

private theorem a_pos (n : ℕ) : 0 < a n := by unfold a; positivity

private theorem a_anti : StrictAnti a := by
  intro m n h
  unfold a
  have hc : (m : ℝ) < n := by exact_mod_cast h
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private theorem length_nonneg (n : ℕ) : 0 ≤ length n :=
  sub_nonneg.mpr (a_anti (Nat.lt_succ_self n)).le

private theorem length_small (n : ℕ) : length n ≤ a n := by
  unfold length
  linarith [a_pos (n + 1)]

private theorem length_sq (n : ℕ) : length n ≤ (a n) ^ 2 := by
  have h₁ : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h₂ : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
  simp only [length, a, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith

private noncomputable def seg (n : ℕ) (u : ℝ) : Set (E 2) :=
  point u '' Icc 0 (length n)

private noncomputable def fiber (n : ℕ) : Set (E 2) := seg n (a n) ∪ seg n (-a n)

private noncomputable def exampleSet : Set (E 2) := {0} ∪ ⋃ n, fiber n

private theorem seg_measurable (n : ℕ) (u : ℝ) : MeasurableSet (seg n u) :=
  (isCompact_Icc.image (isometry_point u).continuous).isClosed.measurableSet

private theorem fiber_measurable (n : ℕ) : MeasurableSet (fiber n) :=
  (seg_measurable n _).union (seg_measurable n _)

private theorem seg_measure (n : ℕ) (u : ℝ) :
    μH[(1 : ℝ)] (seg n u) = ENNReal.ofReal (length n) := by
  rw [seg, (isometry_point u).hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Icc, sub_zero]

private theorem seg_disjoint (n : ℕ) : Disjoint (seg n (a n)) (seg n (-a n)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨v, _, rfl⟩ ⟨w, _, hw⟩
  have h := congrArg (fun y : E 2 => y 0) hw
  simp only [point_zero] at h
  linarith [a_pos n]

private theorem fiber_coords {n : ℕ} {y : E 2} (hy : y ∈ fiber n) :
    |y 0| = a n ∧ y 1 ∈ Icc 0 (length n) := by
  rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact ⟨abs_of_pos (a_pos n), hv⟩
  · exact ⟨by simp [abs_of_pos (a_pos n)], hv⟩

private theorem fiber_pairwise : Pairwise (fun n m => Disjoint (fiber n) (fiber m)) := by
  intro n m hnm
  refine Set.disjoint_left.mpr ?_
  intro y hn hm
  exact hnm (a_anti.injective ((fiber_coords hn).1.symm.trans (fiber_coords hm).1))

private theorem fiber_measure (n : ℕ) :
    μH[(1 : ℝ)] (fiber n) = ENNReal.ofReal (2 * length n) := by
  rw [fiber, measure_union (seg_disjoint n) (seg_measurable n (-a n)), seg_measure, seg_measure,
    two_mul, ENNReal.ofReal_add (length_nonneg n) (length_nonneg n)]

private theorem tail_sum (m : ℕ) :
    HasSum (fun j : ℕ => 2 * length (m + j)) (2 * a m) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => mul_nonneg (by norm_num) (length_nonneg (m + j))) _).2
  have ht : Tendsto (fun j : ℕ => a (j + m)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat m)
  have hlim : Tendsto (fun j : ℕ => a (m + j)) atTop (𝓝 0) :=
    ht.congr fun j => congrArg a (Nat.add_comm j m)
  have hsum : ∀ k : ℕ, (∑ j ∈ Finset.range k, 2 * length (m + j)) =
      2 * (a m - a (m + k)) := by
    intro k
    rw [← Finset.mul_sum]
    exact congrArg (fun t : ℝ => 2 * t) (Finset.sum_range_sub' (fun j => a (m + j)) k)
  simp only [hsum]
  simpa using (tendsto_const_nhds.sub hlim).const_mul (2 : ℝ)

private theorem tail_measure (m : ℕ) :
    μH[(1 : ℝ)] (⋃ j : ℕ, fiber (m + j)) = ENNReal.ofReal (2 * a m) := by
  rw [measure_iUnion (fun _ _ h => fiber_pairwise (fun e => h (Nat.add_left_cancel e)))
    (fun j => fiber_measurable (m + j))]
  simp only [fiber_measure]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by norm_num) (length_nonneg (m+j)))
    (tail_sum m).summable, (tail_sum m).tsum_eq]

private theorem origin_union (s : Set (E 2)) :
    μH[(1 : ℝ)] ({0} ∪ s) = μH[(1 : ℝ)] s :=
  by
    have : NullSingletonClass (μH[(1 : ℝ)] : Measure (E 2)) :=
      Measure.nullSingletonClass_hausdorff _ (by norm_num)
    exact measure_congr (union_ae_eq_right_of_ae_eq_empty (ae_eq_empty.mpr (by simp)))

private theorem example_mass : μH[(1 : ℝ)] exampleSet = ENNReal.ofReal 2 := by
  rw [exampleSet, origin_union]
  simpa [a] using tail_measure 0

private noncomputable def start (e : Bool × ℕ) : ℝ :=
  if e.1 then a e.2 else -a e.2

private def fromLine (u : ℝ) (z : E 1) : E 2 := point u (z 0)

private theorem example_rectifiable : rectifiable 1 2 exampleSet := by
  unfold rectifiable
  rw [hausdorff_plane]
  refine ⟨?_, ?_, Bool × ℕ, inferInstance,
    (fun e => {z | z 0 ∈ Icc 0 (length e.2)}),
    (fun e => fromLine (start e)), ?_, ?_⟩
  · exact ((measurableSet_singleton 0).union (MeasurableSet.iUnion fiber_measurable)).nullMeasurableSet
  · have : IsFiniteMeasure (((μH[(1 : ℝ)]) : Measure (E 2)).restrict exampleSet) :=
      ⟨by rw [Measure.restrict_apply_univ, example_mass]; exact ENNReal.ofReal_lt_top⟩
    infer_instance
  · intro e
    refine ⟨1, ?_⟩
    apply LipschitzWith.lipschitzOnWith
    have hl : LipschitzWith 1 (fun z : E 1 => z 0) :=
      LipschitzWith.of_dist_le_mul (fun x y => by simpa using PiLp.dist_apply_le x y 0)
    change LipschitzWith 1 (point (start e) ∘ (fun z : E 1 => z 0))
    simpa only [one_mul] using (isometry_point (start e)).lipschitz.comp hl
  · have : NullSingletonClass (μH[(1 : ℝ)] : Measure (E 2)) :=
      Measure.nullSingletonClass_hausdorff _ (by norm_num)
    refine measure_mono_null (t := {0}) ?_ (by simp)
    intro y hy
    rcases hy.1 with hy0 | hyF
    · exact hy0
    exfalso
    apply hy.2
    obtain ⟨n, h⟩ := Set.mem_iUnion.mp hyF
    rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨(true, n), WithLp.toLp 2 (fun _ => t), ht, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨(false, n), WithLp.toLp 2 (fun _ => t), ht, rfl⟩

private noncomputable def basis : OrthonormalBasis (Fin 2) ℝ (E 2) :=
  EuclideanSpace.basisFun (Fin 2) ℝ

private theorem cube_coords {y : E 2} {r : ℝ} :
    y ∈ cube 1 basis 0 r ↔ |y 0| ≤ r / 2 ∧ |y 1| ≤ r / 2 := by
  simp [cube, basis, Fin.forall_fin_two]

private theorem normal_inner (y : E 2) :
    ⟪basis (Fin.last 1), y⟫ = y 1 := by
  simp [basis, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, show Fin.last 1 = 1 from rfl]

private theorem coord_zero_le_norm (y : E 2) : |y 0| ≤ ‖y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0

private theorem example_approx_tangent : approxTangent 1 exampleSet 0 (basis (Fin.last 1)) := by
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hempty : exampleSet ∩ Metric.closedBall 0 r ∩
      {y : E 2 | ε * ‖y - 0‖ < |⟪basis (Fin.last 1), y - 0⟫|} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y ⟨⟨hy, hyball⟩, hycone⟩
    change ε * ‖y - 0‖ < |⟪basis (Fin.last 1), y - 0⟫| at hycone
    rw [sub_zero, normal_inner] at hycone
    have hyNorm : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hyball
    rcases hy with hy0 | hyF
    · rw [Set.mem_singleton_iff.mp hy0] at hycone
      simp at hycone
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hyF
    obtain ⟨hzero, hone⟩ := fiber_coords hn
    have ha : a n ≤ ‖y‖ := hzero ▸ coord_zero_le_norm y
    have hay : a n ≤ ε := ha.trans (hyNorm.trans hr.2.le)
    apply (not_lt_of_ge ?_) hycone
    rw [abs_of_nonneg hone.1]
    calc
      y 1 ≤ length n := hone.2
      _ ≤ (a n) ^ 2 := length_sq n
      _ ≤ ε * ‖y‖ := by
        rw [pow_two]
        exact mul_le_mul hay ha (a_pos n).le hε.le
  simp only [hempty, measure_empty, ENNReal.zero_div]

private theorem projected_point (u v : ℝ) :
    project 2 0 (basis (Fin.last 1)) (point u v) = point u 0 := by
  have hb : basis (Fin.last 1) = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [basis, EuclideanSpace.basisFun_apply]
    rfl
  have hnorm : ‖basis (Fin.last 1)‖ = 1 := by
    rw [hb, EuclideanSpace.single, PiLp.norm_single, norm_one]
  rw [project, sub_zero, zero_add, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ hnorm, normal_inner, point_one, hb]
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

private theorem projected_zero (r : ℝ) :
    hausdorff 1 2
      (project 2 0 (basis (Fin.last 1)) '' (cube 1 basis 0 r ∩ exampleSet)) = 0 := by
  rw [hausdorff_plane]
  let S : Set (E 2) :=
    {0} ∪ Set.range (fun n => point (a n) 0) ∪ Set.range (fun n => point (-a n) 0)
  have hc : S.Countable := ((Set.countable_singleton _).union (Set.countable_range _)).union
    (Set.countable_range _)
  have : NullSingletonClass (μH[(1 : ℝ)] : Measure (E 2)) :=
    Measure.nullSingletonClass_hausdorff _ (by norm_num)
  refine measure_mono_null ?_ (hc.measure_zero _)
  rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
  rcases hy with hy0 | hyF
  · rw [Set.mem_singleton_iff.mp hy0]
    apply Or.inl (Or.inl ?_)
    simp [project]
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hyF
  rcases hn with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact Or.inl (Or.inr ⟨n, (projected_point _ _).symm⟩)
  · exact Or.inr ⟨n, (projected_point _ _).symm⟩

/-- In a closed square, every admitted vertical fiber lies entirely in the square. -/
private theorem tail_cut {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hm : a m ≤ r / 2) (hprev : ∀ j < m, r / 2 < a j) :
    cube 1 basis 0 r ∩ exampleSet = {0} ∪ ⋃ j : ℕ, fiber (m + j) := by
  ext y
  constructor
  · rintro ⟨hy, hy0 | hyF⟩
    · exact Or.inl hy0
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hyF
    have hsmall : a n ≤ r / 2 := (fiber_coords hn).1 ▸ (cube_coords.mp hy).1
    have hmn : m ≤ n := le_of_not_gt (fun h => (not_lt_of_ge hsmall) (hprev n h))
    exact Or.inr (Set.mem_iUnion.mpr ⟨n - m, by simpa [Nat.add_sub_of_le hmn] using hn⟩)
  · intro hy
    rcases hy with hy0 | hyF
    · rw [Set.mem_singleton_iff.mp hy0]
      exact ⟨cube_coords.mpr (by simp; positivity), Or.inl rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyF
    refine ⟨cube_coords.mpr ?_, Or.inr (Set.mem_iUnion.mpr ⟨m + j, hj⟩)⟩
    have hle : a (m + j) ≤ r / 2 := (a_anti.antitone (Nat.le_add_right m j)).trans hm
    obtain ⟨ha, hv⟩ := fiber_coords hj
    exact ⟨ha ▸ hle, (abs_of_nonneg hv.1).symm ▸ hv.2.trans ((length_small _).trans hle)⟩

private theorem mass_bounds {r : ℝ} (hr : 0 < r) (hr2 : r < 2) :
    ENNReal.ofReal (1 / (1 + r / 2)) ≤
      hausdorff 1 2 (cube 1 basis 0 r ∩ exampleSet) / ENNReal.ofReal r ∧
      hausdorff 1 2 (cube 1 basis 0 r ∩ exampleSet) / ENNReal.ofReal r ≤ 1 := by
  have hex : ∃ n : ℕ, a n ≤ r / 2 := by
    obtain ⟨n, hn⟩ := exists_nat_ge (1 / (r / 2))
    refine ⟨n, (div_le_iff₀ (by positivity)).2 ?_⟩
    have hc := (div_le_iff₀ (show 0 < r / 2 by positivity)).mp hn
    nlinarith
  let m := Nat.find hex
  have hm : a m ≤ r / 2 := Nat.find_spec hex
  have hprev : ∀ j < m, r / 2 < a j := fun j hj => lt_of_not_ge (Nat.find_min hex hj)
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, a] at hm
    norm_num at hm
    linarith
  have ham : 1 / (1 + r / 2) ≤ 2 * a m / r := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have h := hprev k (by rw [hk]; exact Nat.lt_succ_self k)
    rw [a, lt_div_iff₀ (by positivity)] at h
    rw [hk, a, Nat.cast_succ, mul_one_div, div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have hcu := tail_cut hr hm hprev
  rw [hausdorff_plane, hcu, origin_union, tail_measure, ← ENNReal.ofReal_div_of_pos hr]
  constructor
  · exact ENNReal.ofReal_le_ofReal ham
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hr).2 (by linarith))

private theorem example_density : densityOne 1 (fun r => cube 1 basis 0 r ∩ exampleSet) := by
  unfold densityOne
  simp only [pow_one]
  have hl : Tendsto (fun r : ℝ => ENNReal.ofReal (1 / (1 + r / 2))) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun r : ℝ => 1 / (1 + r / 2)) 0 := by
      apply continuousAt_const.div₀ (continuous_const.add (continuous_id.div_const 2)).continuousAt
      norm_num
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with r hr
    exact (mass_bounds hr.1 hr.2).1
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with r hr
    exact (mass_bounds hr.1 hr.2).2

end OMA.S_mo_228062

open OMA.S_mo_228062 MeasureTheory Filter Set
open scoped Topology ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228062.main) := by
  intro h
  have hd := h 1 exampleSet 0 basis example_rectifiable (Or.inl rfl)
    example_approx_tangent example_density
  have hzero : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[>] 0) (𝓝 1) := by
    refine hd.congr' (Eventually.of_forall fun r => ?_)
    change hausdorff 1 2
      (project 2 0 (basis (Fin.last 1)) '' (cube 1 basis 0 r ∩ exampleSet)) /
        ENNReal.ofReal (r ^ 1) = 0
    rw [projected_zero, ENNReal.zero_div]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hzero)
