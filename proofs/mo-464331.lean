import OMAStatements.S_mo_464331

open OMA.S_mo_464331
open Function Set Filter Topology
open scoped ContDiff

private def openQuadrant : Set Space :=
  {p | 0 < p 0 ∧ 0 < p 1 ∧ p 2 = 0}

private def closedQuadrant : Set Space :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 2 = 0}

private def positive : Set Plane := {a | 0 < a.1 ∧ 0 < a.2}

private noncomputable def planar : Plane →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

@[simp] private theorem planar_x (a : Plane) : planar a 0 = a.1 := by
  norm_num [planar, PiLp.smul_apply, PiLp.single_apply]

@[simp] private theorem planar_y (a : Plane) : planar a 1 = a.2 := by
  norm_num [planar, PiLp.smul_apply, PiLp.single_apply]

@[simp] private theorem planar_z (a : Plane) : planar a 2 = 0 := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [planar, PiLp.smul_apply, h20, h21]

private def coord (i : Fin 3) : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

private theorem continuous_coord (i : Fin 3) : Continuous (fun p : Space => p i) :=
  (coord i).continuous

private def xy (p : Space) : Plane := (p 0, p 1)

private theorem continuous_xy : Continuous xy :=
  (continuous_coord 0).prodMk (continuous_coord 1)

private theorem xy_planar (a : Plane) : xy (planar a) = a := by
  ext <;> simp [xy]

private theorem planar_xy (p : Space) (hz : p 2 = 0) : planar (xy p) = p := by
  ext i
  fin_cases i <;> simp [xy, hz]

private theorem positive_open : IsOpen positive :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)

private def chartOfInverse {model : Set Plane} {S : Set Space} {U : Set Plane}
    (hU : IsOpen U) (f : Plane → Space) (g : Space → Plane)
    (hf : Continuous f) (hg : Continuous g)
    (hinto : MapsTo f (U ∩ model) S) (hback : MapsTo g S (U ∩ model))
    (hleft : LeftInvOn g f (U ∩ model)) (hright : RightInvOn g f S) :
    SurfaceChart model S := by
  let e : ↥(U ∩ model) ≃ₜ S :=
    { toFun := fun a => ⟨f a, hinto a.2⟩
      invFun := fun p => ⟨g p, hback p.2⟩
      left_inv := fun a => Subtype.ext (hleft a.2)
      right_inv := fun p => Subtype.ext (hright p.2)
      continuous_toFun := (hf.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hg.comp continuous_subtype_val).subtype_mk _ }
  have image_eq : f '' (U ∩ model) = S :=
    Subset.antisymm hinto.image_subset (fun p hp => ⟨g p, hback hp, hright hp⟩)
  refine ⟨U, hU, f, hinto, IsEmbedding.subtypeVal.comp e.isEmbedding, ?_⟩
  rw [image_eq]
  have hpre : ((Subtype.val : S → Space) ⁻¹' S : Set S) = univ :=
    eq_univ_of_forall fun p => p.2
  rw [hpre]
  exact isOpen_univ

private noncomputable def interiorChart : SurfaceChart univ openQuadrant :=
  chartOfInverse positive_open planar xy planar.continuous continuous_xy
    (fun a ha => by
      have h : 0 < a.1 ∧ 0 < a.2 := ha.1
      simpa [openQuadrant] using h)
    (fun p hp => ⟨⟨hp.1, hp.2.1⟩, mem_univ _⟩)
    (fun a _ => xy_planar a)
    (fun p hp => planar_xy p hp.2.2)

private theorem interiorChart_derivative {a : Plane} (ha : a ∈ interiorChart.source ∩ univ) :
    fderivWithin ℝ interiorChart.param (interiorChart.source ∩ univ) a = planar :=
  planar.hasFDerivAt.hasFDerivWithinAt.fderivWithin
    ((positive_open.inter isOpen_univ).uniqueDiffOn a ha)

private noncomputable def upward : Space := EuclideanSpace.single 2 1

private theorem oriented_openQuadrant :
    IsOrientedC1Surface openQuadrant (fun _ => upward) := by
  refine ⟨continuous_const, fun p => ⟨?_, interiorChart, xy p, ?_, ?_, ?_, ?_⟩⟩
  · simp [upward]
  · exact ⟨⟨p.2.1, p.2.2.1⟩, mem_univ _⟩
  · exact planar_xy p p.2.2.2
  · refine ⟨planar.contDiff.contDiffOn, fun a ha => ?_⟩
    rw [interiorChart_derivative ha]
    intro u v huv
    simpa only [xy_planar] using congrArg xy huv
  · intro v
    have h : xy p ∈ interiorChart.source ∩ univ := ⟨⟨p.2.1, p.2.2.1⟩, mem_univ _⟩
    rw [interiorChart_derivative h]
    simp [upward, EuclideanSpace.inner_single_left]

private theorem closure_openQuadrant : closure openQuadrant = closedQuadrant := by
  have hclosed : IsClosed closedQuadrant :=
    (isClosed_le continuous_const (continuous_coord 0)).inter
      ((isClosed_le continuous_const (continuous_coord 1)).inter
        (isClosed_eq (continuous_coord 2) continuous_const))
  refine Subset.antisymm (closure_minimal ?_ hclosed) ?_
  · intro p hp
    exact ⟨hp.1.le, hp.2.1.le, hp.2.2⟩
  · intro p hp
    let v : Space := planar (1, 1)
    let step : ℝ → Space := fun t => p + t • v
    have hstep : Continuous step := by
      dsimp [step]
      fun_prop
    have hlim : Tendsto step (𝓝[>] (0 : ℝ)) (𝓝 p) := by
      have ht : ContinuousWithinAt step (Ioi 0) 0 := hstep.continuousAt.continuousWithinAt
      simpa [step] using ht.tendsto
    apply mem_closure_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    change 0 < t at ht
    change 0 < (step t) 0 ∧ 0 < (step t) 1 ∧ (step t) 2 = 0
    simp only [step, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planar_x, planar_y,
      planar_z, mul_one, mul_zero, add_zero]
    exact ⟨add_pos_of_nonneg_of_pos hp.1 ht, add_pos_of_nonneg_of_pos hp.2.1 ht, hp.2.2⟩

private noncomputable def foldChartMap (a : Plane) : Space :=
  planar (a.2 + max a.1 0, a.2 + max (-a.1) 0)

private noncomputable def unfoldChartMap (p : Space) : Plane :=
  (p 0 - p 1, min (p 0) (p 1))

private theorem continuous_foldChartMap : Continuous foldChartMap := by
  unfold foldChartMap
  exact planar.continuous.comp
    ((continuous_snd.add (continuous_fst.max continuous_const)).prodMk
      (continuous_snd.add (continuous_fst.neg.max continuous_const)))

private theorem continuous_unfoldChartMap : Continuous unfoldChartMap :=
  ((continuous_coord 0).sub (continuous_coord 1)).prodMk
    ((continuous_coord 0).min (continuous_coord 1))

private theorem fold_left (a : Plane) : unfoldChartMap (foldChartMap a) = a := by
  rcases le_total 0 a.1 with h | h
  · have hn : -a.1 ≤ 0 := neg_nonpos.mpr h
    apply Prod.ext
    · simp only [unfoldChartMap, foldChartMap, planar_x, planar_y, max_eq_left h,
        max_eq_right hn, add_zero]
      ring
    · simp only [unfoldChartMap, foldChartMap, planar_x, planar_y, max_eq_left h,
        max_eq_right hn, add_zero]
      exact min_eq_right (by linarith)
  · have hn : 0 ≤ -a.1 := neg_nonneg.mpr h
    apply Prod.ext
    · simp only [unfoldChartMap, foldChartMap, planar_x, planar_y, max_eq_right h,
        max_eq_left hn, add_zero]
      ring
    · simp only [unfoldChartMap, foldChartMap, planar_x, planar_y, max_eq_right h,
        max_eq_left hn, add_zero]
      exact min_eq_left (by linarith)

private theorem fold_right {p : Space} (hp : p ∈ closedQuadrant) :
    foldChartMap (unfoldChartMap p) = p := by
  have hpair : (min (p 0) (p 1) + max (p 0 - p 1) 0,
      min (p 0) (p 1) + max (-(p 0 - p 1)) 0) = xy p := by
    rcases le_total (p 1) (p 0) with h | h
    · have hsub : 0 ≤ p 0 - p 1 := sub_nonneg.mpr h
      have hn : -(p 0 - p 1) ≤ 0 := neg_nonpos.mpr hsub
      rw [xy, min_eq_right h, max_eq_left hsub, max_eq_right hn]
      congr 1 <;> ring
    · have hsub : p 0 - p 1 ≤ 0 := sub_nonpos.mpr h
      have hn : 0 ≤ -(p 0 - p 1) := neg_nonneg.mpr hsub
      rw [xy, min_eq_left h, max_eq_right hsub, max_eq_left hn]
      congr 1 <;> ring
  exact (congrArg (fun a => planar a) hpair).trans (planar_xy p hp.2.2)

private noncomputable def cornerChart : SurfaceChart halfPlane closedQuadrant :=
  chartOfInverse isOpen_univ foldChartMap unfoldChartMap
    continuous_foldChartMap continuous_unfoldChartMap
    (fun a ha => by
      have ht : 0 ≤ a.2 := ha.2
      simp only [closedQuadrant, mem_ofPred_eq, foldChartMap, planar_x, planar_y, planar_z]
      exact ⟨add_nonneg ht (le_max_right _ _), add_nonneg ht (le_max_right _ _), trivial⟩)
    (fun p hp => ⟨mem_univ _, le_min hp.1 hp.2.1⟩)
    (fun a _ => fold_left a)
    (fun _ hp => fold_right hp)

private theorem topological_closedQuadrant : IsTopologicalSurfaceWithBoundary closedQuadrant :=
  fun p hp => ⟨cornerChart, unfoldChartMap p, ⟨mem_univ _, le_min hp.1 hp.2.1⟩, fold_right hp⟩

private theorem closedQuadrant_coord_nonneg {p : Space} (hp : p ∈ closedQuadrant) (i : Fin 3) :
    0 ≤ p i := by
  fin_cases i
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2.ge

private theorem not_regular_closedQuadrant : ¬ IsC1SurfaceWithBoundary closedQuadrant := by
  intro h
  have hzero : (0 : Space) ∈ closedQuadrant := by simp [closedQuadrant]
  obtain ⟨c, a, ha, hca, hc⟩ := h 0 hzero
  let L := fderivWithin ℝ c.param (c.source ∩ halfPlane) a
  have hL : HasFDerivWithinAt c.param L (c.source ∩ halfPlane) a :=
    (hc.1.differentiableOn (by norm_num) a ha).hasFDerivWithinAt
  let line : ℝ → Plane := fun t => (t + a.1, a.2)
  have hline : HasDerivAt line ((1, 0) : Plane) 0 :=
    ((hasDerivAt_id (0 : ℝ)).add_const a.1).prodMk (hasDerivAt_const 0 a.2)
  have hline0 : line 0 = a := by simp [line]
  have hnear : ∀ᶠ t in 𝓝 0, line t ∈ c.source ∩ halfPlane := by
    have hopen : ∀ᶠ t in 𝓝 0, line t ∈ c.source :=
      hline.continuousAt.eventually_mem (hline0 ▸ c.source_open.mem_nhds ha.1)
    filter_upwards [hopen] with t ht
    exact ⟨ht, ha.2⟩
  have hd : HasDerivAt (c.param ∘ line) (L (1, 0)) 0 :=
    hL.comp_hasDerivAt_of_eq 0 hline hnear hline0.symm
  have hzeroL : L (1, 0) = 0 := by
    ext i
    have hmin : IsLocalMin (fun t => c.param (line t) i) 0 := by
      filter_upwards [hnear] with t ht
      rw [hline0, hca, PiLp.zero_apply]
      exact closedQuadrant_coord_nonneg (c.mapsTo ht) i
    have hd_coord : HasDerivAt (fun t => c.param (line t) i) (L (1, 0) i) 0 :=
      (coord i).hasFDerivAt.comp_hasDerivAt 0 hd
    rw [PiLp.zero_apply, ← hd_coord.deriv]
    exact hmin.deriv_eq_zero
  have hvanish : ((1, 0) : Plane) = 0 := hc.2 a ha (hzeroL.trans (map_zero L).symm)
  exact one_ne_zero (congrArg Prod.fst hvanish)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464331.main) := by
  intro h
  have htop : IsTopologicalSurfaceWithBoundary (closure openQuadrant) := by
    rw [closure_openQuadrant]
    exact topological_closedQuadrant
  have hreg := h openQuadrant (fun _ => upward) oriented_openQuadrant htop
    ⟨fun _ => upward, continuous_const, fun _ => rfl⟩
  rw [closure_openQuadrant] at hreg
  exact not_regular_closedQuadrant hreg
