import OMAStatements.S_mo_453817

open Filter Topology
open scoped ENNReal InnerProductSpace

namespace OMA.S_mo_453817

set_option maxHeartbeats 1000000 in
private lemma tendsto_strong {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type*} {l : Filter ι} {f : ι → U H} {u : U H} :
    Tendsto f l (@nhds (U H) (strong H) u) ↔
      ∀ x : H, Tendsto (fun i => (f i).val x) l (𝓝 (u.val x)) := by
  let g : U H → (H →Lₚₜ[ℂ] H) :=
    fun w => ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H w.val
  have h : @nhds (U H) (strong H) u = comap g (𝓝 (g u)) :=
    nhds_induced g u
  rw [h, tendsto_comap_iff]
  exact PointwiseConvergenceCLM.tendsto_iff_forall_tendsto
    (σ := RingHom.id ℂ) (a := g ∘ f) (a₀ := g u)

universe v

private abbrev Block := EuclideanSpace ℂ Bool
private noncomputable abbrev Space := lp (fun _ : ULift.{v} ℕ => Block) 2

private noncomputable def coordinate (b : Bool) : Block := EuclideanSpace.single b 1

private lemma norm_coordinate (b : Bool) : ‖coordinate b‖ = 1 := by
  simp [coordinate]

private lemma space_separable : TopologicalSpace.SeparableSpace Space.{v} := by
  classical
  let s : Set Space.{v} := Set.range fun n : ULift.{v} ℕ × Bool => lp.single 2 n.1 (coordinate n.2)
  let V : Submodule ℂ Space.{v} := Submodule.span ℂ s
  have hs : TopologicalSpace.IsSeparable s := (Set.countable_range _).isSeparable
  have hspan : ∀ i (x : Block), lp.single 2 i x ∈ V := by
    intro i x
    have hexp : x = x false • coordinate false + x true • coordinate true := by
      ext b
      cases b <;> simp [coordinate]
    rw [hexp, lp.single_add, lp.single_smul, lp.single_smul]
    apply V.add_mem
    · exact V.smul_mem _ (Submodule.subset_span (Set.mem_range_self (i, false)))
    · exact V.smul_mem _ (Submodule.subset_span (Set.mem_range_self (i, true)))
  apply TopologicalSpace.isSeparable_univ_iff.mp
  have heq : closure (V : Set Space.{v}) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) x)
      (Eventually.of_forall fun s => V.sum_mem fun i _ => hspan i (x i))
  rw [← heq]
  exact (hs.span (R := ℂ)).closure

private def flipBool : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

private noncomputable def swap : Block ≃ₗᵢ[ℂ] Block :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ flipBool

private lemma swap_coordinate (b : Bool) : swap (coordinate b) = coordinate (!b) :=
  EuclideanSpace.piLpCongrLeft_single ..

private noncomputable def blockMap (n : ℕ) (i : ULift.{v} ℕ) : Block ≃ₗᵢ[ℂ] Block :=
  if i = ULift.up n then swap else LinearIsometryEquiv.refl ℂ Block

private noncomputable def blockOp (n : ℕ) : Space.{v} →L[ℂ] Space.{v} :=
  lp.mapCLM 2 (fun i => (blockMap n i).toLinearIsometry.toContinuousLinearMap)
    zero_le_one (fun i => (blockMap n i).toLinearIsometry.norm_toContinuousLinearMap_le)

private lemma blockOp_apply (n : ℕ) (i : ULift.{v} ℕ) (x : Space.{v}) :
    blockOp n x i = blockMap n i (x i) := rfl

private noncomputable def blockInv (n : ℕ) : Space.{v} →L[ℂ] Space.{v} :=
  lp.mapCLM 2 (fun i => (blockMap n i).symm.toLinearIsometry.toContinuousLinearMap)
    zero_le_one (fun i => (blockMap n i).symm.toLinearIsometry.norm_toContinuousLinearMap_le)

private lemma blockInv_apply (n : ℕ) (i : ULift.{v} ℕ) (x : Space.{v}) :
    blockInv n x i = (blockMap n i).symm (x i) := rfl

private noncomputable def blockUnitary (n : ℕ) : Space.{v} ≃ₗᵢ[ℂ] Space.{v} where
  toLinearMap := (blockOp n).toLinearMap
  invFun x := blockInv n x
  left_inv x := by
    apply Subtype.ext
    funext i
    change blockInv n (blockOp n x) i = x i
    simp [blockInv_apply, blockOp_apply]
  right_inv x := by
    apply Subtype.ext
    funext i
    change blockOp n (blockInv n x) i = x i
    simp [blockInv_apply, blockOp_apply]
  norm_map' x := by
    change ‖blockOp n x‖ = ‖x‖
    apply le_antisymm
    · apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      rw [blockOp_apply, (blockMap n i).norm_map]
    · apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      rw [blockOp_apply, (blockMap n i).norm_map]

private noncomputable def u (n : ℕ) : U Space.{v} := Unitary.linearIsometryEquiv.symm (blockUnitary n)

private lemma block_difference (n : ℕ) (x : Space.{v}) :
    blockOp n x - x = lp.single 2 (ULift.up n) (swap (x (ULift.up n)) - x (ULift.up n)) := by
  apply Subtype.ext
  funext i
  change blockOp n x i - x i =
    (lp.single 2 (ULift.up n) (swap (x (ULift.up n)) - x (ULift.up n)) : Space.{v}) i
  by_cases hi : i = ULift.up n
  · subst i
    simp [blockOp_apply, blockMap]
  · simp [blockOp_apply, blockMap, hi]

private lemma strongly_tends_to_one :
    Tendsto u atTop (@nhds (U Space.{v}) (strong Space.{v}) 1) := by
  apply tendsto_strong.mpr
  intro x
  change Tendsto (fun n => blockOp n x) atTop (𝓝 x)
  have hx : Tendsto (fun n => ‖x (ULift.up n)‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
    have hs : Summable (fun n : ℕ => ‖x (ULift.up n)‖ ^ (2 : ℝ)) := by
      change Summable ((fun i : ULift.{v} ℕ => ‖x i‖ ^ (2 : ℝ)) ∘ Equiv.ulift.symm)
      apply (Equiv.ulift.symm.summable_iff).mpr
      simpa using (lp.memℓp x).summable (p := (2 : ℝ≥0∞)) (by norm_num)
    exact hs.tendsto_atTop_zero
  have hx' : Tendsto (fun n => ‖x (ULift.up n)‖) atTop (𝓝 0) := by
    convert (Real.continuous_sqrt.tendsto 0).comp hx using 1
    · funext n
      simp [Real.sqrt_sq (norm_nonneg _)]
    · simp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun n => 2 * ‖x (ULift.up n)‖)
  · intro n
    rw [block_difference, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    calc
      ‖swap (x (ULift.up n)) - x (ULift.up n)‖ ≤ ‖swap (x (ULift.up n))‖ + ‖x (ULift.up n)‖ := norm_sub_le _ _
      _ = 2 * ‖x (ULift.up n)‖ := by rw [swap.norm_map, two_mul]
  · simpa using tendsto_const_nhds.mul hx'

private noncomputable def projection : Block →L[ℂ] Block :=
  InnerProductSpace.rankOne ℂ (coordinate false) (coordinate false)

private lemma projection_false : projection (coordinate false) = coordinate false := by
  simp [projection, inner_self_eq_norm_sq_to_K, norm_coordinate]

private lemma projection_true : projection (coordinate true) = 0 := by
  have h : inner ℂ (coordinate false) (coordinate true) = 0 := by
    simp [coordinate, EuclideanSpace.inner_single_left]
  simp [projection, h]

private noncomputable def a : B Space.{v} :=
  lp.mapCLM 2 (fun _ => projection) zero_le_one
    (fun _ => by simp [projection, norm_coordinate])

private lemma obstruction (n : ℕ) : 1 ≤ ‖(project Space.{v} (u n)).val a - a‖ := by
  let x : Space.{v} := lp.single 2 (ULift.up n) (coordinate false)
  have hx : ‖x‖ = 1 := by
    simp [x, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_coordinate]
  let T : B Space.{v} := (project Space.{v} (u n)).val a - a
  have hT : T x (ULift.up n) = -coordinate false := by
    change ((project Space.{v} (u n)).val a x) (ULift.up n) - a x (ULift.up n) = _
    change (Unitary.conjStarAlgAut ℂ (B Space.{v}) (u n) a x) (ULift.up n) - a x (ULift.up n) = _
    rw [show Unitary.conjStarAlgAut ℂ (B Space.{v}) (u n) = (blockUnitary n).conjStarAlgEquiv from
      Unitary.conjStarAlgAut_symm_unitaryLinearIsometryEquiv (blockUnitary n)]
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    change blockOp n (a (blockInv n x)) (ULift.up n) - a x (ULift.up n) = _
    rw [blockOp_apply]
    change blockMap n (ULift.up n) (projection (blockInv n x (ULift.up n))) - projection (x (ULift.up n)) = _
    rw [blockInv_apply]
    simp only [blockMap, ↓reduceIte, x, lp.single_apply_self]
    have hswap : swap.symm (coordinate false) = coordinate true := by
      apply swap.injective
      rw [swap.apply_symm_apply, swap_coordinate]
      rfl
    rw [hswap, projection_true, projection_false, map_zero, zero_sub]
  have hop := T.le_opNorm x
  rw [hx, mul_one] at hop
  calc
    1 = ‖T x (ULift.up n)‖ := by rw [hT, norm_neg, norm_coordinate]
    _ ≤ ‖T x‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ _
    _ ≤ ‖T‖ := hop

private lemma pointNorm_ne_quotient : pointNorm Space.{v} ≠ quotientStrong Space.{v} := by
  intro h
  have hq : @Continuous (U Space.{v}) (PU Space.{v}) (strong Space.{v}) (quotientStrong Space.{v})
      (project Space.{v}) := continuous_coinduced_rng
  have he : @Continuous (PU Space.{v}) (B Space.{v}) (pointNorm Space.{v}) inferInstance
      (fun q => q.val a) := by
    unfold pointNorm
    exact continuous_iInf_dom (i := a) continuous_induced_dom
  rw [h] at he
  have hcont : @Continuous (U Space.{v}) (B Space.{v}) (strong Space.{v}) inferInstance
      (fun u => (project Space.{v} u).val a) := @Continuous.comp _ _ _ (strong Space.{v})
        (quotientStrong Space.{v}) _ _ _ he hq
  have ht := (@Continuous.tendsto _ _ (strong Space.{v}) _ _ hcont (1 : U Space.{v})).comp
    strongly_tends_to_one
  have ht' : Tendsto (fun n => (project Space.{v} (u n)).val a) atTop (𝓝 a) := by
    have h1 : (project Space.{v} (1 : U Space.{v})).val a = a := by
      change conjugation Space.{v} 1 a = a
      rw [map_one]
      rfl
    simpa only [Function.comp_def, h1] using ht
  have hsmall := Metric.tendsto_nhds.mp ht' 1 zero_lt_one
  obtain ⟨n, hn⟩ := hsmall.exists
  exact (not_lt_of_ge (obstruction n)) (by simpa [dist_eq_norm] using hn)


section Compare

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma conjugation_apply (u : U H) (a : B H) (x : H) :
    (project H u).val a x =
      Unitary.linearIsometryEquiv u (a ((Unitary.linearIsometryEquiv u).symm x)) := rfl

omit [CompleteSpace H] in
private lemma isometry_symm_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → H ≃ₗᵢ[ℂ] H} {u : H ≃ₗᵢ[ℂ] H}
    (hf : ∀ x, Tendsto (fun i => f i x) l (𝓝 (u x))) (x : H) :
    Tendsto (fun i => (f i).symm x) l (𝓝 (u.symm x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp (hf (u.symm x))
  convert ht using 1
  funext i
  change ‖(f i).symm x - u.symm x‖ = ‖f i (u.symm x) - u (u.symm x)‖
  rw [← (f i).norm_map ((f i).symm x - u.symm x), map_sub, (f i).apply_symm_apply,
    u.apply_symm_apply, norm_sub_rev]

omit [CompleteSpace H] in
private lemma isometry_apply_tendsto {ι : Type*} {l : Filter ι}
    {f : ι → H ≃ₗᵢ[ℂ] H} {u : H ≃ₗᵢ[ℂ] H}
    {g : ι → H} {y : H} (hf : ∀ x, Tendsto (fun i => f i x) l (𝓝 (u x)))
    (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => f i (g i)) l (𝓝 (u y)) := by
  apply (hf y).congr_dist
  convert tendsto_iff_norm_sub_tendsto_zero.mp hg using 1
  funext i
  rw [dist_eq_norm, ← map_sub, (f i).norm_map, norm_sub_rev]

private lemma orbit_tendsto {ι : Type*} {l : Filter ι} {f : ι → U H} {u : U H}
    (hf : Tendsto f l (@nhds (U H) (strong H) u)) (a : B H) (x : H) :
    Tendsto (fun i => (project H (f i)).val a x) l (𝓝 ((project H u).val a x)) := by
  have h := tendsto_strong.mp hf
  simp only [conjugation_apply]
  exact isometry_apply_tendsto h (a.continuous.tendsto _ |>.comp (isometry_symm_tendsto h x))

private lemma norm_conjugation (u : U H) (a : B H) : ‖(project H u).val a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map (project H u).val a

private lemma predual_orbit_tendsto {ι : Type*} {l : Filter ι} {f : ι → U H} {u : U H}
    (hf : Tendsto f l (@nhds (U H) (strong H) u)) (a : B H) (ξ : predual H) :
    Tendsto (fun i => ξ.val ((project H (f i)).val a)) l
      (𝓝 (ξ.val ((project H u).val a))) := by
  let S := Submodule.span ℂ {g | ∃ x y : H, g = vectorFunctional H x y}
  have hS : ∀ g ∈ S, Tendsto (fun i => g ((project H (f i)).val a)) l
      (𝓝 (g ((project H u).val a))) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, y, rfl⟩ := hg
      exact (innerSL ℂ y).continuous.tendsto _ |>.comp (orbit_tendsto hf a x)
    | zero =>
      simpa only [zero_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (0 : ℂ)) l (𝓝 0))
    | add g g' _ _ hg hg' =>
      simpa only [add_apply] using hg.add hg'
    | smul c g _ hg =>
      simpa only [smul_apply] using hg.const_smul c
  have hξ : ξ.val ∈ closure (S : Set (B H →L[ℂ] ℂ)) := ξ.property
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hden : 0 < 4 * (‖a‖ + 1) := by positivity
  obtain ⟨g, hg, hnear⟩ := Metric.mem_closure_iff.mp hξ (ε / (4 * (‖a‖ + 1)))
    (div_pos hε hden)
  have herror (v : U H) : dist (ξ.val ((project H v).val a)) (g ((project H v).val a)) ≤ ε / 4 := by
    rw [dist_eq_norm, ← sub_apply]
    calc
      ‖(ξ.val - g) ((project H v).val a)‖ ≤ ‖ξ.val - g‖ * ‖(project H v).val a‖ :=
        (ξ.val - g).le_opNorm _
      _ ≤ (ε / (4 * (‖a‖ + 1))) * (‖a‖ + 1) := by
        rw [norm_conjugation]
        exact mul_le_mul (by simpa [dist_eq_norm] using hnear.le)
          (by linarith) (norm_nonneg _) (by positivity)
      _ = ε / 4 := by field_simp
  have hu := herror u
  rw [dist_comm] at hu
  filter_upwards [Metric.tendsto_nhds.mp (hS g hg) (ε / 2) (by positivity)] with i hi
  calc
    _ ≤ dist (ξ.val ((project H (f i)).val a)) (g ((project H (f i)).val a)) +
        dist (g ((project H (f i)).val a)) (ξ.val ((project H u).val a)) := dist_triangle _ _ _
    _ ≤ dist (ξ.val ((project H (f i)).val a)) (g ((project H (f i)).val a)) +
        (dist (g ((project H (f i)).val a)) (g ((project H u).val a)) +
          dist (g ((project H u).val a)) (ξ.val ((project H u).val a))) :=
        add_le_add (le_refl _) (dist_triangle _ _ _)
    _ < ε := by linarith [herror (f i), hu]

private lemma quotient_le_haagerup : quotientStrong H ≤ haagerup H := by
  have h : @Continuous (U H) (PU H) (strong H) (haagerup H) (project H) := by
    simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]
    intro a ξ
    apply (@continuous_iff_continuousAt _ _ (strong H) _ _).mpr
    intro u
    exact predual_orbit_tendsto tendsto_id a ξ
  exact continuous_iff_coinduced_le.mp h


private noncomputable def representative (q : PU H) : U H := q.property.choose

private lemma project_representative (q : PU H) : project H (representative q) = q :=
  Subtype.ext q.property.choose_spec

private lemma project_smul (z : unitary ℂ) (u : U H) : project H (z • u) = project H u := by
  apply Subtype.ext
  exact (Unitary.conjStarAlgAut_ext_iff' (S := ℂ) _ _).2 ⟨z, rfl⟩

private noncomputable def phase (z : ℂ) : unitary ℂ :=
  if hz : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), by
      let w : ℂ := z / (‖z‖ : ℂ)
      have hn : ‖w‖ = 1 := by
        change ‖z / (‖z‖ : ℂ)‖ = 1
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz)]
      have hs : star w * w = 1 := by
        change (starRingEnd ℂ) w * w = 1
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
        norm_num
      exact Unitary.mem_iff.mpr ⟨hs, (mul_comm _ _).trans hs⟩⟩

private lemma phase_val (z : ℂ) (hz : z ≠ 0) :
    (phase z : ℂ) = z / (‖z‖ : ℂ) := by simp [phase, hz]

private noncomputable def matrixCoefficient (x y : H) : predual H :=
  ⟨vectorFunctional H x y,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, y, rfl⟩)⟩

private lemma continuous_coefficient (a : B H) (x y : H) :
    @Continuous (PU H) ℂ (haagerup H) inferInstance (fun q => inner ℂ y (q.val a x)) := by
  exact continuous_iInf_dom (i := a)
    (continuous_iInf_dom (i := matrixCoefficient x y) continuous_induced_dom)

private lemma conj_rankOne (q : PU H) (x e y : H) :
    q.val (InnerProductSpace.rankOne ℂ x e) y =
      inner ℂ ((representative q).val e) y • (representative q).val x := by
  conv_lhs => rw [← project_representative q]
  rw [conjugation_apply, InnerProductSpace.rankOne_apply, map_smul]
  congr 1
  let v := Unitary.linearIsometryEquiv (representative q)
  change inner ℂ e (v.symm y) = inner ℂ (v e) y
  rw [← v.inner_map_map e (v.symm y), v.apply_symm_apply]

omit [CompleteSpace H] in
private lemma tendsto_of_inner_norm {ι : Type*} {l : Filter ι} {f : ι → H} {y : H}
    (hnorm : ∀ i, ‖f i‖ = ‖y‖)
    (hinner : Tendsto (fun i => inner ℂ y (f i)) l (𝓝 (inner ℂ y y))) :
    Tendsto f l (𝓝 y) := by
  have h := Complex.continuous_re.tendsto _ |>.comp hinner
  have hs : Tendsto (fun i => ‖f i - y‖ ^ 2) l (𝓝 0) := by
    have h' := (tendsto_const_nhds (x := ‖y‖ ^ 2)).sub (h.const_mul 2)
      |>.add (tendsto_const_nhds (x := ‖y‖ ^ 2))
    have htarget : ‖y‖ ^ 2 - 2 * (inner ℂ y y).re + ‖y‖ ^ 2 = 0 := by
      have hself : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
      rw [hself]
      ring
    rw [htarget] at h'
    convert h' using 1
    funext i
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hnorm]
    rfl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  convert (Real.continuous_sqrt.tendsto 0).comp hs using 1
  · funext i
    simp [Real.sqrt_sq (norm_nonneg _)]
  · simp

private lemma haagerup_le_quotient : haagerup H ≤ quotientStrong H := by
  cases subsingleton_or_nontrivial H with
  | inl h =>
    have : Subsingleton (PU H) := ⟨fun x y => Subtype.ext (StarAlgEquiv.ext fun a => by
      apply ContinuousLinearMap.ext
      intro b
      exact Subsingleton.elim _ _)⟩
    exact le_of_eq (Subsingleton.elim _ _)
  | inr h =>
    obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    have hcont : @Continuous (PU H) (PU H) (haagerup H) (quotientStrong H) id := by
      apply (@continuous_iff_continuousAt _ _ (haagerup H) (quotientStrong H) _).mpr
      intro q₀
      let v₀ := representative q₀
      let y : H := v₀.val e
      let c : PU H → ℂ := fun q => inner ℂ ((representative q).val e) y
      let σ : PU H → U H := fun q => phase (c q) • representative q
      let l := @nhds (PU H) (haagerup H) q₀
      have hphase (q : PU H) : project H (σ q) = q :=
        (project_smul _ _).trans (project_representative q)
      have hy : ‖y‖ = 1 := by rw [show y = v₀.val e from rfl, Unitary.norm_map, he]
      have hc : c q₀ = 1 := by
        change inner ℂ y y = 1
        simp [inner_self_eq_norm_sq_to_K, hy]
      have htest (x z : H) :
          Tendsto (fun q => c q * inner ℂ z ((representative q).val x)) l
            (𝓝 (inner ℂ z (v₀.val x))) := by
        have ht := @Continuous.tendsto _ _ (haagerup H) _ _
          (continuous_coefficient (InnerProductSpace.rankOne ℂ x e) y z) q₀
        simp only [conj_rankOne, inner_smul_right] at ht
        change Tendsto (fun q => c q * inner ℂ z ((representative q).val x)) l
          (𝓝 (c q₀ * inner ℂ z (v₀.val x))) at ht
        simpa only [hc, one_mul] using ht
      have hnormsq : Tendsto (fun q => ‖c q‖ ^ 2) l (𝓝 1) := by
        have ht := (htest e y).norm
        change Tendsto (fun q => ‖c q * inner ℂ y ((representative q).val e)‖) l
          (𝓝 ‖inner ℂ y y‖) at ht
        have hz (q : PU H) : inner ℂ y ((representative q).val e) = star (c q) :=
          (inner_conj_symm _ _).symm
        have hyy : inner ℂ y y = 1 := by simp [inner_self_eq_norm_sq_to_K, hy]
        simpa only [hz, hyy, norm_mul, Complex.star_def, Complex.norm_conj, norm_one, pow_two] using ht
      have hnorm : Tendsto (fun q => ‖c q‖) l (𝓝 1) := by
        convert (Real.continuous_sqrt.tendsto 1).comp hnormsq using 1
        · funext q
          simp [Real.sqrt_sq (norm_nonneg _)]
        · simp
      have hnonzero : ∀ᶠ q in l, c q ≠ 0 :=
        ((tendsto_order.mp hnorm).1 0 zero_lt_one).mono (fun _ ht => norm_pos_iff.mp ht)
      have hlift : Tendsto σ l (@nhds (U H) (strong H) v₀) := by
        apply tendsto_strong.mpr
        intro x
        apply tendsto_of_inner_norm
        · intro q
          rw [Unitary.norm_map, Unitary.norm_map]
        · have hd : Tendsto (fun q => (‖c q‖ : ℂ)) l (𝓝 1) := by
            simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hnorm
          have ht := (htest x (v₀.val x)).div hd one_ne_zero
          change Tendsto
            (fun q => (c q * inner ℂ (v₀.val x) ((representative q).val x)) / (‖c q‖ : ℂ))
            l (𝓝 (inner ℂ (v₀.val x) (v₀.val x) / 1)) at ht
          have ht' : Tendsto
              (fun q => (c q * inner ℂ (v₀.val x) ((representative q).val x)) / (‖c q‖ : ℂ))
              l (𝓝 (inner ℂ (v₀.val x) (v₀.val x))) := by
            simpa only [div_one] using ht
          apply ht'.congr'
          filter_upwards [hnonzero] with q hq
          change _ = inner ℂ (v₀.val x) ((phase (c q) : ℂ) • (representative q).val x)
          rw [inner_smul_right, phase_val _ hq, div_mul_eq_mul_div]
      have hq :
          @Continuous (U H) (PU H) (strong H) (quotientStrong H) (project H) :=
        continuous_coinduced_rng
      have ht := (@Continuous.tendsto _ _ (strong H) (quotientStrong H) _ hq v₀).comp hlift
      change Tendsto (fun q => q) l (@nhds (PU H) (quotientStrong H) q₀)
      simpa only [Function.comp_def, hphase, project_representative, v₀] using ht
    simpa only [coinduced_id] using continuous_iff_coinduced_le.mp hcont

theorem haagerup_eq_quotientStrong : haagerup H = quotientStrong H :=
  le_antisymm haagerup_le_quotient quotient_le_haagerup

end Compare

end OMA.S_mo_453817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453817.main) := by
  intro h
  let := OMA.S_mo_453817.space_separable
  exact OMA.S_mo_453817.pointNorm_ne_quotient
    ((h OMA.S_mo_453817.Space).1.trans OMA.S_mo_453817.haagerup_eq_quotientStrong)
