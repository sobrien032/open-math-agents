import OMAStatements.S_mo_439671

namespace OMA.S_mo_439671

open Set Bundle

private theorem locallyConstantOn_iff {B H : Type*} [TopologicalSpace B]
    [TopologicalSpace H] [DiscreteTopology H] {f : B → H} {U : Set B} :
    LocallyConstantOn f U ↔ ContinuousOn f U :=
  (IsLocallyConstant.iff_continuous _).trans continuousOn_iff_continuous_domRestrict.symm

/-- Parallel frames form a covering space with discrete fiber. -/
private def coverCore {B H ι : Type*} [TopologicalSpace B] [Group H]
    [TopologicalSpace H] [DiscreteTopology H] (E : ParallelAtlas B H ι) :
    FiberBundleCore ι B H where
  baseSet := E.baseSet
  isOpen_baseSet := E.isOpen_baseSet
  indexAt := E.indexAt
  mem_baseSet_at := E.mem_baseSet_at
  coordChange i j x v := E.transition i j x * v
  coordChange_self i x h v := by rw [E.transition_self i x h, one_mul]
  continuousOn_coordChange i j := by
    have h := locallyConstantOn_iff.mp (E.locallyConstant_transition i j)
    exact (h.comp continuous_fst.continuousOn (fun p hp => hp.1)).mul
      continuous_snd.continuousOn
  coordChange_comp i j k x hx v := by
    rw [← mul_assoc, E.transition_comp i j k x hx.1.1 hx.1.2 hx.2]

private theorem exists_parallel_frame {B H ι : Type*} [TopologicalSpace B]
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B] [Group H]
    (E : ParallelAtlas B H ι) (o : B) :
    ∃ frame : B → H, frame o = 1 ∧
      ∀ i, LocallyConstantOn (frameInChart E frame i) (E.baseSet i) := by
  let : TopologicalSpace H := ⊥
  let : DiscreteTopology H := ⟨rfl⟩
  let Z := coverCore E
  have cov : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap fun x => ⟨Z.localTriv (Z.indexAt x), Z.mem_baseSet_at x⟩
  obtain ⟨F, ⟨ho, hF⟩, _⟩ :=
    cov.existsUnique_continuousMap_lifts (ContinuousMap.id B) o
      (⟨o, (1 : H)⟩ : Z.TotalSpace) rfl
  have hb (x : B) : (F x).proj = x := congrFun hF x
  let frame : B → H := fun x => (F x).2
  refine ⟨frame, congrArg (fun p : Z.TotalSpace => (show H from p.2)) ho, fun i => ?_⟩
  apply locallyConstantOn_iff.mpr
  have h : ContinuousOn (fun x => Z.localTriv i (F x)) (E.baseSet i) :=
    (Z.localTriv i).continuousOn.comp F.continuous.continuousOn (fun x hx => by
      rw [Z.mem_localTriv_source, hb]
      exact hx)
  refine (continuous_snd.comp_continuousOn h).congr (fun x _ => ?_)
  change E.transition (E.indexAt x) i x * frame x =
    E.transition (E.indexAt (F x).proj) i (F x).proj * frame x
  rw [hb]

private theorem continuous_rotate {d : ℕ} (g : SpecialOrthogonal d) :
    Continuous (rotate g) :=
  ((rotationIsometry g).continuous.comp continuous_subtype_val).subtype_mk _

private theorem rotate_origin {d : ℕ} (g : SpecialOrthogonal d) :
    rotate g (⟨0, Metric.mem_ball_self zero_lt_one⟩ : Ball d) =
    (⟨0, Metric.mem_ball_self zero_lt_one⟩ : Ball d) :=
  Subtype.ext (map_zero (rotationIsometry g))

private theorem equivariant_parallel_frame {d : ℕ} {G : Subgroup (SpecialOrthogonal d)}
    {H ι : Type*} [Group H] {E : ParallelAtlas (Ball d) H ι}
    (a : InvariantAction G E) : EquivariantTrivialization a := by
  let o : Ball d := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let : ContractibleSpace (Ball d) := Metric.contractibleSpace_ball zero_lt_one
  let : LocallyPathConnectedSpace (Ball d) := Metric.isOpen_ball.locallyPathConnectedSpace
  obtain ⟨frame, hzero, hf⟩ := exists_parallel_frame E o
  let ρ : G →* H :=
    { toFun := fun g => a.fiberMap g o
      map_one' := a.one_fiberMap o
      map_mul' := fun g h => by rw [a.mul_fiberMap, rotate_origin] }
  refine ⟨ρ, frame, hf, fun g x => ?_⟩
  let b : Ball d → Ball d := rotate g.val
  let discrepancy (x : Ball d) := (frame (b x))⁻¹ * a.fiberMap g x * frame x
  -- In parallel charts the frame comparison is a product of locally constant maps.
  have hlc : IsLocallyConstant discrepancy := by
    let : TopologicalSpace H := ⊥
    let : DiscreteTopology H := ⟨rfl⟩
    apply (IsLocallyConstant.iff_continuous _).mpr
    refine continuous_iff_continuousAt.mpr fun y => ?_
    let i := E.indexAt y
    let j := E.indexAt (b y)
    let U := E.baseSet i ∩ b ⁻¹' E.baseSet j
    have hb : Continuous b := continuous_rotate g.val
    have hU : U ∈ nhds y := ((E.isOpen_baseSet i).inter
      ((E.isOpen_baseSet j).preimage hb)).mem_nhds
        ⟨E.mem_baseSet_at y, E.mem_baseSet_at (b y)⟩
    have h₁ : ContinuousOn (frameInChart E frame i) U :=
      (locallyConstantOn_iff.mp (hf i)).mono inter_subset_left
    have h₂ : ContinuousOn (frameInChart E frame j ∘ b) U :=
      (locallyConstantOn_iff.mp (hf j)).comp hb.continuousOn inter_subset_right
    have ha : ContinuousOn (actionInCharts E b (a.fiberMap g) i j) U :=
      locallyConstantOn_iff.mp (a.preserves_connection g i j)
    refine (((h₂.inv.mul ha).mul h₁).congr ?_).continuousAt hU
    intro z _
    simp only [Pi.mul_apply, Pi.inv_apply, discrepancy, Function.comp_apply,
      frameInChart, actionInCharts]
    group
  have hd : discrepancy x = ρ g := by
    rw [hlc.apply_eq_of_preconnectedSpace x o]
    change (frame (rotate g.val o))⁻¹ * a.fiberMap g o * frame o = a.fiberMap g o
    rw [rotate_origin, hzero]
    simp
  calc
    a.fiberMap g x * frame x = frame (b x) * discrepancy x := by dsimp [discrepancy]; group
    _ = frame (rotate g.val x) * ρ g := by rw [hd]

end OMA.S_mo_439671

theorem OMA.solution : type_of% @OMA.S_mo_439671.main := by
  intro d G _
  constructor <;> intro r ι E a <;> exact OMA.S_mo_439671.equivariant_parallel_frame a
