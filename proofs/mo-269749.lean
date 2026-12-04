import OMAStatements.S_mo_269749

namespace OMA.S_mo_269749

open Set Filter Topology TopologicalSpace
open scoped unitInterval

private def KSpace (X : Type) := X

private instance {X : Type} [TopologicalSpace X] : TopologicalSpace (KSpace X) :=
  compactlyGenerated.{0} X

private def forget {X : Type} (x : KSpace X) : X := x

private def refinePoint {X : Type} (x : X) : KSpace X := x

private theorem continuous_forget {X : Type} [TopologicalSpace X] :
    Continuous (forget : KSpace X → X) := by
  change Continuous[compactlyGenerated.{0} X, inferInstance] (id : X → X)
  exact continuous_from_compactlyGenerated id (fun _ g => g.continuous)

private theorem continuous_refine_compact {S X : Type} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] [TopologicalSpace X] {f : S → X} (hf : Continuous f) :
    Continuous (fun s => refinePoint (f s)) := by
  let i : (T : CompHaus.{0}) × C(T, X) := ⟨CompHaus.of S, ⟨f, hf⟩⟩
  let ev : (Σ j : (T : CompHaus.{0}) × C(T, X), j.fst) → KSpace X :=
    fun ⟨⟨_, g⟩, x⟩ => refinePoint (g x)
  have he : Continuous ev := continuous_coinduced_rng
  exact he.comp (continuous_sigmaMk (i := i))

private instance {X : Type} [TopologicalSpace X] : CompactlyGeneratedSpace (KSpace X) := by
  constructor
  apply continuous_id_iff_le.mp
  exact continuous_from_compactlyGenerated (X := X) (Y := KSpace (KSpace X))
    (fun x => refinePoint (refinePoint x)) fun S g =>
      continuous_refine_compact (X := KSpace X) (continuous_refine_compact (X := X) g.continuous)

private instance {X : Type} [TopologicalSpace X] [T2Space X] : T2Space (KSpace X) :=
  T2Space.of_injective_continuous (f := (forget : KSpace X → X))
    (fun _ _ h => h) continuous_forget

private theorem continuous_refine {S X : Type} [TopologicalSpace S] [CompactlyGeneratedSpace S]
    [TopologicalSpace X] {f : S → X} (hf : Continuous f) :
    Continuous (fun s => refinePoint (f s)) := by
  refine continuous_from_compactlyGeneratedSpace _ fun T _ _ _ g hg => ?_
  exact continuous_refine_compact (S := T) (X := X) (hf.comp hg)

private theorem cg_projection {F B : Type} [TopologicalSpace F] [TopologicalSpace B] :
    IsCGHurewiczFibration
      (⟨fun z : KSpace (F × B) => (forget z).2, continuous_snd.comp continuous_forget⟩ :
        C(KSpace (F × B), B)) := by
  intro X _ _ g h h₀
  let h' : C(KSpace (X × I), B) := h
  have hf : Continuous (fun z : KSpace (X × I) => (forget (g (forget z).1)).1) :=
    continuous_fst.comp (continuous_forget.comp (g.continuous.comp
      (continuous_fst.comp continuous_forget)))
  let l : C(KSpace (X × I), KSpace (F × B)) :=
    ⟨fun z => refinePoint ((forget (g (forget z).1)).1, h' z),
      continuous_refine (S := KSpace (X × I)) (X := F × B) (hf.prodMk h'.continuous)⟩
  refine ⟨l, ?_, fun _ => rfl⟩
  intro x
  change refinePoint ((forget (g x)).1, h (x, 0)) = g x
  rw [h₀ x]
  exact Prod.eta _

/- A sequential fan is the union of countably many convergent sequences with a common limit. -/
private def Fan := Option (ℕ × ℕ)

private def hub : Fan := none

private def point (n m : ℕ) : Fan := some (n, m)

private def spoke (n : ℕ) (m : OnePoint ℕ) : Fan :=
  OnePoint.rec hub (point n) m

private instance : TopologicalSpace Fan := ⨆ n : ℕ, coinduced (spoke n) inferInstance

private theorem continuous_spoke (n : ℕ) : Continuous (spoke n) :=
  continuous_iSup_rng (i := n) continuous_coinduced_rng

private theorem fan_isOpen {U : Set Fan} :
    IsOpen U ↔ ∀ n, IsOpen (spoke n ⁻¹' U) := by
  change @IsOpen _ (⨆ n : ℕ, coinduced (spoke n) inferInstance) U ↔ _
  simp only [isOpen_iSup_iff, isOpen_coinduced]

private theorem fan_isClosed {D : Set Fan} :
    IsClosed D ↔ ∀ n, IsClosed (spoke n ⁻¹' D) := by
  simp only [← isOpen_compl_iff, fan_isOpen, preimage_compl]

private theorem fan_closed_of_finite {D : Set Fan} (h₀ : hub ∉ D)
    (hd : ∀ n, {m | point n m ∈ D}.Finite) : IsClosed D := by
  refine fan_isClosed.2 fun n => ?_
  have hn : (OnePoint.infty : OnePoint ℕ) ∉ spoke n ⁻¹' D := h₀
  refine (OnePoint.isClosed_iff_of_notMem hn).2 ⟨isClosed_discrete _, ?_⟩
  change IsCompact {m | point n m ∈ D}
  exact (hd n).isCompact

private theorem fan_point_open (n m : ℕ) : IsOpen ({point n m} : Set Fan) := by
  refine fan_isOpen.2 fun i => ?_
  apply (OnePoint.isOpen_iff_of_notMem ?_).2 (isOpen_discrete _)
  exact fun h => (Option.some_ne_none (n, m)) (show none = some (n, m) from h).symm

private theorem fan_point_closed (n m : ℕ) : IsClosed ({point n m} : Set Fan) := by
  refine fan_closed_of_finite (fun h => (Option.some_ne_none (n, m)) (show none = some (n, m) from h).symm) fun i => ?_
  refine (finite_singleton m).subset fun j hj => ?_
  have he : (i, j) = (n, m) := Option.some.inj hj
  exact congrArg Prod.snd he

private theorem fan_point_clopen (n m : ℕ) : IsClopen ({point n m} : Set Fan) :=
  ⟨fan_point_closed n m, fan_point_open n m⟩

private instance : TotallySeparatedSpace Fan := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  cases x using Option.rec with
  | none =>
      cases y using Option.rec with
      | none => exact (hxy rfl).elim
      | some a =>
          exact ⟨{point a.1 a.2}ᶜ, (fan_point_clopen a.1 a.2).compl, hxy,
            by rw [compl_compl]; rfl⟩
  | some a =>
      exact ⟨{point a.1 a.2}, fan_point_clopen a.1 a.2, rfl, Ne.symm hxy⟩

private instance : CompactlyGeneratedSpace Fan := by
  refine compactlyGeneratedSpace_of_isClosed fun D h => fan_isClosed.2 fun n => ?_
  exact h (OnePoint ℕ) (spoke n) (continuous_spoke n)

/- A compact subset of the fan meets only finitely many spokes away from the hub. -/
private theorem finite_spokes {K : Set Fan} (hK : IsCompact K) :
    {n : ℕ | ∃ m, point n m ∈ K}.Finite := by
  classical
  let N : Set ℕ := {n | ∃ m, point n m ∈ K}
  change N.Finite
  choose m hm using (fun n : N => n.property)
  let a : N → Fan := fun n => point n (m n)
  have ha : Function.Injective a := fun n i h =>
    Subtype.ext (congrArg Prod.fst (Option.some.inj h))
  have hclosed : IsClosed (range a) := by
    refine fan_closed_of_finite ?_ fun n => ?_
    · rintro ⟨i, hi⟩
      change some (i.val, m i) = none at hi
      exact Option.some_ne_none _ hi
    · by_cases hn : n ∈ N
      · refine (finite_singleton (m ⟨n, hn⟩)).subset ?_
        rintro j ⟨i, hi⟩
        have hpair : (i.val, m i) = (n, j) := Option.some.inj hi
        have hi' : i = ⟨n, hn⟩ := Subtype.ext (congrArg Prod.fst hpair)
        exact (congrArg Prod.snd hpair).symm.trans (congrArg m hi')
      · refine finite_empty.subset ?_
        rintro j ⟨i, hi⟩
        have he : i.val = n := congrArg Prod.fst (Option.some.inj hi)
        exact (hn (he ▸ i.property)).elim
  have hdisc : IsDiscrete (range a) := isDiscrete_iff_forall_mem_exists_isOpen.2 <| by
    rintro _ ⟨i, rfl⟩
    exact ⟨{a i}, fan_point_open i (m i), inter_eq_left.2 (singleton_subset_iff.2 (mem_range_self i))⟩
  have hsub : range a ⊆ K := by
    rintro _ ⟨i, rfl⟩
    exact hm i
  have : Finite N :=
    (finite_range_iff ha).1 ((hK.of_isClosed_subset hclosed hsub).finite hdisc)
  exact Set.toFinite N

private abbrev Base := lp (fun _ : ℕ => ℝ) ⊤

private noncomputable def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private noncomputable def vector (n m : ℕ) : Base := lp.single ⊤ m (radius n)

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private theorem norm_vector (n m : ℕ) : ‖vector n m‖ = radius n := by
  rw [vector, lp.norm_single (by simp : (0 : ENNReal) < ⊤), Real.norm_eq_abs,
    abs_of_pos (radius_pos n)]

private theorem vector_separated (n : ℕ) : Pairwise fun i j => radius n ≤ dist (vector n i) (vector n j) := by
  intro i j hij
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (vector n i - vector n j) i
  rw [lp.coeFn_sub, Pi.sub_apply, vector, vector,
    lp.single_apply_self, lp.single_apply_ne _ _ _ hij, sub_zero,
    Real.norm_eq_abs, abs_of_pos (radius_pos n)] at h
  rwa [dist_eq_norm]

private theorem finite_vectors {K : Set Base} (hK : IsCompact K) (n : ℕ) :
    {m | vector n m ∈ K}.Finite :=
  ((Metric.isClosedEmbedding_of_pairwise_le_dist (radius_pos n)
    (vector_separated n)).isCompact_preimage hK).finite_of_discrete

private def Bad : Set (Fan × Base) :=
  range fun j : ℕ × ℕ => (point j.1 j.2, vector j.1 j.2)

private theorem bad_compact_inter_finite {K : Set (Fan × Base)} (hK : IsCompact K) :
    (Bad ∩ K).Finite := by
  let N : Set ℕ := {n | ∃ m, point n m ∈ Prod.fst '' K}
  have hN : N.Finite := finite_spokes (hK.image continuous_fst)
  have hM (n : ℕ) : {m | vector n m ∈ Prod.snd '' K}.Finite :=
    finite_vectors (hK.image continuous_snd) n
  refine (hN.biUnion fun n _ => (hM n).image
    (fun m => (point n m, vector n m))).subset ?_
  rintro _ ⟨⟨⟨n, m⟩, rfl⟩, hk⟩
  exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨m, _, hk, rfl⟩, m, ⟨_, hk, rfl⟩, rfl⟩⟩

private theorem bad_closed_in_k : IsClosed (forget ⁻¹' Bad : Set (KSpace (Fan × Base))) := by
  refine CompactlyGeneratedSpace.isClosed fun K hK => ?_
  have hfin := bad_compact_inter_finite (hK.image continuous_forget)
  exact ((hfin.preimage (f := forget) (fun _ _ _ _ h => h)).subset
    (fun _ hz => ⟨hz.1, mem_image_of_mem forget hz.2⟩)).isClosed

private theorem spoke_tendsto (n : ℕ) : Tendsto (point n) atTop (𝓝 hub) := by
  have h : Tendsto (fun m : ℕ => (m : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) := by
    apply OnePoint.tendsto_coe_infty.mono_left
    rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite]
    exact atTop_le_cofinite
  exact (continuous_spoke n).continuousAt.tendsto.comp h

private theorem bad_not_closed : ¬ IsClosed Bad := by
  intro hc
  have h₀ : (hub, (0 : Base)) ∉ Bad := by
    rintro ⟨⟨n, m⟩, hp⟩
    have he : some (n, m) = none := congrArg Prod.fst hp
    exact Option.some_ne_none _ he
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    mem_nhds_prod_iff.1 (hc.isOpen_compl.mem_nhds h₀)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hr : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (hr.eventually_lt_const hε).exists
  obtain ⟨m, hm⟩ := ((spoke_tendsto n).eventually_mem hU).exists
  have hv : vector n m ∈ V := hball <| by
    simpa only [Metric.mem_ball, dist_zero_right, norm_vector] using hn
  exact hUV (show (point n m, vector n m) ∈ U ×ˢ V from ⟨hm, hv⟩)
    (mem_range_self (n, m))

private theorem discontinuous_refine :
    ¬ Continuous (refinePoint : Fan × Base → KSpace (Fan × Base)) := by
  intro h
  exact bad_not_closed (bad_closed_in_k.preimage h)

private def projection : C(KSpace (Fan × Base), Base) :=
  ⟨fun z => (forget z).2, continuous_snd.comp continuous_forget⟩

private theorem projection_not_top : ¬ IsHurewiczFibration projection := by
  intro hp
  let g : C(Fan × Base, KSpace (Fan × Base)) :=
    ⟨fun z => refinePoint (z.1, 0),
      (continuous_refine (continuous_id.prodMk (continuous_const (y := (0 : Base))))).comp
        continuous_fst⟩
  let h : C((Fan × Base) × I, Base) :=
    ⟨fun z => (z.2 : ℝ) • z.1.2,
      (continuous_subtype_val.comp continuous_snd).smul (continuous_snd.comp continuous_fst)⟩
  have h₀ (z : Fan × Base) : h (z, 0) = projection (g z) := by
    change ((0 : I) : ℝ) • z.2 = (0 : Base)
    simp
  obtain ⟨l, hl₀, hl⟩ := hp (Fan × Base) g h h₀
  have hc : Continuous (fun z : Fan × Base => l (z, 1)) :=
    l.continuous.comp (continuous_id.prodMk continuous_const)
  apply discontinuous_refine
  convert hc using 1
  funext z
  have hfst : (forget (l (z, 1))).1 = (forget (l (z, 0))).1 :=
    TotallyDisconnectedSpace.eq_of_continuous _
      (continuous_fst.comp (continuous_forget.comp
        (l.continuous.comp (continuous_const.prodMk continuous_id)))) 1 0
  have hfst' : (forget (l (z, 1))).1 = z.1 := by
    rw [hfst, hl₀ z]
    rfl
  have hsnd : (forget (l (z, 1))).2 = z.2 := by
    simpa [projection, h] using hl (z, 1)
  exact Prod.ext hfst'.symm hsnd.symm

end OMA.S_mo_269749

open OMA.S_mo_269749 in
theorem OMA.solution : type_of% @OMA.S_mo_269749.main := by
  exact ⟨KSpace (Fan × Base), Base, inferInstance, inferInstance,
    inferInstance, inferInstance, projection, cg_projection, projection_not_top⟩
