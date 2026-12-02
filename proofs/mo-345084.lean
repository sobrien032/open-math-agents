import OMAStatements.S_mo_345084

open Set Metric MeasureTheory Topology
open scoped ENNReal NNReal OMA.S_mo_345084

namespace OMA.S_mo_345084

private theorem height_pos {m : ℕ} (x : Hyperbolic m) : 0 < height x := x.property

private theorem continuous_point (m : ℕ) : Continuous (point : Hyperbolic m → Ambient m) :=
  continuous_subtype_val

private theorem continuous_height (m : ℕ) : Continuous (height : Hyperbolic m → ℝ) :=
  (WithLp.continuous_snd 2 _ ℝ).comp (continuous_point m)

private theorem norm_bound {m : ℕ} (p q : Hyperbolic m) :
    dist (point p) (point q) ≤ height q * (Real.exp (hypDist p q) - 1) := by
  obtain ⟨⟨z, w⟩, _, hw, h₁, h₂⟩ := planarPair p q
  simpa only [hw, h₁, h₂] using UpperHalfPlane.dist_coe_le z w

private theorem height_bound {m : ℕ} (p q : Hyperbolic m) :
    height p / Real.exp (hypDist p q) ≤ height q := by
  obtain ⟨⟨z, w⟩, hz, hw, _, h₂⟩ := planarPair p q
  simpa only [hz, hw, h₂] using UpperHalfPlane.im_div_exp_dist_le z w

private theorem isEmbedding_point (m : ℕ) : IsEmbedding (point : Hyperbolic m → Ambient m) :=
  IsEmbedding.subtypeVal

private theorem proper_hyperbolic (m : ℕ) : ProperSpace (Hyperbolic m) := by
  constructor
  intro x r
  let K := closedBall (point x) (height x * (Real.exp r - 1)) ∩
    {p : Ambient m | height x / Real.exp r ≤ p.snd}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (WithLp.continuous_snd 2 _ ℝ))
  let U : Set (Ambient m) := {p | 0 < p.snd}
  have hKU : K ⊆ U := fun p hp => (div_pos (height_pos x) (Real.exp_pos _)).trans_le hp.2
  have hKI : K ⊆ range (point : Hyperbolic m → Ambient m) :=
    fun p hp => ⟨⟨p, hKU hp⟩, rfl⟩
  have hc : IsCompact (point ⁻¹' K : Set (Hyperbolic m)) :=
    (isEmbedding_point m).isCompact_iff.mpr (by rwa [image_preimage_eq_of_subset hKI])
  apply hc.of_isClosed_subset isClosed_closedBall
  intro y hy
  change hypDist y x ≤ r at hy
  have hy' : hypDist x y ≤ r := by
    change dist x y ≤ r
    exact (dist_comm x y).trans_le hy
  have hx := (height_pos x).le
  exact ⟨(norm_bound y x).trans (by gcongr),
    (by gcongr : height x / Real.exp r ≤ height x / Real.exp (hypDist x y)).trans
      (height_bound x y)⟩

private theorem isoPair_embedding {X : Type*} [MetricSpace X] :
    IsEmbedding (isoPair : (X ≃ᵢ X) → (X → X) × (X → X)) :=
  ⟨⟨rfl⟩, fun _ _ h => IsometryEquiv.ext fun x => congrFun (congrArg Prod.fst h) x⟩

private theorem cont_eval {X : Type*} [MetricSpace X] (x : X) :
    Continuous (fun g : X ≃ᵢ X => g x) :=
  (continuous_apply x).comp (continuous_fst.comp isoPair_embedding.continuous)

private theorem cont_left {X : Type*} [MetricSpace X] (g : X ≃ᵢ X) :
    Continuous (fun h : X ≃ᵢ X => g * h) := by
  apply (isoPair_embedding (X := X)).isInducing.continuous_iff.mpr
  apply Continuous.prodMk
  · exact continuous_pi fun x => g.continuous.comp (cont_eval x)
  · refine continuous_pi fun x => ?_
    change Continuous (fun h : X ≃ᵢ X => (g * h)⁻¹ x)
    simp_rw [mul_inv_rev, IsometryEquiv.mul_apply]
    exact (continuous_apply (g⁻¹ x)).comp (continuous_snd.comp isoPair_embedding.continuous)

-- The inverse relation can be tested using fixed evaluation coordinates.
private theorem range_isoPair {X : Type*} [MetricSpace X] :
    range (isoPair : (X ≃ᵢ X) → (X → X) × (X → X)) =
      {p | ∀ a b, dist (p.1 a) b = dist a (p.2 b)} := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩ a b
    change dist (g a) b = dist a (g⁻¹ b)
    rw [← g.dist_eq a (g⁻¹ b), IsometryEquiv.apply_inv_self]
  · intro h
    have h' : ∀ a b, dist (p.1 a) b = dist a (p.2 b) := h
    have hleft (a) : p.2 (p.1 a) = a := by
      have hd := h' a (p.1 a)
      rw [dist_self, zero_eq_dist] at hd
      exact hd.symm
    have hright (b) : p.1 (p.2 b) = b := by
      simpa only [dist_self, dist_eq_zero] using h' (p.2 b) b
    let g : X ≃ᵢ X := ⟨⟨p.1, p.2, hleft, hright⟩,
      Isometry.of_dist_eq fun a b => by rw [h', hleft]⟩
    exact ⟨g, Prod.ext rfl rfl⟩

private theorem isClosed_range_isoPair {X : Type*} [MetricSpace X] :
    IsClosed (range (isoPair : (X ≃ᵢ X) → (X → X) × (X → X))) := by
  rw [range_isoPair]
  let C (a b : X) := {p : (X → X) × (X → X) | dist (p.1 a) b = dist a (p.2 b)}
  have hc (a b : X) : IsClosed (C a b) := by
    apply isClosed_eq
    · exact (((continuous_apply a).comp continuous_fst).dist continuous_const)
    · exact (continuous_const.dist ((continuous_apply b).comp continuous_snd))
  have heq : {p : (X → X) × (X → X) | ∀ a b, dist (p.1 a) b = dist a (p.2 b)} =
      ⋂ a, ⋂ b, C a b := by ext p; simp [C]
  rw [heq]
  exact isClosed_iInter fun a => isClosed_iInter (hc a)

private theorem compact_eval_ball {X : Type*} [MetricSpace X] [ProperSpace X] (x : X) (r : ℝ) :
    IsCompact ((fun g : X ≃ᵢ X => g x) ⁻¹' closedBall x r) := by
  -- Bound the forward and inverse evaluations by products of compact metric balls.
  let K : Set (X → X) := pi univ (fun y => closedBall x (r + dist x y))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply (isoPair_embedding (X := X)).isCompact_iff.mpr
  have heq : isoPair '' ((fun g : X ≃ᵢ X => g x) ⁻¹' closedBall x r) =
      (K ×ˢ K) ∩ ((range isoPair) ∩ {p : (X → X) × (X → X) | p.1 x ∈ closedBall x r}) := by
    ext p
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hg' : dist (g x) x ≤ r := hg
      have hi : dist (g⁻¹ x) x ≤ r := by
        rw [← g.dist_eq, IsometryEquiv.apply_inv_self, dist_comm]
        exact hg'
      have hb (a : X ≃ᵢ X) (ha : dist (a x) x ≤ r) : ∀ y, dist (a y) x ≤ r + dist x y :=
        fun y => calc
          dist (a y) x ≤ dist (a y) (a x) + dist (a x) x := dist_triangle _ _ _
          _ ≤ r + dist x y := by rw [a.dist_eq, dist_comm y x, add_comm r]; gcongr
      refine ⟨⟨?_, ?_⟩, ⟨mem_range_self g, hg⟩⟩
      · exact fun y _ => hb g hg' y
      · exact fun y _ => hb g⁻¹ hi y
    · rintro ⟨_, ⟨g, rfl⟩, hg⟩
      exact ⟨g, hg, rfl⟩
  rw [heq]
  exact (hK.prod hK).inter_right
    (isClosed_range_isoPair.inter
      (isClosed_closedBall.preimage ((continuous_apply x).comp continuous_fst)))

private def horizontal {m : ℕ} (p : Hyperbolic m) : Ambient m :=
  WithLp.toLp 2 ((point p).fst, 0)

private noncomputable def affine {m : ℕ} (p : Hyperbolic m) (q : Ambient m) : Ambient m :=
  height p • q + horizontal p

private theorem affine_continuous {m : ℕ} (p : Hyperbolic m) : Continuous (affine p) := by
  change Continuous (fun q : Ambient m => height p • q + horizontal p)
  exact (continuous_id.const_smul (height p)).add continuous_const

private theorem affine_height {m : ℕ} (p : Hyperbolic m) (q : Ambient m) :
    (affine p q).snd = height p * q.snd := by
  change height p * q.snd + 0 = _
  exact add_zero _

private noncomputable def affineMul {m : ℕ} (p q : Hyperbolic m) : Hyperbolic m :=
  ⟨affine p (point q), by rw [affine_height]; exact mul_pos (height_pos p) (height_pos q)⟩

private noncomputable def affineInv {m : ℕ} (p : Hyperbolic m) : Hyperbolic m :=
  ⟨WithLp.toLp 2 (-(height p)⁻¹ • (point p).fst, (height p)⁻¹), inv_pos.mpr (height_pos p)⟩

private noncomputable def affineOne (m : ℕ) : Hyperbolic m :=
  ⟨WithLp.toLp 2 (0, 1), zero_lt_one⟩

private theorem hyp_ext {m : ℕ} {p q : Hyperbolic m}
    (h₁ : (point p).fst = (point q).fst) (h₂ : height p = height q) : p = q :=
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h₁ h₂))

noncomputable instance affineGroup (m : ℕ) : Group (Hyperbolic m) where
  mul := affineMul
  inv := affineInv
  one := affineOne m
  mul_assoc p q r := by
    refine hyp_ext ?_ ?_
    · change (height p * height q + 0) • (point r).fst +
          (height p • (point q).fst + (point p).fst) =
        height p • (height q • (point r).fst + (point q).fst) + (point p).fst
      rw [add_zero, smul_add, mul_smul, add_assoc]
    · change (height p * height q + 0) * height r + 0 =
        height p * (height q * height r + 0) + 0
      simp only [add_zero, mul_assoc]
  one_mul p := by
    refine hyp_ext ?_ ?_
    · change (1 : ℝ) • (point p).fst + 0 = (point p).fst
      simp
    · change (1 : ℝ) * height p + 0 = height p
      simp
  mul_one p := by
    refine hyp_ext ?_ ?_
    · change height p • (0 : EuclideanSpace ℝ (Fin m)) + (point p).fst = (point p).fst
      simp
    · change height p * 1 + 0 = height p
      simp
  inv_mul_cancel p := by
    refine hyp_ext ?_ ?_
    · change (height p)⁻¹ • (point p).fst + (-(height p)⁻¹) • (point p).fst = 0
      rw [neg_smul, add_neg_cancel]
    · change (height p)⁻¹ * height p + 0 = 1
      simp [(height_pos p).ne']

private theorem height_mul {m : ℕ} (p q : Hyperbolic m) :
    height (p * q) = height p * height q :=
  affine_height p (point q)

private theorem affine_isometry {m : ℕ} (p : Hyperbolic m) :
    Isometry (fun q : Hyperbolic m => p * q) := by
  refine Isometry.of_dist_eq fun x y => ?_
  change hypDist (p * x) (p * y) = hypDist x y
  have hp := height_pos p
  have hx := height_pos x
  have hy := height_pos y
  have hdist : dist (point (p * x)) (point (p * y)) =
      height p * dist (point x) (point y) := by
    change dist (height p • point x + horizontal p) (height p • point y + horizontal p) = _
    rw [dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_pos hp]
  have hrad : Real.sqrt ((height p * height x) * (height p * height y)) =
      height p * Real.sqrt (height x * height y) := by
    rw [mul_mul_mul_comm, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hp.le]
  rw [hypDist, hypDist, height_mul, height_mul, hdist, hrad, mul_left_comm (2 : ℝ),
    mul_div_mul_left _ _ hp.ne']

private noncomputable def affineIso {m : ℕ} (p : Hyperbolic m) : Hyperbolic m ≃ᵢ Hyperbolic m :=
  ⟨Equiv.mulLeft p, affine_isometry p⟩

private theorem continuous_horizontal (m : ℕ) :
    Continuous (horizontal : Hyperbolic m → Ambient m) :=
  (WithLp.prod_continuous_toLp 2 _ _).comp
    (((WithLp.continuous_fst 2 _ ℝ).comp (continuous_point m)).prodMk continuous_const)

instance affineTopGroup (m : ℕ) : IsTopologicalGroup (Hyperbolic m) where
  continuous_mul := by
    change Continuous (fun p : Hyperbolic m × Hyperbolic m => affineMul p.1 p.2)
    apply Continuous.subtype_mk
    exact (((continuous_height m).comp continuous_fst).smul
      ((continuous_point m).comp continuous_snd)).add ((continuous_horizontal m).comp continuous_fst)
  continuous_inv := by
    change Continuous (affineInv : Hyperbolic m → Hyperbolic m)
    apply Continuous.subtype_mk
    apply (WithLp.prod_continuous_toLp 2 _ _).comp
    have h := (continuous_height m).inv₀ (fun x => (height_pos x).ne')
    exact (h.neg.smul ((WithLp.continuous_fst 2 _ ℝ).comp (continuous_point m))).prodMk h

private theorem open_embedding_point (m : ℕ) : IsOpenEmbedding (point : Hyperbolic m → Ambient m) :=
  ⟨isEmbedding_point m, by
    have heq : range (point : Hyperbolic m → Ambient m) = {q | 0 < q.snd} :=
      Set.ext fun q => ⟨fun ⟨x, hx⟩ => hx ▸ height_pos x, fun h => ⟨⟨q, h⟩, rfl⟩⟩
    rw [heq]
    exact isOpen_lt continuous_const (WithLp.continuous_snd 2 _ ℝ)⟩

instance secondCountableHyp (m : ℕ) : SecondCountableTopology (Hyperbolic m) :=
  (isEmbedding_point m).secondCountableTopology

private theorem density_measurable (m : ℕ) : Measurable (density : Ambient m → ℝ≥0∞) :=
  ((WithLp.continuous_snd 2 _ ℝ).measurable.pow_const _).inv.ennreal_ofReal

private theorem map_affine_volume {m : ℕ} (p : Hyperbolic m) :
    (volume : Measure (Ambient m)).map (affine p) =
      ENNReal.ofReal ((height p ^ (m + 1))⁻¹) • volume := by
  -- Euclidean volume scales by the inverse Jacobian under pushforward.
  let a := height p
  have ha : 0 < a := height_pos p
  have hfin : Module.finrank ℝ (Ambient m) = m + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × ℝ)).finrank_eq,
      Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  let scale : Ambient m → Ambient m := fun q => a • q
  let shift : Ambient m → Ambient m := fun q => q + horizontal p
  have hscale : Measurable scale := measurable_const_smul a
  have hshift : Measurable shift := measurable_id.add measurable_const
  change (volume : Measure (Ambient m)).map (shift ∘ scale) = _
  rw [← Measure.map_map hshift hscale]
  have hscl : (volume : Measure (Ambient m)).map scale =
      ENNReal.ofReal ((a ^ (m + 1))⁻¹) • volume := by
    change (volume : Measure (Ambient m)).map (a • ·) = _
    rw [Measure.map_addHaar_smul _ ha.ne', hfin, abs_of_pos (inv_pos.mpr (pow_pos ha _))]
  rw [hscl, Measure.map_smul]
  exact congrArg (ENNReal.ofReal ((a ^ (m + 1))⁻¹) • ·)
    (map_add_right_eq_self volume (horizontal p))

private theorem volume_affine_ambient {m : ℕ} (p : Hyperbolic m) :
    ((volume : Measure (Ambient m)).withDensity density).map (affine p) =
      volume.withDensity density := by
  let c : ℝ := height p ^ (m + 1)
  have hc : 0 < c := pow_pos (height_pos p) _
  have hc' : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
  have hm : Measurable (affine p) := (affine_continuous p).measurable
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator (hm hs) density, ← lintegral_indicator hs density]
  -- The density scales by the reciprocal factor and cancels the Jacobian.
  have hd (q : Ambient m) : density q = ENNReal.ofReal c * density (affine p q) := by
    rw [density, density, affine_height, mul_pow, mul_inv, ← ENNReal.ofReal_mul hc.le]
    change ENNReal.ofReal (q.snd ^ (m + 1))⁻¹ =
      ENNReal.ofReal (c * (c⁻¹ * (q.snd ^ (m + 1))⁻¹))
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hInd (q : Ambient m) :
      (affine p ⁻¹' s).indicator density q =
        ENNReal.ofReal c * s.indicator density (affine p q) := by
    by_cases h : affine p q ∈ s
    · rw [indicator_of_mem h, indicator_of_mem (show q ∈ affine p ⁻¹' s from h), hd]
    · rw [indicator_of_notMem h, indicator_of_notMem (show q ∉ affine p ⁻¹' s from h), mul_zero]
  simp_rw [hInd]
  have hf := (density_measurable m).indicator hs
  have hf' : Measurable (fun q : Ambient m => s.indicator density (affine p q)) := hf.comp hm
  rw [lintegral_const_mul _ hf', ← lintegral_map hf hm, map_affine_volume p,
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, hc', one_mul]

private theorem volume_leftInvariant (m : ℕ) :
    (hyperbolicVolume m).IsMulLeftInvariant := by
  constructor
  intro p
  let he := (open_embedding_point m).measurableEmbedding
  have H : ∀ q : Hyperbolic m, point (p * q) = affine p (point q) := fun _ => rfl
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (affine_isometry p).continuous.measurable hs,
    hyperbolicVolume, he.comap_apply, he.comap_apply]
  have hpre : point '' ((p * ·) ⁻¹' s) = affine p ⁻¹' (point '' s) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨p * x, hx, H x⟩
    · rintro ⟨y, hy, hyq⟩
      have ha := height_pos p
      have hpos : 0 < q.snd := by
        have h := height_pos y
        change 0 < (point y).snd at h
        rw [hyq, affine_height] at h
        exact pos_of_mul_pos_right h ha.le
      let x : Hyperbolic m := ⟨q, hpos⟩
      have hxy : p * x = y := he.injective (hyq.symm)
      exact ⟨x, by change p * x ∈ s; rwa [hxy], rfl⟩
  rw [hpre, ← Measure.map_apply
    (affine_continuous p).measurable
    (he.measurableSet_image.mpr hs)]
  exact congrArg (fun μ : Measure (Ambient m) => μ (point '' s)) (volume_affine_ambient p)

private theorem volume_finite (m : ℕ) : IsFiniteMeasureOnCompacts (hyperbolicVolume m) := by
  constructor
  intro K hK
  let he := (open_embedding_point m).measurableEmbedding
  have hC := hK.image (continuous_point m)
  rw [hyperbolicVolume, he.comap_apply, withDensity_apply _ hC.isClosed.measurableSet]
  let w := fun x : Hyperbolic m => Real.toNNReal ((height x ^ (m + 1))⁻¹)
  have hw : Continuous w :=
    (continuous_real_toNNReal.comp (((continuous_height m).pow _).inv₀
      (fun x => pow_ne_zero _ (height_pos x).ne')))
  obtain ⟨b, hb⟩ := (hK.image hw).bddAbove
  apply setLIntegral_lt_top_of_le_nnreal hC.measure_ne_top
  refine ⟨b, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ENNReal.coe_le_coe.mpr (hb (mem_image_of_mem w hx))

private theorem volume_open_pos (m : ℕ) : (hyperbolicVolume m).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  have he := open_embedding_point m
  have hi : IsOpen (point '' U) := he.isOpenMap U hU
  have hpos : 0 < (volume : Measure (Ambient m)) (point '' U) :=
    hi.measure_pos _ (hne.image point)
  rw [hyperbolicVolume, he.measurableEmbedding.comap_apply]
  change ¬ (volume.withDensity density) (point '' U) = 0
  rw [withDensity_apply_eq_zero (density_measurable m)]
  have hsub : point '' U ⊆ {p : Ambient m | density p ≠ 0} := by
    rintro _ ⟨x, hx, rfl⟩
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos (height_pos x) _))).ne'
  rw [inter_eq_self_of_subset_right hsub]
  exact hpos.ne'

private theorem orbit_finite {m : ℕ} (μ : Measure (Hyperbolic m ≃ᵢ Hyperbolic m))
    [μ.IsHaarMeasure] (x : Hyperbolic m) :
    IsFiniteMeasureOnCompacts (μ.map (fun g : Hyperbolic m ≃ᵢ Hyperbolic m => g x)) := by
  let : ProperSpace (Hyperbolic m) := proper_hyperbolic m
  constructor
  intro K hK
  have he := cont_eval x
  rw [Measure.map_apply he.measurable hK.isClosed.measurableSet]
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall x
  have h := (compact_eval_ball x r).of_isClosed_subset (hK.isClosed.preimage he)
    (preimage_mono hr)
  exact h.measure_lt_top

private theorem orbit_leftInvariant {m : ℕ} (μ : Measure (Hyperbolic m ≃ᵢ Hyperbolic m))
    [μ.IsHaarMeasure] (x : Hyperbolic m) :
    (μ.map (fun g : Hyperbolic m ≃ᵢ Hyperbolic m => g x)).IsMulLeftInvariant := by
  constructor
  intro p
  have he := (cont_eval x).measurable
  have hl := (cont_left (affineIso p)).measurable
  rw [Measure.map_map (affine_isometry p).continuous.measurable he]
  change μ.map ((fun g : Hyperbolic m ≃ᵢ Hyperbolic m => g x) ∘ (affineIso p * ·)) = _
  rw [← Measure.map_map he hl, map_mul_left_eq_self]

private theorem orbit_lt_top (m : ℕ) (x : Hyperbolic m)
    (μ : Measure (Hyperbolic m ≃ᵢ Hyperbolic m)) [μ.IsHaarMeasure]
    (D : Set (Hyperbolic m)) (hD : IsClosed D) (hvol : hyperbolicVolume m D < ∞) :
    μ {g | g x ∈ D} < ∞ := by
  let ν := μ.map (fun g : Hyperbolic m ≃ᵢ Hyperbolic m => g x)
  let : ProperSpace (Hyperbolic m) := proper_hyperbolic m
  let : IsFiniteMeasureOnCompacts ν := orbit_finite μ x
  let : ν.IsMulLeftInvariant := orbit_leftInvariant μ x
  let : IsFiniteMeasureOnCompacts (hyperbolicVolume m) := volume_finite m
  let : (hyperbolicVolume m).IsMulLeftInvariant := volume_leftInvariant m
  let : (hyperbolicVolume m).IsOpenPosMeasure := volume_open_pos m
  let : (hyperbolicVolume m).IsHaarMeasure := ⟨⟩
  -- Compare the two left invariant measures on the upper half-space affine group.
  have h := Measure.isMulLeftInvariant_eq_smul ν (hyperbolicVolume m)
  have hAp : ν D = μ {g | g x ∈ D} :=
    Measure.map_apply (cont_eval x).measurable hD.measurableSet
  rw [← hAp, h]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hvol

end OMA.S_mo_345084

open OMA.S_mo_345084

theorem OMA.solution : type_of% @OMA.S_mo_345084.main := by
  intro m x μ hμ D hD hvol
  exact orbit_lt_top m x μ D hD hvol
