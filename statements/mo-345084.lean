import Mathlib

/-!
# Left invariant Haar measure of $\operatorname{Isom}(\mathbb H^n)$ and finite volume subsets of $\mathbb H^n$

Source: https://mathoverflow.net/questions/345084 (Camilo Arosemena Serrato, 2 November 2019)
Credit: @sobrien032

Question (MathOverflow 345084).

> Fix any $x\in X$. Suppose $D\subseteq X$ is closed and has finite volume with respect to the metric of $X$. Then $$\mu\{\delta\in\operatorname{Isom}(X):\delta(x)\in D\}<\infty.$$

`main` states this assertion for $X=\mathbb H^n$ and arbitrary left Haar measure.

* We take $n=m+1$ with $m$ a natural number, so every positive dimension is included.
  `Ambient m` is the Euclidean product $\mathbb R^m\times\mathbb R$ with its Euclidean norm.
  `Hyperbolic m` is its positive-height half-space. Its distance is
  $2\operatorname{arsinh}(\|p-q\|/(2\sqrt{p_n q_n}))$, the distance for the
  Riemannian metric $p_n^{-2}g_{\rm Eucl}$.
* The isometry group is the full group of bijective metric isometries, with composition.
  The topology is pointwise convergence of the maps and their inverses, which for isometries
  agrees with the compact-open topology. This is the usual topology of the isometry Lie group.
  The spaces use their Borel measurable structures. Haar measure is Mathlib's
  `Measure.IsHaarMeasure` for left translation, with arbitrary normalization.
* `hyperbolicVolume` is Riemannian volume in half-space coordinates, namely Euclidean
  Lebesgue measure with density $p_n^{-n}$ restricted to the positive-height half-space.
* Closedness of $D$, both finiteness comparisons and the arbitrary choice of basepoint are
  retained. The spherical and Euclidean cases are established in the question as background.
  The suggestion about unimodularity is a possible proof approach.
* The prior argument is due to Yves Cornulier in comments on the question.
-/

open Set Metric MeasureTheory Topology
open scoped ENNReal NNReal

namespace OMA.S_mo_345084

abbrev Ambient (m : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)

def Hyperbolic (m : ℕ) := {p : Ambient m // 0 < p.snd}

instance (m : ℕ) : TopologicalSpace (Hyperbolic m) :=
  inferInstanceAs (TopologicalSpace {p : Ambient m // 0 < p.snd})

def point {m : ℕ} (x : Hyperbolic m) : Ambient m := x.val

def height {m : ℕ} (x : Hyperbolic m) : ℝ := (point x).snd

noncomputable def hypDist {m : ℕ} (x y : Hyperbolic m) : ℝ :=
  2 * Real.arsinh (dist (point x) (point y) / (2 * Real.sqrt (height x * height y)))

/-- Two planar representatives with the same heights and pairwise distances. -/
noncomputable def planarPair {m : ℕ} (p q : Hyperbolic m) :
    {zw : UpperHalfPlane × UpperHalfPlane //
      zw.1.im = height p ∧ zw.2.im = height q ∧
      dist (zw.1 : ℂ) zw.2 = dist (point p) (point q) ∧
      dist zw.1 zw.2 = hypDist p q} := by
  let z := UpperHalfPlane.mk ⟨dist (point p).fst (point q).fst, height p⟩ p.property
  let w := UpperHalfPlane.mk ⟨0, height q⟩ q.property
  have h : dist (z : ℂ) w = dist (point p) (point q) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity), WithLp.prod_dist_eq_of_L2,
      Real.sq_sqrt (by positivity), Real.dist_eq, sq_abs]
    change (dist (point p).fst (point q).fst - 0) ^ 2 + (height p - height q) ^ 2 = _
    rw [sub_zero]
    rfl
  exact ⟨(z, w), rfl, rfl, h, by rw [UpperHalfPlane.dist_eq, h]; rfl⟩

private noncomputable abbrev metricAux (m : ℕ) : MetricSpace (Hyperbolic m) := by
  have height_pos (x : Hyperbolic m) : 0 < height x := x.property
  let mirror (q : Ambient m) : Ambient m := WithLp.toLp 2 (q.fst, -q.snd)

  have ambient_dist_sq (p q : Ambient m) :
      dist p q ^ 2 = dist p.fst q.fst ^ 2 + (p.snd - q.snd) ^ 2 := by
    rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), Real.dist_eq, sq_abs]

  have sqrt_height (x y : Hyperbolic m) :
      Real.sqrt (height x * height y) = Real.sqrt (height x) * Real.sqrt (height y) :=
    Real.sqrt_mul (height_pos x).le _

  have sinh_half (x y : Hyperbolic m) :
      Real.sinh (hypDist x y / 2) =
        dist (point x) (point y) / (2 * Real.sqrt (height x * height y)) := by
    rw [hypDist, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

  have cosh_half (x y : Hyperbolic m) :
      Real.cosh (hypDist x y / 2) =
        dist (point x) (mirror (point y)) / (2 * Real.sqrt (height x * height y)) := by
    have hx := height_pos x
    have hy := height_pos y
    have hden : 2 * Real.sqrt (height x * height y) ≠ 0 := by positivity
    rw [← sq_eq_sq₀ (Real.cosh_pos _).le (div_nonneg dist_nonneg (by positivity)),
      Real.cosh_sq', sinh_half, div_pow, div_pow, ← div_self (pow_ne_zero 2 hden),
      ← add_div, mul_pow, Real.sq_sqrt (by positivity), ambient_dist_sq, ambient_dist_sq]
    congr 1
    change (2 : ℝ) ^ 2 * (height x * height y) +
        (dist (point x).fst (point y).fst ^ 2 + (height x - height y) ^ 2) =
        dist (point x).fst (point y).fst ^ 2 + (height x - -height y) ^ 2
    ring

  have reflection_dist (x y : Ambient m) :
      dist x (mirror y) = dist y (mirror x) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [ambient_dist_sq, ambient_dist_sq]
    change dist x.fst y.fst ^ 2 + (x.snd - -y.snd) ^ 2 =
        dist y.fst x.fst ^ 2 + (y.snd - -x.snd) ^ 2
    rw [dist_comm x.fst y.fst]
    ring

  have reflection_self (x : Hyperbolic m) :
      dist (point x) (mirror (point x)) = 2 * height x := by
    apply (sq_eq_sq₀ dist_nonneg (by have := height_pos x; positivity)).mp
    rw [ambient_dist_sq]
    change dist (point x).fst (point x).fst ^ 2 + (height x - -height x) ^ 2 =
        (2 * height x) ^ 2
    rw [dist_self]
    ring

  -- Apply Ptolemy’s inequality using the reflection of the middle point.
  have hyp_triangle (x y z : Hyperbolic m) :
      hypDist x z ≤ hypDist x y + hypDist y z := by
    have hx := height_pos x
    have hy := height_pos y
    have hz := height_pos z
    rw [← div_le_div_iff_of_pos_right (show (0 : ℝ) < 2 by norm_num), ← Real.sinh_le_sinh,
      add_div, Real.sinh_add, sinh_half, sinh_half, sinh_half, cosh_half, cosh_half]
    rw [reflection_dist (point y) (point z)]
    have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist
      (point x) (point y) (point z) (mirror (point y))
    rw [reflection_self] at h
    have hx' : 0 < Real.sqrt (height x) := Real.sqrt_pos.2 hx
    have hy' : 0 < Real.sqrt (height y) := Real.sqrt_pos.2 hy
    have hz' : 0 < Real.sqrt (height z) := Real.sqrt_pos.2 hz
    have heq : Real.sqrt (height y) * Real.sqrt (height y) = height y :=
      Real.mul_self_sqrt hy.le
    simp only [sqrt_height]
    field_simp
    rw [pow_two, heq]
    nlinarith only [h]

  exact {
    dist := hypDist
    dist_self p := by simp [hypDist]
    dist_comm p q := by rw [hypDist, hypDist, dist_comm (point p) (point q), mul_comm (height p)]
    dist_triangle := hyp_triangle
    eq_of_dist_eq_zero {p q} h := by
      have hp := height_pos p
      have hq := height_pos q
      have hn : 2 * Real.sqrt (height p * height q) ≠ 0 := by positivity
      have hh := sinh_half p q
      change hypDist p q = 0 at h
      rw [h, zero_div, Real.sinh_zero, eq_comm, div_eq_zero_iff] at hh
      exact Subtype.ext (dist_eq_zero.mp (hh.resolve_right hn)) }

noncomputable instance (m : ℕ) : MetricSpace (Hyperbolic m) :=
  (metricAux m).replaceTopology <| by
    have continuous_point : Continuous (point : Hyperbolic m → Ambient m) :=
      continuous_subtype_val
    have continuous_height : Continuous (height : Hyperbolic m → ℝ) :=
      (WithLp.continuous_snd 2 _ ℝ).comp continuous_point
    have height_pos (x : Hyperbolic m) : 0 < height x := x.property
    have norm_bound (p q : Hyperbolic m) :
        dist (point p) (point q) ≤ height q * (Real.exp (hypDist p q) - 1) := by
      obtain ⟨⟨z, w⟩, _, hw, h₁, h₂⟩ := planarPair p q
      simpa only [hw, h₁, h₂] using UpperHalfPlane.dist_coe_le z w
    refine le_antisymm (continuous_id_iff_le.1 ?_) ?_
    · refine (@continuous_iff_continuous_dist _ _ (metricAux m).toPseudoMetricSpace _ _).2 ?_
      change Continuous (fun x : Hyperbolic m × Hyperbolic m => hypDist x.1 x.2)
      unfold hypDist
      apply_rules [Continuous.div, Continuous.mul, continuous_const, Real.continuous_arsinh.comp,
        Continuous.dist, continuous_point.comp, continuous_fst, continuous_snd,
        Real.continuous_sqrt.comp, continuous_height.comp]
      intro x
      have := height_pos x.1
      have := height_pos x.2
      positivity
    · let : MetricSpace (Hyperbolic m) := metricAux m
      refine le_of_nhds_le_nhds fun z => ?_
      change @nhds _ (metricAux m).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace z ≤
        @nhds _ (TopologicalSpace.induced (point : Hyperbolic m → Ambient m) inferInstance) z
      rw [nhds_induced]
      refine (nhds_basis_ball.le_basis_iff (nhds_basis_ball.comap _)).2 fun R hR => ?_
      have hz := height_pos z
      have h₁ : 1 < R / height z + 1 := lt_add_of_pos_left _ (div_pos hR hz)
      have h₀ : 0 < R / height z + 1 := one_pos.trans h₁
      refine ⟨Real.log (R / height z + 1), Real.log_pos h₁, fun w hw => ?_⟩
      change dist (point w) (point z) < R
      refine (norm_bound w z).trans_lt ?_
      change hypDist w z < _ at hw
      rwa [← lt_div_iff₀' hz, sub_lt_iff_lt_add, ← Real.lt_log_iff_exp_lt h₀]

instance (m : ℕ) : MeasurableSpace (Hyperbolic m) := borel _
instance (m : ℕ) : BorelSpace (Hyperbolic m) := ⟨rfl⟩

def isoPair {X : Type*} [MetricSpace X] (g : X ≃ᵢ X) : (X → X) × (X → X) :=
  (g, (g⁻¹ : X ≃ᵢ X))

scoped instance {X : Type*} [MetricSpace X] : TopologicalSpace (X ≃ᵢ X) :=
  TopologicalSpace.induced isoPair inferInstance

scoped instance {X : Type*} [MetricSpace X] : MeasurableSpace (X ≃ᵢ X) := borel _
scoped instance {X : Type*} [MetricSpace X] : BorelSpace (X ≃ᵢ X) := ⟨rfl⟩

noncomputable def density {m : ℕ} (p : Ambient m) : ℝ≥0∞ :=
  ENNReal.ofReal ((p.snd ^ (m + 1))⁻¹)

noncomputable def hyperbolicVolume (m : ℕ) : Measure (Hyperbolic m) :=
  ((volume : Measure (Ambient m)).withDensity density).comap point

theorem main : ∀ (m : ℕ) (x : Hyperbolic m)
    (μ : Measure (Hyperbolic m ≃ᵢ Hyperbolic m)) [μ.IsHaarMeasure]
    (D : Set (Hyperbolic m)), IsClosed D → hyperbolicVolume m D < ∞ →
    μ {g | g x ∈ D} < ∞ := by
  sorry

end OMA.S_mo_345084
