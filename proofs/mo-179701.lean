import OMAStatements.S_mo_179701

open Set Filter MeasureTheory
open scoped ContDiff Matrix Topology

namespace Prism179701

open OMA.S_mo_179701

private def X : Space →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private def Y : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def Z : Space →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def coordMap : Fin 3 → Space →L[ℝ] ℝ := ![X, Y, Z]

/-- Unnormalized inward normals for the five planar faces. -/
private def faceNormal : Fin 5 → Space :=
  ![(-1, 0, 0), (0, 1, 0), (1, -1, 0), (0, 0, 1), (0, 0, -1)]

private def slackLin : Fin 5 → Space →L[ℝ] ℝ := ![-X, Y, X - Y, Z, -Z]

private noncomputable def offset : Fin 5 → ℝ := ![Real.pi, 0, 0, 0, Real.pi]

private noncomputable def slack (i : Fin 5) (p : Space) : ℝ := slackLin i p + offset i

private noncomputable def prism : Set Space := {p | ∀ i, 0 ≤ slack i p}

private noncomputable def strictPrism : Set Space := {p | ∀ i, 0 < slack i p}

private theorem mem_prism_coordinates (p : Space) :
    p ∈ prism ↔ p.2.1 ∈ Icc 0 Real.pi ∧ p.2.2 ∈ Icc 0 Real.pi ∧ p.1 ∈ Icc p.2.1 Real.pi := by
  simp [prism, Fin.forall_fin_succ, slack, slackLin, offset, X, Y, Z, mem_Icc]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨⟨h₂, h₃.trans h₁⟩, ⟨h₄, h₅⟩, ⟨h₃, h₁⟩⟩
  · rintro ⟨⟨hy, _⟩, ⟨hz, hz'⟩, ⟨hxy, hx'⟩⟩
    exact ⟨hx', hy, hxy, hz, hz'⟩

private theorem slack_hasFDeriv (i : Fin 5) (p : Space) :
    HasFDerivAt (slack i) (slackLin i) p :=
  (slackLin i).hasFDerivAt.add_const (offset i)

private theorem slack_smooth (i : Fin 5) : ContDiff ℝ ∞ (slack i) :=
  (slackLin i).contDiff.add contDiff_const

private theorem slack_axis (i : Fin 5) (j : Fin 3) :
    slackLin i (axis j) = coords (faceNormal i) j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [slackLin, faceNormal, axis, coords, X, Y, Z]

private theorem slack_nonzero (i : Fin 5) : slackLin i ≠ 0 := by
  intro h
  have e (j : Fin 3) : coords (faceNormal i) j = 0 := by rw [← slack_axis, h]; rfl
  fin_cases i
  · have he := e 0
    norm_num [faceNormal, coords] at he
  · have he := e 1
    norm_num [faceNormal, coords] at he
  · have he := e 0
    norm_num [faceNormal, coords] at he
  · have he := e 2
    change (1 : ℝ) = 0 at he
    norm_num at he
  · have he := e 2
    change (-1 : ℝ) = 0 at he
    norm_num at he

private theorem prism_eq_inter : prism = ⋂ i : Fin 5, {p | 0 ≤ slack i p} := by
  ext p
  simp [prism]

private theorem prism_closed : IsClosed prism := by
  rw [prism_eq_inter]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const (slack_smooth i).continuous

private theorem prism_convex : Convex ℝ prism := by
  rw [prism_eq_inter]
  apply convex_iInter
  intro i
  have eq : {p | 0 ≤ slack i p} = {p | -offset i ≤ slackLin i p} := by
    ext p
    change 0 ≤ slackLin i p + offset i ↔ -offset i ≤ slackLin i p
    constructor <;> intro h <;> linarith
  rw [eq]
  exact convex_halfSpace_ge (slackLin i).toLinearMap.isLinear (-offset i)

private theorem prism_compact : IsCompact prism := by
  apply (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).prod isCompact_Icc)
    |>.of_isClosed_subset prism_closed
  intro p hp
  rcases (mem_prism_coordinates p).mp hp with ⟨hy, hz, hx⟩
  exact ⟨⟨hy.1.trans hx.1, hx.2⟩, hy, hz⟩

private theorem strictPrism_open : IsOpen strictPrism := by
  have eq : strictPrism = ⋂ i : Fin 5, {p | 0 < slack i p} := by
    ext p
    simp [strictPrism]
  rw [eq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (slack_smooth i).continuous

private theorem strictPrism_interior : strictPrism ⊆ interior prism := by
  apply interior_maximal
  · exact fun p hp i => (hp i).le
  · exact strictPrism_open

private theorem strictPrism_nonempty : strictPrism.Nonempty := by
  refine ⟨(Real.pi / 2, Real.pi / 4, Real.pi / 2), ?_⟩
  intro i
  have hπ := Real.pi_pos
  fin_cases i <;> norm_num [slack, slackLin, offset, X, Y, Z] <;> linarith

private theorem prism_interior_nonempty : (interior prism).Nonempty :=
  strictPrism_nonempty.mono strictPrism_interior

private theorem prism_is_closure : prism = closure (interior prism) := by
  rw [prism_convex.closure_interior_eq_closure_of_nonempty_interior prism_interior_nonempty,
    prism_closed.closure_eq]

private theorem active_frontier (i : Fin 5) (p : Space) (hp : p ∈ prism)
    (hi : slack i p = 0) : p ∈ frontier prism := by
  rw [frontier, prism_closed.closure_eq]
  refine ⟨hp, fun hinter => ?_⟩
  have hm : IsMinOn (slack i) prism p := fun q hq => by
    change slack i p ≤ slack i q
    rw [hi]
    exact hq i
  have hlocal := hm.localize.isLocalMin (mem_interior_iff_mem_nhds.mp hinter)
  exact slack_nonzero i (hlocal.hasFDerivAt_eq_zero (slack_hasFDeriv i p))

private theorem frontier_active (p : Space) (hp : p ∈ frontier prism) :
    p ∈ prism ∧ ∃ i, slack i p = 0 := by
  rw [frontier, prism_closed.closure_eq] at hp
  refine ⟨hp.1, ?_⟩
  by_contra! hn
  exact hp.2 (strictPrism_interior (fun i => lt_of_le_of_ne (hp.1 i) (Ne.symm (hn i))))

private noncomputable def faceNeighborhood (i : Fin 5) : Set Space :=
  {p | ∀ j ≠ i, 0 < slack j p}

private theorem faceNeighborhood_open (i : Fin 5) : IsOpen (faceNeighborhood i) := by
  classical
  have h : faceNeighborhood i = ⋂ j : {j : Fin 5 // j ≠ i}, {p | 0 < slack j p} := by
    ext p
    simp [faceNeighborhood]
  rw [h]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (slack_smooth j).continuous

private noncomputable def face (i : Fin 5) : Set Space :=
  {p | slack i p = 0 ∧ p ∈ faceNeighborhood i}

private theorem face_mem_prism (i : Fin 5) (p : Space) (hp : p ∈ face i) : p ∈ prism := by
  intro j
  by_cases hji : j = i
  · exact le_of_eq (hji ▸ hp.1).symm
  · exact (hp.2 j hji).le

private theorem face_subset_frontier (i : Fin 5) : face i ⊆ frontier prism :=
  fun p hp => active_frontier i p (face_mem_prism i p hp) hp.1

private theorem face_frontier_inter (i : Fin 5) :
    face i = frontier prism ∩ faceNeighborhood i := by
  ext p
  constructor
  · intro h
    exact ⟨face_subset_frontier i h, h.2⟩
  · rintro ⟨h, hu⟩
    obtain ⟨j, hj⟩ := (frontier_active p h).2
    by_cases hji : j = i
    · exact ⟨hji ▸ hj, hu⟩
    · exact False.elim ((ne_of_gt (hu j hji)) hj)

private noncomputable def faceCenter : Fin 5 → Space :=
  ![(Real.pi, Real.pi / 2, Real.pi / 2),
    (Real.pi / 2, 0, Real.pi / 2),
    (Real.pi / 2, Real.pi / 2, Real.pi / 2),
    (Real.pi / 2, Real.pi / 4, 0),
    (Real.pi / 2, Real.pi / 4, Real.pi)]

private theorem faceCenter_mem (i : Fin 5) : faceCenter i ∈ face i := by
  change slack i (faceCenter i) = 0 ∧ ∀ j ≠ i, 0 < slack j (faceCenter i)
  have hπ := Real.pi_pos
  constructor
  · fin_cases i <;> norm_num [faceCenter, slack, slackLin, offset, X, Y, Z]
  · intro j h
    fin_cases i <;> fin_cases j <;>
      norm_num at h <;> norm_num [faceCenter, slack, slackLin, offset, X, Y, Z] <;> linarith

private theorem active_mem_closure_face (i : Fin 5) (p : Space) (hp : p ∈ prism)
    (hi : slack i p = 0) : p ∈ closure (face i) := by
  let q := faceCenter i
  have hq : q ∈ face i := faceCenter_mem i
  let path : ℝ → Space := fun t => p + t • (q - p)
  have hcont : Continuous path := by dsimp [path]; fun_prop
  have htend : Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have h := hcont.continuousAt (x := (0 : ℝ))
    have hp0 : path 0 = p := by simp [path]
    rw [ContinuousAt, hp0] at h
    exact h.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto htend
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hs (j : Fin 5) :
      slack j (path t) = (1 - t) * slack j p + t * slack j q := by
    simp [path, slack]
    ring
  refine ⟨by rw [hs, hi, hq.1]; ring, fun j hj => ?_⟩
  rw [hs]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (hp j))
    (mul_pos ht.1 (hq.2 j hj))

private theorem prism_piecewise_smooth : PiecewiseSmoothBoundary prism := by
  refine ⟨5, face, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨hm, i, hi⟩ := frontier_active p hp
      exact mem_iUnion.mpr ⟨i, active_mem_closure_face i p hm hi⟩
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact closure_minimal (face_subset_frontier i) isClosed_frontier hi
  · intro i
    refine ⟨face_subset_frontier i, ?_, ?_, ?_⟩
    · rw [face_frontier_inter]
      simpa using (faceNeighborhood_open i).preimage
        (continuous_subtype_val : Continuous (Subtype.val : frontier prism → Space))
    · intro p hp
      refine ⟨faceNeighborhood i, slack i, faceNeighborhood_open i, hp.2,
        (slack_smooth i).contDiffOn, hp.1,
        (slack_hasFDeriv i p).fderiv.symm ▸ slack_nonzero i, ?_⟩
      intro q hq
      constructor
      · exact fun h => h i
      · intro h j
        by_cases hj : j = i
        · simpa [hj] using h
        · exact (hq j hj).le
    · intro p hp
      refine ⟨univ, slack i, isOpen_univ, mem_univ p, (slack_smooth i).contDiffOn, ?_⟩
      intro q hq
      have hclosed : IsClosed {r | slack i r = 0} :=
        isClosed_eq (slack_smooth i).continuous continuous_const
      exact ⟨closure_minimal (fun r hr => hr.1) hclosed hq.1,
        (slack_hasFDeriv i q).fderiv.symm ▸ slack_nonzero i⟩

private def normalForm (n : Space) : Space →L[ℝ] ℝ :=
  n.1 • X + n.2.1 • Y + n.2.2 • Z

private theorem normalForm_apply (n v : Space) :
    normalForm n v = coords n ⬝ᵥ coords v := by
  simp [normalForm, coords, X, Y, Z, add_assoc]

/-- A supporting face derivative vanishes on the tangent plane of any admissible normal. -/
private theorem normal_multiple (p n : Space) (hn : InwardUnitNormal prism p n)
    (i : Fin 5) (hi : slack i p = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ c • asComplex n = asComplex (faceNormal i) := by
  have huv : normalForm n n = 1 := (normalForm_apply n n).trans hn.2.1
  have hmin : IsMinOn (slack i) prism p := fun r hr => by
    change slack i p ≤ slack i r
    rw [hi]
    exact hr i
  have hkernel (v : Space) (hv : normalForm n v = 0) : slackLin i v = 0 := by
    have hneg : normalForm n (-v) = 0 := by simp [hv]
    have hmem (u : Space) (hu : normalForm n u = 0) : u ∈ posTangentConeAt prism p := by
      rw [hn.2.2]
      change 0 ≤ coords n ⬝ᵥ coords u
      rw [← normalForm_apply, hu]
    have h1 := hmin.localize.hasFDerivWithinAt_nonneg
      (slack_hasFDeriv i p).hasFDerivWithinAt (hmem v hv)
    have h2 := hmin.localize.hasFDerivWithinAt_nonneg
      (slack_hasFDeriv i p).hasFDerivWithinAt (hmem (-v) hneg)
    simp only [map_neg, neg_nonneg] at h2
    exact le_antisymm h2 h1
  have heq (v : Space) : slackLin i v = slackLin i n * normalForm n v := by
    have hv : normalForm n (v - normalForm n v • n) = 0 := by simp [huv]
    have hz := hkernel _ hv
    simpa [sub_eq_zero, mul_comm] using hz
  have hc : slackLin i n ≠ 0 := by
    intro hc
    apply slack_nonzero i
    apply ContinuousLinearMap.ext
    intro v
    rw [heq v, hc, zero_mul]
    rfl
  refine ⟨(slackLin i n : ℂ), by exact_mod_cast hc, ?_⟩
  funext j
  have hj : normalForm n (axis j) = coords n j := by
    fin_cases j <;> simp [normalForm, axis, coords, X, Y, Z]
  have h := (slack_axis i j).symm.trans ((heq (axis j)).trans (congrArg (_ * ·) hj))
  change (slackLin i n : ℂ) * (coords n j : ℂ) = (coords (faceNormal i) j : ℂ)
  exact_mod_cast h.symm

end Prism179701

namespace Prism179701

open OMA.S_mo_179701

private noncomputable def sinC (j : Fin 3) (p : Space) : ℂ := (Real.sin (coordMap j p) : ℂ)

private noncomputable def cosC (j : Fin 3) (p : Space) : ℂ := (Real.cos (coordMap j p) : ℂ)

private theorem sinC_smooth {k : WithTop ℕ∞} (j : Fin 3) : ContDiff ℝ k (sinC j) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (coordMap j).contDiff)

private theorem cosC_smooth {k : WithTop ℕ∞} (j : Fin 3) : ContDiff ℝ k (cosC j) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (coordMap j).contDiff)

@[simp] private theorem sinC_differentiable (j : Fin 3) : Differentiable ℝ (sinC j) :=
  (sinC_smooth (k := 1) j).differentiable (by norm_num)

@[simp] private theorem cosC_differentiable (j : Fin 3) : Differentiable ℝ (cosC j) :=
  (cosC_smooth (k := 1) j).differentiable (by norm_num)

private theorem coordMap_axis (i j : Fin 3) : coordMap j (axis i) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [coordMap, X, Y, Z, axis]

private theorem d_sinC (i j : Fin 3) :
    cartesianPartial i (sinC j) = if i = j then cosC j else 0 := by
  funext p
  have h := Complex.ofRealCLM.hasFDerivAt.comp p
    ((Real.hasDerivAt_sin (coordMap j p)).comp_hasFDerivAt p (coordMap j).hasFDerivAt)
  rw [cartesianPartial, show fderiv ℝ (sinC j) p = _ from h.fderiv]
  by_cases hj : i = j <;>
    simp [coordMap_axis, hj, cosC, ContinuousLinearMap.comp_apply, mul_comm]

private theorem d_cosC (i j : Fin 3) :
    cartesianPartial i (cosC j) = if i = j then -sinC j else 0 := by
  funext p
  have h := Complex.ofRealCLM.hasFDerivAt.comp p
    ((Real.hasDerivAt_cos (coordMap j p)).comp_hasFDerivAt p (coordMap j).hasFDerivAt)
  rw [cartesianPartial, show fderiv ℝ (cosC j) p = _ from h.fderiv]
  by_cases hj : i = j <;>
    simp [coordMap_axis, hj, sinC, ContinuousLinearMap.comp_apply, mul_comm]

private theorem d_const (i : Fin 3) (c : ℂ) :
    cartesianPartial i (fun _ => c) = fun _ => 0 := by
  funext p
  simp [cartesianPartial, fderiv_const_apply]

private theorem d_neg (i : Fin 3) (f : Space → ℂ) :
    cartesianPartial i (fun p => -f p) = fun p => -cartesianPartial i f p := by
  funext p
  simp [cartesianPartial, fderiv_fun_neg]

private theorem d_add (i : Fin 3) (f g : Space → ℂ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    cartesianPartial i (fun p => f p + g p) =
      fun p => cartesianPartial i f p + cartesianPartial i g p := by
  funext p
  simp [cartesianPartial, fderiv_fun_add (hf p) (hg p)]

private theorem d_mul (i : Fin 3) (f g : Space → ℂ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    cartesianPartial i (fun p => f p * g p) =
      fun p => f p * cartesianPartial i g p + g p * cartesianPartial i f p := by
  funext p
  simp [cartesianPartial, fderiv_fun_mul (hf p) (hg p), smul_eq_mul]

private noncomputable def frequency : ℝ := Real.sqrt 2

private theorem frequency_sq : (frequency : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- A transverse electric mode of the triangular prism at frequency sqrt 2. -/
private noncomputable def electric : Field := fun p j =>
  (![(frequency : ℂ) • (sinC 1 * sinC 2),
    (frequency : ℂ) • (-(sinC 0 * sinC 2)), 0] : Fin 3 → Space → ℂ) j p

private noncomputable def magnetic : Field := fun p j =>
  (![(-Complex.I) • (sinC 0 * cosC 2), (-Complex.I) • (sinC 1 * cosC 2),
    (-Complex.I) • (-((cosC 0 + cosC 1) * sinC 2))] : Fin 3 → Space → ℂ) j p

private theorem electric_smooth {k : WithTop ℕ∞} : ContDiff ℝ k electric := by
  rw [contDiff_pi]
  intro j
  fin_cases j
  · exact ((sinC_smooth 1).mul (sinC_smooth 2)).const_smul (frequency : ℂ)
  · exact ((sinC_smooth 0).mul (sinC_smooth 2)).neg.const_smul (frequency : ℂ)
  · exact contDiff_const

private theorem magnetic_smooth {k : WithTop ℕ∞} : ContDiff ℝ k magnetic := by
  rw [contDiff_pi]
  intro j
  fin_cases j
  · exact ((sinC_smooth 0).mul (cosC_smooth 2)).const_smul (-Complex.I)
  · exact ((sinC_smooth 1).mul (cosC_smooth 2)).const_smul (-Complex.I)
  · exact (((cosC_smooth 0).add (cosC_smooth 1)).mul (sinC_smooth 2)).neg.const_smul (-Complex.I)

private theorem curl_electric (p : Space) :
    curl electric p - (Complex.I * (frequency : ℂ)) • magnetic p = 0 := by
  ext j
  fin_cases j <;>
    simp (disch := solve | simp | fun_prop)
      [curl, electric, magnetic, d_mul, d_neg, d_sinC, d_const,
        smul_eq_mul] <;> ring_nf <;> simp [Complex.I_sq]

private theorem curl_magnetic (p : Space) :
    curl magnetic p + (Complex.I * (frequency : ℂ)) • electric p = 0 := by
  ext j
  fin_cases j <;>
    simp (disch := solve | simp | fun_prop)
      [curl, electric, magnetic, d_mul, d_add, d_neg, d_sinC, d_cosC, d_const,
        smul_eq_mul] <;>
    ring_nf <;> rw [frequency_sq] <;> ring

private theorem electric_div (p : Space) : divergence electric p = 0 := by
  simp (disch := solve | simp | fun_prop)
    [divergence, electric, Fin.sum_univ_three, d_mul, d_neg, d_const, d_sinC]

private theorem magnetic_div (p : Space) : divergence magnetic p = 0 := by
  simp (disch := solve | simp | fun_prop)
    [divergence, magnetic, Fin.sum_univ_three, d_mul, d_add, d_neg, d_sinC, d_cosC, d_const,
      smul_eq_mul]
  ring

private theorem fromEuclidean_coords (p : Space) :
    fromEuclidean (WithLp.toLp 2 (coords p)) = p := rfl

private theorem fromEuclidean_basis (i : Fin 3) :
    fromEuclidean (EuclideanSpace.basisFun (Fin 3) ℝ i) = axis i := by
  fin_cases i <;>
    simp [fromEuclidean, EuclideanSpace.basisFun_apply, axis]

private theorem iterated_second (f : Space → ℂ) (hf : ContDiff ℝ 2 f)
    (p : Space) (i : Fin 3) :
    iteratedFDeriv ℝ 2 f p ![axis i, axis i] =
      cartesianPartial i (cartesianPartial i f) p := by
  have hDiff : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hEval := (ContinuousLinearMap.apply ℝ ℂ (axis i)).hasFDerivAt.comp p
    ((hDiff.differentiable (by norm_num) p).hasFDerivAt)
  have hv : fderiv ℝ (cartesianPartial i f) p = _ := hEval.fderiv
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ f) p (axis i) (axis i) =
    fderiv ℝ (cartesianPartial i f) p (axis i)
  rw [hv]
  rfl

private theorem laplace_coordinates (F : Field) (hF : ContDiff ℝ 2 F) (p : Space) (j : Fin 3) :
    laplace F p j = ∑ i : Fin 3, cartesianPartial i (cartesianPartial i (fun q => F q j)) p := by
  unfold laplace
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have hf : ContDiff ℝ 2 (fun q => F q j) := contDiff_pi.mp hF j
  rw [show (fun q : EuclideanCoordinates => F (fromEuclidean q) j) =
        (fun q => F q j) ∘ fromEuclidean from rfl,
    fromEuclidean.iteratedFDeriv_comp_right hf _ (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, fromEuclidean_coords]
  have hv : (fun k : Fin 2 => fromEuclidean (![EuclideanSpace.basisFun (Fin 3) ℝ i,
      EuclideanSpace.basisFun (Fin 3) ℝ i] k)) = ![axis i, axis i] := by
    funext k
    fin_cases k <;> exact fromEuclidean_basis i
  rw [hv, iterated_second _ hf]

private theorem electric_laplace (p : Space) :
    laplace electric p + (frequency : ℂ) ^ 2 • electric p = 0 := by
  ext j
  fin_cases j <;>
    simp (disch := solve | simp | fun_prop)
      [laplace_coordinates electric electric_smooth, electric, Fin.sum_univ_three, d_mul, d_neg, d_const,
        d_sinC, d_cosC, frequency_sq, smul_eq_mul] <;> ring

private theorem magnetic_laplace (p : Space) :
    laplace magnetic p + (frequency : ℂ) ^ 2 • magnetic p = 0 := by
  ext j
  fin_cases j <;>
    simp (disch := solve | simp | fun_prop)
      [laplace_coordinates magnetic magnetic_smooth, magnetic, Fin.sum_univ_three, d_mul, d_add, d_neg, d_const,
        d_sinC, d_cosC, frequency_sq, smul_eq_mul] <;> ring

private theorem on_face (i : Fin 5) (p : Space) (hi : slack i p = 0) :
    asComplex (faceNormal i) ⨯₃ electric p = 0 ∧
      (asComplex (faceNormal i) ⬝ᵥ magnetic p) = 0 := by
  fin_cases i
  · have he : p.1 = Real.pi := by
      simp [slack, slackLin, offset, X, Y, Z] at hi
      linarith
    constructor
    · ext j
      fin_cases j <;> simp [cross_apply, asComplex, faceNormal, coords, electric, sinC,
        coordMap, X, Y, Z, he]
    · simp [asComplex, faceNormal, coords, magnetic, Matrix.vec3_dotProduct, sinC,
        coordMap, X, Y, Z, he]
  · have he : p.2.1 = 0 := by
      simpa [slack, slackLin, offset, X, Y, Z] using hi
    constructor
    · ext j
      fin_cases j <;> simp [cross_apply, asComplex, faceNormal, coords, electric, sinC,
        coordMap, X, Y, Z, he]
    · simp [asComplex, faceNormal, coords, magnetic, Matrix.vec3_dotProduct, sinC,
        coordMap, X, Y, Z, he]
  · have he : p.1 = p.2.1 := by
      simpa [slack, slackLin, offset, X, Y, Z, sub_eq_zero] using hi
    constructor
    · ext j
      fin_cases j <;> simp [cross_apply, asComplex, faceNormal, coords, electric, sinC,
        coordMap, X, Y, Z, he]
    · simp [asComplex, faceNormal, coords, magnetic, Matrix.vec3_dotProduct, sinC,
        coordMap, X, Y, Z, he, smul_eq_mul]
  · have he : p.2.2 = 0 := by
      simpa [slack, slackLin, offset, X, Y, Z] using hi
    constructor
    · ext j
      fin_cases j <;> simp [cross_apply, asComplex, faceNormal, coords, electric, sinC,
        coordMap, X, Y, Z, he]
    · simp [asComplex, faceNormal, coords, magnetic, Matrix.vec3_dotProduct, sinC,
        coordMap, X, Y, Z, he]
  · have he : p.2.2 = Real.pi := by
      simp [slack, slackLin, offset, X, Y, Z] at hi
      linarith
    constructor
    · ext j
      fin_cases j <;> simp [cross_apply, asComplex, faceNormal, coords, electric, sinC,
        coordMap, X, Y, Z, he]
    · simp [asComplex, faceNormal, coords, magnetic, Matrix.vec3_dotProduct, sinC,
        coordMap, X, Y, Z, he]

private theorem prism_boundary (p n : Space) (hn : InwardUnitNormal prism p n) :
    asComplex n ⨯₃ electric p = 0 ∧ (asComplex n ⬝ᵥ magnetic p) = 0 := by
  obtain ⟨_, i, hi⟩ := frontier_active p hn.1
  obtain ⟨c, hc, hcn⟩ := normal_multiple p n hn i hi
  obtain ⟨hE, hB⟩ := on_face i p hi
  rw [← hcn, map_smul, LinearMap.smul_apply, smul_eq_zero] at hE
  rw [← hcn, smul_dotProduct, smul_eq_zero] at hB
  exact ⟨hE.resolve_left hc, hB.resolve_left hc⟩

end Prism179701

namespace Prism179701

open OMA.S_mo_179701

private noncomputable def scalar (p : Space) : ℝ :=
  Real.sin p.1 * (Real.cos p.1 + Real.cos p.2.1) * Real.sin p.2.2 ^ 2

private theorem scalar_continuous : Continuous scalar := by
  unfold scalar
  fun_prop

private noncomputable def sliceValue (y : ℝ) : ℝ :=
  (3 * Real.cos y ^ 2 + 2 * Real.cos y - 1) / 2

private theorem integral_slice (y z : ℝ) (hy : y ≤ Real.pi) :
    ∫ x in Icc y Real.pi, scalar (x, y, z) = sliceValue y * Real.sin z ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy]
  change (∫ x in y..Real.pi, (Real.sin x * (Real.cos x + Real.cos y)) * Real.sin z ^ 2) = _
  rw [intervalIntegral.integral_mul_const]
  have hD (x : ℝ) : HasDerivAt (fun t => -((Real.cos t + Real.cos y) ^ 2) / 2)
      (Real.sin x * (Real.cos x + Real.cos y)) x := by
    have h₀ : HasDerivAt (fun t => -((Real.cos t + Real.cos y) ^ 2) / 2)
        (-(2 * (Real.cos x + Real.cos y) ^ (2 - 1 : ℕ) * -Real.sin x) / 2) x :=
      (((Real.hasDerivAt_cos x).add_const (Real.cos y)).pow 2).neg.div_const 2
    convert h₀ using 1
    norm_num
    ring
  have hcont : Continuous (fun x : ℝ => Real.sin x * (Real.cos x + Real.cos y)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
    (hcont.intervalIntegrable _ _), Real.cos_pi]
  unfold sliceValue
  ring

private theorem integral_sliceValue :
    ∫ y in Icc 0 Real.pi, sliceValue y = Real.pi / 4 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  unfold sliceValue
  have h₁ : Continuous (fun y : ℝ => 3 * Real.cos y ^ 2) := by fun_prop
  have h₂ : Continuous (fun y : ℝ => 2 * Real.cos y) := by fun_prop
  simp only [div_eq_mul_inv]
  have h₁₂ : Continuous (fun y : ℝ => 3 * Real.cos y ^ 2 + 2 * Real.cos y) := h₁.add h₂
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (h₁₂.intervalIntegrable 0 Real.pi)
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_add (h₁.intervalIntegrable 0 Real.pi) (h₂.intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_cos, intervalIntegral.integral_const]
  simp [Real.sin_pi, Real.cos_pi]
  ring

private theorem integral_sin2 :
    ∫ z in Icc 0 Real.pi, Real.sin z ^ 2 = Real.pi / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_sin_sq]
  simp [Real.sin_pi]

/-- Slice at fixed y and z, then integrate the two remaining factors on the square. -/
private theorem integral_scalar :
    ∫ p in prism, scalar p = Real.pi ^ 2 / 8 := by
  classical
  have hint : IntegrableOn scalar prism :=
    scalar_continuous.continuousOn.integrableOn_compact prism_compact
  have hi := hint.integrable_indicator prism_closed.measurableSet
  rw [← integral_indicator prism_closed.measurableSet,
    Measure.volume_eq_prod, integral_prod_symm _ hi]
  let square : Set (ℝ × ℝ) := Icc 0 Real.pi ×ˢ Icc 0 Real.pi
  have hf : (fun q : ℝ × ℝ => ∫ x : ℝ, prism.indicator scalar (x, q)) =
      square.indicator (fun q => sliceValue q.1 * Real.sin q.2 ^ 2) := by
    funext q
    by_cases hq : q ∈ square
    · have hmem (x : ℝ) : (x, q) ∈ prism ↔ x ∈ Icc q.1 Real.pi := by
        rw [mem_prism_coordinates]
        exact ⟨fun h => h.2.2, fun h => ⟨hq.1, hq.2, h⟩⟩
      have hfun : (fun x => prism.indicator scalar (x, q)) =
          (Icc q.1 Real.pi).indicator (fun x => scalar (x, q)) := by
        funext x
        by_cases hx : x ∈ Icc q.1 Real.pi
        · rw [indicator_of_mem ((hmem x).mpr hx), indicator_of_mem hx]
        · rw [indicator_of_notMem (fun h => hx ((hmem x).mp h)), indicator_of_notMem hx]
      rw [hfun, integral_indicator measurableSet_Icc, integral_slice _ _ hq.1.2,
        indicator_of_mem hq]
    · have hfun : (fun x : ℝ => prism.indicator scalar (x, q)) = 0 := by
        funext x
        apply indicator_of_notMem
        intro hx
        obtain ⟨hy, hz, _⟩ := (mem_prism_coordinates (x, q)).mp hx
        exact hq ⟨hy, hz⟩
      rw [hfun, integral_zero', indicator_of_notMem hq]
  rw [hf, integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
  change (∫ q in Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi,
    sliceValue q.1 * Real.sin q.2 ^ 2 ∂(volume : Measure ℝ).prod volume) = _
  rw [setIntegral_prod_mul sliceValue (fun z : ℝ => Real.sin z ^ 2), integral_sliceValue, integral_sin2]
  ring

private theorem poynting_continuous : Continuous (Poynting electric magnetic) := by
  have he (j : Fin 3) : Continuous (fun p => electric p j) :=
    (continuous_apply j).comp (electric_smooth (k := 0)).continuous
  have hb (j : Fin 3) : Continuous (fun p => star (magnetic p j)) :=
    continuous_star.comp ((continuous_apply j).comp (magnetic_smooth (k := 0)).continuous)
  apply continuous_pi
  intro j
  fin_cases j
  · exact ((he 1).mul (hb 2)).sub ((he 2).mul (hb 1))
  · exact ((he 2).mul (hb 0)).sub ((he 0).mul (hb 2))
  · exact ((he 0).mul (hb 1)).sub ((he 1).mul (hb 0))

private theorem poynting_first (p : Space) :
    Poynting electric magnetic p 0 = Complex.I * (frequency : ℂ) * (scalar p : ℂ) := by
  simp [Poynting, cross_apply, electric, magnetic, sinC, cosC, coordMap, X, Y, Z, scalar,
    smul_eq_mul]
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, Complex.conj_ofReal]
  push_cast
  ring

private theorem integral_poynting_first :
    (∫ p in prism, Poynting electric magnetic p) (0 : Fin 3) =
      Complex.I * (frequency : ℂ) * ((Real.pi ^ 2 / 8 : ℝ) : ℂ) := by
  let first : (Fin 3 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj 0
  have hint : IntegrableOn (Poynting electric magnetic) prism :=
    poynting_continuous.continuousOn.integrableOn_compact prism_compact
  change first (∫ p in prism, Poynting electric magnetic p) = _
  rw [← first.integral_comp_comm hint]
  change (∫ p in prism, Poynting electric magnetic p 0) = _
  simp_rw [poynting_first]
  rw [integral_const_mul, integral_complex_ofReal, integral_scalar]

private theorem integral_poynting_ne_zero :
    (∫ p in prism, Poynting electric magnetic p) ≠ 0 := by
  intro hz
  have h := congrFun hz (0 : Fin 3)
  rw [integral_poynting_first] at h
  have hw : 0 < frequency := Real.sqrt_pos.mpr (by norm_num)
  have hπ : 0 < Real.pi ^ 2 / 8 := by positivity
  have hwC : (frequency : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hπC : ((Real.pi ^ 2 / 8 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  exact (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hwC) hπC) h

end Prism179701

open OMA.S_mo_179701 Prism179701 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179701.main) := by
  intro h
  have : ContractibleSpace prism := prism_convex.contractibleSpace
    (prism_interior_nonempty.mono interior_subset)
  exact integral_poynting_ne_zero
    (h prism frequency electric magnetic prism_compact prism_is_closure
      (prism_convex.interior.isConnected prism_interior_nonempty)
      inferInstance prism_piecewise_smooth
      (electric_smooth (k := 0)).continuous.continuousOn
      (magnetic_smooth (k := 0)).continuous.continuousOn
      electric_smooth.contDiffOn magnetic_smooth.contDiffOn
      (fun p _ => ⟨curl_magnetic p, curl_electric p, magnetic_div p, electric_div p,
        electric_laplace p, magnetic_laplace p⟩) prism_boundary)
