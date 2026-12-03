import OMAStatements.S_mo_466014

open Set Filter OMA.S_mo_466014
open scoped Topology ContDiff

private theorem inverseRadius_diagonal (t : ℝ) (ht : 0 ≤ t) :
    inverseRadius (t, t) = (Real.sqrt 2)⁻¹ * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [inverseRadius]
  rw [inverseRadius, if_neg (by simpa using ht.ne')]
  change t * t / Real.sqrt (t ^ 2 + t ^ 2) = (Real.sqrt 2)⁻¹ * t
  rw [show t ^ 2 + t ^ 2 = 2 * t ^ 2 by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq ht.le]
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [hs, ht.ne']

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466014.main) := by
  intro h
  -- It suffices to fix a tangential point and approach the corner on the collar diagonal.
  have noExtension (n : ℕ) (V : Set (Fin n → ℝ)) (y : Fin n → ℝ)
      (ε₁ ε₂ : ℝ) (hy : y ∈ V) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
      (U : Set ((Fin n → ℝ) × (ℝ × ℝ))) (g : (Fin n → ℝ) × (ℝ × ℝ) → ℝ)
      (hU : IsOpen U) (hzero : (y, (0, 0)) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
      (hagree : ∀ y' ∈ V, ∀ a ∈ Ico 0 ε₁, ∀ b ∈ Ico 0 ε₂,
        (y', roundNormal (a, b)) ∈ U →
          g (y', roundNormal (a, b)) = inverseRadius (a, b)) : False := by
    let curve (t : ℝ) : (Fin n → ℝ) × (ℝ × ℝ) := (y, (2 * t ^ 2, 0))
    have hnormal (t : ℝ) : (y, roundNormal (t, t)) = curve t := by
      simp [roundNormal, curve, pow_two]
    have hcurve : HasDerivAt curve 0 0 := by
      have hquad : HasDerivAt (fun t : ℝ => 2 * t ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 : ℝ)
      change HasDerivAt curve (0, (0, 0)) 0
      exact (hasDerivAt_const (0 : ℝ) y).prodMk
        (hquad.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hUzero : U ∈ 𝓝 (curve 0) := hU.mem_nhds (by simpa [curve] using hzero)
    have hgdiff : DifferentiableAt ℝ g (curve 0) :=
      (hg.contDiffAt hUzero).differentiableAt (by simp)
    have hcomposition : HasDerivAt (g ∘ curve) 0 0 := by
      simpa using hgdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve
    have hnear : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), curve t ∈ U :=
      (hcurve.continuousAt.eventually_mem hUzero).filter_mono nhdsWithin_le_nhds
    have hlinear : (g ∘ curve) =ᶠ[𝓝[Ici 0] (0 : ℝ)] (fun t => (Real.sqrt 2)⁻¹ * t) := by
      filter_upwards [eventually_mem_nhdsWithin, hnear,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₁),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₂)] with t ht hmem ht₁ ht₂
      change 0 ≤ t at ht
      change g (curve t) = (Real.sqrt 2)⁻¹ * t
      rw [← hnormal, hagree y hy t ⟨ht, ht₁⟩ t ⟨ht, ht₂⟩ (by simpa only [hnormal] using hmem)]
      exact inverseRadius_diagonal t ht
    have hfirst : HasDerivWithinAt (g ∘ curve) 0 (Ici 0) 0 :=
      hcomposition.hasDerivWithinAt
    have hsecond : HasDerivWithinAt (g ∘ curve) (Real.sqrt 2)⁻¹ (Ici 0) 0 :=
      ((hasDerivAt_const_mul (Real.sqrt 2)⁻¹).hasDerivWithinAt
        (s := Ici 0) (x := 0)).congr_of_eventuallyEq_of_mem hlinear (by simp)
    have hu := uniqueDiffWithinAt_Ici (0 : ℝ)
    have hcontra : (Real.sqrt (2 : ℝ))⁻¹ = 0 :=
      (hsecond.derivWithin hu).symm.trans (hfirst.derivWithin hu)
    exact (inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))).ne' hcontra
  let y : Fin 1 → ℝ := 0
  obtain ⟨U, g, hU, hzero, hg, hagree⟩ :=
    h 1 univ y 1 1 isOpen_univ (mem_univ _) zero_lt_one zero_lt_one
  exact noExtension 1 univ y 1 1 (mem_univ _) zero_lt_one zero_lt_one U g hU hzero hg hagree
