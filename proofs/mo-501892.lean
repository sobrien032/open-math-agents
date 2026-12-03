import OMAStatements.S_mo_501892

namespace OMA.S_mo_501892

open Subgroup

private theorem sigma_of (n : ℕ) (i : Fin (n - 1)) :
    sigma n i.val = PresentedGroup.of i := dif_pos i.isLt

private theorem sigma_valid {n i : ℕ} (h : i + 1 < n) :
    sigma n i = PresentedGroup.of ⟨i, by omega⟩ :=
  dif_pos (by omega)

private def artinLift {n : ℕ} {G : Type*} [Group G] (s : Fin (n - 1) → G)
    (hc : ∀ i j : Fin (n - 1), i.val + 1 < j.val → Commute (s i) (s j))
    (hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      s i * s j * s i = s j * s i * s j) : Braid n →* G :=
  PresentedGroup.toGroup (f := s) (by
    rintro _ (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one] using
        (hc i j hij).eq
    · simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one] using
        hb i j hij)

private theorem sigma_far {n i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n)
    (h : i + 1 < j ∨ j + 1 < i) : Commute (sigma n i) (sigma n j) := by
  rw [sigma_valid hi, sigma_valid hj]
  rcases h with h | h
  · exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inl ⟨_, _, h, rfl⟩)
  · symm
    exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inl ⟨_, _, h, rfl⟩)

private theorem sigma_braid {n i : ℕ} (hi : i + 2 < n) :
    sigma n i * sigma n (i + 1) * sigma n i =
      sigma n (i + 1) * sigma n i * sigma n (i + 1) := by
  rw [sigma_valid (show i + 1 < n by omega), sigma_valid (show i + 1 + 1 < n by omega)]
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr ⟨_, _, rfl, rfl⟩)

private theorem desc_le {n i j : ℕ} (h : j ≤ i) : descending n i j = 1 := by
  cases j with
  | zero => rfl
  | succ j => simp [descending, show ¬ i ≤ j by omega]

private theorem desc_succ {n i j : ℕ} (h : i ≤ j) :
    descending n i (j + 1) = sigma n j * descending n i j := by
  simp [descending, h]

private theorem desc_split {n i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    descending n i k = descending n j k * descending n i j := by
  induction k, hjk using Nat.le_induction with
  | base => simp [desc_le le_rfl]
  | succ k hjk ih =>
    rw [desc_succ (hij.trans hjk), desc_succ hjk, ih, mul_assoc]

private theorem desc_comm {n i j : ℕ} {a : Braid n}
    (h : ∀ k, i ≤ k → k < j → Commute a (sigma n k)) :
    Commute a (descending n i j) := by
  induction j with
  | zero => exact Commute.one_right _
  | succ j ih =>
    by_cases hij : i ≤ j
    · rw [desc_succ hij]
      exact (h j hij (by omega)).mul_right (ih fun k hk hk' => h k hk (by omega))
    · rw [desc_le (by omega)]
      exact Commute.one_right _

private theorem desc_one {n i : ℕ} : descending n i (i + 1) = sigma n i := by
  rw [desc_succ le_rfl, desc_le le_rfl, mul_one]

private theorem desc_tail {n i j : ℕ} (h : i < j) :
    descending n i j = descending n (i + 1) j * sigma n i := by
  rw [desc_split (Nat.le_succ _) h, desc_one]

private theorem desc_push {n k i r : ℕ} (hk : k ≤ i) (hr : i + 1 < r) (hn : r < n) :
    sigma n (i + 1) * (descending n k r)⁻¹ =
      (descending n k r)⁻¹ * sigma n i := by
  have hp : Commute (sigma n (i + 1)) (descending n k i)⁻¹ :=
    (desc_comm fun j _ hj => sigma_far (by omega) (by omega) (Or.inr (by omega))).inv_right
  have hq : Commute (sigma n i) (descending n (i + 2) r)⁻¹ :=
    (desc_comm fun j hj hj' => sigma_far (by omega) (by omega) (Or.inl (by omega))).inv_right
  have hb := sigma_braid (n := n) (i := i) (by omega)
  have hbraid : sigma n (i + 1) * (sigma n i)⁻¹ * (sigma n (i + 1))⁻¹ =
      (sigma n i)⁻¹ * (sigma n (i + 1))⁻¹ * sigma n i := by
    calc
      _ = sigma n (i + 1) * (sigma n i * sigma n (i + 1) * sigma n i)⁻¹ *
          sigma n i := by group
      _ = _ := by rw [hb]; group
  rw [desc_split hk (show i ≤ r by omega), desc_tail (show i < r by omega),
    desc_tail (show i + 1 < r by omega)]
  simp only [mul_inv_rev]
  calc
    _ = (descending n k i)⁻¹ *
        (sigma n (i + 1) * (sigma n i)⁻¹ * (sigma n (i + 1))⁻¹) *
        (descending n (i + 2) r)⁻¹ := by
      simp only [← mul_assoc, hp.eq]
    _ = _ := by rw [hbraid]; simp only [mul_assoc, hq.eq]

private theorem braid_square {G : Type*} [Group G] {a b : G}
    (h : a * b * a = b * a * b) : b * a ^ 2 * b⁻¹ = a⁻¹ * b ^ 2 * a := by
  calc
    _ = a⁻¹ * (a * b * a) * a * b⁻¹ := by simp only [pow_two]; group
    _ = a⁻¹ * (b * a * b) * a * b⁻¹ := by rw [h]
    _ = a⁻¹ * b * (a * b * a) * b⁻¹ := by group
    _ = a⁻¹ * b * (b * a * b) * b⁻¹ := by rw [h]
    _ = _ := by simp only [pow_two]; group

private theorem pure_adj {n i : ℕ} : pureGenerator n i (i + 1) = sigma n i ^ 2 := by
  simp [pureGenerator, desc_le le_rfl]

private theorem pure_upper {n i j : ℕ} (h : i < j) :
    pureGenerator n i (j + 1) = sigma n j * pureGenerator n i j * (sigma n j)⁻¹ := by
  simp only [pureGenerator, desc_succ h, mul_inv_rev]
  group

private theorem pure_lower {n i j : ℕ} (h : i + 1 < j) (hj : j < n) :
    pureGenerator n i j = (sigma n i)⁻¹ * pureGenerator n (i + 1) j * sigma n i := by
  have hc : Commute (sigma n i) (descending n (i + 2) j) :=
    desc_comm fun k hk hk' => sigma_far (by omega) (by omega) (Or.inl (by omega))
  have hb := braid_square (sigma_braid (n := n) (i := i) (by omega))
  simp only [pureGenerator]
  rw [desc_tail h, mul_inv_rev]
  calc
    _ = descending n (i + 2) j * (sigma n (i + 1) * sigma n i ^ 2 *
          (sigma n (i + 1))⁻¹) * (descending n (i + 2) j)⁻¹ := by group
    _ = _ := by
      rw [hb]
      let t := descending n (i + 2) j
      let a := sigma n i
      let b := sigma n (i + 1)
      change t * (a⁻¹ * b ^ 2 * a) * t⁻¹ = a⁻¹ * (t * b ^ 2 * t⁻¹) * a
      calc
        _ = (t * a⁻¹) * b ^ 2 * (a * t⁻¹) := by group
        _ = (a⁻¹ * t) * b ^ 2 * (t⁻¹ * a) := by rw [← hc.inv_left.eq, hc.inv_right.eq]
        _ = _ := by group

private theorem pure_ascending {n i r : ℕ} (hi : i < r) (hr : r < n) :
    pureGenerator n i r = (descending n i (r - 1))⁻¹ * sigma n (r - 1) ^ 2 *
      descending n i (r - 1) := by
  by_cases he : i + 1 = r
  · subst r
    simp [pure_adj, desc_le le_rfl]
  · have h : i + 1 < r := by omega
    rw [pure_lower h hr, pure_ascending h hr, desc_tail (show i < r - 1 by omega)]
    group
termination_by r - i
decreasing_by omega

private theorem pure_commute {n i j r : ℕ} (hi : i < r) (hj : j + 1 < r) (hr : r < n)
    (h : j + 1 < i ∨ i < j) : Commute (sigma n j) (pureGenerator n i r) := by
  rcases h with h | h
  · have hc : Commute (sigma n j) (descending n (i + 1) r) :=
      desc_comm fun k hk hk' => sigma_far (by omega) (by omega) (Or.inl (by omega))
    exact (hc.mul_right ((sigma_far (by omega) (by omega) (Or.inl h)).pow_right 2)).mul_right
      hc.inv_right
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hp := desc_push (n := n) (k := i) (i := j) (r := r - 1) (by omega) (by omega) (by omega)
    have hc : Commute (sigma n j) (sigma n (r - 1) ^ 2) :=
      (sigma_far (by omega) (by omega) (Or.inl (by omega))).pow_right 2
    rw [pure_ascending hi hr]
    have hq : sigma n j * descending n i (r - 1) =
        descending n i (r - 1) * sigma n (j + 1) := by
      calc
        _ = descending n i (r - 1) *
            (sigma n (j + 1) * (descending n i (r - 1))⁻¹) *
            descending n i (r - 1) := by rw [hp]; group
        _ = _ := by group
    unfold Commute SemiconjBy
    simp only [← mul_assoc, hp]
    simp only [mul_assoc, hc.eq, hq]

private theorem pure_pair {n i r : ℕ} (hi : i + 1 < r) (hr : r < n) :
    Commute (sigma n i) (pureGenerator n i r * pureGenerator n (i + 1) r) := by
  let t := descending n (i + 2) r
  let a := sigma n i
  let b := sigma n (i + 1)
  have hc : Commute a t :=
    desc_comm fun k hk hk' => sigma_far (by omega) (by omega) (Or.inl (by omega))
  have hb : a * b * a = b * a * b := sigma_braid (by omega)
  have hd : Commute a (b * a ^ 2 * b) := by
    unfold Commute SemiconjBy
    calc
      _ = (a * b * a) * a * b := by simp only [pow_two]; group
      _ = (b * a * b) * a * b := by rw [hb]
      _ = b * a * (b * a * b) := by group
      _ = b * a * (a * b * a) := by rw [hb]
      _ = _ := by simp only [pow_two]; group
  have he : pureGenerator n i r * pureGenerator n (i + 1) r =
      t * (b * a ^ 2 * b) * t⁻¹ := by
    simp only [pureGenerator, desc_tail hi]
    change (t * b) * a ^ 2 * (t * b)⁻¹ * (t * b ^ 2 * t⁻¹) = _
    group
  rw [he]
  exact (hc.mul_right hd).mul_right hc.inv_right

/-- The subgroup generated by the pure generators incident to position `r`. -/
private def incident (n r : ℕ) : Subgroup (Braid n) :=
  closure {g | ∃ i < r, g = pureGenerator n i r}

private theorem mem_incident {n i r : ℕ} (hi : i < r) :
    pureGenerator n i r ∈ incident n r := Subgroup.subset_closure ⟨i, hi, rfl⟩

private theorem sigma_normalizes_incident {n j r : ℕ} (hj : j + 1 < r) (hr : r < n) :
    sigma n j ∈ normalizer (incident n r) := by
  let M := incident n r
  let a := sigma n j
  let x := pureGenerator n j r
  let y := pureGenerator n (j + 1) r
  have hx : x ∈ M := mem_incident (by omega)
  have hy : y ∈ M := mem_incident hj
  have he : x = a⁻¹ * y * a := pure_lower hj hr
  have he' : a * x * a⁻¹ = y := by rw [he]; group
  have hc : a * (x * y) = (x * y) * a := (pure_pair hj hr).eq
  have h₁ : a * y * a⁻¹ = y⁻¹ * x * y := by
    calc
      _ = (a * x * a⁻¹)⁻¹ * (a * (x * y)) * a⁻¹ := by group
      _ = _ := by rw [he', hc]; group
  have h₂ : a⁻¹ * x * a = x * y * x⁻¹ := by
    calc
      _ = a⁻¹ * ((x * y) * a) * (a⁻¹ * y * a)⁻¹ := by group
      _ = _ := by rw [← hc, ← he]; group
  have hgen (i : ℕ) (hi : i < r) :
      a * pureGenerator n i r * a⁻¹ ∈ M ∧ a⁻¹ * pureGenerator n i r * a ∈ M := by
    by_cases h : i = j
    · subst i
      change a * x * a⁻¹ ∈ M ∧ a⁻¹ * x * a ∈ M
      rw [he', h₂]
      exact ⟨hy, M.mul_mem (M.mul_mem hx hy) (M.inv_mem hx)⟩
    by_cases h' : i = j + 1
    · subst i
      change a * y * a⁻¹ ∈ M ∧ a⁻¹ * y * a ∈ M
      rw [h₁, ← he]
      exact ⟨M.mul_mem (M.mul_mem (M.inv_mem hy) hx) hy, hx⟩
    have hh : Commute a (pureGenerator n i r) := pure_commute hi hj hr (by omega)
    constructor
    · rw [hh.eq, mul_assoc, mul_inv_cancel, mul_one]
      exact mem_incident hi
    · rw [hh.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]
      exact mem_incident hi
  have hpos : M ≤ M.comap (MulAut.conj a).toMonoidHom := (closure_le _).2 (by
    rintro _ ⟨i, hi, rfl⟩
    exact (hgen i hi).1)
  have hneg : M ≤ M.comap (MulAut.conj a⁻¹).toMonoidHom := (closure_le _).2 (by
    rintro _ ⟨i, hi, rfl⟩
    change a⁻¹ * pureGenerator n i r * (a⁻¹)⁻¹ ∈ M
    rw [inv_inv]
    exact (hgen i hi).2)
  refine mem_normalizer_iff.mpr fun b => ⟨fun hb => hpos hb, fun hb => ?_⟩
  have hb' := hneg hb
  change a⁻¹ * (a * b * a⁻¹) * (a⁻¹)⁻¹ ∈ M at hb'
  simpa [mul_assoc] using hb'

private theorem endpoint_sigma {n : ℕ} (i : Fin (n - 1)) :
    endpoint n (sigma n i.val) = adjacentSwap i := by
  rw [sigma_of, endpoint, PresentedGroup.toGroup.of]

private theorem endpoint_sigma_nat {n i : ℕ} (hi : i + 1 < n) :
    endpoint n (sigma n i) =
      Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ :=
  endpoint_sigma ⟨i, by omega⟩

private theorem endpoint_pure {n i j : ℕ} (hi : i + 1 < n) :
    endpoint n (pureGenerator n i j) = 1 := by
  simp [pureGenerator, endpoint_sigma_nat hi, pow_two]

private theorem incident_le_ker {n r : ℕ} (hr : r < n) : incident n r ≤ (endpoint n).ker :=
  (closure_le _).2 (by
    rintro _ ⟨i, hi, rfl⟩
    exact endpoint_pure (by omega))

private def includeBraid (n : ℕ) : Braid n →* Braid (n + 1) :=
  artinLift (fun i => sigma (n + 1) i.val)
    (fun i j h => sigma_far (by have := i.isLt; omega) (by have := j.isLt; omega) (Or.inl h))
    (fun i j h => by
      have hi := i.isLt
      have hj := j.isLt
      rw [← h]
      exact sigma_braid (by omega))

private theorem include_sigma {n i : ℕ} (hi : i + 1 < n) :
    includeBraid n (sigma n i) = sigma (n + 1) i := by
  rw [sigma_valid hi, includeBraid, artinLift, PresentedGroup.toGroup.of]

private theorem include_desc {n i j : ℕ} (hj : j < n) :
    includeBraid n (descending n i j) = descending (n + 1) i j := by
  induction j with
  | zero => simp [descending]
  | succ j ih =>
    by_cases hi : i ≤ j
    · rw [desc_succ hi, desc_succ hi, map_mul, include_sigma hj, ih (by omega)]
    · rw [desc_le (by omega), desc_le (by omega), map_one]

private theorem include_pure {n i j : ℕ} (hi : i < j) (hj : j < n) :
    includeBraid n (pureGenerator n i j) = pureGenerator (n + 1) i j := by
  simp only [pureGenerator, map_mul, map_inv, map_pow, include_desc hj, include_sigma (by omega : i + 1 < n)]

private theorem endpoint_include_hom (n : ℕ) :
    (endpoint (n + 1)).comp (includeBraid n) =
      (Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb).comp (endpoint n) := by
  apply PresentedGroup.ext
  intro i
  have hi := i.isLt
  rw [← sigma_of n i]
  simp only [MonoidHom.comp_apply, include_sigma (by omega : i.val + 1 < n),
    endpoint_sigma_nat (by omega : i.val + 1 < n + 1), endpoint_sigma,
    Equiv.Perm.viaEmbeddingHom_apply]
  ext x
  rcases x.eq_castSucc_or_eq_last with ⟨x, rfl⟩ | rfl
  · rw [← Fin.castSuccEmb_apply x, Equiv.Perm.viaEmbedding_apply]
    have h₁ : (⟨i.val, by omega⟩ : Fin (n + 1)) = (leftEnd i).castSucc := rfl
    have h₂ : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = (rightEnd i).castSucc := rfl
    simp only [h₁, h₂, adjacentSwap, Equiv.swap_apply_def, Fin.castSuccEmb_apply,
      Fin.castSucc_inj]
    split_ifs <;> simp_all
  · have hh : Fin.last n ∉ Set.range (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) := by
      rintro ⟨x, hx⟩
      exact Fin.castSucc_ne_last x hx
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hh]
    exact congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last (leftEnd i)).symm
      (Fin.castSucc_ne_last (rightEnd i)).symm)

private theorem endpoint_include (n : ℕ) (g : Braid n) (x : Fin n) :
    endpoint (n + 1) (includeBraid n g) x.castSucc = (endpoint n g x).castSucc := by
  change ((endpoint (n + 1)).comp (includeBraid n)) g x.castSucc = _
  rw [endpoint_include_hom]
  exact Equiv.Perm.viaEmbedding_apply _ _ x

private theorem include_le_normalizer {n : ℕ} :
    (includeBraid n).range ≤ normalizer (incident (n + 1) n) := by
  rintro _ ⟨g, rfl⟩
  change g ∈ (normalizer (incident (n + 1) n)).comap (includeBraid n)
  apply PresentedGroup.generated_by
  intro i
  have hi := i.isLt
  rw [← sigma_of n i]
  change includeBraid n (sigma n i.val) ∈ normalizer (incident (n + 1) n)
  rw [include_sigma (by omega : i.val + 1 < n)]
  exact sigma_normalizes_incident (by omega) (by omega)

/-- A braid whose endpoint permutation sends the last position to `k`. -/
private def transversal (n : ℕ) (k : Fin (n + 1)) : Braid (n + 1) :=
  (descending (n + 1) k.val n)⁻¹

private theorem transversal_last (n : ℕ) : transversal n (Fin.last n) = 1 := by
  simp [transversal, desc_le le_rfl]

private theorem transversal_step {n : ℕ} (i : Fin ((n + 1) - 1)) :
    transversal n (leftEnd i) = (sigma (n + 1) i.val)⁻¹ * transversal n (rightEnd i) := by
  have hi := i.isLt
  change (descending _ i.val n)⁻¹ = _ * (descending _ (i.val + 1) n)⁻¹
  rw [desc_tail (show i.val < n by omega), mul_inv_rev]

/-- The elements whose Schreier factors all belong to `H` form a subgroup. -/
private def schreierSubgroup {n : ℕ} (t : Fin n → Braid n) (H : Subgroup (Braid n)) :
    Subgroup (Braid n) where
  carrier := {g | ∀ k, (t (endpoint n g k))⁻¹ * g * t k ∈ H}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    intro k
    rw [map_mul, Equiv.Perm.mul_apply]
    have hm := H.mul_mem (hg (endpoint n h k)) (hh k)
    convert hm using 1
    group
  inv_mem' {g} hg := by
    intro k
    have hm := H.inv_mem (hg (endpoint n g⁻¹ k))
    have he : endpoint n g (endpoint n g⁻¹ k) = k := by simp
    rw [he] at hm
    change (t (endpoint n g⁻¹ k))⁻¹ * g⁻¹ * t k ∈ H
    convert hm using 1
    group

private theorem schreier_generator {n : ℕ} (i : Fin ((n + 1) - 1)) (k : Fin (n + 1)) :
    (transversal n (adjacentSwap i k))⁻¹ * sigma (n + 1) i.val * transversal n k ∈
      (includeBraid n).range ⊔ incident (n + 1) n := by
  have hi := i.isLt
  by_cases hl : k = leftEnd i
  · rw [hl, adjacentSwap, Equiv.swap_apply_left, transversal_step]
    simp [mul_assoc]
  by_cases hr : k = rightEnd i
  · rw [hr, adjacentSwap, Equiv.swap_apply_right, transversal_step, mul_inv_rev, inv_inv]
    have he : (transversal n (rightEnd i))⁻¹ * sigma (n + 1) i.val * sigma (n + 1) i.val *
        transversal n (rightEnd i) = pureGenerator (n + 1) i.val n := by
      simp only [transversal, inv_inv, pureGenerator, rightEnd, pow_two]
      group
    rw [he]
    have hm : pureGenerator (n + 1) i.val n ∈ incident (n + 1) n := mem_incident (by omega)
    exact (show incident (n + 1) n ≤ (includeBraid n).range ⊔ incident (n + 1) n from
      le_sup_right) hm
  rw [adjacentSwap, Equiv.swap_apply_of_ne_of_ne hl hr]
  have hl' : k.val ≠ i.val := fun h => hl (Fin.ext h)
  have hr' : k.val ≠ i.val + 1 := fun h => hr (Fin.ext h)
  by_cases hk : k.val < i.val
  · have he : i.val - 1 + 1 = i.val := by omega
    have hp := desc_push (n := n + 1) (k := k.val) (i := i.val - 1) (r := n)
      (by omega) (by omega) (by omega)
    rw [he] at hp
    rw [mul_assoc, transversal, hp, ← transversal, inv_mul_cancel_left]
    refine (show (includeBraid n).range ≤ (includeBraid n).range ⊔ incident (n + 1) n from
      le_sup_left) ?_
    exact ⟨sigma n (i.val - 1), include_sigma (by omega)⟩
  · have hc : Commute (sigma (n + 1) i.val) (transversal n k) :=
      (desc_comm fun j hj hj' => sigma_far (by omega) (by omega) (Or.inl (by omega))).inv_right
    rw [mul_assoc, hc.eq, inv_mul_cancel_left]
    refine (show (includeBraid n).range ≤ (includeBraid n).range ⊔ incident (n + 1) n from
      le_sup_left) ?_
    exact ⟨sigma n i.val, include_sigma (by omega)⟩

open scoped Pointwise in
private theorem comb_last (n : ℕ) (g : Braid (n + 1)) :
    ∃ b : Braid n, ∃ a ∈ incident (n + 1) n,
      g = transversal n (endpoint (n + 1) g (Fin.last n)) * (includeBraid n b * a) := by
  let D := (includeBraid n).range ⊔ incident (n + 1) n
  have hg : g ∈ schreierSubgroup (transversal n) D := by
    apply PresentedGroup.generated_by
    intro i
    rw [← sigma_of (n + 1) i]
    intro k
    rw [endpoint_sigma]
    exact schreier_generator i k
  let t := transversal n (endpoint (n + 1) g (Fin.last n))
  have h : t⁻¹ * g ∈ (D : Set (Braid (n + 1))) := by
    have hh := hg (Fin.last n)
    rw [transversal_last, mul_one] at hh
    exact hh
  change t⁻¹ * g ∈ (↑((includeBraid n).range ⊔ incident (n + 1) n) : Set (Braid (n + 1))) at h
  rw [coe_mul_of_left_le_normalizer_right _ _ include_le_normalizer] at h
  obtain ⟨_, ⟨b, rfl⟩, a, ha, he⟩ := h
  refine ⟨b, a, ha, ?_⟩
  change includeBraid n b * a = t⁻¹ * g at he
  change g = t * (includeBraid n b * a)
  rw [he]
  group

private theorem sigma_mem_mixed {n : ℕ} {cuts : Set (Fin (n - 1))}
    {i : Fin (n - 1)} (hi : i ∉ cuts) : sigma n i.val ∈ mixedBraid n cuts := by
  intro c hc x
  have hic : i.val ≠ c.val := fun he => hi ((Fin.ext he).symm ▸ hc)
  change (endpoint n (sigma n i.val) x).val ≤ c.val ↔ x.val ≤ c.val
  rw [endpoint_sigma]
  simp only [adjacentSwap, Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · subst x
    simp only [leftEnd, rightEnd]
    omega
  · subst x
    simp only [leftEnd, rightEnd]
    omega
  · rfl

private theorem ker_le_mixed (n : ℕ) (cuts : Set (Fin (n - 1))) :
    (endpoint n).ker ≤ mixedBraid n cuts := fun g hg => by
  change endpoint n g ∈ blockPerms n cuts
  rw [MonoidHom.mem_ker.mp hg]
  exact one_mem _

private theorem desc_mem {n i j : ℕ} {H : Subgroup (Braid n)}
    (h : ∀ k, i ≤ k → k < j → sigma n k ∈ H) : descending n i j ∈ H := by
  induction j with
  | zero => exact H.one_mem
  | succ j ih =>
    by_cases hij : i ≤ j
    · rw [desc_succ hij]
      exact H.mul_mem (h _ hij (by omega)) (ih fun k hk hk' => h k hk (by omega))
    · rw [desc_le (by omega)]
      exact H.one_mem

private theorem mem_of_mixed {n : ℕ} {cuts : Set (Fin (n - 1))}
    (H : Subgroup (Braid n))
    (hs : ∀ i : Fin (n - 1), i ∉ cuts → sigma n i.val ∈ H)
    (ha : ∀ i j : ℕ, i < j → j < n → pureGenerator n i j ∈ H) :
    mixedBraid n cuts ≤ H := by
  induction n with
  | zero =>
    intro g _
    exact PresentedGroup.generated_by _ H (fun i => Fin.elim0 i) g
  | succ n ih =>
    intro g hg
    let k := endpoint (n + 1) g (Fin.last n)
    let t := transversal n k
    have hk (c : Fin ((n + 1) - 1)) (hc : c ∈ cuts) : c.val < k.val :=
      Nat.lt_of_not_ge (fun h => by
        have hh := hg c hc (Fin.last n)
        have hc' := c.isLt
        simp only [Fin.val_last] at hh
        have he := hh.mp h
        omega)
    have ht {K : Subgroup (Braid (n + 1))}
        (hK : ∀ i : Fin ((n + 1) - 1), i ∉ cuts → sigma (n + 1) i.val ∈ K) : t ∈ K := by
      apply K.inv_mem
      apply desc_mem
      intro i hik hin
      exact hK ⟨i, hin⟩ (fun hi => Nat.not_lt_of_ge hik (hk ⟨i, hin⟩ hi))
    obtain ⟨b, a, ham, he⟩ := comb_last n g
    change g = t * (includeBraid n b * a) at he
    have hak : a ∈ (endpoint (n + 1)).ker := incident_le_ker (by omega) ham
    have hab : a ∈ H := by
      refine ((closure_le _).2 ?_) ham
      rintro _ ⟨i, hi, rfl⟩
      exact ha _ _ hi (by omega)
    have hlarge : includeBraid n b ∈ mixedBraid (n + 1) cuts := by
      rw [he] at hg
      exact (mul_mem_cancel_right (ker_le_mixed _ _ hak)).mp
        ((mul_mem_cancel_left (ht fun _ => sigma_mem_mixed)).mp hg)
    let cuts' : Set (Fin (n - 1)) := {i | (⟨i.val, by have := i.isLt; omega⟩ : Fin ((n + 1) - 1)) ∈ cuts}
    have hb : b ∈ mixedBraid n cuts' := by
      intro c hc x
      have hc' := c.isLt
      have hh := hlarge ⟨c.val, by omega⟩ hc x.castSucc
      change (endpoint (n + 1) (includeBraid n b) x.castSucc).val ≤ c.val ↔ x.val ≤ c.val at hh
      rw [endpoint_include] at hh
      exact hh
    have hbH : b ∈ H.comap (includeBraid n) := by
      apply ih (cuts := cuts') (H := H.comap (includeBraid n)) _ _ hb
      · intro i hi
        have hi' := i.isLt
        change includeBraid n (sigma n i.val) ∈ H
        rw [include_sigma (by omega : i.val + 1 < n)]
        exact hs ⟨i.val, by omega⟩ hi
      · intro i j hij hj
        change includeBraid n (pureGenerator n i j) ∈ H
        rw [include_pure hij hj]
        exact ha i j hij (by omega)
    rw [he]
    exact H.mul_mem (ht hs) (H.mul_mem hbH hab)

private theorem sigma_mem_corrected {n : ℕ} {cuts : Set (Fin (n - 1))}
    {i : Fin (n - 1)} (hi : i ∉ cuts) :
    sigma n i.val ∈ closure (corrected n cuts) := Subgroup.subset_closure (Or.inl ⟨i, hi, rfl⟩)

private theorem pure_mem_corrected {n : ℕ} (cuts : Set (Fin (n - 1))) {i j : ℕ}
    (hij : i < j) (hj : j < n) : pureGenerator n i j ∈ closure (corrected n cuts) := by
  let H := closure (corrected n cuts)
  let ci : Fin (n - 1) := ⟨i, by omega⟩
  let cj : Fin (n - 1) := ⟨j - 1, by omega⟩
  by_cases hi' : ci ∈ cuts
  · by_cases hj' : cj ∈ cuts
    · apply Subgroup.subset_closure
      exact Or.inr ⟨ci, hi', cj, hj', by change i ≤ j - 1; omega, by
        change pureGenerator n i j = pureGenerator n i (j - 1 + 1)
        rw [show j - 1 + 1 = j by omega]⟩
    · have hne : i < j - 1 := by
        by_contra! h
        exact hj' ((show ci = cj from Fin.ext (by change i = j - 1; omega)) ▸ hi')
      have hs : sigma n (j - 1) ∈ H := sigma_mem_corrected hj'
      have hp : pureGenerator n i (j - 1) ∈ H := pure_mem_corrected cuts hne (by omega)
      have he := pure_upper (n := n) hne
      rw [show j - 1 + 1 = j by omega] at he
      exact he.symm ▸ H.mul_mem (H.mul_mem hs hp) (H.inv_mem hs)
  · have hs : sigma n i ∈ H := sigma_mem_corrected hi'
    by_cases h : i + 1 = j
    · subst j
      rw [pure_adj]
      exact H.pow_mem hs 2
    · have hlt : i + 1 < j := by omega
      rw [pure_lower hlt hj]
      exact H.mul_mem (H.mul_mem (H.inv_mem hs) (pure_mem_corrected cuts hlt hj)) hs
termination_by j - i
decreasing_by all_goals omega

private theorem corrected_eq_mixed (n : ℕ) (cuts : Set (Fin (n - 1))) :
    closure (corrected n cuts) = mixedBraid n cuts := by
  apply le_antisymm
  · refine (closure_le _).2 ?_
    rintro _ (⟨i, hi, rfl⟩ | ⟨i, _, j, _, _, rfl⟩)
    · exact sigma_mem_mixed hi
    · have hi := i.isLt
      exact ker_le_mixed _ _ (endpoint_pure (by omega))
  · exact mem_of_mixed _ (fun _ => sigma_mem_corrected) (fun _ _ => pure_mem_corrected cuts)

/-- The unreduced Burau action at parameter `-1`, on finitely many indexed coordinates
of a sequence of integers. -/
private def coordinateBraid (i : ℕ) : Equiv.Perm (ℕ → ℤ) where
  toFun f k := if k = i then 2 * f i - f (i + 1) else if k = i + 1 then f i else f k
  invFun f k := if k = i then f (i + 1) else if k = i + 1 then 2 * f (i + 1) - f i else f k
  left_inv f := by
    funext k
    dsimp
    by_cases h : k = i
    · subst k
      simp
    by_cases h' : k = i + 1
    · subst k
      simp
    · simp [h, h']
  right_inv f := by
    funext k
    dsimp
    by_cases h : k = i
    · subst k
      simp
    by_cases h' : k = i + 1
    · subst k
      simp
    · simp [h, h']

private theorem coordinate_far {i j : ℕ} (h : i + 1 < j) :
    Commute (coordinateBraid i) (coordinateBraid j) := by
  apply Equiv.ext
  intro f
  funext k
  have h₁ : i ≠ j := by omega
  have h₂ : i ≠ j + 1 := by omega
  have h₃ : i + 1 ≠ j := by omega
  have h₄ : i + 1 ≠ j + 1 := by omega
  simp only [Equiv.Perm.mul_apply, coordinateBraid, Equiv.coe_fn_mk, h₁, h₂, h₃, h₄,
    Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, Ne.symm h₄, if_false]
  split_ifs <;> first | rfl | omega

private theorem coordinate_adj (i : ℕ) :
    coordinateBraid i * coordinateBraid (i + 1) * coordinateBraid i =
      coordinateBraid (i + 1) * coordinateBraid i * coordinateBraid (i + 1) := by
  apply Equiv.ext
  intro f
  funext k
  have h₁ : i ≠ i + 1 := by omega
  have h₂ : i ≠ i + 1 + 1 := by omega
  have h₃ : i + 1 ≠ i + 1 + 1 := by omega
  simp only [Equiv.Perm.mul_apply, coordinateBraid, Equiv.coe_fn_mk, h₁, h₂,
    Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, ↓reduceIte]
  split_ifs <;> omega

private def coordinateAction (n : ℕ) : Braid n →* Equiv.Perm (ℕ → ℤ) :=
  artinLift (fun i => coordinateBraid i.val) (fun _ _ => coordinate_far) (fun i j h => by
    rw [← h]
    exact coordinate_adj i.val)

private theorem coordinateAction_sigma {n : ℕ} (i : Fin (n - 1)) :
    coordinateAction n (sigma n i.val) = coordinateBraid i.val := by
  rw [sigma_of, coordinateAction, artinLift, PresentedGroup.toGroup.of]

private def zeroTail (c : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ k, c < k → f k = 0

private def tailPreserving (c : ℕ) : Subgroup (Equiv.Perm (ℕ → ℤ)) where
  carrier := {p | ∀ f, zeroTail c (p f) ↔ zeroTail c f}
  one_mem' := by simp
  mul_mem' hp hq := fun f => (hp _).trans (hq f)
  inv_mem' {p} hp := by
    intro f
    simpa using (hp (p⁻¹ f)).symm

private theorem coordinate_preserving {c i : ℕ} (h : i ≠ c) :
    coordinateBraid i ∈ tailPreserving c := by
  intro f
  have hpos {f : ℕ → ℤ} (hf : zeroTail c f) : zeroTail c (coordinateBraid i f) := by
    intro k hk
    change (if k = i then 2 * f i - f (i + 1) else if k = i + 1 then f i else f k) = 0
    split_ifs with h₁ h₂
    · rw [hf i (by omega), hf (i + 1) (by omega)]
      omega
    · exact hf i (by omega)
    · exact hf k hk
  have hneg {f : ℕ → ℤ} (hf : zeroTail c f) : zeroTail c ((coordinateBraid i)⁻¹ f) := by
    intro k hk
    change (if k = i then f (i + 1) else if k = i + 1 then 2 * f (i + 1) - f i else f k) = 0
    split_ifs with h₁ h₂
    · exact hf (i + 1) (by omega)
    · rw [hf i (by omega), hf (i + 1) (by omega)]
      omega
    · exact hf k hk
  exact ⟨fun hf => by simpa using hneg hf, hpos⟩

private theorem coordinate_boundary (c : ℕ) : coordinateBraid c ^ 2 ∉ tailPreserving c := by
  intro h
  let f : ℕ → ℤ := fun k => if k = c then 1 else 0
  have hf : zeroTail c f := by intro k hk; simp [f, show k ≠ c by omega]
  have hp := (h f).2 hf (c + 1) (by omega)
  simp [pow_two, Equiv.Perm.mul_apply, coordinateBraid, f] at hp

private theorem printed_lt_two (n : ℕ) (c : Fin (n - 1)) :
    closure (printed n {c}) < mixedBraid n {c} := by
  let H := closure (printed n {c})
  have hle : H ≤ mixedBraid n {c} := by
    rw [← corrected_eq_mixed]
    apply Subgroup.closure_mono
    rintro _ (h | ⟨i, hi, j, hj, h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, j, hj, h.le, rfl⟩
  have htest : H ≤ (tailPreserving c.val).comap (coordinateAction n) := by
    refine (closure_le _).2 ?_
    rintro g (⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, h, rfl⟩)
    · change coordinateAction n (sigma n i.val) ∈ tailPreserving c.val
      rw [coordinateAction_sigma]
      exact coordinate_preserving (fun he => hi (Set.mem_singleton_iff.mpr (Fin.ext he)))
    · rw [Set.mem_singleton_iff.mp hi, Set.mem_singleton_iff.mp hj] at h
      exact (lt_irrefl _ h).elim
  apply lt_of_le_of_ne hle
  intro he
  have hc := c.isLt
  have hp : sigma n c.val ^ 2 ∈ mixedBraid n {c} := by
    rw [← pure_adj]
    exact ker_le_mixed _ _ (endpoint_pure (by omega))
  have hb := htest (he.symm ▸ hp)
  change coordinateAction n (sigma n c.val ^ 2) ∈ tailPreserving c.val at hb
  rw [map_pow, coordinateAction_sigma] at hb
  exact coordinate_boundary c.val hb

end OMA.S_mo_501892

theorem OMA.solution : type_of% @OMA.S_mo_501892.main :=
  ⟨OMA.S_mo_501892.corrected_eq_mixed, OMA.S_mo_501892.printed_lt_two⟩
