import OMAStatements.S_mo_270075

namespace OMA.S_mo_270075

private theorem mem_skew {α lam : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ skewCells α lam ↔ c ∈ lam ∧ c ∉ α := by
  simp [skewCells]

private theorem mem_added {A : ℕ → YoungDiagram} {h : ℕ} {c : ℕ × ℕ} :
    c ∈ addedCells A h ↔ c ∈ A (h + 1) ∧ c ∉ A h :=
  mem_skew

private theorem card_added {A : ℕ → YoungDiagram} {h : ℕ} (hab : A h ≤ A (h + 1)) :
    (addedCells A h).card = (A (h + 1)).card - (A h).card :=
  Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hab)

private theorem colLen_zero {β : YoungDiagram} {h : ℕ} (hh : β.rowLen 0 ≤ h) :
    β.colLen h = 0 := by
  by_contra! hn
  have hm : (0, h) ∈ β := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hn)
  exact (not_lt_of_ge hh) (YoungDiagram.mem_iff_lt_rowLen.mp hm)

private theorem columns_in_added_row {A : ℕ → YoungDiagram} {h i j : ℕ}
    (hc : (i, j) ∈ addedCells A h) :
    (A h).rowLen i ≤ j ∧ j < (A (h + 1)).rowLen i := by
  obtain ⟨hnew, hold⟩ := mem_added.mp hc
  exact ⟨le_of_not_gt (fun hj => hold (YoungDiagram.mem_iff_lt_rowLen.mpr hj)),
    YoungDiagram.mem_iff_lt_rowLen.mp hnew⟩

private theorem added_unique_in_row {A : ℕ → YoungDiagram} {h i j k : ℕ}
    (hv : (A (h + 1)).rowLen i ≤ (A h).rowLen i + 1)
    (hj : (i, j) ∈ addedCells A h) (hk : (i, k) ∈ addedCells A h) : j = k := by
  have hj' := columns_in_added_row hj
  have hk' := columns_in_added_row hk
  omega

private theorem vertical_of_added_unique {A : ℕ → YoungDiagram} {h i : ℕ}
    (hu : ∀ j k, (i, j) ∈ addedCells A h → (i, k) ∈ addedCells A h → j = k) :
    (A (h + 1)).rowLen i ≤ (A h).rowLen i + 1 := by
  by_contra! hbig
  let j := (A h).rowLen i
  have hm (k : ℕ) (hk : j ≤ k) (hlt : k < (A (h + 1)).rowLen i) :
      (i, k) ∈ addedCells A h := by
    exact mem_added.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hlt,
      fun h => (not_lt_of_ge hk) (YoungDiagram.mem_iff_lt_rowLen.mp h)⟩
  have he := hu j (j + 1) (hm j le_rfl (by omega)) (hm (j + 1) (by omega) hbig)
  omega

private theorem prefix_le_tail (S : Finset (ℕ × ℕ)) (i j : ℕ) :
    prefixCount S i j ≤ tailCount S i := by
  apply Finset.card_le_card
  intro c hc
  obtain ⟨hS, h⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨hS, by omega⟩

private theorem tail_le_prefix (S : Finset (ℕ × ℕ)) (i j : ℕ) :
    tailCount S (i + 1) ≤ prefixCount S i j := by
  apply Finset.card_le_card
  intro c hc
  obtain ⟨hS, h⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨hS, Or.inl (by omega)⟩

/-- Inside a partially read row, compare with one of the two complete-row boundaries. -/
private theorem prefix_le_prefix_of_tails (previous next : Finset (ℕ × ℕ))
    (ht : ∀ k, tailCount next k ≤ tailCount previous k)
    (ho : ∀ a ∈ previous, ∀ b ∈ next, a.1 = b.1 → a.2 < b.2)
    (i j : ℕ) : prefixCount next i j ≤ prefixCount previous i j := by
  by_cases hit : ∃ b ∈ next, b.1 = i ∧ b.2 < j
  · obtain ⟨b, hb, hbi, hbj⟩ := hit
    have heq : prefixCount previous i j = tailCount previous i := by
      unfold prefixCount tailCount
      congr 1
      apply Finset.filter_congr
      intro a ha
      constructor
      · omega
      · intro hai
        rcases lt_or_eq_of_le hai with hl | he
        · exact Or.inl hl
        · exact Or.inr ⟨he, (ho a ha b hb (he.symm.trans hbi.symm)).trans hbj⟩
    rw [heq]
    exact (prefix_le_tail next i j).trans (ht i)
  · have heq : prefixCount next i j = tailCount next (i + 1) := by
      unfold prefixCount tailCount
      congr 1
      apply Finset.filter_congr
      intro a ha
      constructor
      · rintro (hl | ⟨he, hj⟩)
        · omega
        · exact (hit ⟨a, ha, he.symm, hj⟩).elim
      · intro h
        exact Or.inl (by omega)
    rw [heq]
    exact (ht (i + 1)).trans (tail_le_prefix previous i j)

private theorem entry_bound {α β lam : YoungDiagram} (f : SkewFilling α β lam)
    {c : ℕ × ℕ} (hc : c ∈ skewCells α lam) : entry f c ≤ β.rowLen 0 := by
  have h := (f ⟨c, hc⟩).isLt
  simpa [entry, hc] using Nat.le_of_lt_succ h

private theorem mem_label {α β lam : YoungDiagram} {f : SkewFilling α β lam} {h : ℕ}
    {c : ℕ × ℕ} : c ∈ labelCells f h ↔ c ∈ skewCells α lam ∧ entry f c = h + 1 :=
  Finset.mem_filter

private theorem tail_eq_prefix {α β lam : YoungDiagram} (f : SkewFilling α β lam) (h i : ℕ) :
    tailCount (labelCells f h) i = prefixCount (labelCells f h) i (lam.rowLen i) := by
  unfold tailCount prefixCount
  congr 1
  apply Finset.filter_congr
  rintro ⟨a, b⟩ hab
  have hm := (mem_skew.mp (mem_label.mp hab).1).1
  change i ≤ a ↔ i < a ∨ i = a ∧ b < lam.rowLen i
  constructor
  · intro ha
    rcases lt_or_eq_of_le ha with hl | he
    · exact Or.inl hl
    · exact Or.inr ⟨he, he ▸ YoungDiagram.mem_iff_lt_rowLen.mp hm⟩
  · omega

private structure PaddedSequence (α β lam : YoungDiagram) where
  shape : ℕ → YoungDiagram
  first : shape 0 = α
  last : ∃ h, shape h = lam
  bounded : ∀ h, shape h ≤ lam
  monotone : Monotone shape
  vertical : ∀ h i, (shape (h + 1)).rowLen i ≤ (shape h).rowLen i + 1
  content : ∀ h, (addedCells shape h).card = β.colLen h
  tail : ∀ h k, tailCount (addedCells shape (h + 1)) k ≤ tailCount (addedCells shape h) k

private def padSequence {α β lam : YoungDiagram} {r : ℕ} {A : ℕ → YoungDiagram}
    (s : IsLRSequence α β lam r A) : PaddedSequence α β lam := by
  let B : ℕ → YoungDiagram := fun h => A (min h r)
  have below {h : ℕ} (hh : h ≤ r) : B h = A h := by
    simp [B, min_eq_left hh]
  have above {h : ℕ} (hh : r ≤ h) : B h = A r := by
    simp [B, min_eq_right hh]
  have hbStep (h : ℕ) : B h ≤ B (h + 1) := by
    by_cases hh : h < r
    · rw [below hh.le, below (by omega)]
      exact s.nested h hh
    · rw [above (by omega), above (by omega)]
  have hbMono : Monotone B := monotone_nat_of_le_succ hbStep
  have hlast : B r = lam := (below le_rfl).trans s.last
  have hempty {h : ℕ} (hh : r ≤ h) : addedCells B h = ∅ := by
    unfold addedCells
    rw [above hh, above (by omega)]
    simp [skewCells]
  have heq {h : ℕ} (hh : h < r) : addedCells B h = addedCells A h := by
    unfold addedCells
    rw [below hh.le, below (by omega)]
  refine ⟨B, (below (Nat.zero_le r)).trans s.first, ⟨r, hlast⟩, ?_, hbMono, ?_, ?_, ?_⟩
  · intro h
    by_cases hh : h ≤ r
    · rw [← hlast]
      exact hbMono hh
    · exact ((above (by omega)).trans s.last).le
  · intro h i
    by_cases hh : h < r
    · rw [below hh.le, below (by omega)]
      exact s.vertical h hh i
    · rw [above (by omega), above (by omega)]
      exact Nat.le_succ _
  · intro h
    have hc := s.content h
    by_cases hh : h < r
    · rw [heq hh, card_added (s.nested h hh)]
      simpa only [if_pos hh] using hc
    · rw [hempty (by omega), Finset.card_empty]
      simpa only [if_neg hh] using hc
  · intro h k
    by_cases hh : h + 1 < r
    · rw [heq hh, heq (by omega)]
      exact s.tail h hh k
    · simp [hempty (by omega : r ≤ h + 1), tailCount]

private theorem tableau_of_sequence {α β lam : YoungDiagram} (s : PaddedSequence α β lam) :
    Nonempty {f : SkewFilling α β lam // IsDualLRTableau α β lam f} := by
  classical
  have hNested : α ≤ lam := s.first ▸ s.bounded 0
  have reaches (c : ℕ × ℕ) (hc : c ∈ skewCells α lam) : ∃ h, c ∈ s.shape h := by
    obtain ⟨h, hr⟩ := s.last
    refine ⟨h, ?_⟩
    rw [hr]
    exact (mem_skew.mp hc).1
  let birth (c : ℕ × ℕ) : ℕ :=
    if hc : c ∈ skewCells α lam then Nat.find (reaches c hc) else 0
  have birth_le {c : ℕ × ℕ} (hc : c ∈ skewCells α lam) (h : ℕ) :
      birth c ≤ h ↔ c ∈ s.shape h := by
    change (if hd : c ∈ skewCells α lam then Nat.find (reaches c hd) else 0) ≤ h ↔ _
    rw [dif_pos hc]
    exact ⟨fun hh => s.monotone hh (Nat.find_spec (reaches c hc)),
      fun hh => Nat.find_min' (reaches c hc) hh⟩
  have birth_pos {c : ℕ × ℕ} (hc : c ∈ skewCells α lam) : 0 < birth c := by
    by_contra! h
    exact (mem_skew.mp hc).2 (s.first ▸ (birth_le hc 0).mp h)
  have added_iff {c : ℕ × ℕ} {h : ℕ} :
      c ∈ addedCells s.shape h ↔ c ∈ skewCells α lam ∧ birth c = h + 1 := by
    constructor
    · intro hc
      obtain ⟨hNew, hOld⟩ := mem_added.mp hc
      have hNotInner : c ∉ α := fun ha => hOld (s.monotone (Nat.zero_le h) (s.first.symm ▸ ha))
      have hm := mem_skew.mpr ⟨s.bounded (h + 1) hNew, hNotInner⟩
      have h1 := (birth_le hm (h + 1)).mpr hNew
      have h2 : ¬ birth c ≤ h := fun hb => hOld ((birth_le hm h).mp hb)
      exact ⟨hm, by omega⟩
    · rintro ⟨hc, he⟩
      exact mem_added.mpr ⟨(birth_le hc (h + 1)).mp (by omega),
        fun hm => by have := (birth_le hc h).mpr hm; omega⟩
  have birth_bound {c : ℕ × ℕ} (hc : c ∈ skewCells α lam) : birth c ≤ β.rowLen 0 := by
    by_contra! hlarge
    let h := birth c - 1
    have hm : c ∈ addedCells s.shape h := added_iff.mpr ⟨hc, by omega⟩
    have hp := Finset.card_pos.mpr ⟨c, hm⟩
    rw [s.content h, colLen_zero (by omega : β.rowLen 0 ≤ h)] at hp
    omega
  let f : SkewFilling α β lam := fun c => ⟨birth c.val, Nat.lt_succ_of_le (birth_bound c.property)⟩
  have hEntry {c : ℕ × ℕ} (hc : c ∈ skewCells α lam) : entry f c = birth c := by
    simp [entry, f, hc]
  have hLabels (h : ℕ) : labelCells f h = addedCells s.shape h := by
    ext c
    rw [mem_label, added_iff]
    exact and_congr_right (fun hc => by rw [hEntry hc])
  refine ⟨⟨f, hNested, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    rw [hEntry hc]
    exact birth_pos hc
  · intro i j k hjk hj hk
    rw [hEntry hj, hEntry hk]
    have hMem := (birth_le hk (birth (i, k))).mp le_rfl
    have hle := (birth_le hj (birth (i, k))).mpr
      ((s.shape (birth (i, k))).up_left_mem le_rfl hjk.le hMem)
    refine lt_of_le_of_ne hle (fun he => ?_)
    let h := birth (i, k) - 1
    have hp := birth_pos hk
    have h1 : (i, j) ∈ addedCells s.shape h := added_iff.mpr ⟨hj, by omega⟩
    have h2 : (i, k) ∈ addedCells s.shape h := added_iff.mpr ⟨hk, by omega⟩
    exact hjk.ne (added_unique_in_row (s.vertical h i) h1 h2)
  · intro i j k hij hi hj
    rw [hEntry hi, hEntry hj]
    have hMem := (birth_le hj (birth (j, k))).mp le_rfl
    exact (birth_le hi (birth (j, k))).mpr
      ((s.shape (birth (j, k))).up_left_mem hij.le le_rfl hMem)
  · intro h
    rw [hLabels h]
    exact s.content h
  · intro h i j
    rw [hLabels, hLabels]
    refine prefix_le_prefix_of_tails _ _ (s.tail h) ?_ i j
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hn he
    change a = c at he
    subst c
    have hOld := (columns_in_added_row hp).2
    have hNew := (columns_in_added_row hn).1
    exact hOld.trans_le hNew

private theorem entry_mono_between_skew_cells {α β lam : YoungDiagram} {f : SkewFilling α β lam}
    (t : IsDualLRTableau α β lam f) {a b : ℕ × ℕ} (hab : a ≤ b)
    (ha : a ∈ skewCells α lam) (hb : b ∈ skewCells α lam) : entry f a ≤ entry f b := by
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  obtain ⟨hi, hj⟩ := Prod.mk_le_mk.mp hab
  have hm : (i, l) ∈ skewCells α lam :=
    mem_skew.mpr ⟨lam.up_left_mem hi le_rfl (mem_skew.mp hb).1,
      fun hin => (mem_skew.mp ha).2 (α.up_left_mem le_rfl hj hin)⟩
  have hrow : entry f (i, j) ≤ entry f (i, l) := by
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact (t.row i j l hlt ha hm).le
    · rfl
  have hcol : entry f (i, l) ≤ entry f (k, l) := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact t.col i k l hlt hm hb
    · rfl
  exact hrow.trans hcol

private def sublevelShape {α β lam : YoungDiagram} {f : SkewFilling α β lam}
    (t : IsDualLRTableau α β lam f) (h : ℕ) : YoungDiagram where
  cells := α.cells ∪ (skewCells α lam).filter fun c => entry f c ≤ h
  isLowerSet := by
    intro b a hab hb
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_filter, YoungDiagram.mem_cells] at hb ⊢
    rcases hb with hin | ⟨hskew, hle⟩
    · exact Or.inl (α.isLowerSet hab hin)
    · by_cases hain : a ∈ α
      · exact Or.inl hain
      · have hs : a ∈ skewCells α lam :=
          mem_skew.mpr ⟨lam.isLowerSet hab (mem_skew.mp hskew).1, hain⟩
        exact Or.inr ⟨hs, (entry_mono_between_skew_cells t hab hs hskew).trans hle⟩

private theorem mem_sublevel {α β lam : YoungDiagram} {f : SkewFilling α β lam}
    {t : IsDualLRTableau α β lam f} {h : ℕ} {c : ℕ × ℕ} :
    c ∈ sublevelShape t h ↔ c ∈ α ∨ (c ∈ skewCells α lam ∧ entry f c ≤ h) := by
  change c ∈ α.cells ∪ (skewCells α lam).filter _ ↔ _
  simp

private theorem sequence_of_tableau {α β lam : YoungDiagram} {f : SkewFilling α β lam}
    (t : IsDualLRTableau α β lam f) : ∃ r A, IsLRSequence α β lam r A := by
  let r := β.rowLen 0
  let A := sublevelShape t
  have hLabels (h : ℕ) : addedCells A h = labelCells f h := by
    ext c
    rw [mem_added, mem_label]
    change (c ∈ sublevelShape t (h + 1) ∧ c ∉ sublevelShape t h) ↔ _
    simp only [mem_sublevel]
    constructor
    · rintro ⟨ha | ⟨hs, hle⟩, hn⟩
      · exact (hn (Or.inl ha)).elim
      · have hnle : ¬ entry f c ≤ h := fun hb => hn (Or.inr ⟨hs, hb⟩)
        exact ⟨hs, by omega⟩
    · rintro ⟨hs, he⟩
      refine ⟨Or.inr ⟨hs, he.le⟩, ?_⟩
      rintro (ha | ⟨_, hle⟩)
      · exact (mem_skew.mp hs).2 ha
      · omega
  have hnested (h : ℕ) : A h ≤ A (h + 1) := by
    intro c hc
    apply mem_sublevel.mpr
    rcases mem_sublevel.mp hc with ha | ⟨hs, hle⟩
    · exact Or.inl ha
    · exact Or.inr ⟨hs, hle.trans (Nat.le_succ h)⟩
  refine ⟨r, A, ?_, ?_, fun h _ => hnested h, ?_, ?_, ?_⟩
  · ext c
    change c ∈ sublevelShape t 0 ↔ c ∈ α
    rw [mem_sublevel]
    exact ⟨fun h => h.elim id (fun ⟨hs, hzero⟩ => (not_lt_of_ge hzero (t.positive c hs)).elim),
      Or.inl⟩
  · ext c
    change c ∈ sublevelShape t r ↔ c ∈ lam
    rw [mem_sublevel]
    constructor
    · rintro (ha | ⟨hs, _⟩)
      · exact t.nested ha
      · exact (mem_skew.mp hs).1
    · intro hc
      by_cases ha : c ∈ α
      · exact Or.inl ha
      · have hs := mem_skew.mpr ⟨hc, ha⟩
        exact Or.inr ⟨hs, entry_bound f hs⟩
  · intro h _ i
    apply vertical_of_added_unique
    intro j k hj hk
    rw [hLabels] at hj hk
    obtain ⟨hjs, hje⟩ := mem_label.mp hj
    obtain ⟨hks, hke⟩ := mem_label.mp hk
    rcases lt_trichotomy j k with hlt | he | hgt
    · have := t.row i j k hlt hjs hks
      omega
    · exact he
    · have := t.row i k j hgt hks hjs
      omega
  · intro h _ k
    rw [hLabels, hLabels, tail_eq_prefix, tail_eq_prefix]
    exact t.lattice h k (lam.rowLen k)
  · intro h
    by_cases hh : h < r
    · rw [if_pos hh, ← card_added (hnested h), hLabels]
      exact t.content h
    · rw [if_neg hh, colLen_zero (by omega : β.rowLen 0 ≤ h)]

end OMA.S_mo_270075

open OMA.S_mo_270075 in
theorem OMA.solution : type_of% @OMA.S_mo_270075.main := by
  classical
  intro α β lam
  unfold lrCoefficient
  constructor
  · rintro ⟨r, A, s⟩
    exact Nat.card_ne_zero.mpr ⟨tableau_of_sequence (padSequence s), inferInstance⟩
  · intro h
    obtain ⟨⟨f, t⟩⟩ := (Nat.card_ne_zero.mp h).1
    exact sequence_of_tableau t
