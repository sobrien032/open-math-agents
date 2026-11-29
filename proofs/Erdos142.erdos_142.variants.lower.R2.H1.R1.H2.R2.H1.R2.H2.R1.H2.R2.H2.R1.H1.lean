import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1
import Mathlib

/-! # Optimal deletion of common differences in triadic bands

For one positive difference in a four-term-free set, different triples
have no common vertex. This bounds their multiplicity by one third of
the size of the set. For each band, remove the largest multiplicities
and count the rest level by level. A legal selector realizes that count
simultaneously on every band. Arbitrary legal selectors leave at least
as much. The argument uses finite counting and the classical
rearrangement principle of Hardy, Littlewood and Pólya. -/

namespace BandOpt
open Finset

theorem layers {α : Type*} [DecidableEq α] (V : Finset α) (w : α → ℕ) (W : ℕ)
    (hw : ∀ x ∈ V, w x ≤ W) :
    ∑ x ∈ V, w x = ∑ j ∈ range W, (V.filter fun x => j < w x).card := by
  classical
  have one (x : α) (hx : x ∈ V) : w x = ∑ j ∈ range W, if j < w x then 1 else 0 := by
    have eq : ((range W).filter fun j => j < w x) = range (w x) := by
      ext j; simp only [mem_filter,mem_range]; constructor
      · exact And.right
      · exact fun h => ⟨h.trans_le (hw x hx),h⟩
    rw [← sum_filter,eq]; simp
  rw [sum_congr rfl one,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]; simp

theorem optimal {α : Type*} [DecidableEq α] (V : Finset α) (w : α → ℕ) (W r : ℕ)
    (hw : ∀ x ∈ V, w x ≤ W) :
    ∃ R ⊆ V, R.card ≤ r ∧
      ∑ x ∈ V \ R, w x = ∑ j ∈ range W, ((V.filter fun x => j < w x).card-r) := by
  classical
  induction r generalizing V with
  | zero => exact ⟨∅,empty_subset _,by simp,by simpa using layers V w W hw⟩
  | succ r ih =>
    by_cases non : V.Nonempty
    · obtain ⟨x,hx,greatest⟩ := V.exists_max_image w non
      obtain ⟨R,hR,hr,eq⟩ := ih (V.erase x) (fun y hy => hw y (mem_of_mem_erase hy))
      have sub : insert x R ⊆ V := insert_subset hx (hR.trans (erase_subset _ _))
      refine ⟨insert x R,sub,(card_insert_le _ _).trans (by omega),?_⟩
      have rem : V \ insert x R = V.erase x \ R := by
        ext y; simp [and_assoc, and_left_comm]
      rw [rem,eq]
      apply sum_congr rfl
      intro j _
      by_cases yes : j < w x
      · have mem : x ∈ V.filter (fun y => j < w y) := mem_filter.mpr ⟨hx,yes⟩
        have e : ((V.erase x).filter fun y => j < w y) = (V.filter fun y => j < w y).erase x := by
          ext z; simp [and_comm,and_left_comm]
        rw [e,card_erase_of_mem mem]; omega
      · have empty : (V.filter fun y => j < w y) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨hy,large⟩ := mem_filter.mp hy
          exact yes (large.trans_le (greatest y hy))
        have empty' : ((V.erase x).filter fun y => j < w y) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨hy,large⟩ := mem_filter.mp hy
          exact yes (large.trans_le (greatest y (mem_of_mem_erase hy)))
        simp [empty,empty']
    · have e := not_nonempty_iff_eq_empty.mp non
      subst V; exact ⟨∅,by simp,by simp,by simp⟩

theorem minimal {α : Type*} [DecidableEq α] (V R : Finset α) (w : α → ℕ) {W r : ℕ}
    (hw : ∀ x ∈ V, w x ≤ W) (hr : R.card ≤ r) :
    (∑ j ∈ range W, ((V.filter fun x => j < w x).card-r)) ≤ ∑ x ∈ V \ R, w x := by
  classical
  rw [layers (V\R) w W (fun x hx => hw x (mem_sdiff.mp hx).1)]
  apply sum_le_sum
  intro j _
  let F := V.filter fun x => j < w x
  have eq : ((V\R).filter fun x => j < w x) = F\R := by
    ext x; simp [F,and_assoc,and_comm]
  rw [eq,card_sdiff]
  have small : (R ∩ F).card ≤ R.card := card_le_card inter_subset_left
  change F.card-r ≤ F.card-_
  omega

theorem regroup {α β : Type*} [DecidableEq β] (V : Finset α) (D : Finset β)
    (f : α → β) (w : α → ℕ) (cover : ∀ x ∈ V, f x ∈ D) :
    (∑ i ∈ D, ∑ x ∈ V.filter (fun x => f x = i), w x) = ∑ x ∈ V, w x := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x hx => by simp [cover x hx]

end BandOpt

namespace BandOpt
open Finset

/-- All ranked choices in a band can be installed as selector rows, filling
the unused rows by the left endpoint. -/
theorem list_rows (N r : ℕ) (R : ℕ → Finset ℕ)
    (sub : ∀ i, R i ⊆ (Icc 1 N).filter (fun s => Nat.log 3 s = i))
    (size : ∀ i, (R i).card ≤ r) :
    ∃ d : Fin r → ℕ → ℕ,
      (∀ u i, 3^i ≤ d u i ∧ d u i < 3^(i+1)) ∧
      ∀ i s, s ∈ R i → ∃ u, d u i = s := by
  classical
  let e (i : ℕ) := Fintype.equivFin ↥(R i)
  let d (u : Fin r) (i : ℕ) : ℕ :=
    if h : u.val < Fintype.card ↥(R i) then ((e i).symm ⟨u.val,h⟩).val else 3^i
  refine ⟨d,?_,?_⟩
  · intro u i
    by_cases h : u.val < Fintype.card ↥(R i)
    · let s := (e i).symm ⟨u.val,h⟩
      obtain ⟨hs,hi⟩ := mem_filter.mp (sub i s.property)
      have hp := (mem_Icc.mp hs).1
      change 3^i ≤ d u i ∧ d u i < 3^(i+1)
      simp only [d,dif_pos h]
      change 3^i ≤ s.val ∧ s.val < 3^(i+1)
      have lo := Nat.pow_log_le_self 3 (x := s.val) (by omega)
      have up := Nat.lt_pow_succ_log_self (by decide : 1 < 3) s.val
      simpa only [hi] using And.intro lo up
    · simp only [d,dif_neg h,le_refl,true_and,pow_succ]
      have : 0 < (3:ℕ)^i := by positivity
      omega
  · intro i s hs
    let x := (e i) ⟨s,hs⟩
    have hx : x.val < r := x.isLt.trans_le (by simpa using size i)
    refine ⟨⟨x.val,hx⟩,?_⟩
    simp only [d,dif_pos x.isLt]
    exact congrArg Subtype.val ((e i).symm_apply_apply ⟨s,hs⟩)

/-- Truncating the multiplicity profile gives exactly the optimal weighted
residual, including zero weights and empty bands. -/
theorem select_bands (N r W : ℕ) (w : ℕ → ℕ) (hw : ∀ s ∈ Icc 1 N, w s ≤ W) :
    let V := Icc 1 N
    let tail := ∑ i ∈ range (N+1), ∑ j ∈ range W,
      ((V.filter fun s => Nat.log 3 s = i ∧ j < w s).card - r)
    let residual := fun (d : Fin r → ℕ → ℕ) =>
      ∑ s ∈ V, if (∀ u, s ≠ d u (Nat.log 3 s)) then w s else 0
    (∃ d : Fin r → ℕ → ℕ, (∀ u i, 3^i ≤ d u i ∧ d u i < 3^(i+1)) ∧ residual d = tail) ∧
      ∀ e : Fin r → ℕ → ℕ, tail ≤ residual e := by
  classical
  let V := Icc 1 N
  let D := range (N+1)
  let G (i : ℕ) := V.filter fun s => Nat.log 3 s = i
  let level (i : ℕ) := ∑ j ∈ range W, (((G i).filter fun s => j < w s).card - r)
  let gone (d : Fin r → ℕ → ℕ) (i : ℕ) := univ.image fun u => d u i
  let total (d : Fin r → ℕ → ℕ) := ∑ s ∈ V, if (∀ u, s ≠ d u (Nat.log 3 s)) then w s else 0
  have profile (i : ℕ) : level i = ∑ j ∈ range W,
      ((V.filter fun s => Nat.log 3 s = i ∧ j < w s).card - r) := by
    simp only [level,G,filter_filter]
  have permitted (i s : ℕ) (hs : s ∈ G i) : w s ≤ W := hw s (mem_filter.mp hs).1
  have cover (s : ℕ) (hs : s ∈ V) : Nat.log 3 s ∈ D :=
    mem_range.mpr (by have := (Nat.log_le_self 3 s).trans (mem_Icc.mp hs).2; omega)
  have partition (d : Fin r → ℕ → ℕ) :
      total d = ∑ i ∈ D, ∑ s ∈ G i \ gone d i, w s := by
    unfold total
    rw [← regroup V D (Nat.log 3) _ cover]
    apply sum_congr rfl
    intro i _
    change (∑ s ∈ G i, _) = _
    have per : ∑ s ∈ G i, (if (∀ u, s ≠ d u (Nat.log 3 s)) then w s else 0) =
        ∑ s ∈ G i, if s ∉ gone d i then w s else 0 := by
      apply sum_congr rfl
      intro s hs
      rw [(mem_filter.mp hs).2]
      have elig : (∀ u, s ≠ d u i) ↔ s ∉ gone d i := by simp [gone,eq_comm]
      exact if_congr elig rfl rfl
    rw [per, ← sum_filter]
    have eq : (G i).filter (fun s => s ∉ gone d i) = G i \ gone d i := by
      ext s; simp
    rw [eq]
  have lower (e : Fin r → ℕ → ℕ) : (∑ i ∈ D, level i) ≤ total e := by
    rw [partition]
    apply sum_le_sum
    intro i _
    apply minimal (G i) (gone e i) w (permitted i)
    exact (card_image_le.trans (by simp : (univ : Finset (Fin r)).card ≤ r))
  choose R sub size eq using fun i => optimal (G i) w W r (permitted i)
  obtain ⟨d,legal,covers⟩ := list_rows N r R sub size
  have upper : total d ≤ ∑ i ∈ D, level i := by
    rw [partition]
    apply sum_le_sum
    intro i _
    change _ ≤ ∑ j ∈ range W, _
    rw [← eq i]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro s hs
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hs
    apply mem_sdiff.mpr
    refine ⟨hg,?_⟩
    intro hR
    obtain ⟨u,hu⟩ := covers i s hR
    exact hn (mem_image.mpr ⟨u,mem_univ _,hu⟩)
  have eqTail : (∑ i ∈ D, level i) = ∑ i ∈ D, ∑ j ∈ range W,
      ((V.filter fun s => Nat.log 3 s = i ∧ j < w s).card - r) :=
    sum_congr rfl (fun i _ => profile i)
  exact ⟨⟨d,legal,(Nat.le_antisymm upper (lower d)).trans eqTail⟩,fun e => eqTail ▸ lower e⟩

end BandOpt

namespace TriadicProfile142
open Finset

/-- For a fixed positive difference the triples in a four-term-free set
have disjoint vertex sets. -/
theorem starts_bound {B : Finset ℕ} (free : (B : Set ℕ).IsAPOfLengthFree 4)
    {s : ℕ} (hs : 0 < s) : (B.filter fun x => x+s ∈ B ∧ x+2*s ∈ B).card ≤ B.card/3 := by
  classical
  let X := B.filter fun x => x+s ∈ B ∧ x+2*s ∈ B
  have noFour := OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step
    (by decide : 1 < 4) free
  have ends (x : ℕ) (hx : x ∈ X) : x+3*s ∉ B := by
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp hx
    intro h₃
    apply noFour
    refine ⟨x,s,hs,?_⟩
    intro i hi
    interval_cases i <;> first | exact h₃ | exact h₂ | simpa using h₁ | simpa using h₀
  have separate (x y : ℕ) (hx : x ∈ X) (hy : y ∈ X) :
      y ≠ x+s ∧ y ≠ x+2*s := by
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hy
    constructor
    · intro eq
      exact ends x hx ((show y+2*s=x+3*s by omega) ▸ h₂)
    · intro eq
      exact ends x hx ((show y+s=x+3*s by omega) ▸ h₁)
  let f (z : ℕ × ℕ) := z.1+z.2*s
  have maps : Set.MapsTo f (↑(X ×ˢ range 3)) (↑B) := by
    rintro ⟨x,i⟩ hz
    obtain ⟨hx,hi⟩ := mem_product.mp hz
    obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp hx
    have hi' := mem_range.mp hi
    change x+i*s ∈ B
    interval_cases i <;> first | exact h₂ | simpa using h₁ | simpa using h₀
  have inj : (↑(X ×ˢ range 3) : Set (ℕ × ℕ)).InjOn f := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    change x+i*s = y+j*s at eq
    by_cases same : x=y
    · subst y
      have : i=j := Nat.eq_of_mul_eq_mul_right hs (Nat.add_left_cancel eq)
      simp [this]
    · exfalso
      obtain ⟨h₁,h₂⟩ := separate x y hx hy
      obtain ⟨h₃,h₄⟩ := separate y x hy hx
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      interval_cases i <;> interval_cases j <;> (try simp only [zero_mul,add_zero,one_mul] at eq) <;> omega
  have bound := card_le_card_of_injOn f maps inj
  rw [card_product,card_range] at bound
  change X.card ≤ B.card/3
  omega

/-- Group the ordered positive triples by their common difference. -/
theorem residual_count (B : Finset ℕ) (N m r : ℕ) (d : Fin r → ℕ → ℕ) :
    ((B ×ˢ Icc 1 N).filter (fun p => p.1+p.2 ∈ B ∧ p.1+2*p.2 ∈ B ∧
      m ∣ p.2 ∧ ∀ u, p.2 ≠ d u (Nat.log 3 p.2))).card =
      ∑ s ∈ Icc 1 N, if ∀ u, s ≠ d u (Nat.log 3 s) then
        (if m ∣ s then (B.filter fun x => x+s ∈ B ∧ x+2*s ∈ B).card else 0) else 0 := by
  classical
  simp only [card_eq_sum_ones,sum_filter,sum_product]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  by_cases keep : ∀ u, s ≠ d u (Nat.log 3 s) <;> by_cases div : m ∣ s <;> simp [div,keep]

theorem optimal_triadic_deletion : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro N m r B free
  let w (s : ℕ) := if m ∣ s then (B.filter fun x => x+s ∈ B ∧ x+2*s ∈ B).card else 0
  have hw (s : ℕ) (hs : s ∈ Icc 1 N) : w s ≤ B.card/3 := by
    dsimp only [w]
    split_ifs
    · exact starts_bound free (mem_Icc.mp hs).1
    · exact Nat.zero_le _
  obtain ⟨⟨d,legal,eq⟩,bound⟩ := BandOpt.select_bands N r (B.card/3) w hw
  constructor
  · exact ⟨d,legal,(residual_count B N m r d).trans eq⟩
  · intro e _
    exact (bound e).trans (residual_count B N m r e).ge

end TriadicProfile142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1.H1 :=
  TriadicProfile142.optimal_triadic_deletion
