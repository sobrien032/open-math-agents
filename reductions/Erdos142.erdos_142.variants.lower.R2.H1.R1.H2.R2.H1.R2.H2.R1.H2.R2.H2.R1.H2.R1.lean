import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1
import Mathlib

/-! # Disjoint modular progressions and the triadic difference tail

A translate of a progression-free residue set permits only divisible steps. Removing
disjoint triples before translation controls those steps outside the designated
differences in each band. If six times the number of disjoint triples is less
than the size of the set, the surviving set has zero tail and satisfies the budget with
constant four. A maximal packing supplies the exact equality in the deletion count.
The finite transfer is proved below. The remaining uniform estimate is open. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R1

open Finset

/-- Deleting disjoint modular progressions and translating a cyclic palette gives the
stated mass bound on a subset whose remaining differences are all designated. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (q : ℕ) [NeZero q] (F : Finset (ZMod q)) (D : ℕ → Finset ℕ),
    (∀ x h : ZMod q, x ∈ F → x+h ∈ F → x+2*h ∈ F → h = 0) →
    ∃ (P : Finset (Finset ℕ)) (B : Finset ℕ), B ⊆ A ∧
      (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (∀ T ∈ P, T ⊆ A ∧ ∃ a d : ℕ, 0 < d ∧ q ∣ d ∧ d ∉ D (Nat.log 3 d) ∧
        T = {a,a+d,a+2*d}) ∧
      A.card*F.card ≤ q*B.card + 3*P.card*F.card ∧
      ∀ a d : ℕ, 0 < d → a ∈ B → a+d ∈ B → a+2*d ∈ B → d ∈ D (Nat.log 3 d)

/-- The uniform tail estimate for inputs supporting large disjoint families of divisible
progressions for every affordable cyclic palette and every choice of band exceptions. -/
def H2 : Prop := by
  classical
  exact
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    let tail := fun (B : Finset ℕ) (m r : ℕ) =>
      ∑ i ∈ range (N+1), ∑ j ∈ range (B.card/3),
        (((Icc 1 N).filter fun s => Nat.log 3 s = i ∧
          j < (if m ∣ s then (B.filter fun x => x+s ∈ B ∧ x+2*s ∈ B).card else 0)).card - r)
    N < tail A 1 1 →
    2*(A.filter (fun x => A.card * ((Icc 1 N).filter fun s => x+s ∈ A ∧ x+2*s ∈ A).card ≤ N)).card < A.card →
    (∀ (q r : ℕ) (F : Finset (ZMod q)) (D : ℕ → Finset ℕ),
      0 < q → F.Nonempty →
      (∀ x h : ZMod q, x ∈ F → x+h ∈ F → x+2*h ∈ F → h = 0) →
      (∀ i, (D i).card ≤ r) → 16^r*q^2*A.card ≤ N*F.card^2 →
      ∃ P : Finset (Finset ℕ), (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
        (∀ T ∈ P, T ⊆ A ∧ ∃ a d : ℕ, 0 < d ∧ q ∣ d ∧ d ∉ D (Nat.log 3 d) ∧
          T = {a,a+d,a+2*d}) ∧ A.card ≤ 6*P.card) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k r : ℕ, 0 < m ∧ m ≤ 12^k ∧
      A.card^3 * 9^k * 16^r * (B.card + tail B m r) ≤ L*N*B.card^3

namespace ModularPacking
open Finset

theorem mask_average (q : ℕ) [NeZero q] (X : Finset ℕ) (F : Finset (ZMod q)) :
    ∃ b : ZMod q, X.card * F.card ≤ q * (X.filter (fun x : ℕ => (x : ZMod q) + b ∈ F)).card := by
  classical
  let B := fun b : ZMod q => X.filter (fun x : ℕ => (x : ZMod q) + b ∈ F)
  have each (x : ℕ) : ∑ b : ZMod q, (if (x : ZMod q)+b ∈ F then 1 else 0 : ℕ) = F.card := by
    calc
      _ = ∑ y : ZMod q, (if y ∈ F then 1 else 0 : ℕ) :=
        Equiv.sum_comp (Equiv.addLeft (x : ZMod q)) (fun y => if y ∈ F then 1 else 0)
      _ = _ := by simp
  have total : (∑ b : ZMod q, (B b).card) = X.card * F.card := by
    calc
      _ = ∑ b : ZMod q, ∑ x ∈ X, if (x : ZMod q)+b ∈ F then 1 else 0 := by
        apply sum_congr rfl
        intro b _
        simp [B]
      _ = ∑ x ∈ X, ∑ b : ZMod q, if (x : ZMod q)+b ∈ F then 1 else 0 := sum_comm
      _ = _ := by simp_rw [each]; simp
  obtain ⟨b, _, largest⟩ := (univ : Finset (ZMod q)).exists_max_image (fun b => (B b).card)
    univ_nonempty
  refine ⟨b, ?_⟩
  change X.card * F.card ≤ q * (B b).card
  calc
    _ = ∑ t : ZMod q, (B t).card := total.symm
    _ ≤ ∑ _t : ZMod q, (B b).card := sum_le_sum largest
    _ = _ := by simp [ZMod.card]

/-- Repeatedly delete the three vertices of an exceptional modular progression. -/
theorem extract (q : ℕ) (D : ℕ → Finset ℕ) (A : Finset ℕ) :
    ∃ (P : Finset (Finset ℕ)) (X : Finset ℕ), X ⊆ A ∧
      (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (∀ T ∈ P, T ⊆ A ∧ ∃ a d : ℕ, 0 < d ∧ q ∣ d ∧ d ∉ D (Nat.log 3 d) ∧
        T = {a, a+d, a+2*d}) ∧
      X.card + 3*P.card = A.card ∧
      ∀ a d : ℕ, 0 < d → q ∣ d → a ∈ X → a+d ∈ X → a+2*d ∈ X → d ∈ D (Nat.log 3 d) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases noEdge : ∀ a d : ℕ, 0 < d → q ∣ d → a ∈ A → a+d ∈ A → a+2*d ∈ A →
        d ∈ D (Nat.log 3 d)
    · exact ⟨∅, A, Subset.rfl, by simp, by simp, by simp, noEdge⟩
    push Not at noEdge
    obtain ⟨a,d,hd,hq,ha,hm,he,hD⟩ := noEdge
    let C : Finset ℕ := {a,a+d,a+2*d}
    have ca : a ∈ C := by simp [C]
    have sub : C ⊆ A := insert_subset ha (insert_subset hm (singleton_subset_iff.mpr he))
    have ccard : C.card = 3 := by
      have first : a ∉ ({a+d,a+2*d} : Finset ℕ) := by
        simp only [mem_insert,mem_singleton]
        omega
      have middle : a+d ∉ ({a+2*d} : Finset ℕ) := by
        simp only [mem_singleton]
        omega
      dsimp only [C]
      rw [card_insert_of_notMem first,card_insert_of_notMem middle,card_singleton]
    have strict : A \ C ⊂ A := by
      refine ssubset_iff_of_subset sdiff_subset |>.mpr ⟨a,ha,?_⟩
      exact fun h => (mem_sdiff.mp h).2 ca
    obtain ⟨P,X,hX,apart,inside,count,free⟩ := ih (A \ C) strict
    have dis (T : Finset ℕ) (ht : T ∈ P) : Disjoint C T := by
      apply Finset.disjoint_left.mpr
      intro x hx hT
      exact (mem_sdiff.mp ((inside T ht).1 hT)).2 hx
    have fresh : C ∉ P := fun h => (Finset.disjoint_left.mp (dis C h)) ca ca
    refine ⟨insert C P,X,hX.trans sdiff_subset,?_,?_,?_,free⟩
    · rw [coe_insert]
      exact apart.insert_of_notMem fresh dis
    · intro T hT
      rcases mem_insert.mp hT with rfl | h
      · exact ⟨sub,a,d,hd,hq,hD,rfl⟩
      · exact ⟨(inside T h).1.trans sdiff_subset,(inside T h).2⟩
    · rw [card_insert_of_notMem fresh]
      have size := card_sdiff_add_card_eq_card sub
      omega

/-- A cyclic translate of a progression-free palette removes every step outside the kernel. -/
theorem transfer (A : Finset ℕ) (q : ℕ) [NeZero q] (F : Finset (ZMod q))
    (D : ℕ → Finset ℕ)
    (mask : ∀ x h : ZMod q, x ∈ F → x+h ∈ F → x+2*h ∈ F → h = 0) :
    ∃ (P : Finset (Finset ℕ)) (B : Finset ℕ), B ⊆ A ∧
      (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (∀ T ∈ P, T ⊆ A ∧ ∃ a d : ℕ, 0 < d ∧ q ∣ d ∧ d ∉ D (Nat.log 3 d) ∧
        T = {a, a+d, a+2*d}) ∧
      A.card*F.card ≤ q*B.card + 3*P.card*F.card ∧
      ∀ a d : ℕ, 0 < d → a ∈ B → a+d ∈ B → a+2*d ∈ B → d ∈ D (Nat.log 3 d) := by
  classical
  obtain ⟨P,X,sub,apart,inside,count,free⟩ := extract q D A
  obtain ⟨b,hb⟩ := mask_average q X F
  let B := X.filter fun x : ℕ => (x : ZMod q)+b ∈ F
  refine ⟨P,B,(filter_subset _ _).trans sub,apart,inside,?_,?_⟩
  · rw [← count, Nat.add_mul]
    exact Nat.add_le_add_right hb _
  · intro a d hd ha hm he
    obtain ⟨ha, fa⟩ := mem_filter.mp ha
    obtain ⟨hm, fm⟩ := mem_filter.mp hm
    obtain ⟨he, fe⟩ := mem_filter.mp he
    have zero : (d : ZMod q) = 0 := by
      apply mask ((a : ZMod q)+b) (d : ZMod q) fa
      · simpa [Nat.cast_add,add_assoc,add_left_comm,add_comm] using fm
      · simpa [Nat.cast_add,Nat.cast_mul,add_assoc,add_left_comm,add_comm] using fe
    exact free a d hd ((ZMod.natCast_eq_zero_iff d q).mp zero) ha hm he

/-- If every surviving step lies in its band's allowed family, the optimal residual is zero. -/
theorem tail_zero (N : ℕ) (B : Finset ℕ) (r : ℕ) (D : ℕ → Finset ℕ)
    (limited : ∀ i, (D i).card ≤ r)
    (kept : ∀ a d : ℕ, 0 < d → a ∈ B → a+d ∈ B → a+2*d ∈ B → d ∈ D (Nat.log 3 d)) :
    (∑ i ∈ range (N+1), ∑ j ∈ range (B.card/3),
      (((Icc 1 N).filter fun s => Nat.log 3 s = i ∧
        j < (if 1 ∣ s then (B.filter fun x => x+s ∈ B ∧ x+2*s ∈ B).card else 0)).card-r)) = 0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  apply Nat.sub_eq_zero_of_le
  apply le_trans _ (limited i)
  apply card_le_card
  intro s hs
  obtain ⟨hN, hi, count⟩ := mem_filter.mp hs
  simp only [one_dvd,if_true] at count
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le j).trans_lt count)
  obtain ⟨hx,hm,he⟩ := mem_filter.mp hx
  exact hi ▸ kept x s (mem_Icc.mp hN).1 hx hm he

theorem packing_budget {a f q b t N w : ℕ} (hf : 0 < f) (ha : 0 < a)
    (small : 6*t < a) (mass : a*f ≤ q*b+3*t*f) (budget : w*q^2*a ≤ N*f^2) :
    0 < b ∧ w*a^3 ≤ 4*N*b^2 := by
  have remove : (6*t)*f ≤ a*f := Nat.mul_le_mul_right f small.le
  have taken : a*f ≤ 2*(q*b) := by nlinarith only [mass,remove]
  have non : 0 < b := by
    by_contra! h
    have hb : b = 0 := Nat.eq_zero_of_le_zero h
    rw [hb,Nat.mul_zero,Nat.mul_zero] at taken
    exact (Nat.mul_pos ha hf).not_ge taken
  have sqtaken := Nat.pow_le_pow_left taken 2
  have lhs : (w*a^3)*(q^2*f^2) ≤ (4*N*b^2)*(q^2*f^2) := by
    calc
      _ = (w*q^2*a)*(a*f)^2 := by ring
      _ ≤ (N*f^2)*(2*(q*b))^2 := Nat.mul_le_mul budget sqtaken
      _ = _ := by ring
  have hq : 0 < q := by
    by_contra! h
    have hzero : q = 0 := Nat.eq_zero_of_le_zero h
    rw [hzero,Nat.zero_mul,Nat.mul_zero] at taken
    exact (Nat.mul_pos ha hf).not_ge taken
  exact ⟨non, Nat.le_of_mul_le_mul_right lhs (by positivity)⟩

end ModularPacking

/-- Closed finite transfer, available independently of the remaining analytic estimate. -/
theorem finite_transfer : H1 := by
  exact ModularPacking.transfer

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro transfer remaining
  obtain ⟨L, solve⟩ := remaining
  refine ⟨max 4 L, ?_⟩
  intro N A hN sub free flat rich sums tail high low
  by_cases pack : ∀ (q r : ℕ) (F : Finset (ZMod q)) (D : ℕ → Finset ℕ),
      0 < q → F.Nonempty →
      (∀ x h : ZMod q, x ∈ F → x+h ∈ F → x+2*h ∈ F → h = 0) →
      (∀ i, (D i).card ≤ r) → 16^r*q^2*A.card ≤ N*F.card^2 →
      ∃ P : Finset (Finset ℕ), (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
        (∀ T ∈ P, T ⊆ A ∧ ∃ a d : ℕ, 0 < d ∧ q ∣ d ∧ d ∉ D (Nat.log 3 d) ∧
          T = {a,a+d,a+2*d}) ∧ A.card ≤ 6*P.card
  · obtain ⟨B,hB,non,m,k,r,hm,hk,bound⟩ := solve N A hN sub free flat rich sums high low pack
    refine ⟨B,hB,non,m,k,r,hm,hk,?_⟩
    exact bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (le_max_right 4 L)))
  · simp only [not_forall] at pack
    obtain ⟨q,r,F,D,hq,hF,mask,limited,budget,noPack⟩ := pack
    let _ : NeZero q := ⟨Nat.ne_of_gt hq⟩
    obtain ⟨P,B,hB,apart,inside,mass,kept⟩ := transfer A q F D mask
    have small : 6*P.card < A.card := lt_of_not_ge fun large => noPack ⟨P,apart,inside,large⟩
    have ha : 0 < A.card := (Nat.zero_le _).trans_lt low
    obtain ⟨non,bound⟩ := ModularPacking.packing_budget (card_pos.mpr hF) ha small mass budget
    have zero : tail B 1 r = 0 := ModularPacking.tail_zero N B r D limited kept
    refine ⟨B,hB,card_pos.mp non,1,0,r,by decide,by decide,?_⟩
    rw [zero]
    simp only [pow_zero,Nat.mul_one,Nat.add_zero]
    calc
      A.card^3*16^r*B.card = (16^r*A.card^3)*B.card := by ring
      _ ≤ (4*N*B.card^2)*B.card := Nat.mul_le_mul_right _ bound
      _ = 4*N*B.card^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (le_max_left 4 L))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R1
