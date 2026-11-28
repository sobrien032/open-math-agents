import Mathlib

/-! Sampling three-term arithmetic progressions in a four-term-free set.
An overlap saves one deletion. A change of retained endpoint costs one deletion only
if a fourth frame continues the chain. Each such configuration occupies six points. -/

namespace EventChartExtraction

open Finset

private def mass {α : Type*} [DecidableEq α] (p : ℝ) (B S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (B \ S).card

private theorem mass_containing {α : Type*} [DecidableEq α] (p : ℝ) {U B : Finset α}
    (hU : U ⊆ B) :
    ∑ S ∈ B.powerset, (if U ⊆ S then mass p B S else 0) = p ^ U.card := by
  classical
  let outside (x : α) : ℝ := if x ∈ U then 0 else 1 - p
  calc
    _ = ∑ S ∈ B.powerset, (∏ _x ∈ S, p) * ∏ x ∈ B \ S, outside x := by
      apply sum_congr rfl
      intro S _
      by_cases hs : U ⊆ S
      · rw [if_pos hs, prod_const]
        have he : (∏ x ∈ B \ S, outside x) = ∏ _x ∈ B \ S, (1-p) := by
          exact prod_congr rfl fun x hx => if_neg fun hu => (mem_sdiff.mp hx).2 (hs hu)
        rw [he, prod_const]
        rfl
      · obtain ⟨x, hx, hxS⟩ := Finset.not_subset.mp hs
        have hz : (∏ y ∈ B \ S, outside y) = 0 :=
          Finset.prod_eq_zero (mem_sdiff.mpr ⟨hU hx, hxS⟩) (if_pos hx)
        simp [hs, hz]
    _ = ∏ x ∈ B, (p + outside x) := (Finset.prod_add _ outside B).symm
    _ = ∏ x ∈ B, (if x ∈ U then p else 1) := by
      apply prod_congr rfl
      intro x _
      by_cases hx : x ∈ U <;> simp [outside, hx]
    _ = _ := by rw [prod_ite_mem B U (fun _ => p), inter_eq_right.mpr hU, prod_const]

private theorem mean_surviving {α ι : Type*} [DecidableEq α]
    (p : ℝ) (B : Finset α) (G : Finset ι) (edge : ι → Finset α)
    (hsub : ∀ i ∈ G, edge i ⊆ B) :
    ∑ S ∈ B.powerset, mass p B S * ((G.filter fun i => edge i ⊆ S).card : ℝ) =
      ∑ i ∈ G, p ^ (edge i).card := by
  classical
  calc
    _ = ∑ S ∈ B.powerset, ∑ i ∈ G, (if edge i ⊆ S then mass p B S else 0) := by
      apply sum_congr rfl
      intro S _
      rw [← sum_filter]
      simp [mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i hi => mass_containing p (hsub i hi)

private theorem mean_card {α : Type*} [DecidableEq α] (p : ℝ) (B : Finset α) :
    ∑ S ∈ B.powerset, mass p B S * (S.card : ℝ) = p*B.card := by
  classical
  have vertices := mean_surviving p B B (fun x => {x}) (fun x hx => singleton_subset_iff.mpr hx)
  have same (S : Finset α) (hs : S ∈ B.powerset) :
      (B.filter (fun x => ({x} : Finset α) ⊆ S)) = S := by
    simp only [singleton_subset_iff, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hs)]
  rw [← sum_congr rfl (fun S hS => congrArg (fun T : Finset α => mass p B S * (T.card : ℝ)) (same S hS))]
  simpa [mul_comm] using vertices

def ThreeFree (D : Finset ℕ) : Prop :=
  ∀ x t : ℕ, 0 < t → x ∈ D → x+t ∈ D → x+2*t ∈ D → False

end EventChartExtraction

namespace EventTripleOverlaps

open Finset EventChartExtraction

abbrev Frame := ℕ × ℕ

def vertices (f : Frame) : Finset ℕ := {f.1, f.1+f.2, f.1+2*f.2}

def Supported (A : Finset ℕ) (f : Frame) : Prop := 0 < f.2 ∧ vertices f ⊆ A

def FourFree (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ A → a+d ∈ A → a+2*d ∈ A → a+3*d ∈ A → False

def Overlap (f g : Frame) : Prop :=
  ∃ x y : ℕ, x < y ∧ x ∈ vertices f ∧ y ∈ vertices f ∧ x ∈ vertices g ∧ y ∈ vertices g

private theorem positions {f : Frame} {x y : ℕ}
    (hxy : x < y) (hx : x ∈ vertices f) (hy : y ∈ vertices f) :
    (x=f.1 ∧ y=f.1+f.2) ∨ (x=f.1+f.2 ∧ y=f.1+2*f.2) ∨ (x=f.1 ∧ y=f.1+2*f.2) := by
  simp only [vertices, mem_insert, mem_singleton] at hx hy
  omega

private theorem points {A : Finset ℕ} {f : Frame} (hf : Supported A f) :
    f.1 ∈ A ∧ f.1+f.2 ∈ A ∧ f.1+2*f.2 ∈ A := by
  exact ⟨hf.2 (by simp [vertices]), hf.2 (by simp [vertices]), hf.2 (by simp [vertices])⟩

theorem same_step {A : Finset ℕ} (hA : FourFree A) {f g : Frame}
    (hf : Supported A f) (hg : Supported A g) (common : Overlap f g) (he : f.2 = g.2) : f = g := by
  obtain ⟨x, y, hxy, hxf, hyf, hxg, hyg⟩ := common
  have pf := positions hxy hxf hyf
  have pg := positions hxy hxg hyg
  have starts : f.1 = g.1 ∨ f.1+f.2 = g.1 ∨ g.1+g.2 = f.1 := by omega
  obtain ⟨hf0,hf1,hf2⟩ := points hf
  obtain ⟨hg0,hg1,hg2⟩ := points hg
  rcases starts with equal | next | prev
  · exact Prod.ext equal he
  · have last : f.1+3*f.2 = g.1+2*g.2 := by omega
    exact (hA f.1 f.2 hf.1 hf0 hf1 hf2 (last ▸ hg2)).elim
  · have last : g.1+3*g.2 = f.1+2*f.2 := by omega
    exact (hA g.1 g.2 hg.1 hg0 hg1 hg2 (last ▸ hf2)).elim

theorem longer_shape {f g : Frame} (common : Overlap f g) (long : f.2 < g.2) :
    g.2 = 2*f.2 ∧ (g.1 = f.1 ∨ g.1+g.2 = f.1) ∧
      f.1 ∈ vertices g ∧ f.1+2*f.2 ∈ vertices g := by
  obtain ⟨x, y, hxy, hxg', hyg', hxg, hyg⟩ := common
  have pf := positions hxy hxg' hyg'
  have pg := positions hxy hxg hyg
  have hx : x = f.1 := by omega
  have hy : y = f.1 + 2*f.2 := by omega
  exact ⟨by omega, by omega, hx ▸ hxg, hy ▸ hyg⟩

theorem unique_longer {A : Finset ℕ} (hA : FourFree A) {f g h : Frame}
    (hf : Supported A f) (hg : Supported A g) (hh : Supported A h)
    (fg : Overlap f g) (fh : Overlap f h) (long_g : f.2 < g.2) (long_h : f.2 < h.2) : g = h := by
  obtain ⟨eg, _, g0, g2⟩ := longer_shape fg long_g
  obtain ⟨eh, _, h0, h2⟩ := longer_shape fh long_h
  have pos := hf.1
  exact same_step hA hg hh ⟨f.1, f.1+2*f.2, by omega, g0, g2, h0, h2⟩ (eg.trans eh.symm)

theorem unique_shorter {A : Finset ℕ} (hA : FourFree A) {f g h : Frame}
    (hg : Supported A g) (hh : Supported A h)
    (gf : Overlap g f) (hf : Overlap h f) (short_g : g.2 < f.2) (short_h : h.2 < f.2) : g = h := by
  obtain ⟨eg, sg, _, _⟩ := longer_shape gf short_g
  obtain ⟨eh, sh, _, _⟩ := longer_shape hf short_h
  have equal_step : g.2 = h.2 := by omega
  have starts : g.1 = h.1 ∨ g.1+2*g.2 = h.1 ∨ h.1+2*h.2 = g.1 := by omega
  obtain ⟨g0,g1,g2⟩ := points hg
  obtain ⟨h0,h1,h2⟩ := points hh
  rcases starts with equal | forward | reverse
  · exact Prod.ext equal equal_step
  · have last : g.1+3*g.2 = h.1+h.2 := by omega
    exact (hA g.1 g.2 hg.1 g0 g1 g2 (last ▸ h1)).elim
  · have last : h.1+3*h.2 = g.1+g.2 := by omega
    exact (hA h.1 h.2 hh.1 h0 h1 h2 (last ▸ g1)).elim

noncomputable def collisions (F : Finset Frame) : Finset (Frame × Frame) := by
  classical
  exact (F ×ˢ F).filter fun p => p.1.2 < p.2.2 ∧ Overlap p.1 p.2

private abbrev Arrow (f g : Frame) : Prop := f.2 < g.2 ∧ Overlap f g

private theorem mem_collision {f g : Frame} {F : Finset Frame} :
    (f,g) ∈ collisions F ↔ f ∈ F ∧ g ∈ F ∧ Arrow f g := by
  classical
  simp only [collisions, mem_filter, mem_product, Arrow, and_assoc]

private theorem three_vertices {f : Frame} (hd : 0 < f.2) : (vertices f).card = 3 := by
  change (insert f.1 (insert (f.1+f.2) {f.1+2*f.2}) : Finset ℕ).card = 3
  rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]

private theorem four_points {a b c d : ℕ} (h1 : a<b) (h2 : b<c) (h3 : c<d) :
    ({a,b,c,d} : Finset ℕ).card = 4 := by
  rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
    card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]

private theorem shared_four {f g : Frame} (hd : 0 < f.2) (fg : f.2 < g.2) (share : Overlap f g) :
    (vertices f ∪ vertices g).card = 4 := by
  obtain ⟨double, start, _, _⟩ := longer_shape share fg
  rcases start with forward | reverse
  · have union : vertices f ∪ vertices g = {f.1,f.1+f.2,f.1+2*f.2,f.1+4*f.2} := by
      ext x
      simp only [vertices, mem_union, mem_insert, mem_singleton]
      omega
    rw [union]
    exact four_points (by omega) (by omega) (by omega)
  · have union : vertices f ∪ vertices g = {g.1,f.1,f.1+f.2,f.1+2*f.2} := by
      ext x
      simp only [vertices, mem_union, mem_insert, mem_singleton]
      omega
    rw [union]
    exact four_points (by omega) (by omega) (by omega)

def framesIn (N : ℕ) (A : Finset ℕ) : Finset Frame :=
  (A ×ˢ Icc 1 N).filter fun f => f.1+f.2 ∈ A ∧ f.1+2*f.2 ∈ A

def anchor (f g : Frame) : ℕ :=
  if g.1 = f.1 then f.1 else f.1 + 2*f.2

/-- Index a change of retained endpoint in two consecutive overlaps. -/
noncomputable def turns (F : Finset Frame) : Finset ((Frame × Frame) × Frame) := by
  classical
  exact ((collisions F) ×ˢ F).filter fun u =>
    Arrow u.1.2 u.2 ∧ anchor u.1.1 u.1.2 ≠ anchor u.1.2 u.2

private theorem image_with_identifications {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (E : Finset (α × α)) (mark : α → β) (rank : α → ℕ)
    (ends : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ rank e.1 < rank e.2 ∧ mark e.1 = mark e.2)
    (unique : Set.InjOn Prod.snd (↑E : Set (α × α))) :
    (S.image mark).card + E.card ≤ S.card := by
  classical
  let targets := E.image Prod.snd
  have inside : targets ⊆ S := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact (ends e he).2.1
  have remaining : S.image mark ⊆ (S \ targets).image mark := by
    intro x hx
    obtain ⟨b,hb,hbx⟩ := mem_image.mp hx
    let fibre := S.filter fun a => mark a = x
    have valid : b ∈ fibre := mem_filter.mpr ⟨hb,hbx⟩
    obtain ⟨a,ha,least⟩ := fibre.exists_min_image rank ⟨b,valid⟩
    obtain ⟨haS,hax⟩ := mem_filter.mp ha
    have fresh : a ∉ targets := by
      intro targeted
      obtain ⟨e,he,equals⟩ := mem_image.mp targeted
      obtain ⟨hs,_,smaller,same⟩ := ends e he
      have prev : e.1 ∈ fibre := mem_filter.mpr ⟨hs,same.trans (equals ▸ hax)⟩
      have minimal := least _ prev
      change e.2=a at equals
      rw [equals] at smaller
      exact (not_lt_of_ge minimal) smaller
    exact mem_image.mpr ⟨a,mem_sdiff.mpr ⟨haS,fresh⟩,hax⟩
  have imageSize : (S.image mark).card ≤ (S \ targets).card :=
    (Finset.card_le_card remaining).trans Finset.card_image_le
  have count : targets.card=E.card := Finset.card_image_of_injOn unique
  have total := Finset.card_sdiff_add_card_eq_card inside
  omega

private theorem five_sites {f g h : Frame} (start : 0 < f.2)
    (fg : Arrow f g) (gh : Arrow g h) :
    ((vertices f ∪ vertices g) ∪ vertices h).card = 5 := by
  obtain ⟨dg,sg,_,_⟩ := longer_shape fg.2 fg.1
  obtain ⟨dh,sh,_,_⟩ := longer_shape gh.2 gh.1
  have four := shared_four start fg.1 fg.2
  rcases sh with right | left
  · have fresh : h.1+2*h.2 ∉ vertices f ∪ vertices g := by
      simp only [vertices, mem_union,mem_insert,mem_singleton]
      omega
    have joined : (vertices f ∪ vertices g) ∪ vertices h =
        insert (h.1+2*h.2) (vertices f ∪ vertices g) := by
      ext x
      simp only [vertices, mem_union,mem_insert,mem_singleton]
      omega
    rw [joined,Finset.card_insert_of_notMem fresh,four]
  · have fresh : h.1 ∉ vertices f ∪ vertices g := by
      simp only [vertices, mem_union,mem_insert,mem_singleton]
      omega
    have joined : (vertices f ∪ vertices g) ∪ vertices h =
        insert h.1 (vertices f ∪ vertices g) := by
      ext x
      simp only [vertices, mem_union,mem_insert,mem_singleton]
      omega
    rw [joined,Finset.card_insert_of_notMem fresh,four]

private theorem mean_fixed_size {ι : Type*} (p : ℝ) (B : Finset ℕ) (F : Finset ι)
    (sites : ι → Finset ℕ) (k : ℕ) (inside : ∀ f ∈ F, sites f ⊆ B)
    (size : ∀ f ∈ F, (sites f).card = k) :
    (∑ S ∈ B.powerset, mass p B S * ((F.filter fun f => sites f ⊆ S).card : ℝ)) =
      p^k * F.card := by
  classical
  rw [mean_surviving p B F sites inside, sum_congr rfl fun f hf => congrArg (p ^ ·) (size f hf)]
  simp [mul_comm]

/-- Index a change of retained endpoint followed by one further overlap. -/
noncomputable def continuedTurns (F : Finset Frame) : Finset (((Frame × Frame) × Frame) × Frame) := by
  classical
  exact ((turns F) ×ˢ F).filter fun w => Arrow w.1.2 w.2

private abbrev Endpoint (f : Frame) (x : ℕ) := x = f.1 ∨ x = f.1+2*f.2

private theorem anchor_left_end (f g : Frame) : Endpoint f (anchor f g) := by
  unfold anchor Endpoint
  split <;> simp_all

private theorem anchor_right_end {f g : Frame} (edge : Arrow f g) :
    Endpoint g (anchor f g) := by
  obtain ⟨double, starts, _, _⟩ := longer_shape edge.2 edge.1
  by_cases h : g.1=f.1
  · exact Or.inl (by simp [anchor,h])
  · exact Or.inr (by simp only [anchor,if_neg h]; omega)

private abbrev Growing (F : Finset Frame) (f : Frame) := ∃ g ∈ F, Arrow f g

private abbrev Continuing (F : Finset Frame) (f : Frame) := ∃ g ∈ F, Arrow f g ∧ Growing F g

/-- Choose the outward endpoint when two further frames remain, or the inward endpoint near a sink. -/
private noncomputable def corePivot (F : Finset Frame) (f : Frame) : ℕ := by
  classical
  exact if h : Continuing F f then anchor f h.choose
    else if i : ∃ e ∈ F, Arrow e f then anchor i.choose f else f.1

private theorem core_end (F : Finset Frame) (f : Frame) : Endpoint f (corePivot F f) := by
  classical
  unfold corePivot
  split_ifs with grows parent
  · exact anchor_left_end .. 
  · exact anchor_right_end parent.choose_spec.2
  · exact Or.inl rfl

private theorem core_out {A : Finset ℕ} (hA : FourFree A) {F : Finset Frame}
    (supported : ∀ f ∈ F, Supported A f) {f g : Frame}
    (hf : f ∈ F) (hg : g ∈ F) (edge : Arrow f g) (further : Growing F g) :
    corePivot F f = anchor f g := by
  classical
  have witness : Continuing F f := ⟨g,hg,edge,further⟩
  have pick := witness.choose_spec
  have same := unique_longer hA (supported f hf) (supported _ pick.1) (supported g hg)
    pick.2.1.2 edge.2 pick.2.1.1 edge.1
  simp only [corePivot,dif_pos witness,same]

private theorem core_in {A : Finset ℕ} (hA : FourFree A) {F : Finset Frame}
    (supported : ∀ f ∈ F, Supported A f) {f g : Frame}
    (hf : f ∈ F) (edge : Arrow f g) (last : ¬ Continuing F g) :
    corePivot F g = anchor f g := by
  classical
  have incoming : ∃ e ∈ F, Arrow e g := ⟨f,hf,edge⟩
  have pick := incoming.choose_spec
  have same := unique_shorter hA (supported _ pick.1) (supported f hf)
    pick.2.2 edge.2 pick.2.1 edge.1
  simp only [corePivot,dif_neg last,dif_pos incoming,same]

/-- At a sink use the preceding frame’s mark, which belongs to the sink as well. -/
private noncomputable def widePivot (F : Finset Frame) (f : Frame) : ℕ := by
  classical
  exact if Growing F f then corePivot F f
    else if prev : ∃ e ∈ F, Arrow e f then corePivot F prev.choose else f.1

private theorem wide_mem (F : Finset Frame) (f : Frame) : widePivot F f ∈ vertices f := by
  classical
  unfold widePivot
  split_ifs with grows parent
  · rcases core_end F f with a|b
    · simp [a,vertices]
    · simp [b,vertices]
  · have edge := parent.choose_spec.2
    have shape := longer_shape edge.2 edge.1
    rcases core_end F parent.choose with a|b
    · rw [a]; exact shape.2.2.1
    · rw [b]; exact shape.2.2.2
  · simp [vertices]

private theorem wide_sink {A : Finset ℕ} (hA : FourFree A) {F : Finset Frame}
    (supported : ∀ f ∈ F, Supported A f) {f g : Frame}
    (hf : f ∈ F) (edge : Arrow f g) (stop : ¬ Growing F g) :
    widePivot F g = corePivot F f := by
  classical
  have incoming : ∃ e ∈ F, Arrow e g := ⟨f,hf,edge⟩
  have pick := incoming.choose_spec
  have same := unique_shorter hA (supported _ pick.1) (supported f hf)
    pick.2.2 edge.2 pick.2.1 edge.1
  simp only [widePivot,if_neg stop,dif_pos incoming,same]

private theorem broken_continues {A : Finset ℕ} (hA : FourFree A) {F : Finset Frame}
    (supported : ∀ f ∈ F, Supported A f) {f g : Frame}
    (hf : f ∈ F) (hg : g ∈ F) (fg : Arrow f g) (broken : widePivot F f ≠ widePivot F g) :
    ∃ h ∈ F, Arrow g h ∧ anchor f g ≠ anchor g h ∧ Growing F h := by
  classical
  have growsF : Growing F f := ⟨g,hg,fg⟩
  have first : widePivot F f = corePivot F f := by simp [widePivot,growsF]
  have growsG : Growing F g := by
    by_contra last
    exact broken (first.trans (wide_sink hA supported hf fg last).symm)
  have firstAnchor := first.trans (core_out hA supported hf hg fg growsG)
  have second : widePivot F g = corePivot F g := by simp [widePivot,growsG]
  have more : Continuing F g := by
    by_contra last
    exact broken (firstAnchor.trans (second.trans (core_in hA supported hf fg last)).symm)
  obtain ⟨h,hh,gh,more⟩ := more
  have secondAnchor := second.trans (core_out hA supported hg hh gh more)
  exact ⟨h,hh,gh,fun eqn => broken (firstAnchor.trans (eqn.trans secondAnchor.symm)),more⟩

/-- The number of distinct deletions is at most the number of frames less their overlaps plus the continued turns. -/
theorem delete_at_continued_turns {A : Finset ℕ} (hA : FourFree A) (F : Finset Frame)
    (supported : ∀ f ∈ F, Supported A f) :
    ∃ D ⊆ A, (∀ f ∈ F, ¬ vertices f ⊆ D) ∧
      A.card + (collisions F).card ≤ D.card + F.card + (continuedTurns F).card := by
  classical
  let marks := F.image (widePivot F)
  have inA : marks ⊆ A := by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    exact (supported f hf).2 (wide_mem F f)
  let D := A \ marks
  have hits (f : Frame) (hf : f ∈ F) : ¬ vertices f ⊆ D := by
    intro missed
    exact (mem_sdiff.mp (missed (wide_mem F f))).2 (mem_image_of_mem _ hf)
  let C := collisions F
  let straight := C.filter fun e => widePivot F e.1 = widePivot F e.2
  let changes := C.filter fun e => ¬ widePivot F e.1 = widePivot F e.2
  have sameEnds := image_with_identifications F straight (widePivot F) Prod.snd
    (by
      intro e he
      obtain ⟨hc,same⟩ := mem_filter.mp he
      obtain ⟨hl,hr,edge⟩ := mem_collision.mp hc
      exact ⟨hl,hr,edge.1,same⟩)
    (by
      rintro ⟨f,g⟩ hg ⟨x,y⟩ hy eqn
      change g=y at eqn
      subst y
      obtain ⟨hf,_,fg⟩ := mem_collision.mp (mem_filter.mp hg).1
      obtain ⟨hx,_,xg⟩ := mem_collision.mp (mem_filter.mp hy).1
      have eqn := unique_shorter hA (supported f hf) (supported x hx) fg.2 xg.2 fg.1 xg.1
      rw [eqn])
  have projected : changes ⊆ (continuedTurns F).image (fun w => w.1.1) := by
    rintro ⟨f,g⟩ hpair
    obtain ⟨hc,broken⟩ := mem_filter.mp hpair
    obtain ⟨hf,hg,fg⟩ := mem_collision.mp hc
    obtain ⟨h,hh,gh,switched,i,hi,more⟩ := broken_continues hA supported hf hg fg broken
    have turn : ((f,g),h) ∈ turns F :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hc,hh⟩,gh,switched⟩
    exact mem_image.mpr ⟨(((f,g),h),i),mem_filter.mpr ⟨mem_product.mpr ⟨turn,hi⟩,more⟩,rfl⟩
  have changeCount : changes.card ≤ (continuedTurns F).card :=
    (Finset.card_le_card projected).trans Finset.card_image_le
  have split : straight.card + changes.card = C.card := Finset.card_filter_add_card_filter_not ..
  have markCount : marks.card + straight.card ≤ F.card := sameEnds
  have size : D.card + marks.card = A.card := Finset.card_sdiff_add_card_eq_card inA
  exact ⟨D,Finset.sdiff_subset,hits,by change A.card+C.card ≤ _; omega⟩

private theorem six_sites {f g h i : Frame} (start : 0 < f.2)
    (fg : Arrow f g) (gh : Arrow g h) (hi : Arrow h i) :
    (((vertices f ∪ vertices g) ∪ vertices h) ∪ vertices i).card = 6 := by
  obtain ⟨dg,sg,_,_⟩ := longer_shape fg.2 fg.1
  obtain ⟨dh,sh,_,_⟩ := longer_shape gh.2 gh.1
  obtain ⟨di,si,_,_⟩ := longer_shape hi.2 hi.1
  have five := five_sites start fg gh
  rcases si with right | left
  · have fresh : i.1+2*i.2 ∉ (vertices f ∪ vertices g) ∪ vertices h := by
      simp only [vertices, mem_union,mem_insert,mem_singleton]
      omega
    have joined : ((vertices f ∪ vertices g) ∪ vertices h) ∪ vertices i =
        insert (i.1+2*i.2) ((vertices f ∪ vertices g) ∪ vertices h) := by
      ext x
      simp only [vertices, mem_union,mem_insert,mem_singleton]
      omega
    rw [joined,Finset.card_insert_of_notMem fresh,five]
  · have fresh : i.1 ∉ (vertices f ∪ vertices g) ∪ vertices h := by
      simp only [vertices, mem_union,mem_insert,mem_singleton]
      omega
    have joined : ((vertices f ∪ vertices g) ∪ vertices h) ∪ vertices i =
        insert i.1 ((vertices f ∪ vertices g) ∪ vertices h) := by
      ext x
      simp only [vertices, mem_union,mem_insert,mem_singleton]
      omega
    rw [joined,Finset.card_insert_of_notMem fresh,five]

/-- Under independent sampling with density p, frames, overlaps and continued turns survive with probabilities p³, p⁴ and p⁶. -/
theorem sampled_continued_turn_bound {A : Finset ℕ} (hA : FourFree A) (F : Finset Frame)
    (support : ∀ f ∈ F, Supported A f) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ D ⊆ A, (∀ f ∈ F, ¬vertices f ⊆ D) ∧
      p*A.card + p^4*(collisions F).card ≤ D.card + p^3*F.card + p^6*(continuedTurns F).card := by
  classical
  let candidates := A.powerset.filter fun D => ∀ f ∈ F, ¬vertices f ⊆ D
  have empty : ∅ ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩
    intro f _ sub
    exact Finset.notMem_empty f.1 (sub (by simp [vertices]))
  obtain ⟨D, hd, maximal⟩ := candidates.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨inA,clear⟩ := mem_filter.mp hd
  refine ⟨D,mem_powerset.mp inA,clear,?_⟩
  let four (e : Frame × Frame) := vertices e.1 ∪ vertices e.2
  let five (u : (Frame × Frame) × Frame) := four u.1 ∪ vertices u.2
  let six (w : ((Frame × Frame) × Frame) × Frame) := five w.1 ∪ vertices w.2
  have threeMean := mean_fixed_size p A F vertices 3 (fun f hf => (support f hf).2)
    (fun f hf => three_vertices (support f hf).1)
  have fourMean := mean_fixed_size p A (collisions F) four 4 (by
    intro e he
    obtain ⟨hf,hg,_⟩ := mem_collision.mp he
    exact union_subset (support _ hf).2 (support _ hg).2) (by
    intro e he
    obtain ⟨hf,_,fg⟩ := mem_collision.mp he
    exact shared_four (support _ hf).1 fg.1 fg.2)
  have sixMean := mean_fixed_size p A (continuedTurns F) six 6 (by
    intro w hw
    obtain ⟨up,_⟩ := mem_filter.mp hw
    obtain ⟨turn,more⟩ := mem_product.mp up
    obtain ⟨three,_,_⟩ := mem_filter.mp turn
    obtain ⟨pair,third⟩ := mem_product.mp three
    obtain ⟨first,second,_⟩ := mem_collision.mp pair
    exact union_subset (union_subset (union_subset (support _ first).2 (support _ second).2)
      (support _ third).2) (support _ more).2) (by
    intro w hw
    obtain ⟨up,more⟩ := mem_filter.mp hw
    obtain ⟨three,gh,_⟩ := mem_filter.mp (mem_product.mp up).1
    obtain ⟨hf,_,fg⟩ := mem_collision.mp (mem_product.mp three).1
    exact six_sites (support _ hf).1 fg gh more)
  have total : ∑ S ∈ A.powerset, mass p A S = 1 := by
    simpa using mass_containing p (Finset.empty_subset A)
  have weighted (S : Finset ℕ) (hs : S ∈ A.powerset) :
      mass p A S * S.card + mass p A S * (((collisions F).filter fun e => four e ⊆ S).card : ℝ) ≤
      mass p A S * (D.card : ℝ) + mass p A S * ((F.filter fun f => vertices f ⊆ S).card : ℝ) +
        mass p A S * (((continuedTurns F).filter fun w => six w ⊆ S).card : ℝ) := by
    have sub := mem_powerset.mp hs
    let retained := F.filter fun f => vertices f ⊆ S
    have freeS : FourFree S := fun a d hp h0 h1 h2 h3 => hA a d hp (sub h0) (sub h1) (sub h2) (sub h3)
    have supportS (f) (hf : f ∈ retained) : Supported S f :=
      ⟨(support _ (mem_filter.mp hf).1).1,(mem_filter.mp hf).2⟩
    obtain ⟨R,rs,clean,remove⟩ := delete_at_continued_turns freeS retained supportS
    have candidate : R ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (rs.trans sub),?_⟩
      intro f hf bad
      exact clean f (mem_filter.mpr ⟨hf,bad.trans rs⟩) bad
    have edges : collisions retained = (collisions F).filter fun e => four e ⊆ S := by
      ext e
      simp only [collisions, retained, mem_filter, mem_product, four, union_subset_iff]
      tauto
    have switches : continuedTurns retained = (continuedTurns F).filter fun w => six w ⊆ S := by
      ext u
      simp only [continuedTurns,turns,collisions,retained,mem_filter,mem_product,six,five,four,union_subset_iff]
      tauto
    rw [edges,switches] at remove
    have raw := remove.trans (Nat.add_le_add_right (Nat.add_le_add_right (maximal _ candidate) _) _)
    have cast : (S.card : ℝ) + (((collisions F).filter fun e => four e ⊆ S).card : ℝ) ≤
        D.card + ((F.filter fun f => vertices f ⊆ S).card : ℝ) +
          (((continuedTurns F).filter fun w => six w ⊆ S).card : ℝ) := by exact_mod_cast raw
    have pos : 0 ≤ mass p A S := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
    simpa only [mul_add] using mul_le_mul_of_nonneg_left cast pos
  have bound := Finset.sum_le_sum weighted
  simpa only [sum_add_distrib, mean_card, fourMean, threeMean, sixMean, ← sum_mul,total,one_mul] using bound

theorem interval_continued_turn_bound {N : ℕ} {A : Finset ℕ} (inside : A ⊆ Icc 1 N) (free : FourFree A)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ D ⊆ A, ThreeFree D ∧
      p*A.card + p^4*(collisions (framesIn N A)).card ≤
        D.card + p^3*(framesIn N A).card + p^6*(continuedTurns (framesIn N A)).card := by
  have supported (f : Frame) (h : f ∈ framesIn N A) : Supported A f := by
    obtain ⟨pair,mid,last⟩ := mem_filter.mp h
    obtain ⟨first,pos⟩ := mem_product.mp pair
    exact ⟨(mem_Icc.mp pos).1,insert_subset first (insert_subset mid (singleton_subset_iff.mpr last))⟩
  obtain ⟨D,sub,clear,bound⟩ := sampled_continued_turn_bound free (framesIn N A) supported p hp hp1
  refine ⟨D,sub,?_,bound⟩
  intro a t ht first mid last
  have top := (mem_Icc.mp (inside (sub last))).2
  have frame : (a,t) ∈ framesIn N A :=
    mem_filter.mpr ⟨mem_product.mpr ⟨sub first,mem_Icc.mpr ⟨ht,by omega⟩⟩, sub mid,sub last⟩
  exact clear _ frame (insert_subset first (insert_subset mid (singleton_subset_iff.mpr last)))

private theorem mem_continued {f g h i : Frame} {F : Finset Frame} :
    (((f,g),h),i) ∈ continuedTurns F ↔ (f,g) ∈ collisions F ∧ h ∈ F ∧
      i ∈ F ∧ Arrow g h ∧ Arrow h i ∧ anchor f g ≠ anchor g h := by
  classical
  simp only [continuedTurns, turns, mem_filter, mem_product]
  tauto

theorem continued_turns_le_overlaps {A : Finset ℕ} (free : FourFree A) (F : Finset Frame)
    (support : ∀ f ∈ F, Supported A f) : (continuedTurns F).card ≤ (collisions F).card := by
  classical
  let first (w : ((Frame × Frame) × Frame) × Frame) := w.1.1
  have inside : (continuedTurns F).image first ⊆ collisions F := by
    intro e he
    obtain ⟨⟨⟨⟨f,g⟩,h⟩,i⟩,hw,rfl⟩ := Finset.mem_image.mp he
    exact (mem_continued.mp hw).1
  have unique : Set.InjOn first (↑(continuedTurns F) : Set _) := by
    rintro ⟨⟨⟨f,g⟩,h⟩,i⟩ ha ⟨⟨⟨x,y⟩,z⟩,t⟩ hb eqn
    change (f,g) = (x,y) at eqn
    cases eqn
    obtain ⟨pair,hh,hi,gh,hiEdge,_⟩ := mem_continued.mp ha
    obtain ⟨_,hz,ht,gz,zt,_⟩ := mem_continued.mp hb
    have hg := (mem_collision.mp pair).2.1
    have same := unique_longer free (support _ hg) (support _ hh) (support _ hz)
      gh.2 gz.2 gh.1 gz.1
    subst z
    have sameLast := unique_longer free (support _ hh) (support _ hi) (support _ ht)
      hiEdge.2 zt.2 hiEdge.1 zt.1
    subst t
    rfl
  simpa only [Finset.card_image_of_injOn unique] using Finset.card_le_card inside

/-- Every overlap contributes at least (1 − p²)p⁴ in the resulting interval bound. -/
theorem interval_overlap_coefficient {N : ℕ} {A : Finset ℕ} (inside : A ⊆ Icc 1 N)
    (free : FourFree A) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ D ⊆ A, ThreeFree D ∧ p*A.card + (1-p^2)*p^4*(collisions (framesIn N A)).card ≤
        D.card + p^3*(framesIn N A).card := by
  have support (f : Frame) (h : f ∈ framesIn N A) : Supported A f := by
    obtain ⟨pair,mid,last⟩ := mem_filter.mp h
    obtain ⟨first,pos⟩ := mem_product.mp pair
    exact ⟨(mem_Icc.mp pos).1,insert_subset first (insert_subset mid (singleton_subset_iff.mpr last))⟩
  obtain ⟨D,sub,clean,bound⟩ := interval_continued_turn_bound inside free p hp hp1
  have count := continued_turns_le_overlaps free (framesIn N A) support
  have cost := mul_le_mul_of_nonneg_left (show ((continuedTurns (framesIn N A)).card : ℝ) ≤
    (collisions (framesIn N A)).card by exact_mod_cast count) (pow_nonneg hp 6)
  refine ⟨D,sub,clean,?_⟩
  calc
    _ = p*A.card+p^4*(collisions (framesIn N A)).card-p^6*(collisions (framesIn N A)).card := by ring
    _ ≤ _ := by linarith

end EventTripleOverlaps
