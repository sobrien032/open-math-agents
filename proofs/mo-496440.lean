import OMAStatements.S_mo_496440

namespace OMA.Mo496440Proof

open Set Finset OMA.S_mo_496440

/-!
We subdivide edges of the boundary of the cross-polytope in six coordinates.
Three stretches create many triangles between three blocks of vertices. A fourth
stretch along an edge with a small link adds many vertices and comparatively few
edges. Counting in dimensions at most two then gives the strict h-inequality.
-/

/-! ### Barycentric edge subdivision -/

private def split (G : SimpleGraph ℕ) (a b z : ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧
    if u = z then v = a ∨ v = b ∨ (G.Adj a v ∧ G.Adj b v)
    else if v = z then u = a ∨ u = b ∨ (G.Adj a u ∧ G.Adj b u)
    else G.Adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))
  symm := by
    constructor
    intro u v huv
    rcases huv with ⟨hne, huv⟩
    refine ⟨hne.symm, ?_⟩
    by_cases hu : u = z <;> by_cases hv : v = z <;>
      simp only [hu, hv, if_true, if_false] at huv ⊢
    · exact (hne (hu.trans hv.symm)).elim
    · exact huv
    · exact huv
    · exact ⟨huv.1.symm, by tauto⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma split_old {G : SimpleGraph ℕ} {a b z u v : ℕ}
    (hu : u ≠ z) (hv : v ≠ z) :
    (split G a b z).Adj u v ↔ G.Adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
  change (_ ∧ (if _ then _ else if _ then _ else _)) ↔ _
  simp only [hu, hv, if_false]
  exact ⟨And.right, fun h => ⟨h.1.ne, h⟩⟩

private lemma split_new {G : SimpleGraph ℕ} {a b z v : ℕ} (hv : v ≠ z) :
    (split G a b z).Adj z v ↔ v = a ∨ v = b ∨ (G.Adj a v ∧ G.Adj b v) := by
  change (_ ∧ (if _ then _ else _)) ↔ _
  simp [hv.symm]

private def bump (i : ℕ) (r : ℝ) : ℕ → ℝ := fun j => if j = i then r else 0

private lemma sum_bump {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) (r : ℝ) :
    (∑ j ∈ A, bump i r j) = r := by
  simp [bump, hi]

private lemma continuous_bump (i j : ℕ) {f : (ℕ → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (fun x => bump i (f x) j) := by
  by_cases h : j = i <;> simp [bump, h, hf, continuous_const]

private noncomputable def contract (a b z : ℕ) (y : ℕ → ℝ) : ℕ → ℝ :=
  fun v => y v + bump a (y z / 2) v + bump b (y z / 2) v - bump z (y z) v

private def refineWeights (a b z : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun v => x v - bump a (min (x a) (x b)) v - bump b (min (x a) (x b)) v +
    bump z (2 * min (x a) (x b)) v

private lemma contract_a (y : ℕ → ℝ) {a b z : ℕ}
    (hab : a ≠ b) (haz : a ≠ z) : contract a b z y a = y a + y z / 2 := by
  simp [contract, bump, hab, haz]

private lemma contract_b (y : ℕ → ℝ) {a b z : ℕ}
    (hab : a ≠ b) (hbz : b ≠ z) : contract a b z y b = y b + y z / 2 := by
  simp [contract, bump, hab.symm, hbz]

private lemma contract_z (y : ℕ → ℝ) {a b z : ℕ}
    (haz : a ≠ z) (hbz : b ≠ z) : contract a b z y z = 0 := by
  simp [contract, bump, haz.symm, hbz.symm]

private lemma contract_other (y : ℕ → ℝ) {a b z v : ℕ}
    (hva : v ≠ a) (hvb : v ≠ b) (hvz : v ≠ z) : contract a b z y v = y v := by
  simp [contract, bump, hva, hvb, hvz]

private lemma refine_a (x : ℕ → ℝ) {a b z : ℕ}
    (hab : a ≠ b) (haz : a ≠ z) :
    refineWeights a b z x a = x a - min (x a) (x b) := by
  simp [refineWeights, bump, hab, haz]

private lemma refine_b (x : ℕ → ℝ) {a b z : ℕ}
    (hab : a ≠ b) (hbz : b ≠ z) :
    refineWeights a b z x b = x b - min (x a) (x b) := by
  simp [refineWeights, bump, hab.symm, hbz]

private lemma refine_z (x : ℕ → ℝ) {a b z : ℕ}
    (haz : a ≠ z) (hbz : b ≠ z) (hx : x z = 0) :
    refineWeights a b z x z = 2 * min (x a) (x b) := by
  simp [refineWeights, bump, haz.symm, hbz.symm, hx]

private lemma refine_other (x : ℕ → ℝ) {a b z v : ℕ}
    (hva : v ≠ a) (hvb : v ≠ b) (hvz : v ≠ z) : refineWeights a b z x v = x v := by
  simp [refineWeights, bump, hva, hvb, hvz]

private lemma refine_mem {A : Finset ℕ} {G : SimpleGraph ℕ} {a b z : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hz : z ∉ A) (hab : G.Adj a b)
    {x : ℕ → ℝ} (hx : x ∈ carrier A G) :
    refineWeights a b z x ∈ carrier (insert z A) (split G a b z) := by
  have haz : a ≠ z := fun h => hz (h ▸ ha)
  have hbz : b ≠ z := fun h => hz (h ▸ hb)
  obtain ⟨hn, ho, hs, hc⟩ := hx
  have ea := refine_a (z := z) x hab.ne haz
  have eb := refine_b (z := z) x hab.ne hbz
  have ez := refine_z (a := a) (b := b) x haz hbz (ho z hz)
  have eother := @refine_other x a b z
  have mn : 0 ≤ min (x a) (x b) := le_min (hn a) (hn b)
  have before : ∀ v, v ≠ z → 0 < refineWeights a b z x v → 0 < x v := by
    intro v hv hp
    by_cases hva : v = a
    · subst v; rw [ea] at hp; linarith
    by_cases hvb : v = b
    · subst v; rw [eb] at hp; linarith
    rwa [eother hva hvb hv] at hp
  have exclusive : ¬ (0 < refineWeights a b z x a ∧ 0 < refineWeights a b z x b) := by
    rw [ea, eb]
    rcases le_total (x a) (x b) with h | h
    · rw [min_eq_left h, sub_self]; simp
    · rw [min_eq_right h, sub_self]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    by_cases h : v = a
    · subst v; rw [ea]; exact sub_nonneg.mpr (min_le_left ..)
    by_cases h' : v = b
    · subst v; rw [eb]; exact sub_nonneg.mpr (min_le_right ..)
    by_cases h'' : v = z
    · subst v; rw [ez]; positivity
    rw [eother h h' h'']; exact hn v
  · intro v hv
    have h : v ∉ A := fun h => hv (mem_insert_of_mem h)
    have hz' : v ≠ z := fun h => hv (h ▸ mem_insert_self z A)
    rw [eother (show v ≠ a from fun e => h (e.symm ▸ ha)) (show v ≠ b from fun e => h (e.symm ▸ hb)) hz', ho v h]
  · unfold refineWeights
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_insert hz, ho z hz, zero_add, hs,
      sum_bump (mem_insert_of_mem ha), sum_bump (mem_insert_of_mem hb), sum_bump (mem_insert_self z A)]
    ring
  · have new_adj : ∀ v, v ≠ z → 0 < refineWeights a b z x z →
        0 < refineWeights a b z x v → (split G a b z).Adj z v := by
      intro v hv hq hp
      rw [split_new hv]
      by_cases hva : v = a
      · exact Or.inl hva
      by_cases hvb : v = b
      · exact Or.inr (Or.inl hvb)
      rw [ez] at hq
      have hmin : 0 < min (x a) (x b) := by linarith
      exact Or.inr (Or.inr ⟨hc (lt_min_iff.mp hmin).1 (before v hv hp) (Ne.symm hva),
        hc (lt_min_iff.mp hmin).2 (before v hv hp) (Ne.symm hvb)⟩)
    intro u hu v hv huv
    by_cases huz : u = z
    · subst u; exact new_adj v huv.symm hu hv
    by_cases hvz : v = z
    · subst v; exact (new_adj u huz hv hu).symm
    rw [split_old huz hvz]
    refine ⟨hc (before u huz hu) (before v hvz hv) huv, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact exclusive ⟨hu, hv⟩
    · exact exclusive ⟨hv, hu⟩

private lemma contract_mem {A : Finset ℕ} {G : SimpleGraph ℕ} {a b z : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hz : z ∉ A) (hab : G.Adj a b)
    {y : ℕ → ℝ} (hy : y ∈ carrier (insert z A) (split G a b z)) :
    contract a b z y ∈ carrier A G := by
  have haz : a ≠ z := fun h => hz (h ▸ ha)
  have hbz : b ≠ z := fun h => hz (h ▸ hb)
  obtain ⟨hn, ho, hs, hc⟩ := hy
  have ea := contract_a y hab.ne haz
  have eb := contract_b y hab.ne hbz
  have ez := contract_z y haz hbz
  have eother := @contract_other y a b z
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    by_cases h : v = a
    · subst v; rw [ea]; exact add_nonneg (hn _) (div_nonneg (hn _) (by norm_num))
    by_cases h' : v = b
    · subst v; rw [eb]; exact add_nonneg (hn _) (div_nonneg (hn _) (by norm_num))
    by_cases h'' : v = z
    · subst v; rw [ez]
    rw [eother h h' h'']; exact hn v
  · intro v hv
    by_cases h : v = z
    · subst v; exact ez
    rw [eother (show v ≠ a from fun e => hv (e.symm ▸ ha)) (show v ≠ b from fun e => hv (e.symm ▸ hb)) h]
    exact ho v (by simpa [h] using hv)
  · unfold contract
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_bump ha, sum_bump hb]
    have ho' : (∑ j ∈ A, bump z (y z) j) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [bump, show j ≠ z from fun e => hz (e ▸ hj)]
    rw [ho', sub_zero, sum_insert hz] at *
    linarith
  · have existing : ∀ {u v}, u ≠ v → u ≠ z → v ≠ z → 0 < y u → 0 < y v → G.Adj u v :=
      fun h huv hvz hp hq => ((split_old huv hvz).mp (hc hp hq h)).1
    have cross : ∀ v, v ≠ a → v ≠ b → v ≠ z → 0 < y v → 0 < y z →
        G.Adj a v ∧ G.Adj b v := by
      intro v hva hvb hvz hp hq
      have hv := (split_new hvz).mp (hc hq hp hvz.symm)
      tauto
    have at_a : ∀ v, v ≠ a → v ≠ b → v ≠ z → 0 < y v →
        0 < contract a b z y a → G.Adj a v := by
      intro v hva hvb hvz hp hq
      by_cases h : 0 < y a
      · exact existing hva.symm haz hvz h hp
      · rw [ea] at hq
        exact (cross v hva hvb hvz hp (by linarith)).1
    have at_b : ∀ v, v ≠ a → v ≠ b → v ≠ z → 0 < y v →
        0 < contract a b z y b → G.Adj b v := by
      intro v hva hvb hvz hp hq
      by_cases h : 0 < y b
      · exact existing hvb.symm hbz hvz h hp
      · rw [eb] at hq
        exact (cross v hva hvb hvz hp (by linarith)).2
    intro u hu v hv huv
    change 0 < contract a b z y u at hu
    change 0 < contract a b z y v at hv
    have huz : u ≠ z := by rintro rfl; rw [ez] at hu; exact (lt_irrefl _ hu).elim
    have hvz : v ≠ z := by rintro rfl; rw [ez] at hv; exact (lt_irrefl _ hv).elim
    by_cases hua : u = a
    · subst u
      by_cases hvb : v = b
      · subst v; exact hab
      · rw [eother (Ne.symm huv) hvb hvz] at hv
        exact at_a v (Ne.symm huv) hvb hvz hv hu
    by_cases hub : u = b
    · subst u
      by_cases hva : v = a
      · subst v; exact hab.symm
      · rw [eother hva (Ne.symm huv) hvz] at hv
        exact at_b v hva (Ne.symm huv) hvz hv hu
    rw [eother hua hub huz] at hu
    by_cases hva : v = a
    · subst v; exact (at_a u hua hub huz hu hv).symm
    by_cases hvb : v = b
    · subst v; exact (at_b u hua hub huz hu hv).symm
    rw [eother hva hvb hvz] at hv
    exact existing huv huz hvz hu hv

private noncomputable def splitHomeo {A : Finset ℕ} {G : SimpleGraph ℕ} {a b z : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hz : z ∉ A) (hab : G.Adj a b) :
    Realization A G ≃ₜ Realization (insert z A) (split G a b z) where
  toFun x := ⟨_, refine_mem ha hb hz hab x.2⟩
  invFun y := ⟨_, contract_mem ha hb hz hab y.2⟩
  left_inv := by
    intro x
    have haz : a ≠ z := fun h => hz (h ▸ ha)
    have hbz : b ≠ z := fun h => hz (h ▸ hb)
    have h0 := x.2.2.1 z hz
    apply Subtype.ext
    funext v
    change contract a b z (refineWeights a b z x.1) v = x.1 v
    by_cases hva : v = a
    · subst v; rw [contract_a _ hab.ne haz, refine_a _ hab.ne haz, refine_z _ haz hbz h0]; ring
    by_cases hvb : v = b
    · subst v; rw [contract_b _ hab.ne hbz, refine_b _ hab.ne hbz, refine_z _ haz hbz h0]; ring
    by_cases hvz : v = z
    · subst v; rw [contract_z _ haz hbz, h0]
    rw [contract_other _ hva hvb hvz, refine_other _ hva hvb hvz]
  right_inv := by
    intro y
    have haz : a ≠ z := fun h => hz (h ▸ ha)
    have hbz : b ≠ z := fun h => hz (h ▸ hb)
    have hzero : min (y.1 a) (y.1 b) = 0 := by
      have hnot : ¬ (0 < y.1 a ∧ 0 < y.1 b) := by
        intro hp
        have h := y.2.2.2.2 hp.1 hp.2 hab.ne
        exact ((split_old haz hbz).mp h).2 (Or.inl ⟨rfl, rfl⟩)
      push Not at hnot
      rcases le_or_gt (y.1 a) 0 with h | h
      · rw [le_antisymm h (y.2.1 a), min_eq_left (y.2.1 b)]
      · rw [le_antisymm (hnot h) (y.2.1 b), min_eq_right (y.2.1 a)]
    have hmin : min (contract a b z y.1 a) (contract a b z y.1 b) = y.1 z / 2 := by
      rw [contract_a _ hab.ne haz, contract_b _ hab.ne hbz, min_add_add_right, hzero, zero_add]
    apply Subtype.ext
    funext v
    change refineWeights a b z (contract a b z y.1) v = y.1 v
    by_cases hva : v = a
    · subst v; rw [refine_a _ hab.ne haz, hmin, contract_a _ hab.ne haz]; ring
    by_cases hvb : v = b
    · subst v; rw [refine_b _ hab.ne hbz, hmin, contract_b _ hab.ne hbz]; ring
    by_cases hvz : v = z
    · subst v; rw [refine_z _ haz hbz (contract_z _ haz hbz), hmin]; ring
    rw [refine_other _ hva hvb hvz, contract_other _ hva hvb hvz]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have H : Continuous (refineWeights a b z) := by
      apply continuous_pi
      intro v
      have h : Continuous (fun x : ℕ → ℝ => min (x a) (x b)) :=
        (continuous_apply a).min (continuous_apply b)
      exact (((continuous_apply v).sub (continuous_bump a v h)).sub
        (continuous_bump b v h)).add (continuous_bump z v (continuous_const.mul h))
    exact H.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    have H : Continuous (contract a b z) := by
      apply continuous_pi
      intro v
      have h : Continuous (fun x : ℕ → ℝ => x z / 2) := (continuous_apply z).div_const 2
      exact (((continuous_apply v).add (continuous_bump a v h)).add
        (continuous_bump b v h)).sub (continuous_bump z v (continuous_apply z))
    exact H.comp continuous_subtype_val

/-! ### Coordinate homeomorphism for the cross-polytope boundary -/

private def cross : SimpleGraph ℕ where
  Adj i j := i / 2 ≠ j / 2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private noncomputable def mass (y : Fin 6 → ℝ) : ℝ := ∑ i, |y i|

private abbrev AbsSphere := {y : Fin 6 → ℝ // mass y = 1}

private noncomputable def signedWeights (x : ℕ → ℝ) (i : Fin 6) : ℝ :=
  x (2 * i.val) - x (2 * i.val + 1)

private noncomputable def unsignedWeights (y : Fin 6 → ℝ) (j : ℕ) : ℝ :=
  if h : j / 2 < 6 then
    if j % 2 = 0 then max (y ⟨j / 2, h⟩) 0 else max (-y ⟨j / 2, h⟩) 0
  else 0

private lemma unsigned_even (y : Fin 6 → ℝ) (i : Fin 6) :
    unsignedWeights y (2 * i.val) = max (y i) 0 := by
  have he : (2 * i.val) / 2 = i.val := by omega
  have hm : (2 * i.val) % 2 = 0 := by omega
  simp [unsignedWeights, he, i.isLt]

private lemma unsigned_odd (y : Fin 6 → ℝ) (i : Fin 6) :
    unsignedWeights y (2 * i.val + 1) = max (-y i) 0 := by
  have he : (2 * i.val + 1) / 2 = i.val := by omega
  simp [unsignedWeights, he, i.isLt]

private lemma sum_pairs (x : ℕ → ℝ) :
    (∑ v ∈ range 12, x v) = ∑ i : Fin 6, (x (2 * i.val) + x (2 * i.val + 1)) := by
  norm_num [Finset.sum_range_succ, Fin.sum_univ_succ]
  ring

private lemma cross_pair_zero {x : ℕ → ℝ} (hx : x ∈ carrier (range 12) cross)
    (i : Fin 6) : x (2 * i.val) = 0 ∨ x (2 * i.val + 1) = 0 := by
  by_contra! h
  have ha : 0 < x (2 * i.val) := lt_of_le_of_ne (hx.1 _) (Ne.symm h.1)
  have hb : 0 < x (2 * i.val + 1) := lt_of_le_of_ne (hx.1 _) (Ne.symm h.2)
  have H := hx.2.2.2 ha hb (show 2 * i.val ≠ 2 * i.val + 1 by omega)
  change (2 * i.val) / 2 ≠ (2 * i.val + 1) / 2 at H
  omega

private lemma signed_mem {x : ℕ → ℝ} (hx : x ∈ carrier (range 12) cross) :
    mass (signedWeights x) = 1 := by
  rw [← hx.2.2.1, sum_pairs]
  apply sum_congr rfl
  intro i _
  rcases cross_pair_zero hx i with h | h
  · simp [signedWeights, h, abs_of_nonneg (hx.1 _)]
  · simp [signedWeights, h, abs_of_nonneg (hx.1 _)]

private lemma unsigned_mem {y : Fin 6 → ℝ} (hy : mass y = 1) :
    unsignedWeights y ∈ carrier (range 12) cross := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    unfold unsignedWeights
    split
    · split <;> exact le_max_right _ _
    · exact le_rfl
  · intro j hj
    have h : ¬ j / 2 < 6 := by simp only [Finset.mem_range] at hj; omega
    simp [unsignedWeights, h]
  · rw [← hy, sum_pairs]
    apply sum_congr rfl
    intro i _
    rw [unsigned_even, unsigned_odd]
    rcases le_total 0 (y i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
  · intro u hu v hv huv hq
    change u / 2 = v / 2 at hq
    change 0 < unsignedWeights y u at hu
    change 0 < unsignedWeights y v at hv
    simp only [unsignedWeights, hq] at hu hv
    split at hu
    next h =>
      simp only [dif_pos h] at hv
      by_cases hm : u % 2 = 0
      · have hm' : v % 2 ≠ 0 := by omega
        simp [hm, hm'] at hu hv
        linarith
      · have hm' : v % 2 = 0 := by omega
        simp [hm, hm'] at hu hv
        linarith
    next h => simp at hu

private noncomputable def crossAbsHomeo : Realization (range 12) cross ≃ₜ AbsSphere where
  toFun x := ⟨signedWeights x.1, signed_mem x.2⟩
  invFun y := ⟨unsignedWeights y.1, unsigned_mem y.2⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext j
    change unsignedWeights (signedWeights x.1) j = x.1 j
    by_cases hj : j / 2 < 6
    · let i : Fin 6 := ⟨j / 2, hj⟩
      by_cases hj' : j % 2 = 0
      · have he : j = 2 * i.val := by dsimp [i]; omega
        rw [he, unsigned_even]
        rcases cross_pair_zero x.2 i with h | h
        · simp [signedWeights, h, max_eq_right (show -x.1 (2 * i.val + 1) ≤ 0 by
            have := x.2.1 (2 * i.val + 1)
            linarith)]
        · simp [signedWeights, h, max_eq_left (x.2.1 _)]
      · have he : j = 2 * i.val + 1 := by dsimp [i]; omega
        rw [he, unsigned_odd]
        rcases cross_pair_zero x.2 i with h | h
        · simp [signedWeights, h, max_eq_left (x.2.1 _)]
        · simp [signedWeights, h, max_eq_right (show -x.1 (2 * i.val) ≤ 0 by
            have := x.2.1 (2 * i.val)
            linarith)]
    · rw [show unsignedWeights (signedWeights x.1) j = 0 from dif_neg hj]
      exact (x.2.2.1 j (by simp only [Finset.mem_range]; omega)).symm
  right_inv := by
    intro y
    apply Subtype.ext
    funext i
    change unsignedWeights y.1 (2 * i.val) - unsignedWeights y.1 (2 * i.val + 1) = y.1 i
    rw [unsigned_even, unsigned_odd]
    rcases le_total 0 (y.1 i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have H : Continuous signedWeights := by
      apply continuous_pi
      intro i
      exact (continuous_apply (2 * i.val)).sub (continuous_apply (2 * i.val + 1))
    exact H.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    have H : Continuous unsignedWeights := by
      apply continuous_pi
      intro i
      unfold unsignedWeights
      split
      · split
        · exact (continuous_apply _).max continuous_const
        · exact ((continuous_apply _).neg).max continuous_const
      · exact continuous_const
    exact H.comp continuous_subtype_val

private abbrev E6 := EuclideanSpace ℝ (Fin 6)
private abbrev Sphere5 := ↥(Metric.sphere (0 : E6) 1)

private lemma mass_smul (r : ℝ) (y : Fin 6 → ℝ) : mass (r • y) = |r| * mass y := by
  simp [mass, Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum]

private lemma mass_pos {y : Fin 6 → ℝ} (h : y ≠ 0) : 0 < mass y := by
  have hn : 0 ≤ mass y := sum_nonneg (fun _ _ => abs_nonneg _)
  refine lt_of_le_of_ne hn (Ne.symm ?_)
  intro h0
  apply h
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (y j))).mp h0 i
    (mem_univ i)
  exact abs_eq_zero.mp hi

private noncomputable def radialOut (y : Fin 6 → ℝ) : E6 :=
  ‖(WithLp.toLp 2 y : E6)‖⁻¹ • WithLp.toLp 2 y

private noncomputable def radialIn (y : E6) : Fin 6 → ℝ :=
  (mass (WithLp.ofLp y))⁻¹ • WithLp.ofLp y

private lemma toLp_nonzero {y : Fin 6 → ℝ} (hy : mass y = 1) :
    (WithLp.toLp 2 y : E6) ≠ 0 := by
  intro h
  have h0 : y = 0 := by simpa using congrArg WithLp.ofLp h
  simp [h0, mass] at hy

private lemma sphere_norm (y : Sphere5) : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2

private lemma sphere_mass_pos (y : Sphere5) : 0 < mass (WithLp.ofLp y.1) := by
  apply mass_pos
  intro h
  have h0 : y.1 = 0 := by simpa using congrArg (WithLp.toLp 2) h
  have h1 := sphere_norm y
  simp [h0] at h1

private noncomputable def absSphereHomeo : AbsSphere ≃ₜ Sphere5 where
  toFun y := ⟨radialOut y.1, mem_sphere_zero_iff_norm.mpr (by
    have hn := norm_pos_iff.mpr (toLp_nonzero y.2)
    rw [radialOut, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne'])⟩
  invFun y := ⟨radialIn y.1, by
    have hm := sphere_mass_pos y
    rw [radialIn, mass_smul, abs_of_pos (inv_pos.mpr hm), inv_mul_cancel₀ hm.ne']⟩
  left_inv := by
    intro y
    apply Subtype.ext
    have hn := norm_pos_iff.mpr (toLp_nonzero y.2)
    change radialIn (radialOut y.1) = y.1
    rw [radialIn, radialOut, WithLp.ofLp_smul, WithLp.ofLp_toLp, mass_smul,
      abs_of_pos (inv_pos.mpr hn), y.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  right_inv := by
    intro y
    apply Subtype.ext
    have hm := sphere_mass_pos y
    change radialOut (radialIn y.1) = y.1
    rw [radialOut, radialIn, WithLp.toLp_smul, WithLp.toLp_ofLp, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hm), sphere_norm y, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ hm.ne', one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun y : AbsSphere => ‖(WithLp.toLp 2 y.1 : E6)‖⁻¹ •
      (WithLp.toLp 2 y.1 : E6))
    have hc : Continuous (fun y : AbsSphere => (WithLp.toLp 2 y.1 : E6)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℝ)).comp continuous_subtype_val
    exact (hc.norm.inv₀ (fun y => norm_ne_zero_iff.mpr (toLp_nonzero y.2))).smul hc
  continuous_invFun := by
    apply Continuous.subtype_mk
    change Continuous (fun y : Sphere5 => (mass (WithLp.ofLp y.1))⁻¹ • WithLp.ofLp y.1)
    have hc : Continuous (fun y : Sphere5 => (WithLp.ofLp y.1 : Fin 6 → ℝ)) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin 6 => ℝ)).comp continuous_subtype_val
    have hm : Continuous mass :=
      continuous_finsetSum _ (fun i _ => (continuous_apply i).abs)
    exact ((hm.comp hc).inv₀ (fun y => (sphere_mass_pos y).ne')).smul hc

private noncomputable def baseHomeo : Realization (range 12) cross ≃ₜ Sphere5 :=
  crossAbsHomeo.trans absSphereHomeo

private lemma split_keep {G : SimpleGraph ℕ} {a b z u v : ℕ}
    (hu : u ≠ z) (hv : v ≠ z)
    (h : (u ≠ a ∧ u ≠ b) ∨ (v ≠ a ∧ v ≠ b)) :
    (split G a b z).Adj u v ↔ G.Adj u v := by
  rw [split_old hu hv]
  tauto

/-! ### Maximum face size under subdivision -/

private lemma max_of_cliques {A : Finset ℕ} {G : SimpleGraph ℕ} {D : ℕ}
    (hbound : ∀ s ⊆ A, G.IsClique (s : Set ℕ) → s.card ≤ D)
    (hsize : ∃ s ⊆ A, G.IsClique (s : Set ℕ) ∧ s.card = D) :
    maxFaceCard A G = D := by
  classical
  unfold maxFaceCard
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro s hs
    rw [mem_filter, Finset.mem_powerset] at hs
    exact hbound s hs.1 hs.2
  · obtain ⟨s, hs, hcl, rfl⟩ := hsize
    exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hcl⟩)

private lemma max_spec {A : Finset ℕ} {G : SimpleGraph ℕ} :
    (∀ s ⊆ A, G.IsClique (s : Set ℕ) → s.card ≤ maxFaceCard A G) ∧
    ∃ s ⊆ A, G.IsClique (s : Set ℕ) ∧ s.card = maxFaceCard A G := by
  classical
  let C := A.powerset.filter fun (s : Finset ℕ) => G.IsClique (s : Set ℕ)
  change (∀ s ⊆ A, G.IsClique (s : Set ℕ) → s.card ≤ C.sup Finset.card) ∧
    ∃ s ⊆ A, G.IsClique (s : Set ℕ) ∧ s.card = C.sup Finset.card
  have h0 : ∅ ∈ C := by simp [C]
  refine ⟨fun s hs hc => Finset.le_sup (f := Finset.card)
    (mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hc⟩), ?_⟩
  obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup C ⟨_, h0⟩ Finset.card
  rw [mem_filter, Finset.mem_powerset] at hs
  exact ⟨s, hs.1, hs.2, he.symm⟩

private lemma old_clique_of_new {A : Finset ℕ} {G : SimpleGraph ℕ} {a b z : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hz : z ∉ A) (hab : G.Adj a b)
    {s : Finset ℕ} (hs : s ⊆ insert z A) (hc : (split G a b z).IsClique (s : Set ℕ)) :
    ∃ t ⊆ A, G.IsClique (t : Set ℕ) ∧ t.card = s.card := by
  have restrict (t : Finset ℕ) (ht : t ⊆ s) (hzt : z ∉ t) :
      t ⊆ A ∧ G.IsClique (t : Set ℕ) := by
    have ne_z : ∀ x ∈ t, x ≠ z := fun _ hx e => hzt (e ▸ hx)
    exact ⟨fun x hx => (mem_insert.mp (hs (ht hx))).resolve_left (ne_z x hx),
      fun _ hu _ hv huv => ((split_old (ne_z _ hu) (ne_z _ hv)).mp
        (hc (ht hu) (ht hv) huv)).1⟩
  by_cases hzs : z ∈ s
  · let t := s.erase z
    have hzt : z ∉ t := notMem_erase _ _
    have ⟨htA, htC⟩ := restrict t (erase_subset _ _) hzt
    have haz : a ≠ z := fun e => hz (e ▸ ha)
    have hbz : b ≠ z := fun e => hz (e ▸ hb)
    have both : ¬(a ∈ t ∧ b ∈ t) := by
      intro h
      exact ((split_old haz hbz).mp
        (hc (erase_subset _ _ h.1) (erase_subset _ _ h.2) hab.ne)).2 (Or.inl ⟨rfl, rfl⟩)
    have from_z : ∀ v ∈ t, v = a ∨ v = b ∨ (G.Adj a v ∧ G.Adj b v) := by
      intro v hv
      have hvz := (mem_erase.mp hv).1
      exact (split_new hvz).mp (hc hzs (erase_subset _ _ hv) (Ne.symm hvz))
    have size (p : ℕ) (hp : p ∉ t) : (insert p t).card = s.card := by
      rw [card_insert_of_notMem hp, ← card_insert_of_notMem hzt, insert_erase hzs]
    by_cases hat : a ∈ t
    · have hbt : b ∉ t := fun h => both ⟨hat, h⟩
      refine ⟨insert b t, insert_subset_iff.mpr ⟨hb, htA⟩, ?_, size b hbt⟩
      rw [Finset.coe_insert]
      apply htC.insert
      intro v hv _
      rcases from_z v hv with h | h | h
      · rw [h]; exact hab.symm
      · exact (hbt (h ▸ hv)).elim
      · exact h.2
    · refine ⟨insert a t, insert_subset_iff.mpr ⟨ha, htA⟩, ?_, size a hat⟩
      rw [Finset.coe_insert]
      apply htC.insert
      intro v hv _
      rcases from_z v hv with h | h | h
      · exact (hat (h ▸ hv)).elim
      · rw [h]; exact hab
      · exact h.1
  · have h := restrict s Finset.Subset.rfl hzs
    exact ⟨s, h.1, h.2, rfl⟩

private lemma new_clique_of_old {A : Finset ℕ} {G : SimpleGraph ℕ} {a b z : ℕ}
    (hz : z ∉ A) (hab : G.Adj a b)
    {s : Finset ℕ} (hs : s ⊆ A) (hc : G.IsClique (s : Set ℕ)) :
    ∃ t ⊆ insert z A, (split G a b z).IsClique (t : Set ℕ) ∧ t.card = s.card := by
  have no_z : ∀ x ∈ s, x ≠ z := fun _ hx e => hz (e ▸ hs hx)
  have keep (t : Finset ℕ) (ht : t ⊆ s) (hn : ¬(a ∈ t ∧ b ∈ t)) :
      (split G a b z).IsClique (t : Set ℕ) := by
    intro u hu v hv huv
    apply (split_old (no_z u (ht hu)) (no_z v (ht hv))).mpr
    refine ⟨hc (ht hu) (ht hv) huv, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hn ⟨hu, hv⟩
    · exact hn ⟨hv, hu⟩
  by_cases h : a ∈ s ∧ b ∈ s
  · let t := s.erase b
    have ht : t ⊆ s := erase_subset _ _
    have hzt : z ∉ t := fun h => no_z z (ht h) rfl
    refine ⟨insert z t, insert_subset_iff.mpr ⟨mem_insert_self _ _,
      fun v hv => mem_insert_of_mem (hs (ht hv))⟩, ?_, ?_⟩
    · rw [Finset.coe_insert]
      apply (keep t ht (fun h => notMem_erase _ _ h.2)).insert
      intro v hv _
      apply (split_new (no_z v (ht hv))).mpr
      by_cases hv' : v = a
      · exact Or.inl hv'
      · exact Or.inr (Or.inr ⟨hc h.1 (ht hv) (Ne.symm hv'),
          hc h.2 (ht hv) (Ne.symm (mem_erase.mp hv).1)⟩)
    · rw [card_insert_of_notMem hzt, ← card_insert_of_notMem (notMem_erase b s),
        insert_erase h.2]
  · exact ⟨s, fun _ hv => mem_insert_of_mem (hs hv), keep s Finset.Subset.rfl h, rfl⟩

private lemma split_maxFaceCard {A : Finset ℕ} {G : SimpleGraph ℕ} {a b z : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hz : z ∉ A) (hab : G.Adj a b) :
    maxFaceCard (insert z A) (split G a b z) = maxFaceCard A G := by
  obtain ⟨hmax, s, hs, hc, he⟩ := max_spec (A := A) (G := G)
  refine max_of_cliques (fun t ht htc => ?_) ?_
  · obtain ⟨u, hu, huc, heq⟩ := old_clique_of_new ha hb hz hab ht htc
    rw [← heq]
    exact hmax u hu huc
  · obtain ⟨t, ht, htc, hsize⟩ := new_clique_of_old hz hab hs hc
    exact ⟨t, ht, htc, hsize.trans he⟩

private lemma cross_maxFaceCard : maxFaceCard (range 12) cross = 6 := by
  refine max_of_cliques (fun s hs hc => ?_) ?_
  · apply card_le_card_of_injOn (fun v => v / 2) (t := range 6)
    · intro v hv
      have hv' := Finset.mem_range.mp (hs hv)
      change v / 2 ∈ range 6
      exact Finset.mem_range.mpr (by omega)
    · intro u hu v hv he
      by_contra huv
      exact hc hu hv huv he
  · let s := (range 6).image (fun v => 2 * v)
    have hinj : Function.Injective (fun v : ℕ => 2 * v) := by
      intro x y h
      change 2 * x = 2 * y at h
      omega
    refine ⟨s, ?_, ?_, by simp [s, Finset.card_image_of_injective _ hinj]⟩
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have hu' := Finset.mem_range.mp hu
      exact Finset.mem_range.mpr (by omega)
    · intro u hu v hv huv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
      change (2 * x) / 2 ≠ (2 * y) / 2
      omega

/-! ### The three growing blocks and the protected edge -/

private structure State where
  verts : Finset ℕ
  graph : SimpleGraph ℕ
  sphere : Nonempty (Realization verts graph ≃ₜ Sphere5)
  dimension : maxFaceCard verts graph = 6

private def cut (S : State) (a b z : ℕ) (ha : a ∈ S.verts) (hb : b ∈ S.verts)
    (hz : z ∉ S.verts) (hab : S.graph.Adj a b) : State where
  verts := insert z S.verts
  graph := split S.graph a b z
  sphere := S.sphere.map fun h => (splitHomeo ha hb hz hab).symm.trans h
  dimension := (split_maxFaceCard ha hb hz hab).trans S.dimension

private def fresh (A : Finset ℕ) : ℕ := A.sup id + 1

private lemma fresh_not_mem (A : Finset ℕ) : fresh A ∉ A := by
  intro h
  have he : fresh A ≤ A.sup id := Finset.le_sup (f := id) h
  unfold fresh at he
  omega

private instance (G : SimpleGraph ℕ) [DecidableRel G.Adj] (a b z : ℕ) :
    DecidableRel (split G a b z).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧
    if u = z then v = a ∨ v = b ∨ (G.Adj a v ∧ G.Adj b v)
    else if v = z then u = a ∨ u = b ∨ (G.Adj a u ∧ G.Adj b u)
    else G.Adj u v ∧ ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))))

private instance : DecidableRel cross.Adj :=
  fun u v => inferInstanceAs (Decidable (u / 2 ≠ v / 2))

private abbrev prepGraph := split (split cross 0 4 12) 12 8 13

private def prepared : State :=
  let start : State := ⟨range 12, cross, ⟨baseHomeo⟩, cross_maxFaceCard⟩
  let first := cut start 0 4 12 (by decide) (by decide) (by decide) (by decide)
  cut first 12 8 13 (by decide) (by decide) (by decide)
    (show (split cross 0 4 12).Adj 12 8 by decide)

private lemma prepared_verts : prepared.verts = range 14 := by
  change insert 13 (insert 12 (range 12)) = range 14
  decide

private def anchor (i : Fin 3) : ℕ := 4 * i.val + 1

private structure Assembly where
  state : State
  block : Fin 3 → Finset ℕ
  tip : Fin 3 → ℕ
  contained : ∀ i, block i ⊆ state.verts
  anchor_mem : ∀ i, anchor i ∈ block i
  tip_mem : ∀ i, tip i ∈ block i
  active_edge : ∀ i, state.graph.Adj (anchor i) (tip i)
  joined : ∀ i j, i ≠ j → ∀ x ∈ block i, ∀ y ∈ block j, state.graph.Adj x y
  lacks12 : ∀ i, 12 ∉ block i
  lacks13 : ∀ i, 13 ∉ block i
  obstructed : ∀ i, ¬state.graph.Adj (anchor i) 13
  mark12 : 12 ∈ state.verts
  mark13 : 13 ∈ state.verts
  marked_edge : state.graph.Adj 12 13
  small_link : ∀ x ∈ state.verts, state.graph.Adj 12 x → state.graph.Adj 13 x → x < 14

private lemma Assembly.apart (P : Assembly) {i j : Fin 3} (hij : i ≠ j)
    {x : ℕ} (hx : x ∈ P.block j) : x ∉ P.block i :=
  fun h => (P.joined i j hij x h x hx).ne rfl

private def initBlock (i : Fin 3) : Finset ℕ := {anchor i, 4 * i.val + 2}

private def init : Assembly where
  state := prepared
  block := initBlock
  tip := fun i => 4 * i.val + 2
  contained := by
    intro i
    rw [prepared_verts]
    fin_cases i <;> decide
  anchor_mem i := by simp [initBlock]
  tip_mem i := by simp [initBlock]
  active_edge := by
    intro i
    change prepGraph.Adj _ _
    fin_cases i <;> decide
  joined := by
    intro i j
    change i ≠ j → ∀ x ∈ initBlock i, ∀ y ∈ initBlock j, prepGraph.Adj x y
    fin_cases i <;> fin_cases j <;> decide
  lacks12 := by intro i; fin_cases i <;> decide
  lacks13 := by intro i; fin_cases i <;> decide
  obstructed := by
    intro i
    change ¬prepGraph.Adj _ 13
    fin_cases i <;> decide
  mark12 := by rw [prepared_verts]; decide
  mark13 := by rw [prepared_verts]; decide
  marked_edge := (show prepGraph.Adj 12 13 by decide)
  small_link := by
    intro x hx _ _
    rwa [prepared_verts, Finset.mem_range] at hx

private def inflate (P : Assembly) (i : Fin 3) : Assembly := by
  let S := P.state
  let z := fresh S.verts
  let a := anchor i
  let b := P.tip i
  have ha := P.contained i (P.anchor_mem i)
  have hb := P.contained i (P.tip_mem i)
  have hz : z ∉ S.verts := fresh_not_mem _
  have ne_z : ∀ v ∈ S.verts, v ≠ z := fun _ hv e => hz (e ▸ hv)
  let Q := cut S a b z ha hb hz (P.active_edge i)
  let B : Fin 3 → Finset ℕ := fun j => if j = i then insert z (P.block j) else P.block j
  let t : Fin 3 → ℕ := fun j => if j = i then z else P.tip j
  have start12 : 12 ≠ z := ne_z 12 P.mark12
  have start13 : 13 ≠ z := ne_z 13 P.mark13
  have off12 : 12 ≠ a ∧ 12 ≠ b :=
    ⟨fun e => P.lacks12 i (e.symm ▸ P.anchor_mem i),
      fun e => P.lacks12 i (e.symm ▸ P.tip_mem i)⟩
  have off13 : 13 ≠ a ∧ 13 ≠ b :=
    ⟨fun e => P.lacks13 i (e.symm ▸ P.anchor_mem i),
      fun e => P.lacks13 i (e.symm ▸ P.tip_mem i)⟩
  have preserve : ∀ x ∈ S.verts, ∀ y ∈ S.verts,
      (x ≠ a ∧ x ≠ b) ∨ (y ≠ a ∧ y ≠ b) → (Q.graph.Adj x y ↔ S.graph.Adj x y) :=
    fun x hx y hy h => split_keep (ne_z x hx) (ne_z y hy) h
  have other : ∀ j, j ≠ i → ∀ v ∈ P.block j, v ≠ a ∧ v ≠ b := by
    intro j hji v hv
    have H := P.apart hji.symm hv
    exact ⟨fun e => H (e.symm ▸ P.anchor_mem i), fun e => H (e.symm ▸ P.tip_mem i)⟩
  have joinedOne : ∀ j, j ≠ i → ∀ x ∈ insert z (P.block i), ∀ y ∈ P.block j,
      Q.graph.Adj x y := by
    intro j hji x hx y hy
    have hy' := P.contained j hy
    rcases mem_insert.mp hx with rfl | hx
    · exact (split_new (ne_z y hy')).mpr (Or.inr (Or.inr
        ⟨P.joined i j hji.symm a (P.anchor_mem i) y hy,
          P.joined i j hji.symm b (P.tip_mem i) y hy⟩))
    · exact (preserve x (P.contained i hx) y hy' (Or.inr (other j hji y hy))).mpr
        (P.joined i j hji.symm x hx y hy)
  refine ⟨Q, B, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    mem_insert_of_mem P.mark12, mem_insert_of_mem P.mark13, ?_, ?_⟩
  · intro j v hv
    change v ∈ insert z S.verts
    by_cases h : j = i
    · have hh : v ∈ insert z (P.block j) := by simpa only [B, h, if_true] using hv
      exact mem_insert.mpr ((mem_insert.mp hh).imp_right (fun h => P.contained j h))
    · exact mem_insert_of_mem (P.contained j (by simpa [B, h] using hv))
  · intro j
    by_cases h : j = i <;> simp [B, h, P.anchor_mem]
  · intro j
    by_cases h : j = i <;> simp [B, t, h, P.tip_mem]
  · intro j
    by_cases h : j = i
    · subst j
      rw [show t i = z by simp [t]]
      change (split S.graph a b z).Adj a z
      exact ((split_new (ne_z a ha)).mpr (Or.inl rfl)).symm
    · rw [show t j = P.tip j by simp [t, h]]
      exact (preserve _ (P.contained j (P.anchor_mem j)) _ (P.contained j (P.tip_mem j))
        (Or.inl (other j h _ (P.anchor_mem j)))).mpr (P.active_edge j)
  · intro j k hjk x hx y hy
    by_cases hj : j = i
    · subst j
      simp only [B, if_pos rfl, if_neg hjk.symm] at hx hy
      exact joinedOne k hjk.symm x hx y hy
    by_cases hk : k = i
    · subst k
      simp only [B, if_neg hj, if_pos rfl] at hx hy
      exact (joinedOne j hj y hy x hx).symm
    simp [B, hj, hk] at hx hy
    exact (preserve x (P.contained j hx) y (P.contained k hy)
      (Or.inl (other j hj x hx))).mpr (P.joined j k hjk x hx y hy)
  · intro j
    by_cases h : j = i <;> simp [B, h, start12, P.lacks12]
  · intro j
    by_cases h : j = i <;> simp [B, h, start13, P.lacks13]
  · intro j
    rw [preserve _ (P.contained j (P.anchor_mem j)) 13 P.mark13 (Or.inr off13)]
    exact P.obstructed j
  · exact (preserve 12 P.mark12 13 P.mark13 (Or.inr off13)).mpr P.marked_edge
  · intro x hx h12 h13
    change x ∈ insert z S.verts at hx
    rcases mem_insert.mp hx with rfl | hx
    · have h := (split_new start13).mp h13.symm
      exact (h.elim off13.1 (fun h' => h'.elim off13.2 (fun hh => P.obstructed i hh.1))).elim
    · exact P.small_link x hx ((preserve 12 P.mark12 x hx (Or.inl off12)).mp h12)
        ((preserve 13 P.mark13 x hx (Or.inl off13)).mp h13)

private lemma inflate_verts (P : Assembly) (i : Fin 3) :
    (inflate P i).state.verts.card = P.state.verts.card + 1 := by
  change (insert (fresh P.state.verts) P.state.verts).card = _
  exact card_insert_of_notMem (fresh_not_mem _)

private lemma inflate_block (P : Assembly) (i j : Fin 3) :
    ((inflate P i).block j).card = (P.block j).card + (if j = i then 1 else 0) := by
  change (if j = i then insert (fresh P.state.verts) (P.block j) else P.block j).card = _
  by_cases h : j = i
  · simp [h, card_insert_of_notMem (show fresh P.state.verts ∉ P.block i from
      fun hv => fresh_not_mem _ (P.contained i hv))]
  · simp [h]

private def grow : ℕ → Assembly
  | 0 => init
  | n + 1 => inflate (inflate (inflate (grow n) 0) 1) 2

private lemma grow_verts (n : ℕ) : (grow n).state.verts.card = 14 + 3 * n := by
  induction n with
  | zero => change prepared.verts.card = _; rw [prepared_verts]; decide
  | succ n ih => simp only [grow, inflate_verts, ih]; omega

private lemma grow_block (n : ℕ) (i : Fin 3) : ((grow n).block i).card = n + 2 := by
  induction n with
  | zero =>
    change (initBlock i).card = _
    fin_cases i <;> decide
  | succ n ih =>
    simp only [grow, inflate_block, ih]
    fin_cases i <;> norm_num [Fin.ext_iff]

/-! ### Face counts for the final stretch -/

private lemma mem_faces {A : Finset ℕ} {G : SimpleGraph ℕ} {k : ℕ} {s : Finset ℕ} :
    s ∈ faces A G k ↔ (s ⊆ A ∧ s.card = k) ∧ G.IsClique (s : Set ℕ) := by
  classical
  rw [faces, mem_filter, mem_powersetCard]

private lemma faces_zero (A : Finset ℕ) (G : SimpleGraph ℕ) :
    (faces A G 0).card = 1 := by
  have he : faces A G 0 = {∅} := by
    ext s
    simp only [mem_faces, card_eq_zero, Finset.mem_singleton]
    constructor
    · exact fun h => h.1.2
    · rintro rfl
      exact ⟨⟨empty_subset _, rfl⟩, by simp⟩
  rw [he, Finset.card_singleton]

private lemma faces_one (A : Finset ℕ) (G : SimpleGraph ℕ) :
    (faces A G 1).card = A.card := by
  have he : faces A G 1 = A.image (fun i => {i}) := by
    ext s
    rw [mem_faces, Finset.mem_image]
    constructor
    · rintro ⟨⟨hs, hsz⟩, _⟩
      obtain ⟨i, rfl⟩ := card_eq_one.mp hsz
      exact ⟨i, hs (mem_singleton_self i), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨singleton_subset_iff.mpr hi, Finset.card_singleton i⟩, by simp⟩
  rw [he, Finset.card_image_of_injective]
  intro i j h
  simpa using h

private lemma faces_two_le (A : Finset ℕ) (G : SimpleGraph ℕ) :
    (faces A G 2).card ≤ A.card ^ 2 := by
  classical
  exact ((Finset.card_filter_le _ _).trans_eq (card_powersetCard 2 A)).trans
    (Nat.choose_le_pow _ _)

private lemma split_faces_two_le {A L : Finset ℕ} {G : SimpleGraph ℕ} {a b z : ℕ}
    (hL : ∀ x ∈ A, G.Adj a x → G.Adj b x → x ∈ L) :
    (faces (insert z A) (split G a b z) 2).card ≤ (faces A G 2).card + (L.card + 2) := by
  let E := faces (insert z A) (split G a b z) 2
  let C := insert a (insert b L)
  have hC : C.card ≤ L.card + 2 := by
    dsimp [C]
    have h := card_insert_le a (insert b L)
    have h' := card_insert_le b L
    omega
  have hnew : (E.filter (fun s => z ∈ s)).card ≤ C.card := by
    rw [← Finset.card_image_of_injective C (show Function.Injective (fun (v : ℕ) => ({v} : Finset ℕ))
      from fun _ _ h => by simpa using h)]
    apply card_le_card_of_injOn (fun s => s.erase z)
    · intro s hs
      have ⟨hsE, hzs⟩ := mem_filter.mp hs
      have ⟨⟨hsub, hcard⟩, hcl⟩ := mem_faces.mp hsE
      have herase : (s.erase z).card = 1 := by rw [card_erase_of_mem hzs, hcard]
      obtain ⟨v, hv⟩ := card_eq_one.mp herase
      have hn : v ∈ s.erase z := hv ▸ mem_singleton_self v
      have ⟨hvz, hvs⟩ := mem_erase.mp hn
      have hvA := (mem_insert.mp (hsub hvs)).resolve_left hvz
      have hadj := (split_new hvz).mp (hcl hzs hvs (Ne.symm hvz))
      have hvC : v ∈ C := by
        rcases hadj with h | h | ⟨h, h'⟩
        · exact mem_insert.mpr (Or.inl h)
        · exact mem_insert_of_mem (mem_insert.mpr (Or.inl h))
        · exact mem_insert_of_mem (mem_insert_of_mem (hL v hvA h h'))
      exact Finset.mem_image.mpr ⟨v, hvC, hv.symm⟩
    · intro s hs t ht h
      have hs' := (mem_filter.mp hs).2
      have ht' := (mem_filter.mp ht).2
      change s.erase z = t.erase z at h
      rw [← insert_erase hs', ← insert_erase ht', h]
  have hold : (E.filter (fun s => z ∉ s)).card ≤ (faces A G 2).card := by
    apply Finset.card_le_card
    intro s hs
    have ⟨hsE, hzs⟩ := mem_filter.mp hs
    have ⟨⟨hsub, hcard⟩, hcl⟩ := mem_faces.mp hsE
    have ne : ∀ v ∈ s, v ≠ z := fun v hv h => hzs (h ▸ hv)
    refine mem_faces.mpr ⟨⟨fun v hv => (mem_insert.mp (hsub hv)).resolve_left (ne v hv),
      hcard⟩, ?_⟩
    intro u hu v hv huv
    exact ((split_old (ne u hu) (ne v hv)).mp (hcl hu hv huv)).1
  have hsum := Finset.card_filter_add_card_filter_not (s := E) (p := fun s => z ∈ s)
  change E.card ≤ _
  omega

private lemma stretch (S : State) (a b : ℕ) (ha : a ∈ S.verts) (hb : b ∈ S.verts)
    (hab : S.graph.Adj a b) (L T : Finset ℕ)
    (hL : ∀ x ∈ S.verts, S.graph.Adj a x → S.graph.Adj b x → x ∈ L)
    (hT : T ⊆ S.verts) (haT : a ∉ T) (hbT : b ∉ T) (n : ℕ) :
    ∃ Q : State, T ⊆ Q.verts ∧ Q.verts.card = S.verts.card + n ∧
      (faces Q.verts Q.graph 2).card ≤ (faces S.verts S.graph 2).card + (L.card + 2) * n ∧
      ∀ x ∈ T, ∀ y ∈ T, S.graph.Adj x y → Q.graph.Adj x y := by
  induction n generalizing S b with
  | zero => exact ⟨S, hT, by simp, by simp, fun _ _ _ _ h => h⟩
  | succ n ih =>
    let z := fresh S.verts
    have hz : z ∉ S.verts := fresh_not_mem _
    have ne_z : ∀ v ∈ S.verts, v ≠ z := fun _ hv h => hz (h ▸ hv)
    let M := cut S a b z ha hb hz hab
    have hza : M.graph.Adj a z := ((split_new (ne_z a ha)).mpr (Or.inl rfl)).symm
    have hLT : ∀ x ∈ M.verts, M.graph.Adj a x → M.graph.Adj z x → x ∈ L := by
      intro x hx hax hzx
      change x ∈ insert z S.verts at hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (hzx.ne rfl).elim
      · have hzx' := (split_new (ne_z x hx)).mp hzx
        rcases hzx' with he | he | hh
        · subst x
          exact (hax.ne rfl).elim
        · subst x
          exact (((split_old (ne_z a ha) (ne_z b hb)).mp hax).2 (Or.inl ⟨rfl, rfl⟩)).elim
        · exact hL x hx hh.1 hh.2
    have haM : a ∈ M.verts := mem_insert_of_mem ha
    have hzM : z ∈ M.verts := mem_insert_self _ _
    have hTM : T ⊆ M.verts := fun _ h => mem_insert_of_mem (hT h)
    have hzT : z ∉ T := fun h => hz (hT h)
    obtain ⟨Q, hQT, hcard, hcount, hlinks⟩ := ih M z haM hzM hza hLT hTM hzT
    have hMcard : M.verts.card = S.verts.card + 1 := card_insert_of_notMem hz
    have hMcount : (faces M.verts M.graph 2).card ≤
        (faces S.verts S.graph 2).card + (L.card + 2) := split_faces_two_le hL
    refine ⟨Q, hQT, by omega, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · intro x hx y hy hadj
      have hxa : x ≠ a := fun e => haT (e ▸ hx)
      have hxb : x ≠ b := fun e => hbT (e ▸ hx)
      apply hlinks x hx y hy
      exact (split_keep (ne_z x (hT hx)) (ne_z y (hT hy)) (Or.inl ⟨hxa, hxb⟩)).mpr hadj

private lemma triangles_le {A B C V : Finset ℕ} {G : SimpleGraph ℕ}
    (hA : A ⊆ V) (hB : B ⊆ V) (hC : C ⊆ V)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (hAC : ∀ x ∈ A, ∀ y ∈ C, G.Adj x y)
    (hBC : ∀ x ∈ B, ∀ y ∈ C, G.Adj x y) :
    A.card * (B.card * C.card) ≤ (faces V G 3).card := by
  have disAB : ∀ x ∈ A, x ∉ B := fun x hx hy => (hAB x hx x hy).ne rfl
  have disAC : ∀ x ∈ A, x ∉ C := fun x hx hy => (hAC x hx x hy).ne rfl
  have disBC : ∀ x ∈ B, x ∉ C := fun x hx hy => (hBC x hx x hy).ne rfl
  rw [← card_product, ← card_product]
  let toFace : ℕ × ℕ × ℕ → Finset ℕ := fun p => {p.1, p.2.1, p.2.2}
  apply card_le_card_of_injOn toFace
  · rintro ⟨x,y,z⟩ hp
    have ⟨hx, hp'⟩ := mem_product.mp hp
    have ⟨hy, hz⟩ := mem_product.mp hp'
    have hxy := hAB x hx y hy
    have hxz := hAC x hx z hz
    have hyz := hBC y hy z hz
    apply mem_faces.mpr
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change ({x,y,z} : Finset ℕ) ⊆ V
      exact insert_subset_iff.mpr ⟨hA hx, insert_subset_iff.mpr
        ⟨hB hy, singleton_subset_iff.mpr (hC hz)⟩⟩
    · change ({x,y,z} : Finset ℕ).card = 3
      rw [card_insert_of_notMem (by simp [hxy.ne, hxz.ne]), card_pair hyz.ne]
    · intro u hu v hv huv
      have hu' : u = x ∨ u = y ∨ u = z := by simpa [toFace] using hu
      have hv' : v = x ∨ v = y ∨ v = z := by simpa [toFace] using hv
      rcases hu' with he | he | he <;> rcases hv' with hf | hf | hf <;> rw [he, hf] at huv ⊢
      all_goals
        first
        | exact (huv rfl).elim
        | exact hxy
        | exact hxy.symm
        | exact hxz
        | exact hxz.symm
        | exact hyz
        | exact hyz.symm
  · intro p hp q hq he
    rcases p with ⟨x,y,z⟩
    rcases q with ⟨x',y',z'⟩
    have ⟨hx, hp'⟩ := mem_product.mp hp
    have ⟨hy, hz⟩ := mem_product.mp hp'
    have ⟨hx', hq'⟩ := mem_product.mp hq
    have ⟨hy', hz'⟩ := mem_product.mp hq'
    have hmem (w : ℕ) (hw : w ∈ ({x,y,z} : Finset ℕ)) : w = x' ∨ w = y' ∨ w = z' := by
      change ({x,y,z} : Finset ℕ) = {x',y',z'} at he
      rwa [he, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
    have ex : x = x' := by
      rcases hmem x (by simp) with h | h | h
      · exact h
      · exact (disAB x hx (h ▸ hy')).elim
      · exact (disAC x hx (h ▸ hz')).elim
    have ey : y = y' := by
      rcases hmem y (by simp) with h | h | h
      · exact (disAB x' hx' (h ▸ hy)).elim
      · exact h
      · exact (disBC y hy (h ▸ hz')).elim
    have ez : z = z' := by
      rcases hmem z (by simp) with h | h | h
      · exact (disAC x' hx' (h ▸ hz)).elim
      · exact (disBC y' hy' (h ▸ hz)).elim
      · exact h
    simp [ex, ey, ez]

/-! ### Conversion from face counts to h-coefficients -/

private lemma coeff_one_sub_X_pow (n k : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff k = (-1 : ℤ) ^ k * n.choose k := by
  have h : (1 - Polynomial.X : Polynomial ℤ) = Polynomial.X * Polynomial.C (-1) + 1 := by
    simp [sub_eq_add_neg, add_comm]
  rw [h, add_pow, Polynomial.finsetSum_coeff]
  simp_rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_mul_natCast,
    Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hk
    have hnk : n < k := by simp only [Finset.mem_range] at hk; omega
    simp [Nat.choose_eq_zero_of_lt hnk]

private lemma h_coeff_formula {A : Finset ℕ} {G : SimpleGraph ℕ} {i : ℕ}
    (hi : i ≤ maxFaceCard A G) :
    (hPolynomial A G).coeff i =
      ∑ j ∈ range (i + 1), (-1 : ℤ) ^ (i - j) *
        (Nat.choose (maxFaceCard A G - j) (i - j) : ℤ) * (faces A G j).card := by
  simp only [hPolynomial, Polynomial.finsetSum_coeff]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi))]
  · apply sum_congr rfl
    intro j hj
    have hji : j ≤ i := by have := Finset.mem_range.mp hj; omega
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos hji,
      coeff_one_sub_X_pow]
    ring
  · intro j _ hj
    have hji : ¬ j ≤ i := by
      simp only [Finset.mem_range] at hj
      omega
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg hji, mul_zero]

private lemma h_one (A : Finset ℕ) (G : SimpleGraph ℕ) (hD : maxFaceCard A G = 6) :
    (hPolynomial A G).coeff 1 = (A.card : ℤ) - 6 := by
  rw [h_coeff_formula (show 1 ≤ maxFaceCard A G by omega)]
  norm_num [hD, Finset.sum_range_succ, faces_zero, faces_one]
  ring

private lemma h_two (A : Finset ℕ) (G : SimpleGraph ℕ) (hD : maxFaceCard A G = 6) :
    (hPolynomial A G).coeff 2 = ((faces A G 2).card : ℤ) - 5 * A.card + 15 := by
  rw [h_coeff_formula (show 2 ≤ maxFaceCard A G by omega)]
  norm_num [hD, Finset.sum_range_succ, faces_zero, faces_one, Nat.choose]
  ring

private lemma h_three (A : Finset ℕ) (G : SimpleGraph ℕ) (hD : maxFaceCard A G = 6) :
    (hPolynomial A G).coeff 3 = ((faces A G 3).card : ℤ) - 4 * (faces A G 2).card + 10 * A.card - 20 := by
  rw [h_coeff_formula (show 3 ≤ maxFaceCard A G by omega)]
  norm_num [hD, Finset.sum_range_succ, faces_zero, faces_one, Nat.choose]
  ring

private lemma witness_of_assembly (P : Assembly)
    (hPsize : P.state.verts.card = 3086) (hblocks : ∀ i, (P.block i).card = 1026) :
    ∃ Q : State, Q.verts.card = 1051662 ∧
      (faces Q.verts Q.graph 2).card ≤ 26300612 ∧
      1073741824 ≤ (faces Q.verts Q.graph 3).card := by
  let T := P.block 0 ∪ P.block 1 ∪ P.block 2
  have hT : T ⊆ P.state.verts := union_subset (union_subset (P.contained 0) (P.contained 1))
    (P.contained 2)
  have hn12 : 12 ∉ T := by simp [T, P.lacks12]
  have hn13 : 13 ∉ T := by simp [T, P.lacks13]
  obtain ⟨Q, hQT, hsize, hedges, hkeep⟩ :=
    stretch P.state 12 13 P.mark12 P.mark13 P.marked_edge (range 14) T
      (fun x hx h1 h2 => Finset.mem_range.mpr (P.small_link x hx h1 h2)) hT hn12 hn13 1048576
  have inc0 : P.block 0 ⊆ T := fun _ hx => mem_union_left _ (mem_union_left _ hx)
  have inc1 : P.block 1 ⊆ T := fun _ hx => mem_union_left _ (mem_union_right _ hx)
  have inc2 : P.block 2 ⊆ T := fun _ hx => mem_union_right _ hx
  have htri := triangles_le (inc0.trans hQT) (inc1.trans hQT) (inc2.trans hQT)
    (fun x hx y hy => hkeep x (inc0 hx) y (inc1 hy) (P.joined 0 1 (by decide) x hx y hy))
    (fun x hx y hy => hkeep x (inc0 hx) y (inc2 hy) (P.joined 0 2 (by decide) x hx y hy))
    (fun x hx y hy => hkeep x (inc1 hx) y (inc2 hy) (P.joined 1 2 (by decide) x hx y hy))
  have hPedge := faces_two_le P.state.verts P.state.graph
  rw [hPsize] at hsize hPedge
  simp only [card_range] at hedges
  simp only [hblocks] at htri
  refine ⟨Q, by omega, ?_, ?_⟩
  · omega
  · omega

private lemma exists_witness : ∃ Q : State, Q.verts.card = 1051662 ∧
    (faces Q.verts Q.graph 2).card ≤ 26300612 ∧
    1073741824 ≤ (faces Q.verts Q.graph 3).card :=
  witness_of_assembly (grow 1024) (grow_verts 1024) (grow_block 1024)

end OMA.Mo496440Proof

open OMA.S_mo_496440 OMA.Mo496440Proof in
theorem OMA.solution : type_of% @OMA.S_mo_496440.main := by
  obtain ⟨Q, hV, hE, hT⟩ := exists_witness
  refine ⟨Q.verts, Q.graph, 5, Q.sphere, 2, by decide, by rw [Q.dimension]; decide, ?_⟩
  rw [show (2 : ℕ) - 1 = 1 by decide, show (2 : ℕ) + 1 = 3 by decide,
    h_one _ _ Q.dimension, h_two _ _ Q.dimension, h_three _ _ Q.dimension, hV]
  have hE' : ((faces Q.verts Q.graph 2).card : ℤ) ≤ 26300612 := by exact_mod_cast hE
  have hE0 : 0 ≤ ((faces Q.verts Q.graph 2).card : ℤ) := by positivity
  have hT' : (1073741824 : ℤ) ≤ ((faces Q.verts Q.graph 3).card : ℤ) := by exact_mod_cast hT
  have hm : |((faces Q.verts Q.graph 2).card : ℤ) - 5 * (1051662 : ℤ) + 15| ≤
      31558937 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hsq
  have h3 : (968539356 : ℤ) ≤ ((faces Q.verts Q.graph 3).card : ℤ) -
      4 * (faces Q.verts Q.graph 2).card + 10 * (1051662 : ℤ) - 20 := by linarith
  exact hsq.trans_lt ((show (31558937 : ℤ)^2 < (1051662 - 6) * 968539356 by norm_num).trans_le
    (mul_le_mul_of_nonneg_left h3 (by norm_num)))
