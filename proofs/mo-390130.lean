import OMAStatements.S_mo_390130

namespace OMA.S_mo_390130

variable {M : Type*}
variable {α β : Type}

private theorem extend_rename (a : β → M) (x : M) (f : α → β) :
    extend a x ∘ Option.map f = extend (a ∘ f) x := by
  funext i
  cases i <;> rfl

private theorem extend_restrict (a : α → M) (x : M) :
    extend a x ∘ some = a := rfl

private theorem extend_last (a : α → M) (x : M) :
    extend a x none = x := rfl

private def swapLast : Option (Option α) → Option (Option α)
  | none => some none
  | some none => none
  | some (some i) => some (some i)

private theorem extend_swap (a : α → M) (x z : M) :
    extend (extend a z) x ∘ swapLast = extend (extend a x) z := by
  funext i
  rcases i with _ | (_ | i) <;> rfl

private theorem boundMono [LT M]
    {C D : ∀ {α : Type}, ((α → M) → Prop) → Prop}
    (h : ∀ {α : Type} {p : (α → M) → Prop}, C p → D p)
    (bounds : Bounding D) : Bounding C :=
  fun hp => bounds (h hp)

private def boundedWitness [LT M] (p : (Option α → M) → Prop) (a : Option α → M) : Prop :=
  ∃ z < a none, p (extend (a ∘ some) z)

private theorem boundedWitness_extend {p : (Option α → M) → Prop} [LT M]
    {a : α → M} {w : M} :
    boundedWitness p (extend a w) ↔ ∃ z < w, p (extend a z) := Iff.rfl

private def swappedWitness [LT M] (p : (Option (Option α) → M) → Prop)
    (a : Option (Option α) → M) : Prop :=
  boundedWitness p (a ∘ swapLast)

private theorem swappedWitness_extend [LT M] {p : (Option (Option α) → M) → Prop}
    {a : α → M} {w x : M} :
    swappedWitness p (extend (extend a w) x) ↔
      ∃ z < w, p (extend (extend a x) z) := by
  rw [swappedWitness, extend_swap, boundedWitness_extend]

variable [CommSemiring M] [LinearOrder M]

private theorem variable_value (i : α) (a : α → M) :
    termValue (.var i) a = a i := rfl

private theorem relabel_value (t : ArithmeticTerm α) (f : α → β) (a : β → M) :
    termValue (t.relabel f) a = termValue t (a ∘ f) := by
  let := arithmeticStructure M
  exact FirstOrder.Language.Term.realize_relabel

private theorem raiseLevel {s n α} {p : (α → M) → Prop}
    (h : ArithmeticClass M s n p) : ArithmeticClass M s (n + 1) p := by
  induction h with
  | eq neg t r => exact .eq neg t r
  | lt neg t r => exact .lt neg t r
  | conj _ _ hp hq => exact .conj hp hq
  | disj _ _ hp hq => exact .disj hp hq
  | boundedExists t _ hp => exact .boundedExists t hp
  | boundedForall t _ hp => exact .boundedForall t hp
  | existsQ _ hp => exact .existsQ hp
  | forallQ _ hp => exact .forallQ hp
  | previous _ hp => exact .previous hp
  | rename f _ hp => exact .rename f hp

private theorem changeLevelZero {s n α} {p : (α → M) → Prop}
    (h : ArithmeticClass M s n p) (hz : n = 0) (side : Bool) :
    ArithmeticClass M side 0 p := by
  induction h with
  | eq neg t r => exact .eq neg t r
  | lt neg t r => exact .lt neg t r
  | conj _ _ hp hq => exact .conj (hp hz) (hq hz)
  | disj _ _ hp hq => exact .disj (hp hz) (hq hz)
  | boundedExists t _ hp => exact .boundedExists t (hp hz)
  | boundedForall t _ hp => exact .boundedForall t (hp hz)
  | existsQ => contradiction
  | forallQ => contradiction
  | previous => contradiction
  | rename f _ hp => exact .rename f (hp hz)

private theorem boundedWitness_pi {n} {p : (Option α → M) → Prop} (hp : Pi n p) :
    Pi n (boundedWitness p) := by
  show Pi n (fun a : Option α → M => ∃ z < a none, p (extend (a ∘ some) z))
  simpa only [variable_value, extend_rename] using
    (hp.rename (Option.map some)).boundedExists (.var (none : Option α))

private theorem swappedWitness_pi {n} {p : (Option (Option α) → M) → Prop}
    (hp : Pi n p) : Pi n (swappedWitness p) :=
  (boundedWitness_pi hp).rename swapLast

private theorem pairedWitness_pi {n} {p : (Option (Option α) → M) → Prop}
    (hp : Pi n p) :
    Pi n (fun a : Option α → M => ∃ x < a none, swappedWitness p (extend a x)) := by
  simpa only [variable_value] using (swappedWitness_pi hp).boundedExists (.var (none : Option α))

private theorem below_successor [IsStrictOrderedRing M] (x : M) : x < x + 1 := by
  simpa only [add_zero] using (add_lt_add_right (zero_lt_one : (0 : M) < 1) x)

private theorem pair_bound [IsStrictOrderedRing M] (x y : M) : ∃ w : M, x < w ∧ y < w :=
  ⟨max x y + 1, (le_max_left x y).trans_lt (below_successor _),
    (le_max_right x y).trans_lt (below_successor _)⟩

private def ExistsNormal (n : ℕ) (p : (α → M) → Prop) : Prop :=
  ∃ q : (Option α → M) → Prop, Pi n q ∧
    ∀ a, p a ↔ ∃ z, q (extend a z)

private theorem normal_of_pi {n} {p : (α → M) → Prop} (hp : Pi n p) :
    ExistsNormal n p :=
  ⟨_, hp.rename some, fun _ =>
    ⟨fun ha => ⟨0, ha⟩, fun ⟨_, hz⟩ => hz⟩⟩

private theorem normal_conj [IsStrictOrderedRing M] {n} {p q : (α → M) → Prop}
    (hp : ExistsNormal n p) (hq : ExistsNormal n q) :
    ExistsNormal n (fun a => p a ∧ q a) := by
  obtain ⟨r, hr, er⟩ := hp
  obtain ⟨s, hs, es⟩ := hq
  refine ⟨_, (boundedWitness_pi hr).conj (boundedWitness_pi hs), fun a => ?_⟩
  simp only [er a, es a, boundedWitness_extend]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨w, hxw, hyw⟩ := pair_bound x y
    exact ⟨w, ⟨x, hxw, hx⟩, ⟨y, hyw, hy⟩⟩
  · rintro ⟨_, ⟨x, _, hx⟩, ⟨y, _, hy⟩⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

private theorem normal_disj {n} {p q : (α → M) → Prop}
    (hp : ExistsNormal n p) (hq : ExistsNormal n q) :
    ExistsNormal n (fun a => p a ∨ q a) := by
  obtain ⟨r, hr, er⟩ := hp
  obtain ⟨s, hs, es⟩ := hq
  refine ⟨_, hr.disj hs, fun a => ?_⟩
  simp only [er a, es a, exists_or]

private theorem normal_boundedExists [IsStrictOrderedRing M] {n} {p : (Option α → M) → Prop}
    (t : ArithmeticTerm α) (hp : ExistsNormal n p) :
    ExistsNormal n (fun a => ∃ x < termValue t a, p (extend a x)) := by
  obtain ⟨r, hr, er⟩ := hp
  refine ⟨_, (swappedWitness_pi hr).boundedExists (t.relabel some), fun a => ?_⟩
  simp only [er, relabel_value, extend_restrict, swappedWitness_extend]
  constructor
  · rintro ⟨x, hx, z, hz⟩
    exact ⟨z + 1, x, hx, z, below_successor z, hz⟩
  · rintro ⟨_, x, hx, z, _, hz⟩
    exact ⟨x, hx, z, hz⟩

private theorem normal_boundedForall {n} {p : (Option α → M) → Prop}
    (t : ArithmeticTerm α) (hp : ExistsNormal n p) (bounds : Bounding (M := M) (Pi n)) :
    ExistsNormal n (fun a => ∀ x < termValue t a, p (extend a x)) := by
  obtain ⟨r, hr, er⟩ := hp
  refine ⟨_, (swappedWitness_pi hr).boundedForall (t.relabel some), fun a => ?_⟩
  simp only [er, relabel_value, extend_restrict, swappedWitness_extend]
  constructor
  · exact bounds hr a (termValue t a)
  · rintro ⟨_, hw⟩ x hx
    obtain ⟨z, _, hz⟩ := hw x hx
    exact ⟨z, hz⟩

private theorem normal_exists [IsStrictOrderedRing M] {n} {p : (Option α → M) → Prop}
    (hp : ExistsNormal n p) :
    ExistsNormal n (fun a => ∃ x, p (extend a x)) := by
  obtain ⟨r, hr, er⟩ := hp
  refine ⟨_, pairedWitness_pi hr, fun a => ?_⟩
  simp only [er, extend_last, swappedWitness_extend]
  constructor
  · rintro ⟨x, z, hz⟩
    obtain ⟨w, hxw, hzw⟩ := pair_bound x z
    exact ⟨w, x, hxw, z, hzw, hz⟩
  · rintro ⟨_, x, _, z, _, hz⟩
    exact ⟨x, z, hz⟩

private theorem normal_rename {n} {p : (α → M) → Prop}
    (f : α → β) (hp : ExistsNormal n p) :
    ExistsNormal n (fun a => p (a ∘ f)) := by
  obtain ⟨r, hr, er⟩ := hp
  refine ⟨_, hr.rename (Option.map f), fun a => ?_⟩
  simpa only [extend_rename] using er (a ∘ f)

private theorem sigma_normal [IsStrictOrderedRing M] {s k α} {p : (α → M) → Prop}
    (h : ArithmeticClass M s k p) :
    ∀ n, s = true → k = n + 1 → Bounding (M := M) (Pi n) → ExistsNormal n p := by
  induction h with
  | eq neg t r => exact fun _ _ _ _ => normal_of_pi (.eq neg t r)
  | lt neg t r => exact fun _ _ _ _ => normal_of_pi (.lt neg t r)
  | conj _ _ hp hq => exact fun n hs hk b => normal_conj (hp n hs hk b) (hq n hs hk b)
  | disj _ _ hp hq => exact fun n hs hk b => normal_disj (hp n hs hk b) (hq n hs hk b)
  | boundedExists t _ hp => exact fun n hs hk b => normal_boundedExists t (hp n hs hk b)
  | boundedForall t _ hp => exact fun n hs hk b => normal_boundedForall t (hp n hs hk b) b
  | existsQ _ hp => exact fun n hs hk b => normal_exists (hp n hs hk b)
  | forallQ => intro _ hs; contradiction
  | previous hp _ =>
    intro n hs hk _
    cases hs
    cases Nat.succ.inj hk
    exact normal_of_pi hp
  | rename f _ hp => exact fun n hs hk b => normal_rename f (hp n hs hk b)

private theorem sigma_bounding_of_pi [IsStrictOrderedRing M] {n}
    (bounds : Bounding (M := M) (Pi n)) :
    Bounding (M := M) (Sigma (n + 1)) := by
  intro α p hp a u total
  obtain ⟨r, hr, er⟩ := sigma_normal hp n rfl rfl bounds
  have hw : ∀ x < u, ∃ w, ∃ y < w, swappedWitness r (extend (extend (extend a x) w) y) := by
    intro x hx
    obtain ⟨y, hy⟩ := total x hx
    obtain ⟨z, hz⟩ := (er _).mp hy
    obtain ⟨w, hyw, hzw⟩ := pair_bound y z
    exact ⟨w, y, hyw, swappedWitness_extend.mpr ⟨z, hzw, hz⟩⟩
  obtain ⟨v, hv⟩ := bounds (pairedWitness_pi hr) a u hw
  refine ⟨v, fun x hx => ?_⟩
  obtain ⟨w, hwv, y, hyw, hy⟩ := hv x hx
  obtain ⟨z, _, hz⟩ := swappedWitness_extend.mp hy
  exact ⟨y, hyw.trans hwv, (er _).mpr ⟨z, hz⟩⟩

private theorem delta_of_sigma_bounding {n} :
    Bounding (M := M) (Sigma n) → Bounding (M := M) (Delta n) :=
  boundMono (fun h => h.1)

private theorem pi_of_delta_bounding {n} :
    Bounding (M := M) (Delta (n + 1)) → Bounding (M := M) (Pi n) :=
  boundMono (fun h => ⟨.previous h, raiseLevel h⟩)

end OMA.S_mo_390130

theorem OMA.solution : type_of% @OMA.S_mo_390130.main := by
  intro M _ _ _ _ _
  open OMA.S_mo_390130 in
  refine ⟨?_, fun n => ⟨pi_of_delta_bounding, fun h =>
    delta_of_sigma_bounding (sigma_bounding_of_pi h)⟩⟩
  intro n
  refine ⟨?_, delta_of_sigma_bounding⟩
  cases n with
  | zero => exact boundMono (fun h => ⟨h, changeLevelZero h rfl false⟩)
  | succ n => exact fun h => sigma_bounding_of_pi (pi_of_delta_bounding h)
