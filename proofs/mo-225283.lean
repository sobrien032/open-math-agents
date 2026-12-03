import OMAStatements.S_mo_225283

namespace MO225283
open List
variable {K L I : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable [LinearOrder I]

private abbrev WordSpace (K I : Type*) [Field K] := MonoidAlgebra K (FreeMonoid I)

private noncomputable def word (K : Type*) [Field K] {I : Type*} (w : List I) : WordSpace K I :=
  MonoidAlgebra.single (FreeMonoid.ofList w) 1

private abbrev Smaller : List I → List I → Prop := List.Shortlex (· < ·)

private theorem swap_smaller (p s : List I) {x y : I} (h : y < x) :
    Smaller (p ++ y :: x :: s) (p ++ x :: y :: s) :=
  .of_lex (by simp) (List.Lex.append_left _ (.rel h) p)

private theorem contract_smaller (p s : List I) (x y z : I) :
    Smaller (p ++ z :: s) (p ++ x :: y :: s) :=
  .of_length_lt (by simp)

private structure Redex (w : List I) where
  pre : List I
  left : I
  right : I
  post : List I
  word : w = pre ++ left :: right :: post
  inv : right < left

private noncomputable def atLetter (b : Module.Basis I K L) {V : Type*}
    [AddCommGroup V] [Module K V] (f : List I → V) (p s : List I) : L →ₗ[K] V :=
  b.constr K (fun i => f (p ++ i :: s))

omit [LinearOrder I] in
private theorem atLetter_basis (b : Module.Basis I K L) {V : Type*}
    [AddCommGroup V] [Module K V] (f : List I → V) (p s : List I) (i : I) :
    atLetter b f p s (b i) = f (p ++ i :: s) :=
  b.constr_basis K _ _

-- Swapping a descending pair decreases lexicographic order. Its bracket decreases length.
private noncomputable def normalize [WellFoundedLT I] (b : Module.Basis I K L) :
    List I → WordSpace K I := by
  classical
  refine (List.Shortlex.wf wellFounded_lt).fix (C := fun _ => WordSpace K I) fun w rec => ?_
  exact if has : Nonempty (Redex w) then
    let r := Classical.choice has
    rec (r.pre ++ r.right :: r.left :: r.post) (Eq.mpr (congrArg (Smaller _) r.word) (swap_smaller r.pre r.post r.inv)) +
      (b.repr ⁅b r.left, b r.right⁆).sum (fun i c =>
        c • rec (r.pre ++ i :: r.post)
          (Eq.mpr (congrArg (Smaller _) r.word) (contract_smaller r.pre r.post r.left r.right i)))
    else word K w

open Classical in
private theorem normalize_eq [WellFoundedLT I] (b : Module.Basis I K L) (w : List I) :
    normalize b w =
      if has : Nonempty (Redex w) then
        let r := Classical.choice has
        normalize b (r.pre ++ r.right :: r.left :: r.post) +
          atLetter b (normalize b) r.pre r.post ⁅b r.left, b r.right⁆
      else word K w := by
  classical
  unfold normalize
  rw [WellFounded.fix_eq]
  simp [atLetter, Module.Basis.constr_apply]

private noncomputable abbrev Reduction (b : Module.Basis I K L) {V : Type*} [AddCommGroup V]
    [Module K V] (f : List I → V) (p s : List I) (x y : I) : V :=
  f (p ++ y :: x :: s) + atLetter b f p s ⁅b x, b y⁆

private def Respects (b : Module.Basis I K L) {V : Type*} [AddCommGroup V]
    [Module K V] (f : List I → V) (w : List I) : Prop :=
  ∀ (p s : List I) (x y : I), w = p ++ x :: y :: s → y < x →
    f w = Reduction b f p s x y

private theorem respect_here (b : Module.Basis I K L) {V : Type*} [AddCommGroup V]
    [Module K V] {f : List I → V} {p s : List I} {x y : I}
    (h : Respects b f (p ++ x :: y :: s)) (hxy : y < x) :
    f (p ++ x :: y :: s) = Reduction b f p s x y :=
  h p s x y rfl hxy

private noncomputable def atTwo (b : Module.Basis I K L) {V : Type*}
    [AddCommGroup V] [Module K V] (f : List I → V) (p m s : List I) :
    L →ₗ[K] L →ₗ[K] V :=
  b.constr K fun i => atLetter b f (p ++ i :: m) s

omit [LinearOrder I] in
private theorem atTwo_left (b : Module.Basis I K L) {V : Type*}
    [AddCommGroup V] [Module K V] (f : List I → V) (p m s : List I) (i : I) :
    atTwo b f p m s (b i) = atLetter b f (p ++ i :: m) s :=
  b.constr_basis K _ _

omit [LinearOrder I] in
private theorem atTwo_right (b : Module.Basis I K L) {V : Type*}
    [AddCommGroup V] [Module K V] (f : List I → V) (p m s : List I) (j : I) :
    (atTwo b f p m s).flip (b j) = atLetter b f p (m ++ j :: s) := by
  apply b.ext
  intro i
  simp only [LinearMap.flip_apply, atTwo_left, atLetter_basis, List.append_assoc, List.cons_append]

omit [LinearOrder I] in
private theorem atTwo_right_apply (b : Module.Basis I K L) {V : Type*}
    [AddCommGroup V] [Module K V] (f : List I → V) (p m s : List I) (u : L) (j : I) :
    atTwo b f p m s u (b j) = atLetter b f p (m ++ j :: s) u :=
  congrArg (fun g : L →ₗ[K] V => g u) (atTwo_right b f p m s j)

-- Reductions at disjoint positions commute by bilinearity.
private theorem disjoint (b : Module.Basis I K L) {V : Type*} [AddCommGroup V] [Module K V]
    (f : List I → V) (p m s : List I) {a c x y : I}
    (hca : c < a) (hyx : y < x)
    (ih : ∀ w, Smaller w (p ++ a :: c :: (m ++ x :: y :: s)) → Respects b f w) :
    Reduction b f p (m ++ x :: y :: s) a c =
      Reduction b f (p ++ a :: c :: m) s x y := by
  have hx := respect_here b
    (ih (p ++ a :: c :: (m ++ y :: x :: s)) (by
      simpa only [List.append_assoc, List.cons_append] using swap_smaller (p ++ a :: c :: m) s hyx))
  have hc' : f (p ++ c :: a :: (m ++ x :: y :: s)) =
      Reduction b f (p ++ c :: a :: m) s x y := by
    apply ih
    · exact swap_smaller p _ hca
    · simp only [List.append_assoc, List.cons_append]
    · exact hyx
  have hx' : f (p ++ a :: c :: (m ++ y :: x :: s)) =
      Reduction b f p (m ++ y :: x :: s) a c := hx hca
  have e₁ : atLetter b f p (m ++ x :: y :: s) =
      atLetter b f p (m ++ y :: x :: s) + (atTwo b f p m s).flip ⁅b x, b y⁆ := by
    apply b.ext
    intro i
    simp only [LinearMap.add_apply, atLetter_basis, LinearMap.flip_apply, atTwo_left]
    have e := ih (p ++ i :: (m ++ x :: y :: s))
      (contract_smaller p _ a c i) (p ++ i :: m) s x y
      (by simp only [List.append_assoc, List.cons_append]) hyx
    simpa only [Reduction, List.append_assoc, List.cons_append] using e
  have e₂ : atLetter b f (p ++ a :: c :: m) s =
      atLetter b f (p ++ c :: a :: m) s + atTwo b f p m s ⁅b a, b c⁆ := by
    apply b.ext
    intro j
    simp only [LinearMap.add_apply, atLetter_basis, ← LinearMap.flip_apply, atTwo_right]
    have e : Smaller ((p ++ a :: c :: m) ++ j :: s) (p ++ a :: c :: (m ++ x :: y :: s)) := by
      simpa only [List.append_assoc, List.cons_append] using contract_smaller (p ++ a :: c :: m) s x y j
    have h := ih _ e p (m ++ j :: s) a c (by simp only [List.append_assoc, List.cons_append]) hca
    simpa only [Reduction, List.append_assoc, List.cons_append] using h
  dsimp only [Reduction]
  rw [e₁, e₂, LinearMap.add_apply, LinearMap.add_apply, LinearMap.flip_apply]
  rw [hc', show f ((p ++ a :: c :: m) ++ y :: x :: s) =
      f (p ++ a :: c :: (m ++ y :: x :: s)) by simp only [List.append_assoc, List.cons_append], hx']
  dsimp only [Reduction]
  simp only [List.append_assoc, List.cons_append]
  abel

private theorem commBasis (b : Module.Basis I K L) {V : Type*} [AddCommGroup V] [Module K V]
    (f : List I → V) (p s : List I) (i j : I)
    (h : ∀ x y, Respects b f (p ++ x :: y :: s)) :
    f (p ++ i :: j :: s) - f (p ++ j :: i :: s) = atLetter b f p s ⁅b i, b j⁆ := by
  rcases lt_trichotomy j i with hji | rfl | hij
  · have e := respect_here b (h i j) hji
    dsimp only [Reduction] at e
    rw [e]
    abel
  · simp
  · have e := respect_here b (h j i) hij
    dsimp only [Reduction] at e
    rw [e, ← lie_skew (x := b i) (y := b j), map_neg]
    abel

private theorem commTwo (b : Module.Basis I K L) {V : Type*} [AddCommGroup V] [Module K V]
    (f : List I → V) (p s : List I) (u v : L)
    (h : ∀ x y, Respects b f (p ++ x :: y :: s)) :
    atTwo b f p [] s u v - atTwo b f p [] s v u = atLetter b f p s ⁅u, v⁆ := by
  let bracket : L →ₗ[K] L →ₗ[K] L :=
    { toFun := fun a =>
        { toFun := fun z => ⁅a, z⁆
          map_add' := lie_add a
          map_smul' := fun t z => lie_smul t a z }
      map_add' := fun a c => LinearMap.ext fun z => add_lie a c z
      map_smul' := fun t a => LinearMap.ext fun z => smul_lie t a z }
  have e : atTwo b f p [] s - (atTwo b f p [] s).flip =
      (LinearMap.llcomp K L L V (atLetter b f p s)).comp bracket := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    simpa only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.comp_apply,
      LinearMap.llcomp_apply, atTwo_left, atLetter_basis, List.append_assoc, List.cons_append,
      List.nil_append, bracket, LinearMap.coe_mk, AddHom.coe_mk] using
      commBasis b f p s i j h
  exact congrArg (fun M : L →ₗ[K] L →ₗ[K] V => M u v) e

private theorem first_smaller (p : List I) {x y : I} {u v : List I}
    (h : x < y) (hLen : u.length = v.length) : Smaller (p ++ x :: u) (p ++ y :: v) :=
  .of_lex (by simpa using hLen) (List.Lex.append_left _ (.rel h) p)

-- The two ways of reducing a descending triple differ by a Jacobi identity.
private theorem overlap (basis : Module.Basis I K L) {V : Type*} [AddCommGroup V] [Module K V]
    (f : List I → V) (p s : List I) {a b c : I} (hba : b < a) (hcb : c < b)
    (ih : ∀ w, Smaller w (p ++ a :: b :: c :: s) → Respects basis f w) :
    Reduction basis f p (c :: s) a b = Reduction basis f (p ++ [a]) s b c := by
  have hca := hcb.trans hba
  have e₁ : f (p ++ b :: a :: c :: s) = Reduction basis f (p ++ [b]) s a c :=
    ih _ (swap_smaller p (c :: s) hba) (p ++ [b]) s a c
      (by simp only [List.append_assoc, List.cons_append, List.nil_append]) hca
  have e₂ : f (p ++ b :: c :: a :: s) = Reduction basis f p (a :: s) b c :=
    respect_here basis (ih _ (first_smaller p hba (by simp))) hcb
  have e₃ : f (p ++ a :: c :: b :: s) = Reduction basis f p (b :: s) a c :=
    respect_here basis (ih _
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append]
          using swap_smaller (p ++ [a]) s hcb)) hca
  have e₄ : f (p ++ c :: a :: b :: s) = Reduction basis f (p ++ [c]) s a b :=
    ih _ (first_smaller p hca (by simp)) (p ++ [c]) s a b
      (by simp only [List.append_assoc, List.cons_append, List.nil_append]) hba
  dsimp only [Reduction] at *
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₄ ⊢
  rw [e₁, e₂, e₃, e₄]
  have hSmall (i j : I) : Respects basis f (p ++ i :: j :: s) :=
    ih _ (.of_length_lt (by simp))
  have jacobi :
      ⁅⁅basis a, basis b⁆, basis c⁆ + ⁅basis b, ⁅basis a, basis c⁆⁆ +
        ⁅⁅basis b, basis c⁆, basis a⁆ = 0 := by
    rw [lie_lie, ← lie_skew (x := ⁅basis b, basis c⁆) (y := basis a)]
    abel
  have e := congrArg (atLetter basis f p s) jacobi
  simp only [map_add, map_zero] at e
  have ea := commTwo basis f p s ⁅basis a, basis b⁆ (basis c) hSmall
  have eb := commTwo basis f p s (basis b) ⁅basis a, basis c⁆ hSmall
  have ec := commTwo basis f p s ⁅basis b, basis c⁆ (basis a) hSmall
  simp only [atTwo_left, atTwo_right_apply, List.nil_append] at ea eb ec
  apply sub_eq_zero.mp
  calc
    _ = _ + _ + _ := by
      rw [← ea, ← eb, ← ec]
      abel
    _ = 0 := e

private theorem choose_reduction (basis : Module.Basis I K L) {V : Type*}
    [AddCommGroup V] [Module K V] (f : List I → V)
    (p q s t : List I) (a b c d : I) (hba : b < a) (hdc : d < c)
    (heq : p ++ a :: b :: s = q ++ c :: d :: t)
    (ih : ∀ w, Smaller w (p ++ a :: b :: s) → Respects basis f w) :
    Reduction basis f p s a b = Reduction basis f q t c d := by
  wlog hlen : p.length ≤ q.length generalizing p q s t a b c d
  · symm
    exact this q p t s c d a b hdc hba heq.symm (heq ▸ ih) (by omega)
  have hp : p <+: q ++ c :: d :: t := heq ▸ List.prefix_append p (a :: b :: s)
  obtain ⟨m, rfl⟩ := (List.isPrefix_append_of_length hlen).mp hp
  have heq' : a :: b :: s = m ++ c :: d :: t :=
    List.append_cancel_left (by simpa only [List.append_assoc] using heq)
  cases m with
  | nil =>
    simp only [List.nil_append] at heq' ⊢
    obtain ⟨rfl, rfl, rfl⟩ := by simpa only [List.cons.injEq] using heq'
    simp
  | cons i m =>
    cases m with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq'
      obtain ⟨rfl, rfl, rfl⟩ := heq'
      exact overlap basis f p t hba hdc ih
    | cons j m =>
      simp only [List.cons_append, List.cons.injEq] at heq'
      obtain ⟨rfl, rfl, rfl⟩ := heq'
      exact disjoint basis f p m t hba hdc ih

private theorem normalize_respects [WellFoundedLT I] (b : Module.Basis I K L) (w : List I) :
    Respects b (normalize b) w := by
  classical
  refine (List.Shortlex.wf (wellFounded_lt (α := I))).induction w ?_
  intro w ih p s a c eq hca
  subst w
  have hex : Nonempty (Redex (p ++ a :: c :: s)) := ⟨⟨p, a, c, s, rfl, hca⟩⟩
  rw [normalize_eq, dif_pos hex]
  let r := Classical.choice hex
  exact choose_reduction b (normalize b) r.pre p r.post s r.left r.right a c
    r.inv hca r.word.symm (fun v hv => ih v (Eq.mpr (congrArg (Smaller v) r.word) hv))

omit [LinearOrder I] in
private theorem word_append (K : Type*) [Field K] (p s : List I) :
    word K (p ++ s) = word K p * word K s := by
  simp [word]

omit [LinearOrder I] in
private theorem word_nil (K : Type*) [Field K] : word K ([] : List I) = 1 := rfl

omit [LinearOrder I] in
private theorem word_cons (K : Type*) [Field K] (i : I) (w : List I) :
    word K (i :: w) = word K [i] * word K w :=
  word_append K [i] w

omit [LinearOrder I] in
private theorem single_eq_smul_word (m : FreeMonoid I) (a : K) :
    MonoidAlgebra.single m a = a • word K (FreeMonoid.toList m) := by
  simp [word]

private noncomputable def normLinear [WellFoundedLT I] (b : Module.Basis I K L) :
    WordSpace K I →ₗ[K] WordSpace K I :=
  (MonoidAlgebra.basis (FreeMonoid I) K).constr K (fun w => normalize b (FreeMonoid.toList w))

private theorem normLinear_word [WellFoundedLT I] (b : Module.Basis I K L) (w : List I) :
    normLinear b (word K w) = normalize b w :=
  (MonoidAlgebra.basis (FreeMonoid I) K).constr_basis K _ (FreeMonoid.ofList w)

private noncomputable def basisLetter (b : Module.Basis I K L) : L →ₗ[K] WordSpace K I :=
  atLetter b (word K) [] []

omit [LinearOrder I] in
private theorem basisLetter_basis (b : Module.Basis I K L) (i : I) :
    basisLetter b (b i) = word K [i] :=
  atLetter_basis b (word K) [] [] i

private noncomputable def ctxMap (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (p s : A) : A →ₗ[K] A :=
  ((LinearMap.mul K A).flip s).comp (LinearMap.mul K A p)

private theorem ctxMap_apply {A : Type*} [Ring A] [Algebra K A] (p s z : A) :
    ctxMap K p s z = p * z * s :=
  rfl

private theorem ctxLetter [WellFoundedLT I] (b : Module.Basis I K L) (p s : List I) (u : L) :
    normLinear b (word K p * basisLetter b u * word K s) =
      atLetter b (normalize b) p s u := by
  have h : (normLinear b).comp ((ctxMap K (word K p) (word K s)).comp (basisLetter b)) =
      atLetter b (normalize b) p s := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, ctxMap_apply, basisLetter_basis, atLetter_basis,
      ← word_append, List.append_assoc, List.singleton_append, normLinear_word]
  exact congrArg (fun f : L →ₗ[K] WordSpace K I => f u) h

private theorem ctxPair [WellFoundedLT I] (b : Module.Basis I K L) (p s : List I) (u v : L) :
    normLinear b (word K p * (basisLetter b u * basisLetter b v) * word K s) =
      atTwo b (normalize b) p [] s u v := by
  let F := (normLinear b).comp (ctxMap K (word K p) (word K s))
  let G : L →ₗ[K] L →ₗ[K] WordSpace K I :=
    { toFun := fun x => F.comp ((LinearMap.mul K (WordSpace K I) (basisLetter b x)).comp (basisLetter b))
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        simp only [LinearMap.comp_apply, LinearMap.mul_apply', LinearMap.add_apply, map_add]
      map_smul' := by
        intro a x
        apply LinearMap.ext
        intro z
        simp only [LinearMap.comp_apply, LinearMap.mul_apply', LinearMap.smul_apply, RingHom.id_apply,
          map_smul] }
  have e : G = atTwo b (normalize b) p [] s := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change normLinear b (word K p * (basisLetter b (b i) * basisLetter b (b j)) * word K s) = _
    simp only [basisLetter_basis, atTwo_left, atLetter_basis,
      ← word_append, List.append_assoc, List.cons_append, List.nil_append, normLinear_word]
  exact congrArg (fun f : L →ₗ[K] L →ₗ[K] WordSpace K I => f u v) e

private theorem relation_annihilated [WellFoundedLT I] (b : Module.Basis I K L) (u v : L)
    (P S : WordSpace K I) :
    normLinear b (P * (basisLetter b u * basisLetter b v -
      basisLetter b v * basisLetter b u - basisLetter b ⁅u, v⁆) * S) = 0 := by
  let d := basisLetter b u * basisLetter b v - basisLetter b v * basisLetter b u -
    basisLetter b ⁅u, v⁆
  change normLinear b (P * d * S) = 0
  induction P using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [add_mul, hp, hq]
  | single p a =>
    rw [single_eq_smul_word, smul_mul_assoc, smul_mul_assoc, map_smul]
    suffices normLinear b (word K (FreeMonoid.toList p) * d * S) = 0 by rw [this, smul_zero]
    induction S using MonoidAlgebra.induction_linear with
    | zero => simp
    | add s t hs ht => simp [mul_add, hs, ht]
    | single s c =>
      rw [single_eq_smul_word, mul_smul_comm, map_smul]
      dsimp only [d]
      simp only [mul_sub, sub_mul, map_sub, ctxPair, ctxLetter]
      rw [commTwo b (normalize b) _ _ u v (fun i j => normalize_respects b _), sub_self, smul_zero]

-- Comparing normal forms in every left and right context gives a ring congruence.
private noncomputable def wordCongruence [WellFoundedLT I] (b : Module.Basis I K L) :
    RingCon (WordSpace K I) where
  r X Y := ∀ p s, normLinear b (p * X * s) = normLinear b (p * Y * s)
  iseqv :=
    ⟨fun _ _ _ => rfl, fun h p s => (h p s).symm, fun h g p s => (h p s).trans (g p s)⟩
  add' {X Y U V} h g p s := by
    simp only [mul_add, add_mul, map_add, h, g]
  mul' {X Y U V} h g p s := by
    exact (by simpa only [mul_assoc] using h p (U * s) :
      normLinear b (p * (X * U) * s) = normLinear b (p * (Y * U) * s)).trans
        (by simpa only [mul_assoc] using g (p * Y) s)

private theorem wordCongruence_rel [WellFoundedLT I] (b : Module.Basis I K L) (x y : L) :
    wordCongruence b (basisLetter b x * basisLetter b y)
      (basisLetter b ⁅x, y⁆ + basisLetter b y * basisLetter b x) := by
  intro p s
  have h := relation_annihilated b x y p s
  simp only [mul_sub, sub_mul, map_sub, sub_eq_iff_eq_add, zero_add] at h
  simpa only [mul_add, add_mul, map_add] using h

open UniversalEnvelopingAlgebra in
private noncomputable def evalWords (b : Module.Basis I K L) :
    WordSpace K I →ₐ[K] UniversalEnvelopingAlgebra K L :=
  MonoidAlgebra.lift K (UniversalEnvelopingAlgebra K L) (FreeMonoid I)
    (FreeMonoid.lift (fun i => ι K (b i)))

omit [LinearOrder I] in
private theorem evalWords_letter (b : Module.Basis I K L) (i : I) :
    evalWords b (word K [i]) = UniversalEnvelopingAlgebra.ι K (b i) := by
  simp only [evalWords, word, FreeMonoid.ofList_singleton, MonoidAlgebra.lift_single, one_smul,
    FreeMonoid.lift_eval_of]

omit [LinearOrder I] in
private theorem eval_basisLetter (b : Module.Basis I K L) (u : L) :
    evalWords b (basisLetter b u) = UniversalEnvelopingAlgebra.ι K u := by
  let : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
  have h : (evalWords b).toLinearMap.comp (basisLetter b) =
      (UniversalEnvelopingAlgebra.ι (L := L) K).toLinearMap := by
    apply b.ext
    intro i
    exact (congrArg (evalWords b) (basisLetter_basis b i)).trans (evalWords_letter b i)
  exact congrArg (fun f : L →ₗ[K] UniversalEnvelopingAlgebra K L => f u) h

private noncomputable def tensorWords (b : Module.Basis I K L) :
    TensorAlgebra K L →ₐ[K] WordSpace K I :=
  TensorAlgebra.lift K (basisLetter b)

omit [LinearOrder I] in
private theorem eval_tensorWords (b : Module.Basis I K L) :
    (evalWords b).comp (tensorWords b) = UniversalEnvelopingAlgebra.mkAlgHom K L := by
  apply TensorAlgebra.hom_ext
  apply LinearMap.ext
  intro x
  change evalWords b (tensorWords b (TensorAlgebra.ι K x)) = UniversalEnvelopingAlgebra.ι K x
  rw [tensorWords, TensorAlgebra.lift_ι_apply, eval_basisLetter]

omit [LinearOrder I] in
private theorem evalWords_surjective (b : Module.Basis I K L) :
    Function.Surjective (evalWords b) := by
  intro x
  have h : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom K L) :=
    RingCon.mkₐ_surjective _
  obtain ⟨z, rfl⟩ := h x
  exact ⟨tensorWords b z, AlgHom.congr_fun (eval_tensorWords b) z⟩

omit [LinearOrder I] in
private theorem tensorWords_word_preimage (b : Module.Basis I K L) :
    Function.Surjective (tensorWords b) := by
  intro w
  have h (l : List I) : word K l ∈ (tensorWords b).range := by
    induction l with
    | nil => simpa only [word_nil] using (tensorWords b).range.one_mem
    | cons i w ih =>
      have hi : word K [i] ∈ (tensorWords b).range := by
        refine ⟨TensorAlgebra.ι K (b i), ?_⟩
        change tensorWords b (TensorAlgebra.ι K (b i)) = _
        rw [tensorWords, TensorAlgebra.lift_ι_apply, basisLetter_basis]
      rw [word_cons]
      exact (tensorWords b).range.mul_mem hi ih
  change w ∈ (tensorWords b).range
  induction w using MonoidAlgebra.induction_linear with
  | zero => exact (tensorWords b).range.zero_mem
  | add x y hx hy => exact (tensorWords b).range.add_mem hx hy
  | single m a =>
    rw [single_eq_smul_word]
    exact (tensorWords b).range.smul_mem (h _) a

private theorem norm_factor [WellFoundedLT I] (b : Module.Basis I K L)
    {x y : WordSpace K I} (h : evalWords b x = evalWords b y) :
    normLinear b x = normLinear b y := by
  obtain ⟨x, rfl⟩ := tensorWords_word_preimage b x
  obtain ⟨y, rfl⟩ := tensorWords_word_preimage b y
  change (evalWords b).comp (tensorWords b) x = (evalWords b).comp (tensorWords b) y at h
  rw [eval_tensorWords] at h
  have hc : UniversalEnvelopingAlgebra.ringCon K L x y := Quotient.exact h
  have H : UniversalEnvelopingAlgebra.ringCon K L ≤
      (wordCongruence b).comap (tensorWords b).toRingHom := by
    rw [UniversalEnvelopingAlgebra.ringCon, RingCon.ringConGen_le]
    intro u v h
    cases h with
    | lie_compat x y =>
      change wordCongruence b (tensorWords b (TensorAlgebra.ι K ⁅x, y⁆ +
        TensorAlgebra.ι K y * TensorAlgebra.ι K x)) (tensorWords b (TensorAlgebra.ι K x * TensorAlgebra.ι K y))
      simp only [tensorWords, map_add, map_mul, TensorAlgebra.lift_ι_apply]
      intro p s
      exact (wordCongruence_rel b x y p s).symm
  have hctx : wordCongruence b (tensorWords b x) (tensorWords b y) := H hc
  simpa only [one_mul, mul_one] using hctx 1 1

private theorem normalize_eval [WellFoundedLT I] (b : Module.Basis I K L) (w : List I) :
    evalWords b (normalize b w) = evalWords b (word K w) := by
  classical
  let : LieRing (UniversalEnvelopingAlgebra K L) := LieRing.ofAssociativeRing
  refine (List.Shortlex.wf (wellFounded_lt (α := I))).induction
    (C := fun w => evalWords b (normalize b w) = evalWords b (word K w)) w ?_
  intro w ih
  rw [normalize_eq]
  split
  next hex =>
    let r := Classical.choice hex
    change evalWords b (normalize b (r.pre ++ r.right :: r.left :: r.post) +
      atLetter b (normalize b) r.pre r.post ⁅b r.left, b r.right⁆) = evalWords b (word K w)
    have hswap : Smaller (r.pre ++ r.right :: r.left :: r.post) w :=
      Eq.mpr (congrArg (Smaller _) r.word) (swap_smaller r.pre r.post r.inv)
    have hl : (evalWords b).toLinearMap.comp (atLetter b (normalize b) r.pre r.post) =
        ((evalWords b).toLinearMap.comp (ctxMap K (word K r.pre) (word K r.post))).comp
          (basisLetter b) := by
      apply b.ext
      intro i
      have h : Smaller (r.pre ++ i :: r.post) w :=
        Eq.mpr (congrArg (Smaller _) r.word) (contract_smaller r.pre r.post r.left r.right i)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, atLetter_basis, ih _ h,
        ctxMap_apply, basisLetter_basis, ← word_append, List.append_assoc, List.singleton_append]
    have he := congrArg (fun f : L →ₗ[K] UniversalEnvelopingAlgebra K L =>
      f ⁅b r.left, b r.right⁆) hl
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ctxMap_apply, map_mul,
      eval_basisLetter] at he
    rw [map_add, ih _ hswap, he]
    have hright : word K w = word K r.pre * (word K [r.left] * (word K [r.right] * word K r.post)) :=
      (congrArg (word K) r.word).trans (by
        simp only [word_append K r.pre (r.left :: r.right :: r.post),
          word_cons K r.left (r.right :: r.post), word_cons K r.right r.post])
    have hLie := (UniversalEnvelopingAlgebra.ι K).map_lie (b r.left) (b r.right)
    rw [LieRing.of_associative_ring_bracket] at hLie
    rw [hright]
    simp only [word_append, word_cons K r.right (r.left :: r.post),
      word_cons K r.left r.post, map_mul, evalWords_letter, hLie]
    noncomm_ring
  next _ => rfl

private theorem eval_normLinear [WellFoundedLT I] (b : Module.Basis I K L) (a : WordSpace K I) :
    evalWords b (normLinear b a) = evalWords b a := by
  have e : (evalWords b).toLinearMap.comp (normLinear b) = (evalWords b).toLinearMap := by
    apply (MonoidAlgebra.basis (FreeMonoid I) K).ext
    intro m
    change evalWords b (normLinear b (word K (FreeMonoid.toList m))) =
      evalWords b (word K (FreeMonoid.toList m))
    rw [normLinear_word, normalize_eval]
  exact congrArg (fun f : WordSpace K I →ₗ[K] UniversalEnvelopingAlgebra K L => f a) e

omit [LinearOrder I] in
private theorem atLetter_mem (b : Module.Basis I K L) {V : Type*} [AddCommGroup V]
    [Module K V] (f : List I → V) (p s : List I) (M : Submodule K V) (u : L)
    (h : ∀ i, f (p ++ i :: s) ∈ M) :
    atLetter b f p s u ∈ M := by
  rw [atLetter, Module.Basis.constr_apply, Finsupp.sum]
  exact M.sum_mem fun i _ => M.smul_mem _ (h i)

private theorem sorted_of_no_redex (w : List I) (h : ¬ Nonempty (Redex w)) :
    w.Pairwise (· ≤ ·) := by
  induction w with
  | nil => exact .nil
  | cons i w ih =>
    have htail : w.Pairwise (· ≤ ·) := ih (fun ⟨r⟩ =>
      h ⟨⟨i :: r.pre, r.left, r.right, r.post, congrArg (i :: ·) r.word, r.inv⟩⟩)
    cases w with
    | nil => simp
    | cons j s =>
      have hij : i ≤ j := le_of_not_gt fun inv => h ⟨⟨[], i, j, s, rfl, inv⟩⟩
      refine List.pairwise_cons.mpr ⟨?_, htail⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hij
      · exact hij.trans ((List.pairwise_cons.mp htail).1 k hk)

private noncomputable abbrev sortedSpace (K I : Type*) [Field K] [LinearOrder I] :
    Submodule K (WordSpace K I) :=
  MonoidAlgebra.supported K K {w : FreeMonoid I | (FreeMonoid.toList w).Pairwise (· ≤ ·)}

private theorem normalize_sorted [WellFoundedLT I] (b : Module.Basis I K L) (w : List I) :
    normalize b w ∈ sortedSpace K I := by
  classical
  refine (List.Shortlex.wf (wellFounded_lt (α := I))).induction
    (C := fun w => normalize b w ∈ sortedSpace K I) w ?_
  intro w ih
  rw [normalize_eq]
  split
  next hex =>
    let r := Classical.choice hex
    refine (sortedSpace K I).add_mem
      (ih _ (Eq.mpr (congrArg (Smaller _) r.word) (swap_smaller r.pre r.post r.inv))) ?_
    apply atLetter_mem
    intro i
    exact ih _ (Eq.mpr (congrArg (Smaller _) r.word)
      (contract_smaller r.pre r.post r.left r.right i))
  next hn =>
    apply MonoidAlgebra.mem_supported.mpr
    simpa [word, MonoidAlgebra.coeff_single] using sorted_of_no_redex w hn

private theorem normLinear_sorted [WellFoundedLT I] (b : Module.Basis I K L) (a : WordSpace K I) :
    normLinear b a ∈ sortedSpace K I := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact (sortedSpace K I).zero_mem
  | add a c ha hc => rw [map_add]; exact (sortedSpace K I).add_mem ha hc
  | single m r =>
    rw [single_eq_smul_word, map_smul, normLinear_word]
    exact (sortedSpace K I).smul_mem r (normalize_sorted b _)

private noncomputable def exponents (w : List I) : I →₀ ℕ :=
  Multiset.toFinsupp (w : Multiset I)

private theorem exponents_append (p s : List I) :
    exponents (p ++ s) = exponents p + exponents s := by
  rw [exponents, ← Multiset.coe_add, Multiset.toFinsupp_add]
  rfl

private theorem exponents_swap (p s : List I) (i j : I) :
    exponents (p ++ i :: j :: s) = exponents (p ++ j :: i :: s) := by
  apply congrArg Multiset.toFinsupp
  exact Multiset.coe_eq_coe.mpr ((List.Perm.swap j i s).append_left p)

-- In a fixed degree each word maps to the commutative monomial with the same exponents.
private noncomputable def degreeEval (K : Type*) [Field K] (I : Type*) [LinearOrder I] (n : ℕ) :
    WordSpace K I →ₗ[K] MvPolynomial I K :=
  (MonoidAlgebra.basis (FreeMonoid I) K).constr K fun w =>
    if (FreeMonoid.toList w).length = n then
      MvPolynomial.monomial (exponents (FreeMonoid.toList w)) 1
    else 0

private theorem degreeEval_word (n : ℕ) (w : List I) :
    degreeEval K I n (word K w) =
      if w.length = n then MvPolynomial.monomial (exponents w) 1 else 0 :=
  (MonoidAlgebra.basis (FreeMonoid I) K).constr_basis K _ (FreeMonoid.ofList w)

private theorem degreeEval_normalize [WellFoundedLT I] (b : Module.Basis I K L) (n : ℕ)
    (w : List I) (h : w.length ≤ n) :
    degreeEval K I n (normalize b w) = degreeEval K I n (word K w) := by
  classical
  revert h
  refine (List.Shortlex.wf (wellFounded_lt (α := I))).induction
    (C := fun w => w.length ≤ n →
      degreeEval K I n (normalize b w) = degreeEval K I n (word K w)) w ?_
  intro w ih h
  rw [normalize_eq]
  split
  next hex =>
    let r := Classical.choice hex
    change degreeEval K I n (normalize b (r.pre ++ r.right :: r.left :: r.post) +
      atLetter b (normalize b) r.pre r.post ⁅b r.left, b r.right⁆) = _
    have hs : (r.pre ++ r.right :: r.left :: r.post).length = w.length := by
      conv_rhs => rw [r.word]
      simp
    have hswap : Smaller (r.pre ++ r.right :: r.left :: r.post) w :=
      Eq.mpr (congrArg (Smaller _) r.word) (swap_smaller r.pre r.post r.inv)
    have hz : (degreeEval K I n).comp (atLetter b (normalize b) r.pre r.post) = 0 := by
      apply b.ext
      intro i
      have hd : (r.pre ++ i :: r.post).length < w.length := by
        conv_rhs => rw [r.word]
        simp
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, atLetter_basis,
        ih _ (.of_length_lt hd) (hd.le.trans h), degreeEval_word, if_neg (hd.trans_le h).ne]
    have hz' := LinearMap.congr_fun hz ⁅b r.left, b r.right⁆
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hz'
    rw [map_add, ih _ hswap (hs.le.trans h), hz', add_zero, degreeEval_word, degreeEval_word, hs]
    have he : exponents (r.pre ++ r.right :: r.left :: r.post) = exponents w :=
      (exponents_swap r.pre r.post r.right r.left).trans (congrArg exponents r.word.symm)
    rw [he]
  next _ => rfl

private theorem degreeEval_normalize_product [WellFoundedLT I] (b : Module.Basis I K L)
    (m n : ℕ) (p q : List I) (hp : p.length ≤ m) (hq : q.length ≤ n) :
    degreeEval K I (m + n) (normLinear b (word K p * word K q)) =
      degreeEval K I m (word K p) * degreeEval K I n (word K q) := by
  rw [← word_append, normLinear_word, degreeEval_normalize b _ _ (by simpa using add_le_add hp hq)]
  simp only [degreeEval_word, List.length_append, exponents_append]
  by_cases ep : p.length = m
  · by_cases eq : q.length = n
    · simp [ep, eq, MvPolynomial.monomial_mul]
    · have hne : p.length + q.length ≠ m + n := by omega
      simp [ep, eq]
  · have hne : p.length + q.length ≠ m + n := by omega
    simp [ep, hne]

private theorem degreeEval_mul [WellFoundedLT I] (b : Module.Basis I K L)
    (m n : ℕ) (a c : WordSpace K I)
    (ha : ∀ i ∈ a.coeff.support, (FreeMonoid.toList i).length ≤ m)
    (hc : ∀ j ∈ c.coeff.support, (FreeMonoid.toList j).length ≤ n) :
    degreeEval K I (m + n) (normLinear b (a * c)) =
      degreeEval K I m a * degreeEval K I n c := by
  classical
  have reprA : a = ∑ i ∈ a.coeff.support, MonoidAlgebra.single i (a.coeff i) :=
    a.sum_coeff_single.symm
  have reprC : c = ∑ j ∈ c.coeff.support, MonoidAlgebra.single j (c.coeff j) :=
    c.sum_coeff_single.symm
  conv_lhs => rw [reprA, reprC]
  conv_rhs => rw [reprA, reprC]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [single_eq_smul_word, smul_mul_assoc, mul_smul_comm, map_smul]
  rw [degreeEval_normalize_product b m n _ _ (ha j hj) (hc i hi)]

private theorem degreeEval_nonzero (a : WordSpace K I) (ha : a ≠ 0)
    (hs : a ∈ sortedSpace K I) :
    ∃ n, (∀ i ∈ a.coeff.support, (FreeMonoid.toList i).length ≤ n) ∧
      degreeEval K I n a ≠ 0 := by
  classical
  have hex : a.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h => ha (MonoidAlgebra.coeff_injective h))
  obtain ⟨i, hi, hmax⟩ := a.coeff.support.exists_max_image (fun i => (FreeMonoid.toList i).length) hex
  let n := (FreeMonoid.toList i).length
  let e := exponents (FreeMonoid.toList i)
  refine ⟨n, hmax, ?_⟩
  have sorted := MonoidAlgebra.mem_supported.mp hs
  have hcoef : MvPolynomial.coeff e (degreeEval K I n a) = a.coeff i := by
    conv_lhs => rw [← a.sum_coeff_single]
    simp only [Finsupp.sum, map_sum, MvPolynomial.coeff_sum, single_eq_smul_word,
      map_smul, degreeEval_word]
    rw [Finset.sum_eq_single i]
    · simp [n, e]
    · intro j hj hji
      have hne : exponents (FreeMonoid.toList j) ≠ e := by
        intro h
        have hperm := Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective h)
        exact hji (FreeMonoid.toList.injective (hperm.eq_of_pairwise' (sorted hj) (sorted hi)))
      split <;> simp [hne]
    · exact fun hn => (hn hi).elim
  intro h
  have hcoeff : a.coeff i = 0 := hcoef.symm.trans (by simp [h])
  exact (Finsupp.mem_support_iff.mp hi) hcoeff

private theorem enveloping_no_zero_divisors (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    NoZeroDivisors (UniversalEnvelopingAlgebra K L) := by
  classical
  let I := Module.Basis.ofVectorSpaceIndex K L
  obtain ⟨order, wf⟩ := exists_wellFoundedLT I
  let : LinearOrder I := order
  let : WellFoundedLT I := wf
  let b : Module.Basis I K L := Module.Basis.ofVectorSpace K L
  constructor
  intro x y hxy
  by_contra! hz
  obtain ⟨x', hx'⟩ := evalWords_surjective b x
  obtain ⟨y', hy'⟩ := evalWords_surjective b y
  let a := normLinear b x'
  let c := normLinear b y'
  have ea : evalWords b a = x := (eval_normLinear b x').trans hx'
  have ec : evalWords b c = y := (eval_normLinear b y').trans hy'
  have ha : a ≠ 0 := by
    intro h
    exact hz.1 (by simpa [h] using ea.symm)
  have hc : c ≠ 0 := by
    intro h
    exact hz.2 (by simpa [h] using ec.symm)
  obtain ⟨m, hma, hm⟩ := degreeEval_nonzero a ha (normLinear_sorted b x')
  obtain ⟨n, hnc, hn⟩ := degreeEval_nonzero c hc (normLinear_sorted b y')
  have hz' : normLinear b (a * c) = 0 := by
    have h : evalWords b (a * c) = evalWords b 0 := by
      simpa only [map_mul, ea, ec, map_zero] using hxy
    simpa only [map_zero] using norm_factor b h
  have product := degreeEval_mul b m n a c hma hnc
  rw [hz', map_zero] at product
  exact (mul_ne_zero hm hn) product.symm

end MO225283

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225283.main) := by
  rintro ⟨K, hK, L, hL, hKL, _, x, y, hx, hy, hxy⟩
  let : Field K := hK
  let : LieRing L := hL
  let : LieAlgebra K L := hKL
  exact ((MO225283.enveloping_no_zero_divisors K L).eq_zero_or_eq_zero_of_mul_eq_zero hxy).elim hx hy
