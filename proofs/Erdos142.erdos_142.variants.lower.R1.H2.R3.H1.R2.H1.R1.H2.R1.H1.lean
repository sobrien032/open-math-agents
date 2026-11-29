import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1
import Mathlib

/-! Counting arithmetic progressions in an interval embedded in a cyclic group.
The finite counting argument uses the interval as the reference measure. -/

namespace EventIntervalCube

open Finset

def paths (k p : ℕ) [NeZero p] (S : Finset ℕ) : Finset (ZMod p × ZMod p) :=
  univ.filter fun w => ∀ i : Fin k, (w.1 + (i.val : ZMod p) * w.2).val ∈ S

/-- All successive differences have the same ordinary sign inside an interval
shorter than half the modulus. An arithmetic progression therefore unwraps
either in its given order or in reverse. -/
theorem no_wrap {k N p : ℕ} [NeZero p] (_hk : 2 ≤ k) (hp : 2 * N < p)
    {S : Finset ℕ} (sub : S ⊆ Icc 1 N)
    (free : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S)
    {x d : ZMod p} (inside : ∀ i < k, (x + (i : ZMod p) * d).val ∈ S) : d = 0 := by
  by_contra hd
  let z (i : ℕ) := x + (i : ZMod p) * d
  have pos : 0 < d.val := by
    by_contra! bad
    apply hd
    apply ZMod.val_injective p
    simpa using Nat.eq_zero_of_le_zero bad
  have next (i : ℕ) : z (i+1) = z i + d := by simp [z, add_mul, add_assoc]
  have bound (i : ℕ) (hi : i < k) : (z i).val ≤ N := (mem_Icc.mp (sub (inside i hi))).2
  by_cases forward : d.val ≤ N
  · have rep (i : ℕ) (hi : i < k) : (z i).val = (z 0).val + i * d.val := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h := bound i (by omega)
        rw [next, ZMod.val_add_of_lt (by omega), ih (by omega), Nat.succ_mul]
        omega
    exact free ⟨(z 0).val, d.val, pos, fun i hi => rep i hi ▸ inside i hi⟩
  · have back (i : ℕ) (hi : i+1 < k) : (z (i+1)).val + (p - d.val) = (z i).val := by
      have bd := bound (i+1) hi
      have turn : p ≤ (z i).val + d.val := by
        by_contra! small
        rw [next, ZMod.val_add_of_lt small] at bd
        omega
      have eq := ZMod.val_add_val_of_le (a := z i) (b := d) turn
      rw [← next] at eq
      have := ZMod.val_lt d
      omega
    have rep (i : ℕ) (hi : i < k) :
        (z (k-1-i)).val = (z (k-1)).val + i * (p-d.val) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hj : k-1-(i+1)+1 = k-1-i := by omega
        have hb := back (k-1-(i+1)) (by omega)
        rw [hj, ih (by omega)] at hb
        rw [Nat.succ_mul]
        omega
    refine free ⟨(z (k-1)).val, p-d.val, Nat.sub_pos_of_lt (ZMod.val_lt d), ?_⟩
    intro i hi
    rw [← rep i hi]
    exact inside _ (by omega)

theorem sparse_paths {k N p : ℕ} [NeZero p] (hk : 2 ≤ k) (hp : 2*N < p)
    {S : Finset ℕ} (sub : S ⊆ Icc 1 N)
    (free : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S) :
    (paths k p S).card ≤ S.card := by
  classical
  have diff {w : ZMod p × ZMod p} (hw : w ∈ paths k p S) : w.2 = 0 :=
    no_wrap hk hp sub free (fun i hi => (mem_filter.mp hw).2 ⟨i,hi⟩)
  apply card_le_card_of_injOn (fun w : ZMod p × ZMod p => w.1.val)
  · intro w hw
    simpa using (mem_filter.mp hw).2 (⟨0, by omega⟩ : Fin k)
  · intro v hv w hw eq
    exact Prod.ext (ZMod.val_injective p eq) ((diff hv).trans (diff hw).symm)

/-- A rectangle of forward progressions stays inside the interval, including
the boundary starts and the zero step. -/
theorem interval_paths {k N p : ℕ} [NeZero p] (hk : 2 ≤ k) (hN : k ≤ N)
    (hp : 2*N < p) :
    N ^ 2 ≤ 8 * k * (paths k p (Icc 1 N)).card := by
  classical
  let starts := Icc 1 (N/2)
  let steps := range (N/(2*k)+1)
  have embed : (starts ×ˢ steps).card ≤ (paths k p (Icc 1 N)).card := by
    apply card_le_card_of_injOn (fun w : ℕ × ℕ => ((w.1 : ZMod p), (w.2 : ZMod p)))
    · intro w hw
      obtain ⟨hx,hd⟩ := mem_product.mp hw
      obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
      have hd' : w.2 ≤ N/(2*k) := Nat.le_of_lt_succ (mem_range.mp hd)
      have budget : 2 * (k * w.2) ≤ N := calc
        2 * (k * w.2) = w.2 * (2*k) := by ring
        _ ≤ N/(2*k)*(2*k) := Nat.mul_le_mul_right _ hd'
        _ ≤ N := Nat.div_mul_le_self _ _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro i
      have small := Nat.mul_le_mul_right w.2 (Nat.le_of_lt i.isLt)
      have upper : w.1 + i.val * w.2 ≤ N := by omega
      change ((w.1 : ZMod p) + (i.val : ZMod p)*(w.2 : ZMod p)).val ∈ Icc 1 N
      rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
      exact mem_Icc.mpr ⟨by omega, upper⟩
    · intro v hv w hw eq
      have lt {u : ℕ × ℕ} (hu : u ∈ starts ×ˢ steps) : u.1 < p ∧ u.2 < p := by
        obtain ⟨h₁,h₂⟩ := mem_product.mp hu
        have a := (mem_Icc.mp h₁).2
        have b := mem_range.mp h₂
        have c := Nat.div_le_self N (2*k)
        change u.2 < N/(2*k)+1 at b
        omega
      have lx := congrArg (fun u : ZMod p × ZMod p => u.1.val) eq
      have ld := congrArg (fun u : ZMod p × ZMod p => u.2.val) eq
      dsimp only at lx ld
      rw [ZMod.val_natCast_of_lt (lt hv).1, ZMod.val_natCast_of_lt (lt hw).1] at lx
      rw [ZMod.val_natCast_of_lt (lt hv).2, ZMod.val_natCast_of_lt (lt hw).2] at ld
      exact Prod.ext lx ld
  have room : N < (N/(2*k)+1)*(2*k) := by
    have := Nat.mod_lt N (show 0 < 2*k by omega)
    have h := Nat.div_add_mod N (2*k)
    rw [Nat.add_mul, Nat.mul_comm (N/(2*k)) (2*k)]
    omega
  have a : N ≤ 3*(N/2) := by omega
  have rect : N*N ≤ (3*(N/2))*((N/(2*k)+1)*(2*k)) :=
    Nat.mul_le_mul a (Nat.le_of_lt room)
  have slots : (N/2)*(N/(2*k)+1) ≤ (paths k p (Icc 1 N)).card := by
    simpa [starts,steps] using embed
  calc
    N^2 = N*N := by ring
    _ ≤ 6*k*((N/2)*(N/(2*k)+1)) := by convert rect using 1; ring
    _ ≤ 6*k*(paths k p (Icc 1 N)).card := Nat.mul_le_mul_left _ slots
    _ ≤ 8*k*(paths k p (Icc 1 N)).card := Nat.mul_le_mul_right _ (by omega)

/-- The interval reference measure has a positive, explicitly quantified
excess of progressions over the actual set. Both counts are unnormalized. -/
theorem interval_count_gap {k N p : ℕ} [NeZero p] (hk : 5 ≤ k) (hN : k ≤ N)
    (hp : 2*N < p) (hp' : p ≤ 4*N) {S : Finset ℕ} (sub : S ⊆ Icc 1 N)
    (free : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S)
    (thick : 64*(k : ℝ) ≤ (N : ℝ)*((S.card : ℝ)/N)^(k-1)) :
    let δ : ℝ := (S.card : ℝ)/N
    δ^k*(p : ℝ)^2/(256*k) ≤ δ^k*((paths k p (Icc 1 N)).card : ℝ) - (paths k p S).card := by
  dsimp only
  let δ : ℝ := (S.card : ℝ)/N
  change δ^k*(p : ℝ)^2/(256*k) ≤ δ^k*((paths k p (Icc 1 N)).card : ℝ) - (paths k p S).card
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have kh : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have dn : 0 ≤ δ := by dsimp [δ]; positivity
  have weight : δ * (N : ℝ) = S.card := by dsimp [δ]; field_simp
  have factor : δ^(k-1)*δ = δ^k := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have sparse : ((paths k p S).card : ℝ) ≤ S.card := by exact_mod_cast sparse_paths (by omega) hp sub free
  have diag : 64*(k : ℝ)*((paths k p S).card : ℝ) ≤ δ^k*(N : ℝ)^2 := calc
    _ ≤ (64*k)*(S.card : ℝ) := mul_le_mul_of_nonneg_left sparse (by positivity)
    _ ≤ ((N : ℝ)*δ^(k-1))*(δ*N) := by rw [weight]; exact mul_le_mul_of_nonneg_right thick (by positivity)
    _ = (δ^(k-1)*δ)*(N : ℝ)^2 := by ring
    _ = _ := by rw [factor]
  have ic : (N : ℝ)^2 ≤ 8*k*((paths k p (Icc 1 N)).card : ℝ) := by
    exact_mod_cast interval_paths (by omega : 2 ≤ k) hN hp
  have cp : (p : ℝ) ≤ 4*N := by exact_mod_cast hp'
  have squared : (p : ℝ)^2 ≤ (4*(N : ℝ))^2 := pow_le_pow_left₀ (by positivity) cp 2
  apply (div_le_iff₀ (by positivity : 0 < 256*(k : ℝ))).2
  nlinarith only [diag, mul_le_mul_of_nonneg_left ic (pow_nonneg dn k),
    mul_le_mul_of_nonneg_left squared (pow_nonneg dn k),
    mul_nonneg (pow_nonneg dn k) (sq_nonneg (N : ℝ))]

end EventIntervalCube

/- Finite averaging and a differencing proof of the generalized von Neumann
inequality for progressions over a prime field. The mathematical sources are
W. T. Gowers's uniformity norms and Ben Green and Terence Tao, An inverse
theorem for the Gowers U³(G) norm, Proposition 1.11 and Corollary 1.12.
The interval count and the constants for this statement are proved below. -/

namespace EventIntervalCube

open Finset

noncomputable def mean {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ := (∑ x, f x)/p

section Means

variable {p : ℕ} [NeZero p]

theorem mean_congr {f g : ZMod p → ℝ} (h : ∀ x, f x = g x) : mean f = mean g :=
  congrArg mean (funext h)

theorem mean_mono {f g : ZMod p → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg p)

theorem mean_const (a : ℝ) : mean (fun _ : ZMod p => a) = a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp [mean, ZMod.card, nsmul_eq_mul, hp]

theorem mean_nonneg {f : ZMod p → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f := by
  simpa only [mean_const] using mean_mono h

theorem mean_add (f g : ZMod p → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by simp [mean, sum_add_distrib, add_div]

theorem mean_mul_left (a : ℝ) (f : ZMod p → ℝ) :
    mean (fun x => a * f x) = a * mean f := by rw [mean, mean, ← mul_sum]; ring

theorem mean_perm (e : ZMod p ≃ ZMod p) (f : ZMod p → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  unfold mean
  rw [e.sum_comp f]

theorem mean_shift (f : ZMod p → ℝ) (t : ZMod p) :
    mean (fun x => f (x+t)) = mean f := mean_perm (Equiv.addRight t) f

theorem mean_swap (f : ZMod p → ZMod p → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean fun x => f x y) := by
  unfold mean
  simp only [← sum_div]
  rw [sum_comm]

theorem mean_reverse (f : ZMod p → ZMod p → ZMod p → ℝ) :
    mean (fun x => mean fun y => mean fun z => f x y z) =
      mean (fun z => mean fun y => mean fun x => f x y z) := calc
  _ = mean (fun x => mean fun z => mean fun y => f x y z) := mean_congr fun x => mean_swap (f x)
  _ = mean (fun z => mean fun x => mean fun y => f x y z) := mean_swap _
  _ = _ := mean_congr fun _ => mean_swap _

theorem mean_square (f : ZMod p → ℝ) : (mean f)^2 ≤ mean fun x => (f x)^2 := by
  have h := mean_nonneg (p := p) (f := fun x => (f x - mean f)^2) fun _ => sq_nonneg _
  have expand (x : ZMod p) : (f x-mean f)^2 = (f x)^2 + (-(2*mean f)*(f x) + (mean f)^2) := by ring
  rw [mean_congr expand, mean_add, mean_add, mean_mul_left, mean_const] at h
  linarith

theorem mean_power (s : ℕ) (f : ZMod p → ℝ) :
    (mean f)^(2^s) ≤ mean fun x => (f x)^(2^s) := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    have lift := pow_le_pow_left₀ (sq_nonneg (mean f)) (mean_square f) (2^s)
    calc
      (mean f)^(2^(s+1)) = ((mean f)^2)^(2^s) := by rw [← pow_mul, pow_succ']
      _ ≤ (mean fun x => (f x)^2)^(2^s) := lift
      _ ≤ mean fun x => ((f x)^2)^(2^s) := ih _
      _ = _ := mean_congr fun _ => by rw [← pow_mul, pow_succ']

theorem mean_difference_product (f : ZMod p → ℝ) :
    (mean f)^2 = mean fun d => mean fun r => f d * f (d+r) := by
  calc
    _ = mean fun d => mean f * f d := by rw [mean_mul_left]; ring
    _ = _ := mean_congr fun d => by
      rw [mean_mul_left]
      simp only [add_comm d, mean_shift]
      ring

noncomputable def pairMean (f : ZMod p → ZMod p → ℝ) : ℝ :=
  mean fun d => mean fun x => f x d

/-- Lose the bounded function at slope c using Cauchy–Schwarz on its fiber.
The new direction r moves the base point by -c*r. -/
theorem difference_bound (c : ZMod p) (F : ZMod p → ZMod p → ℝ)
    (b : ZMod p → ℝ) (hb : ∀ x, |b x| ≤ 1) :
    (pairMean fun x d => b (x+c*d) * F x d)^2 ≤
      mean fun r => pairMean fun x d => F x d * F (x-c*r) (d+r) := by
  let B (y : ZMod p) := mean fun d => F (y-c*d) d
  have project : (pairMean fun x d => b (x+c*d)*F x d) = mean fun y => b y * B y := calc
    _ = mean (fun d => mean fun y => b y * F (y-c*d) d) := by
      apply mean_congr
      intro d
      simpa only [add_sub_cancel_right] using mean_shift (fun y => b y * F (y-c*d) d) (c*d)
    _ = mean (fun y => mean fun d => b y * F (y-c*d) d) := mean_swap _
    _ = _ := mean_congr fun _ => mean_mul_left _ _
  rw [project]
  calc
    _ ≤ mean (fun y => (b y * B y)^2) := mean_square _
    _ ≤ mean (fun y => (B y)^2) := by
      apply mean_mono
      intro y
      have hsq : (b y)^2 ≤ 1 := by
        obtain ⟨lo, hi⟩ := abs_le.mp (hb y)
        nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1 + b y by linarith)]
      rw [mul_pow]
      simpa using mul_le_mul_of_nonneg_right hsq (sq_nonneg (B y))
    _ = mean (fun y => mean fun d => mean fun r => F (y-c*d) d * F (y-c*(d+r)) (d+r)) :=
      mean_congr fun _ => mean_difference_product _
    _ = mean (fun r => mean fun d => mean fun y => F (y-c*d) d * F (y-c*(d+r)) (d+r)) :=
      mean_reverse _
    _ = _ := by
      apply mean_congr; intro r
      apply mean_congr; intro d
      symm
      have shift (x : ZMod p) : x+c*d-c*(d+r) = x-c*r := by ring
      simpa only [shift, add_sub_cancel_right] using
        mean_shift (fun y => F (y-c*d) d * F (y-c*(d+r)) (d+r)) (c*d)

end Means

noncomputable def cube {p : ℕ} [NeZero p] : ℕ → (ZMod p → ℝ) → ℝ
  | 0, g => mean g
  | s+1, g => mean fun t => cube s (fun x => g x * g (x+t))

noncomputable def mixed {p : ℕ} [NeZero p] {ι : Type*} (V : Finset ι)
    (g : ZMod p → ℝ) (c : ι → ZMod p) (h : ι → ZMod p → ℝ) : ℝ :=
  pairMean fun x d => g x * ∏ i ∈ V, h i (x + c i*d)

/-- Average a product of bounded functions at nonzero slopes against g.
Each Cauchy–Schwarz step removes one bounded factor. -/
theorem mixed_bound {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] (V : Finset ι)
    (g : ZMod p → ℝ) (c : ι → ZMod p) (h : ι → ZMod p → ℝ)
    (hc : ∀ i ∈ V, c i ≠ 0) (hh : ∀ i ∈ V, ∀ x, |h i x| ≤ 1) :
    (mixed V g c h)^(2^V.card) ≤ cube V.card g := by
  induction V using Finset.induction_on generalizing g h with
  | empty => simp [mixed, pairMean, cube, mean_const]
  | @insert j U hj ih =>
    have cj : c j ≠ 0 := hc j (mem_insert_self ..)
    have small : ∀ i ∈ U, c i ≠ 0 := fun i hi => hc i (mem_insert_of_mem hi)
    let diff (r x : ZMod p) := g x * g (x + (-c j)*r)
    let pair (r : ZMod p) (i : ι) (x : ZMod p) := h i x * h i (x + (c i-c j)*r)
    let F (x d : ZMod p) := g x * ∏ i ∈ U, h i (x+c i*d)
    have step : (mixed (insert j U) g c h)^2 ≤ mean fun r => mixed U (diff r) c (pair r) := by
      have eq : mixed (insert j U) g c h = pairMean fun x d => h j (x+c j*d) * F x d := by
        unfold mixed pairMean F
        apply mean_congr; intro d
        apply mean_congr; intro x
        dsimp only
        rw [prod_insert hj]; ring
      rw [eq]
      refine (difference_bound (c j) F (h j) (hh j (mem_insert_self ..))).trans_eq ?_
      apply mean_congr; intro r
      unfold mixed pairMean
      apply mean_congr; intro d
      apply mean_congr; intro x
      dsimp [pair, diff, F]
      rw [prod_mul_distrib]
      have arg (i : ι) : x-c j*r+c i*(d+r) = x+c i*d+(c i-c j)*r := by ring
      simp only [arg, neg_mul, ← sub_eq_add_neg]
      ring
    have bounded (r : ZMod p) (i : ι) (hi : i ∈ U) (x : ZMod p) : |pair r i x| ≤ 1 := by
      have hb := hh i (mem_insert_of_mem hi)
      dsimp only [pair]
      rw [abs_mul]
      exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [card_insert_of_notMem hj]
    calc
      _ = ((mixed (insert j U) g c h)^2)^(2^U.card) := by rw [← pow_mul, pow_succ']
      _ ≤ (mean fun r => mixed U (diff r) c (pair r))^(2^U.card) :=
        pow_le_pow_left₀ (sq_nonneg _) step _
      _ ≤ mean fun r => (mixed U (diff r) c (pair r))^(2^U.card) := mean_power _ _
      _ ≤ mean fun r => cube U.card (diff r) :=
        mean_mono fun r => ih (diff r) (pair r) small (bounded r)
      _ = cube (U.card+1) g := by
        exact mean_perm (Equiv.mulLeft₀ (-c j) (neg_ne_zero.mpr cj))
          (fun t => cube U.card (fun x => g x * g (x+t)))

section CubeFormula

variable {p : ℕ} [NeZero p]

noncomputable def displacement {s : ℕ} (h : Fin s → ZMod p) (w : Fin s → Bool) : ZMod p :=
  ∑ j, if w j then h j else 0

noncomputable def vertices {s : ℕ} (g : ZMod p → ℝ) (x : ZMod p) (h : Fin s → ZMod p) : ℝ :=
  ∏ w : Fin s → Bool, g (x + displacement h w)

noncomputable def rawCube (s : ℕ) (g : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ h : Fin s → ZMod p, vertices g x h

omit [NeZero p] in
theorem vertices_cons {s : ℕ} (g : ZMod p → ℝ) (x t : ZMod p) (h : Fin s → ZMod p) :
    vertices g x (Fin.cons t h) = vertices (fun y => g y * g (y+t)) x h := by
  unfold vertices
  let E := Fin.consEquiv (n := s) (fun _ => Bool)
  calc
    _ = ∏ bw : Bool × (Fin s → Bool), g (x + displacement (Fin.cons t h) (Fin.cons bw.1 bw.2)) :=
      (E.prod_comp (fun w => g (x + displacement (Fin.cons t h) w))).symm
    _ = (∏ w : Fin s → Bool, g (x + (t + displacement h w))) *
        (∏ w : Fin s → Bool, g (x + displacement h w)) := by
      rw [Fintype.prod_prod_type, Fintype.prod_bool]
      simp [displacement, Fin.sum_univ_succ]
    _ = _ := by
      rw [prod_mul_distrib, mul_comm]
      simp only [add_left_comm, add_comm]

theorem rawCube_succ (s : ℕ) (g : ZMod p → ℝ) :
    rawCube (s+1) g = ∑ t : ZMod p, rawCube s (fun y => g y * g (y+t)) := by
  let E := Fin.consEquiv (n := s) (fun _ => ZMod p)
  have split (x : ZMod p) : (∑ h : Fin (s+1) → ZMod p, vertices g x h) =
      ∑ t : ZMod p, ∑ h : Fin s → ZMod p, vertices g x (Fin.cons t h) := by
    calc
      _ = ∑ z : ZMod p × (Fin s → ZMod p), vertices g x (Fin.cons z.1 z.2) :=
        (E.sum_comp (vertices g x)).symm
      _ = _ := Fintype.sum_prod_type _
  unfold rawCube
  simp_rw [split, vertices_cons]
  rw [sum_comm]

theorem cube_formula (s : ℕ) (g : ZMod p → ℝ) : cube s g = rawCube s g / (p : ℝ)^(s+1) := by
  induction s generalizing g with
  | zero => simp [cube, rawCube, mean, vertices, displacement]
  | succ s ih =>
    rw [cube, mean]
    simp_rw [ih]
    rw [← sum_div, div_div, ← rawCube_succ, pow_succ (p : ℝ) (s+1)]

end CubeFormula

end EventIntervalCube

namespace EventIntervalCube

open Finset

section Progressions

variable {p k : ℕ} [NeZero p]

noncomputable def ind (S : Finset ℕ) (x : ZMod p) : ℝ := if x.val ∈ S then 1 else 0

noncomputable def apMean (f : Fin k → ZMod p → ℝ) : ℝ :=
  pairMean fun x d => ∏ i : Fin k, f i (x + (i.val : ZMod p) * d)

theorem apMean_ind (S : Finset ℕ) :
    apMean (fun _ : Fin k => ind (p := p) S) = ((paths k p S).card : ℝ) / (p : ℝ)^2 := by
  classical
  let test (w : ZMod p × ZMod p) := ∀ i : Fin k, (w.1 + (i.val : ZMod p)*w.2).val ∈ S
  have point (x d : ZMod p) : (∏ i : Fin k, ind S (x+(i.val : ZMod p)*d)) =
      (if test (x,d) then (1 : ℝ) else 0) := by simp [ind, prod_ite_zero, test]
  unfold apMean pairMean mean
  simp_rw [point]
  rw [← sum_div, div_div, ← sq, sum_comm]
  change (∑ x : ZMod p, ∑ d : ZMod p, if test (x,d) then (1 : ℝ) else 0) / _ = _
  rw [← Fintype.sum_prod_type (fun w : ZMod p × ZMod p => if test w then (1 : ℝ) else 0), sum_boole]
  rfl

theorem apMean_scale (b : ℝ) (f : Fin k → ZMod p → ℝ) :
    apMean (fun i x => b*f i x) = b^k*apMean f := by
  unfold apMean pairMean
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mean_mul_left]

theorem mean_sub (f g : ZMod p → ℝ) : mean (fun x => f x-g x) = mean f-mean g := by
  simp [mean, sum_sub_distrib, sub_div]

noncomputable def cut (a b : ZMod p → ℝ) (j : ℕ) (i : Fin k) (x : ZMod p) : ℝ :=
  if i.val < j then b x else a x

/-- Replacing the factor at j changes the progression count by a single
mixed average, after translating the base point by j times the step. -/
theorem cut_difference (a b : ZMod p → ℝ) (j : Fin k) :
    apMean (cut a b j.val : Fin k → _) - apMean (cut a b (j.val+1) : Fin k → _) =
      mixed (univ.erase j) (fun x => a x-b x)
        (fun i => (i.val : ZMod p)-(j.val : ZMod p)) (cut a b j.val) := by
  classical
  let U := univ.erase j
  let F (x d : ZMod p) := ∏ i ∈ U, cut a b j.val i (x+(i.val : ZMod p)*d)
  have other (i : Fin k) (hi : i ∈ U) (x : ZMod p) :
      cut a b j.val i x = cut a b (j.val+1) i x := by
    have hne := (mem_erase.mp hi).1
    have ne : i.val ≠ j.val := fun eq => hne (Fin.ext eq)
    simp only [cut, show (i.val < j.val+1) ↔ i.val < j.val by omega]
  have point (x d : ZMod p) :
      (∏ i : Fin k, cut a b j.val i (x+(i.val : ZMod p)*d)) -
      (∏ i : Fin k, cut a b (j.val+1) i (x+(i.val : ZMod p)*d)) =
      (a (x+(j.val : ZMod p)*d) - b (x+(j.val : ZMod p)*d))*F x d := by
    rw [← mul_prod_erase univ (fun i : Fin k => cut a b j.val i (x+(i.val : ZMod p)*d)) (mem_univ j),
        ← mul_prod_erase univ (fun i : Fin k => cut a b (j.val+1) i (x+(i.val : ZMod p)*d)) (mem_univ j)]
    have eq : (∏ i ∈ U, cut a b (j.val+1) i (x+(i.val : ZMod p)*d)) = F x d :=
      prod_congr rfl fun i hi => (other i hi _).symm
    change cut a b j.val j _ * F x d - cut a b (j.val+1) j _ * _ = _
    rw [eq]
    simp [cut, sub_mul]
  unfold apMean mixed pairMean
  rw [← mean_sub]
  apply mean_congr; intro d
  rw [← mean_sub]
  calc
    _ = mean (fun x => (a (x+(j.val : ZMod p)*d)-b (x+(j.val : ZMod p)*d))*F x d) :=
      mean_congr fun x => point x d
    _ = _ := by
      let Q (y : ZMod p) := (a y-b y) * ∏ i ∈ U,
        cut a b j.val i (y+((i.val : ZMod p)-(j.val : ZMod p))*d)
      calc
        _ = mean (fun x => Q (x+(j.val : ZMod p)*d)) := by
          apply mean_congr; intro x
          dsimp only [Q, F]
          congr 1
          apply prod_congr rfl; intro i _
          congr 1
          ring
        _ = _ := mean_shift Q _

theorem telescope_step (k : ℕ) (hk : 0 < k) (t : ℕ → ℝ) (b : ℝ)
    (h : (k : ℝ)*b ≤ t k - t 0) : ∃ j : Fin k, b ≤ t (j.val+1) - t j.val := by
  by_contra! fail
  have all : ∀ i ∈ range k, t (i+1) - t i < b := fun i hi => fail ⟨i,mem_range.mp hi⟩
  have sum := sum_lt_sum_of_nonempty (show (range k).Nonempty from ⟨0, mem_range.mpr hk⟩) all
  rw [sum_range_sub] at sum
  simp only [sum_const, card_range, nsmul_eq_mul] at sum
  linarith

end Progressions

theorem interval_obstruction {k N p : ℕ} [NeZero p] (hk : 5 ≤ k) (prime : p.Prime)
    (hN : k ≤ N) (hp : 2*N < p) (hp' : p ≤ 4*N) {S : Finset ℕ}
    (sub : S ⊆ Icc 1 N) (free : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S)
    (thick : 64*(k : ℝ) ≤ (N : ℝ)*((S.card : ℝ)/N)^(k-1)) :
    let δ : ℝ := (S.card : ℝ)/N
    let g : ZMod p → ℝ := fun x => ind S x - δ * ind (Icc 1 N) x
    (δ^k/(256*(k : ℝ)^2))^(2^(k-1)) ≤ rawCube (k-1) g / (p : ℝ)^k := by
  classical
  let _ : Fact p.Prime := ⟨prime⟩
  let δ := (S.card : ℝ) / N
  let a : ZMod p → ℝ := ind S
  let b : ZMod p → ℝ := fun x => δ * ind (Icc 1 N) x
  let g := fun x => a x - b x
  let t (j : ℕ) := apMean (cut a b j : Fin k → _)
  let L := δ^k/(256*(k : ℝ)^2)
  change L^(2^(k-1)) ≤ rawCube (k-1) g / (p : ℝ)^k
  have kpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have npos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ppos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have dn : 0 ≤ δ := by dsimp [δ]; positivity
  have du : δ ≤ 1 := by
    have size : S.card ≤ N := by simpa using card_le_card sub
    exact (div_le_one npos).mpr (by exact_mod_cast size)
  have Lpos : 0 ≤ L := by dsimp [L]; positivity
  have zero : t 0 = ((paths k p S).card : ℝ)/(p : ℝ)^2 := by
    have all : (cut a b 0 : Fin k → _) = fun _ => a := by funext i x; simp [cut]
    simpa only [t, all, a] using (apMean_ind (k := k) (p := p) S)
  have top : t k = δ^k*(((paths k p (Icc 1 N)).card : ℝ)/(p : ℝ)^2) := by
    have all : (cut a b k : Fin k → _) = fun _ => b := by funext i x; simp [cut, i.isLt]
    change apMean (cut a b k : Fin k → _) = _
    rw [all]
    change apMean (fun _ : Fin k => fun x : ZMod p => δ*ind (Icc 1 N) x) = _
    rw [apMean_scale δ (fun _ : Fin k => ind (p := p) (Icc 1 N)), apMean_ind]
  have gap : (k : ℝ)*L ≤ t k-t 0 := by
    have count := interval_count_gap hk hN hp hp' sub free thick
    change δ^k*(p : ℝ)^2/(256*k) ≤ δ^k*((paths k p (Icc 1 N)).card : ℝ) - (paths k p S).card at count
    rw [top, zero, ← mul_div_assoc (δ^k) _ ((p : ℝ)^2), ← sub_div]
    apply (le_div_iff₀ (by positivity : 0 < (p : ℝ)^2)).2
    calc
      (k : ℝ)*L*(p : ℝ)^2 = δ^k*(p : ℝ)^2/(256*k) := by
        dsimp only [L]
        field_simp
      _ ≤ _ := count
  obtain ⟨j, hj⟩ := telescope_step k (by omega) t L gap
  let U := (univ : Finset (Fin k)).erase j
  let c (i : Fin k) := (i.val : ZMod p) - (j.val : ZMod p)
  let f := (cut a b j.val : Fin k → _)
  have sumdiff : t j.val - t (j.val+1) = mixed U g c f := cut_difference a b j
  have lower : L ≤ |mixed U g c f| := by linarith [neg_le_abs (mixed U g c f)]
  have hc (i : Fin k) (hi : i ∈ U) : c i ≠ 0 := by
    intro same
    have eq : (i.val : ZMod p) = (j.val : ZMod p) := sub_eq_zero.mp same
    have v := congrArg ZMod.val eq
    have ilt := i.isLt
    have jlt := j.isLt
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at v
    exact (mem_erase.mp hi).1 (Fin.ext v)
  have small (i : Fin k) (_hi : i ∈ U) (x : ZMod p) : |f i x| ≤ 1 := by
    dsimp [f, cut, a, b, ind]
    split
    · split <;> simp [abs_of_nonneg dn, du]
    · split <;> norm_num
  have card : U.card = k-1 := by simp [U]
  have estimate := mixed_bound U g c f hc small
  rw [card] at estimate
  have even : Even (2^(k-1) : ℕ) := even_two.pow_of_ne_zero (by omega)
  calc
    L^(2^(k-1)) ≤ |mixed U g c f|^(2^(k-1)) := pow_le_pow_left₀ Lpos lower _
    _ = (mixed U g c f)^(2^(k-1)) := even.pow_abs _
    _ ≤ cube (k-1) g := estimate
    _ = _ := by rw [cube_formula, Nat.sub_add_cancel (by omega : 1 ≤ k)]

end EventIntervalCube

/-- The interval-balanced Gowers obstruction in Cole Dexter's reduction. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1.H1 := by
  intro k hk N p inst prime hN hp hp' S sub free thick
  let δ : ℝ := (S.card : ℝ) / N
  let g : ZMod p → ℝ := fun x =>
    (if x.val ∈ S then (1 : ℝ) else 0) -
    δ * (if 1 ≤ x.val ∧ x.val ≤ N then 1 else 0)
  have equal : (fun x : ZMod p => EventIntervalCube.ind S x - δ * EventIntervalCube.ind (Finset.Icc 1 N) x) = g := by
    funext x
    dsimp only [g, EventIntervalCube.ind]
    simp only [Finset.mem_Icc]
  have estimate := EventIntervalCube.interval_obstruction hk prime hN hp hp' sub free thick
  change (δ^k/(256*(k : ℝ)^2))^(2^(k-1)) ≤ EventIntervalCube.rawCube (k-1) _ / (p : ℝ)^k at estimate
  rw [equal] at estimate
  change (δ^k/(256*(k : ℝ)^2))^(2^(k-1)) ≤ (1/(p : ℝ)^k)*EventIntervalCube.rawCube (k-1) g
  simpa only [div_eq_inv_mul, mul_one] using estimate
