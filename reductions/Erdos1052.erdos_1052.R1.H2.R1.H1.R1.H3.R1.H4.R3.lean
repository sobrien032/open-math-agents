import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-! Parity of prime valuations in the unitary divisor product. -/

open scoped BigOperators

namespace ParitySupply

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (pmod_one pmod_two_even fact_pos)

theorem sum_even {I : Finset ℕ} {f : ℕ → ℕ} (h : ∀ i ∈ I, f i % 2 = 0) :
    (∑ i ∈ I, f i) % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (Finset.dvd_sum (fun i hi => Nat.dvd_of_mod_eq_zero (h i hi)))

theorem odd_entry {I : Finset ℕ} {f : ℕ → ℕ} (h : (∑ i ∈ I, f i) % 2 = 1) :
    ∃ i ∈ I, f i % 2 = 1 := by
  by_contra! none
  have even := sum_even (I := I) (f := f) (fun i hi => by
    have := none i hi
    omega)
  omega

/-- An odd contribution from the dyadic term to a cut needs an odd
contribution from another term to the same cut. -/
theorem cut {J R T : Finset ℕ} {v : ℕ → ℕ → ℕ} (seed : 2 ∈ J) (sub : T ⊆ R)
    (columns : ∀ q ∈ R, (∑ p ∈ J, v p q) % 2 = 0)
    (seed_sum : (∑ q ∈ T, v 2 q) % 2 = 1) :
    ∃ p ∈ J.erase 2, (∑ q ∈ T, v p q) % 2 = 1 := by
  have even := sum_even (I := T) (f := fun q => ∑ p ∈ J, v p q)
    (fun q hq => columns q (sub hq))
  rw [Finset.sum_comm] at even
  have split := Finset.add_sum_erase J (fun p => ∑ q ∈ T, v p q) seed
  apply odd_entry
  omega

/-- An odd number of incidences on one side of the cut and an even
row total force two distinct primes, one on either side. -/
theorem bridge {R T : Finset ℕ} {v : ℕ → ℕ} (sub : T ⊆ R)
    (side : (∑ q ∈ T, v q) % 2 = 1) (row : (∑ q ∈ R, v q) % 2 = 0) :
    (∃ r ∈ T, v r % 2 = 1) ∧ ∃ s ∈ R \ T, v s % 2 = 1 := by
  refine ⟨odd_entry side, odd_entry ?_⟩
  have split := Finset.sum_sdiff sub (f := v)
  omega

/-- From a seed neighbor one can move between odd-valuation prime
divisors of the same odd-prime term and reach an odd row. -/
theorem component {J R : Finset ℕ} {v : ℕ → ℕ → ℕ} (seed : 2 ∈ J)
    (columns : ∀ q ∈ R, (∑ p ∈ J, v p q) % 2 = 0)
    (seed_sum : (∑ q ∈ R, v 2 q) % 2 = 1) :
    ∃ q ∈ R, v 2 q % 2 = 1 ∧ ∃ r ∈ R,
      Relation.ReflTransGen
        (fun x y => x ∈ R ∧ y ∈ R ∧ ∃ p ∈ J.erase 2, v p x % 2 = 1 ∧ v p y % 2 = 1)
        q r ∧ ∃ p ∈ J.erase 2, v p r % 2 = 1 ∧ (∑ s ∈ R, v p s) % 2 = 1 := by
  classical
  let edge := fun x y => x ∈ R ∧ y ∈ R ∧ ∃ p ∈ J.erase 2, v p x % 2 = 1 ∧ v p y % 2 = 1
  let T := R.filter fun r => ∃ q ∈ R, v 2 q % 2 = 1 ∧ Relation.ReflTransGen edge q r
  have sub : T ⊆ R := Finset.filter_subset _ _
  have outside : (∑ r ∈ R \ T, v 2 r) % 2 = 0 := by
    apply sum_even
    intro r hr
    obtain ⟨inside,excluded⟩ := Finset.mem_sdiff.mp hr
    by_contra ne
    apply excluded
    exact Finset.mem_filter.mpr ⟨inside,r,inside,by omega,Relation.ReflTransGen.refl⟩
  have seed_split := Finset.sum_sdiff sub (f := v 2)
  have seed_in : (∑ r ∈ T, v 2 r) % 2 = 1 := by omega
  obtain ⟨p,hp,side⟩ := cut seed sub columns seed_in
  obtain ⟨r,hr,vr⟩ := odd_entry side
  obtain ⟨rR,q,hq,vq,walk⟩ := Finset.mem_filter.mp hr
  refine ⟨q,hq,vq,r,rR,walk,p,hp,vr,?_⟩
  by_contra ne
  obtain ⟨s,hs,vs⟩ := (bridge sub side (by omega)).2
  obtain ⟨sR,sT⟩ := Finset.mem_sdiff.mp hs
  exact sT (Finset.mem_filter.mpr ⟨sR,q,hq,vq,walk.tail ⟨rR,sR,p,hp,vr,vs⟩⟩)

theorem product_mod_three {I : Finset ℕ} {f : ℕ → ℕ} (units : ∀ p ∈ I, p%3 ≠ 0) :
    (∏ p ∈ I, p ^ f p) ≡ 2 ^ (∑ p ∈ I, if p%3=2 then f p else 0) [MOD 3] := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert p I fresh ih =>
    rw [Finset.prod_insert fresh,Finset.sum_insert fresh,pow_add]
    apply Nat.ModEq.mul _ (ih (fun q hq => units q (Finset.mem_insert_of_mem hq)))
    by_cases two : p%3=2
    · rw [if_pos two]
      exact (show p ≡ 2 [MOD 3] from two).pow _
    · rw [if_neg two,pow_zero]
      have unit := units p (Finset.mem_insert_self p I)
      exact pmod_one (e := f p) (by omega)

/-- Each divisor-sum term is 2 mod 3. Its binary valuation plus
the valuations at odd primes 2 mod 3 therefore has odd parity. -/
theorem row_parity {a n : ℕ} (a0 : a ≠ 0) (ares : a%3=2) (node : 2∈n.primeFactors)
    (no_three : ¬3 ∣ n) (support : a.primeFactors ⊆ n.primeFactors) :
    (a.factorization 2 +
      ∑ q ∈ (n.primeFactors.erase 2).filter (fun q => q%3=2), a.factorization q) % 2 = 1 := by
  let I := n.primeFactors.erase 2
  have all : a = ∏ q ∈ n.primeFactors, q ^ a.factorization q := by
    exact (Nat.prod_primeFactors_pow_factorization a0).trans (Finset.prod_subset support
      (fun q hq out => by
        have missing : q ∉ a.factorization.support := by simpa only [Nat.support_factorization] using out
        simp [Finsupp.notMem_support_iff.mp missing]))
  have units : ∀ q ∈ I, q%3≠0 := fun q hq hzero => no_three
    ((Nat.dvd_of_mod_eq_zero hzero).trans (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq)))
  have odd_part := product_mod_three (f := a.factorization) units
  rw [← Finset.sum_filter] at odd_part
  have da : a ≡ 2 ^ (a.factorization 2 + ∑ q ∈ I.filter (fun q => q%3=2), a.factorization q) [MOD 3] := by
    have split := all.trans (Finset.mul_prod_erase n.primeFactors (fun q => q ^ a.factorization q) node).symm
    rw [pow_add]
    exact (show a ≡ 2 ^ a.factorization 2 * ∏ q ∈ I, q ^ a.factorization q [MOD 3] from
      congrArg (fun t : ℕ => t%3) split).trans ((Nat.ModEq.refl _).mul odd_part)
  change a%3 = _ at da
  by_contra ne
  have he := pmod_two_even (q:=2) (by decide)
    (show (a.factorization 2 + ∑ q ∈ I.filter (fun q => q%3=2), a.factorization q) % 2 = 0
      from by dsimp [I]; omega)
  omega

theorem system_parity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no_three : ¬3 ∣ n)
    (exp_even : ∀ q ∈ n.primeFactors, q%3=2 → n.factorization q%2=0) :
    let J := n.primeFactors
    let R := (J.erase 2).filter fun q => q%3=2
    let C := fun p : ℕ => 1 + p ^ n.factorization p
    (2∈J) ∧ (∀ q ∈ R, (∑ p ∈ J, (C p).factorization q)%2=0) ∧
      (∑ q ∈ R, (C 2).factorization q)%2=1 ∧
      (∀ p ∈ J, ((C p).factorization 2 + ∑ q ∈ R, (C p).factorization q)%2=1) := by
  classical
  dsimp only
  let J := n.primeFactors
  let R := (J.erase 2).filter fun q => q%3=2
  let C := fun p : ℕ => 1 + p ^ n.factorization p
  have h2 : 2∈J := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have hprod : ∏ p ∈ J, C p = 2*n := prod_eq_two_mul hn
  have positive (p : ℕ) : C p ≠ 0 := by dsimp [C]; omega
  have char (p : ℕ) (hp : p∈J) : ((C p).factorization 2 + ∑ q ∈ R, (C p).factorization q)%2=1 := by
    have cp : C p % 3 = 2 := by
      have not_zero : p%3≠0 := fun h => no_three ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hp))
      have power : p^(n.factorization p)%3=1 := by
        by_cases one : p%3=1
        · exact pmod_one one
        · have two : p%3=2 := by omega
          exact pmod_two_even two (exp_even p hp two)
      dsimp [C]
      omega
    apply row_parity (positive p) cp h2 no_three
    intro q hq
    have qprime := Nat.prime_of_mem_primeFactors hq
    have qdvd : q ∣ 2*n := hprod ▸ (Nat.dvd_of_mem_primeFactors hq).trans (Finset.dvd_prod_of_mem C hp)
    rcases qprime.dvd_mul.mp qdvd with two|inside
    · exact ((Nat.prime_dvd_prime_iff_eq qprime Nat.prime_two).mp two) ▸ h2
    · exact Nat.mem_primeFactors.mpr ⟨qprime,inside,hn.2.ne'⟩
  refine ⟨h2,?_,?_,char⟩
  · intro q hq
    obtain ⟨hi,res⟩ := Finset.mem_filter.mp hq
    obtain ⟨q2,hj⟩ := Finset.mem_erase.mp hi
    have v := congrArg (fun x : ℕ => x.factorization q) hprod
    change (∏ p ∈ J, C p).factorization q = (2*n).factorization q at v
    rw [Nat.factorization_prod_apply (fun p _ => positive p),Nat.factorization_mul (by decide) hn.2.ne',
      Finsupp.add_apply] at v
    have twice : (2:ℕ).factorization q=0 := by simp [Nat.prime_two.factorization,q2]
    rw [twice,zero_add] at v
    change (∑ p ∈ J, (C p).factorization q)%2=0
    rw [v]
    exact exp_even q hj res
  · have dyadic := char 2 h2
    have even := dvd_pow_self 2 (show n.factorization 2 ≠ 0 from by have := fact_pos h2; omega)
    have factor : (C 2).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (by dsimp [C]; omega)
    simpa [factor] using dyadic

theorem terminal_residue {n p : ℕ} (no_three : ¬3∣n)
    (exp_even : ∀ q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (hp : p∈n.primeFactors.erase 2) (terminal : (1+p^n.factorization p).factorization 2%2=0) :
    p%12=7 ∧ n.factorization p%2=1 := by
  obtain ⟨p2,pJ⟩ := Finset.mem_erase.mp hp
  have pp := Nat.prime_of_mem_primeFactors pJ
  have po := pp.eq_two_or_odd.resolve_left p2
  let e := n.factorization p
  have odd_pow : p ^ e % 2 = 1 := by rw [Nat.pow_mod,po,one_pow]; decide
  have C0 : 1+p^e≠0 := by omega
  have pos := Nat.prime_two.factorization_pos_of_dvd C0 (show 2 ∣ 1+p^e from by omega)
  change (1+p^e).factorization 2%2=0 at terminal
  have four : 4 ∣ 1+p^e := (Nat.prime_two.pow_dvd_iff_le_factorization C0).mpr
    (by omega : 2≤(1+p^e).factorization 2)
  have p4 : p%4=3 := by
    by_contra no
    have one : p%4=1 := by omega
    have v : p^e%4=1 := by rw [Nat.pow_mod,one,one_pow]; decide
    omega
  have eo : e%2=1 := by
    by_contra no
    have de : e=2*(e/2) := by omega
    have sq : p^2 ≡ 1 [MOD 4] := by change p^2%4=1; rw [Nat.pow_mod,p4]
    have same := sq.pow (e/2)
    rw [one_pow,← pow_mul,← de] at same
    change p^e%4=1 at same
    omega
  have p3 : p%3=1 := by
    have nonzero : p%3≠0 := fun h => no_three ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors pJ))
    have not_two : p%3≠2 := by
      intro h
      have a := exp_even p pJ h
      change e%2=0 at a
      omega
    omega
  exact ⟨by omega,eo⟩

/-- In an odd-exponent prime-power term, its base has the same
quadratic character as minus one at each odd divisor of the term. -/
theorem euler_sign {p r e : ℕ} (hr : r.Prime) (odd_r : r≠2) (he : e%2=1)
    (hd : r∣1+p^e) : (p : ZMod r)^((r-1)/2) = (-1 : ZMod r)^((r-1)/2) := by
  let : Fact r.Prime := ⟨hr⟩
  have rh := hr.eq_two_or_odd.resolve_left odd_r
  have base : (1:ZMod r)+(p:ZMod r)^e=0 := by
    have zero := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    push_cast at zero
    exact zero
  have minus : (p:ZMod r)^e = -1 := eq_neg_of_add_eq_zero_right base
  have p0 : (p:ZMod r)≠0 := by
    intro zero
    rw [zero,zero_pow (by omega : e≠0)] at minus
    exact (one_ne_zero : (1 : ZMod r) ≠ 0) (by simpa using congrArg (fun x : ZMod r => -x) minus.symm)
  let d := (r-1)/2
  have two : ((p:ZMod r)^d)^2=1 := by
    rw [← pow_mul,show d*2=r-1 by dsimp [d]; omega]
    exact ZMod.pow_card_sub_one_eq_one p0
  have pass : ((p:ZMod r)^d)^e = (p:ZMod r)^d := by
    calc
      _ = ((p:ZMod r)^d)^(2*(e/2)+1) := congrArg _ (by omega : e=2*(e/2)+1)
      _ = _ := by rw [pow_add,pow_mul,two,one_pow,one_mul,pow_one]
  calc
    (p:ZMod r)^d = ((p:ZMod r)^d)^e := pass.symm
    _ = ((p:ZMod r)^e)^d := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ = (-1 : ZMod r)^d := by rw [minus]

theorem even_power_divisor {p r e : ℕ} (hr : r.Prime) (r2 : r≠2) (even : e%2=0)
    (divides : r∣1+p^e) : r%4=1 := by
  have exp : (e/2)*2^1=e := by omega
  have hd : r ∣ (p^(e/2))^(2^1)+1 := by rw [← pow_mul,exp,add_comm]; exact divides
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hr r2 hd
  norm_num at hk
  omega

theorem positive_character {p r e : ℕ} (hr : r.Prime) (r2 : r≠2) (h5 : r%12=5)
    (he : e%2=1) (hd : r∣1+p^e) : (p : ZMod r)^((r-1)/2) = 1 := by
  rw [euler_sign hr r2 he hd]
  exact Even.neg_one_pow ⟨(r-1)/4,by omega⟩

theorem negative_character {p r e : ℕ} (hr : r.Prime) (r2 : r≠2) (h11 : r%12=11)
    (he : e%2=1) (hd : r∣1+p^e) : (p : ZMod r)^((r-1)/2) = -1 := by
  rw [euler_sign hr r2 he hd]
  exact Odd.neg_one_pow ⟨(r-1)/4,by omega⟩


theorem arithmetic_branches {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (no_three : ¬3 ∣ n)
    (exp_even : ∀ q∈n.primeFactors, q%3=2 → n.factorization q%2=0) :
    let J := n.primeFactors
    let R := (J.erase 2).filter fun q => q%3=2
    let C := fun p : ℕ => 1+p^(n.factorization p)
    (∃ p ∈ J.erase 2, p%12=7 ∧ n.factorization p%2=1 ∧ (C p).factorization 2%2=0 ∧
       ∃ r ∈ S, r%12=5 ∧ (C p).factorization r%2=1 ∧ (p : ZMod r)^((r-1)/2)=1) ∨
    (∀ p ∈ J.erase 2, (C p).factorization 2%2=0 → ∀ r ∈ R, r%12=5 →
       (C p).factorization r%2=0) ∧
    (∃ p ∈ J.erase 2, n.factorization p%2=1 ∧ (C p).factorization 2%2=1 ∧
       ∃ r ∈ S, r%12=5 ∧ (C p).factorization r%2=1 ∧ (p : ZMod r)^((r-1)/2)=1 ∧
       ∃ s ∈ S, s%12=11 ∧ ¬s∣C 2 ∧ (C p).factorization s%2=1 ∧ (p : ZMod s)^((s-1)/2) = -1) ∧
    (∃ q ∈ R, (C 2).factorization q%2=1 ∧ ∃ r ∈ R, r%12=11 ∧
       Relation.ReflTransGen (fun x y => x∈R ∧ y∈R ∧ ∃ p ∈ J.erase 2,
         (C p).factorization x%2=1 ∧ (C p).factorization y%2=1) q r ∧
       ∃ t ∈ J.erase 2, t%12=7 ∧ n.factorization t%2=1 ∧
         (C t).factorization 2%2=0 ∧ (C t).factorization r%2=1) := by
  classical
  dsimp only
  let J := n.primeFactors
  let R := (J.erase 2).filter fun q => q%3=2
  let C := fun p : ℕ => 1+p^(n.factorization p)
  let T := R.filter fun q => q%12=5
  let v := fun p q : ℕ => (C p).factorization q
  obtain ⟨seed, columns, seed_total, rows⟩ := system_parity hn no_three exp_even
  have subset : T⊆R := Finset.filter_subset _ _
  have member {q : ℕ} (hq : q∈R) : q.Prime ∧ q≠2 ∧ q∈S ∧ (q%12=5 ∨ q%12=11) := by
    obtain ⟨jq,res⟩ := Finset.mem_filter.mp hq
    obtain ⟨q2,qJ⟩ := Finset.mem_erase.mp jq
    have qp := Nat.prime_of_mem_primeFactors qJ
    have qe := exp_even q qJ res
    have qpos := fact_pos qJ
    have qo := qp.eq_two_or_odd.resolve_left q2
    exact ⟨qp,q2,(repeated q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩,by omega⟩
  have term_dvd {p q : ℕ} (hq : q∈R) (h : v p q%2=1) : q ∣ C p :=
    ((member hq).1.dvd_iff_one_le_factorization (show C p≠0 from by dsimp [C]; omega)).mpr
      (by change (C p).factorization q%2=1 at h; omega)
  have absent {s : ℕ} (hs : s∈R) (eleven : s%12=11) : ¬s∣C 2 := by
    intro hd
    have info := member hs
    have even := exp_even 2 seed (by decide)
    have mod := even_power_divisor info.1 info.2.1 even hd
    omega
  let terminalHit := ∃ p∈J.erase 2, v p 2%2=0 ∧ ∃ q∈T, v p q%2=1
  by_cases hit : terminalHit
  · left
    obtain ⟨p,hp,binary,q,hq,odd⟩ := hit
    obtain ⟨qR,m5⟩ := Finset.mem_filter.mp hq
    have info := member qR
    have pr := terminal_residue no_three exp_even hp binary
    exact ⟨p,hp,pr.1,pr.2,binary,q,info.2.2.1,m5,odd,
      positive_character info.1 info.2.1 m5 pr.2 (term_dvd qR odd)⟩
  right
  have no_hit (p : ℕ) (hp : p∈J.erase 2) (binary : v p 2%2=0) (q : ℕ) (hq : q∈R)
      (m5 : q%12=5) : v p q%2=0 := by
    by_contra ne
    exact hit ⟨p,hp,binary,q,Finset.mem_filter.mpr ⟨hq,m5⟩,by omega⟩
  refine ⟨no_hit,?_,?_⟩
  · have external : (∑ r∈R \ T, v 2 r)%2=0 := by
      apply sum_even
      intro r hr
      obtain ⟨rR,outside⟩ := Finset.mem_sdiff.mp hr
      have not_five : r%12≠5 := fun h => outside (Finset.mem_filter.mpr ⟨rR,h⟩)
      have missing := absent rR ((member rR).2.2.2.resolve_left not_five)
      change (C 2).factorization r%2=0
      rw [Nat.factorization_eq_zero_of_not_dvd missing]
    have seed_split := Finset.sum_sdiff subset (f := v 2)
    change (∑ q∈R,v 2 q)%2=1 at seed_total
    have seed_in : (∑ q∈T,v 2 q)%2=1 := by omega
    obtain ⟨p,hp,side⟩ := cut (v:=v) seed subset columns seed_in
    obtain ⟨r,hr,vr⟩ := odd_entry side
    obtain ⟨rR,r5⟩ := Finset.mem_filter.mp hr
    have binary : v p 2%2=1 := by
      by_contra ne
      have h := no_hit p hp (by omega) r rR r5
      omega
    have row := rows p (Finset.mem_of_mem_erase hp)
    change (v p 2 + ∑ q∈R,v p q)%2=1 at row
    obtain ⟨s,hs,vs⟩ := (bridge subset side (by omega)).2
    obtain ⟨sR,outside⟩ := Finset.mem_sdiff.mp hs
    have ri := member rR
    have si := member sR
    have not_five : s%12≠5 := fun h => outside (Finset.mem_filter.mpr ⟨sR,h⟩)
    have s11 := si.2.2.2.resolve_left not_five
    have sd := term_dvd sR vs
    have odd : n.factorization p%2=1 := by
      by_contra ne
      have obstruction := even_power_divisor si.1 si.2.1 (show n.factorization p%2=0 from by omega) sd
      omega
    exact ⟨p,hp,odd,binary,r,ri.2.2.1,r5,vr,
      positive_character ri.1 ri.2.1 r5 odd (term_dvd rR vr),
      s,si.2.2.1,s11,absent sR s11,vs,negative_character si.1 si.2.1 s11 odd sd⟩
  · obtain ⟨q,hq,sq,r,hr,path,p,hp,vr,total⟩ := component (v:=v) seed columns seed_total
    have parity := rows p (Finset.mem_of_mem_erase hp)
    change (v p 2 + ∑ s∈R,v p s)%2=1 at parity
    change (∑ s∈R,v p s)%2=1 at total
    have binary : v p 2%2=0 := by omega
    have not_five : r%12≠5 := fun h => by have hi := no_hit p hp binary r hr h; omega
    have r11 := (member hr).2.2.2.resolve_left not_five
    have terminal := terminal_residue no_three exp_even hp binary
    exact ⟨q,hq,sq,r,hr,r11,path,p,hp,terminal.1,terminal.2,binary,vr⟩

end ParitySupply

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R3

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 2 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    (padicValNat 2 n % 4 = 2 → 5 ∈ S) → (padicValNat 2 n % 8 = 4 → 17 ∈ S) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) → (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    n.primeFactors.card % 2 = 1 →
    let J := n.primeFactors
    let C := fun p : ℕ => 1+p^(n.factorization p)
    (∃ p ∈ J.erase 2, p%12=7 ∧ n.factorization p%2=1 ∧ (C p).factorization 2%2=0 ∧
       ∃ r ∈ S, r%12=5 ∧ (C p).factorization r%2=1 ∧ (p : ZMod r)^((r-1)/2)=1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 2 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    (padicValNat 2 n % 4 = 2 → 5 ∈ S) → (padicValNat 2 n % 8 = 4 → 17 ∈ S) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) → (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    n.primeFactors.card % 2 = 1 →
    let J := n.primeFactors
    let R := (J.erase 2).filter fun q => q%3=2
    let C := fun p : ℕ => 1+p^(n.factorization p)
    (∀ p ∈ J.erase 2, (C p).factorization 2%2=0 → ∀ r ∈ R, r%12=5 →
       (C p).factorization r%2=0) →
    (∃ p ∈ J.erase 2, n.factorization p%2=1 ∧ (C p).factorization 2%2=1 ∧
       ∃ r ∈ S, r%12=5 ∧ (C p).factorization r%2=1 ∧ (p : ZMod r)^((r-1)/2)=1 ∧
       ∃ s ∈ S, s%12=11 ∧ ¬s∣C 2 ∧ (C p).factorization s%2=1 ∧ (p : ZMod s)^((s-1)/2) = -1) →
    (∃ q ∈ R, (C 2).factorization q%2=1 ∧ ∃ r ∈ R, r%12=11 ∧
       Relation.ReflTransGen (fun x y => x∈R ∧ y∈R ∧ ∃ p ∈ J.erase 2,
         (C p).factorization x%2=1 ∧ (C p).factorization y%2=1) q r ∧
       ∃ t ∈ J.erase 2, t%12=7 ∧ n.factorization t%2=1 ∧
         (C t).factorization 2%2=0 ∧ (C t).factorization r%2=1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H4 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn S hS size large no3 even lower simple exps seed five seventeen fermat8 fermat16 card
  rcases ParitySupply.arithmetic_branches hn hS no3 exps with h|⟨disjoint,bridge,walk⟩
  · exact (hA n hn S hS size large no3 even lower simple exps seed five seventeen fermat8 fermat16 card h).trans (le_max_left _ _)
  · exact (hB n hn S hS size large no3 even lower simple exps seed five seventeen fermat8 fermat16 card disjoint bridge walk).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R3
