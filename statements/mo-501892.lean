import Mathlib

/-!
# Presentation of the mixed braid group

Source: https://mathoverflow.net/questions/501892 (Chitrabhanu, 21 October 2025)
Credit: @sobrien032

Question. “I suspect that there is a typo here and we should have
$$\sigma_i, \quad 1\leq i < n, \ i \neq h_j, \qquad A_{h_j, h_k+1}, \quad 1 \leq j \leq k < m.$$
That is we have to allow the elements $A_{h_j, h_j +1}$ to be in the generating set.
Otherwise this presentation does not work for the case when $P$ has 2 parts.”

`main` states that the proposed list generates the mixed braid group for every partition
and that the printed list fails to generate it for every two-part partition.

* Use the numbering implicit in Manfredini's boundary indices. Order the parts and
  number the strands consecutively within each part. The parts are intervals and
  `h_j` is the cumulative size of the first `j` parts, for `1 ≤ j < m`.
  Every partition has such a numbering. In Lean the strands are `Fin n` and a
  cut at `h_j` is recorded by the zero-based index `h_j - 1` in `Fin (n - 1)`.
  Every set of cuts gives such an interval partition. A singleton cut set gives
  exactly two nonempty parts.
* `Braid n` is the group defined by Artin's adjacent braid and distant commutation
  relations. The endpoint homomorphism sends each Artin generator to the transposition
  of its two adjacent positions. A permutation belongs to `blockPerms` if and only
  if it preserves every initial segment ending at a cut, equivalently every part
  individually. The mixed braid group is its preimage under `endpoint`.
* At zero-based positions `i < j < n`, `pureGenerator n i j` is the conjugate of
  `sigma n i ^ 2` by the descending word from index `j - 1` down to `i + 1`.
  The word is empty when the positions are adjacent. The out-of-range value of
  `sigma` is unused by either generator list. Ordering cuts by their positions
  gives exactly the index ranges `j ≤ k` and `j < k` in the two lists.
* The assertion concerns the generating set in Theorem 4. The editorial history of
  the index and the request for further explanation are omitted.
-/

namespace OMA.S_mo_501892

/-- Artin's commuting and braid relations, expressed as words equal to the identity. -/
def ArtinRelations (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | (∃ i j : Fin (n - 1), i.val + 1 < j.val ∧
      r = (FreeGroup.of i * FreeGroup.of j) * (FreeGroup.of j * FreeGroup.of i)⁻¹) ∨
    (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧
      r = (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)}

abbrev Braid (n : ℕ) := PresentedGroup (ArtinRelations n)

/-- Adjacent Artin generator at zero-based index `i`. The value is `1` out of range. -/
def sigma (n i : ℕ) : Braid n :=
  if h : i < n - 1 then PresentedGroup.of ⟨i, h⟩ else 1

/-- The descending word on the adjacent indices in `[i,j)`. -/
def descending (n i : ℕ) : ℕ → Braid n
  | 0 => 1
  | j + 1 => if i ≤ j then sigma n j * descending n i j else 1

/-- The pure generator `A_{i,j}` at zero-based endpoints `i < j < n`. -/
def pureGenerator (n i j : ℕ) : Braid n :=
  let t := descending n (i + 1) j
  t * sigma n i ^ 2 * t⁻¹

/-- The endpoints of an adjacent Artin generator. -/
def leftEnd {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by omega⟩

def rightEnd {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

/-- The permutation of endpoints of an adjacent Artin generator. -/
def adjacentSwap {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (leftEnd i) (rightEnd i)

/-- The endpoint permutation homomorphism of the Artin braid group. -/
def endpoint (n : ℕ) : Braid n →* Equiv.Perm (Fin n) :=
  PresentedGroup.toGroup (f := adjacentSwap) (by
    rintro _ (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      ext x
      have h₁ : leftEnd i ≠ leftEnd j := by
        intro h
        have hv : i.val = j.val := congrArg (fun x : Fin n => x.val) h
        omega
      have h₂ : leftEnd i ≠ rightEnd j := by
        intro h
        have hv : i.val = j.val + 1 := congrArg (fun x : Fin n => x.val) h
        omega
      have h₃ : rightEnd i ≠ leftEnd j := by
        intro h
        have hv : i.val + 1 = j.val := congrArg (fun x : Fin n => x.val) h
        omega
      have h₄ : rightEnd i ≠ rightEnd j := by
        intro h
        have hv : i.val + 1 = j.val + 1 := congrArg (fun x : Fin n => x.val) h
        omega
      simp only [adjacentSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      grind
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      ext x
      have e : rightEnd i = leftEnd j := Fin.ext hij
      have h₁ : leftEnd i ≠ rightEnd i := by
        intro h
        have hv : i.val = i.val + 1 := congrArg (fun x : Fin n => x.val) h
        omega
      have h₂ : leftEnd i ≠ rightEnd j := by
        intro h
        have hv : i.val = j.val + 1 := congrArg (fun x : Fin n => x.val) h
        omega
      have h₃ : rightEnd i ≠ rightEnd j := by
        intro h
        have hv : i.val + 1 = j.val + 1 := congrArg (fun x : Fin n => x.val) h
        omega
      simp only [adjacentSwap, ← e, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      grind)

/-- A cut `i` lies between positions `i` and `i+1`. The intervals cut out by the boundaries
are the parts. Preserving each such part is equivalent to preserving each initial segment
ending at a cut. -/
def blockPerms (n : ℕ) (cuts : Set (Fin (n - 1))) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {p | ∀ c ∈ cuts, ∀ x : Fin n, (p x).val ≤ c.val ↔ x.val ≤ c.val}
  one_mem' := by simp
  mul_mem' hp hq := by
    intro c hc x
    exact (hp c hc _).trans (hq c hc _)
  inv_mem' {p} hp := by
    intro c hc x
    simpa using (hp c hc (p⁻¹ x)).symm

/-- The mixed braid subgroup for the consecutive partition specified by `cuts`. -/
def mixedBraid (n : ℕ) (cuts : Set (Fin (n - 1))) : Subgroup (Braid n) :=
  (blockPerms n cuts).comap (endpoint n)

/-- The proposed corrected generator set. Ordering cuts by position is the ordering of
the indices of the partial sums in the question. -/
def corrected (n : ℕ) (cuts : Set (Fin (n - 1))) : Set (Braid n) :=
  {g | (∃ i : Fin (n - 1), i ∉ cuts ∧ g = sigma n i.val) ∨
    (∃ i ∈ cuts, ∃ j ∈ cuts, i ≤ j ∧ g = pureGenerator n i.val (j.val + 1))}

/-- The generator set with strict inequality between the two cut indices. -/
def printed (n : ℕ) (cuts : Set (Fin (n - 1))) : Set (Braid n) :=
  {g | (∃ i : Fin (n - 1), i ∉ cuts ∧ g = sigma n i.val) ∨
    (∃ i ∈ cuts, ∃ j ∈ cuts, i < j ∧ g = pureGenerator n i.val (j.val + 1))}

/-- The proposed range generates, and the strict range fails for every two-part partition. -/
theorem main : (∀ (n : ℕ) (cuts : Set (Fin (n - 1))),
    Subgroup.closure (corrected n cuts) = mixedBraid n cuts) ∧
    (∀ (n : ℕ) (c : Fin (n - 1)),
      Subgroup.closure (printed n {c}) < mixedBraid n {c}) := by
  sorry

end OMA.S_mo_501892
