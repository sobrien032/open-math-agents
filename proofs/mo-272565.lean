import OMAStatements.S_mo_272565

namespace OMA.S_mo_272565

noncomputable section

variable {R : Type*} [CommRing R]

private def concentratedPiece (V : ModuleCat R) (n : ℤ) : Submodule R V :=
  if n = 0 then ⊤ else ⊥

private abbrev concentrated (V : ModuleCat R) : GradedComplex R where
  V := V
  piece := concentratedPiece V
  grading := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rw [iSupIndep_def]
      intro n
      by_cases hn : n = 0
      · subst n
        have hi : (⨆ (j : ℤ) (_ : j ≠ 0), concentratedPiece V j) = ⊥ :=
          bot_unique (iSup₂_le fun j hj ↦ by simp [concentratedPiece, hj])
        simp [hi]
      · simp [concentratedPiece, hn]
    · apply top_unique
      simpa [concentratedPiece] using
        (le_iSup (concentratedPiece V) (0 : ℤ))
  d := 0
  d_grade _ := by simpa only [LinearMap.zero_apply] using Submodule.zero_mem _
  d_squared _ := by simp

private def twoPiece (V W : ModuleCat R) (n : ℤ) : Submodule R (V × W) :=
  if n = 0 then (⊤ : Submodule R V).prod ⊥
  else if n = 1 then (⊥ : Submodule R V).prod ⊤ else ⊥

private theorem twoPiece_internal (V W : ModuleCat R) :
    DirectSum.IsInternal (twoPiece V W) := by
  have hdis : Disjoint (twoPiece V W 0) (twoPiece V W 1) := by
    rw [Submodule.disjoint_def]
    rintro ⟨x,y⟩ hx hy
    simp [twoPiece, Submodule.mem_prod, Submodule.mem_bot] at hx hy
    simp [hx, hy]
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro n
    rcases eq_or_ne n 0 with rfl | h0
    · apply hdis.mono_right
      refine iSup₂_le fun j hj ↦ ?_
      rcases eq_or_ne j 1 with rfl | hj'
      · exact le_rfl
      · simp [twoPiece, hj, hj']
    rcases eq_or_ne n 1 with rfl | h1
    · apply hdis.symm.mono_right
      refine iSup₂_le fun j hj ↦ ?_
      rcases eq_or_ne j 0 with rfl | hj'
      · exact le_rfl
      · simp [twoPiece, hj, hj']
    · simp [twoPiece, h0, h1]
  · apply top_unique
    rintro ⟨x,y⟩ _
    have hx : (x, 0) ∈ ⨆ i, twoPiece V W i :=
      (le_iSup (twoPiece V W) 0) (by simp [twoPiece, Submodule.mem_prod])
    have hy : (0, y) ∈ ⨆ i, twoPiece V W i :=
      (le_iSup (twoPiece V W) 1) (by simp [twoPiece, Submodule.mem_prod])
    simpa using Submodule.add_mem _ hx hy

private abbrev representable {C : DgCat R} (a : C.Obj) : DgModule C where
  val b := C.hom b a
  act := C.comp
  act_grade := C.comp_grade
  act_id := C.comp_id
  act_assoc := C.assoc
  leibniz := C.leibniz

section Counterexample

/-! In the counterexample, A = k[t]/(t²) with t in degree one and zero differential.
B = k[v,t]/(v²,t²) has v in degree zero and d(v) = vt. Its coordinates are
((coefficient of 1, coefficient of v), (coefficient of t, coefficient of vt)).
The inclusion has an extra contractible pair v ↦ vt. Tensoring with k = A/tA
kills vt and leaves v as a new degree-zero class. -/

universe v
variable (K : Type v) [CommRing K]

private abbrev Pair := K × K
private abbrev Quad := Pair K × Pair K

private abbrev vec := ModuleCat.of K K
private abbrev pair := ModuleCat.of K (Pair K)

/-- Multiplication of dual numbers in coordinates. -/
private def pmul : Pair K →ₗ[K] Pair K →ₗ[K] Pair K :=
  LinearMap.mk₂ K (fun x y ↦ (x.1 * y.1, x.1 * y.2 + x.2 * y.1))
    (by intros; apply Prod.ext <;> simp <;> ring)
    (by intros; apply Prod.ext <;> simp [smul_eq_mul] <;> ring)
    (by intros; apply Prod.ext <;> simp <;> ring)
    (by intros; apply Prod.ext <;> simp [smul_eq_mul] <;> ring)

@[simp] private theorem pmul_apply (x y : Pair K) :
    pmul K x y = (x.1 * y.1, x.1 * y.2 + x.2 * y.1) := rfl

private def qmul : Quad K →ₗ[K] Quad K →ₗ[K] Quad K :=
  LinearMap.mk₂ K (fun x y ↦ (pmul K x.1 y.1, pmul K x.1 y.2 + pmul K x.2 y.1))
    (by intros; apply Prod.ext <;> apply Prod.ext <;> simp <;> ring)
    (by intros; apply Prod.ext <;> apply Prod.ext <;> simp [smul_eq_mul] <;> ring)
    (by intros; apply Prod.ext <;> apply Prod.ext <;> simp <;> ring)
    (by intros; apply Prod.ext <;> apply Prod.ext <;> simp [smul_eq_mul] <;> ring)

@[simp] private theorem qmul_apply (x y : Quad K) :
    qmul K x y = (pmul K x.1 y.1, pmul K x.1 y.2 + pmul K x.2 y.1) := rfl

private theorem two_cases (V W : ModuleCat K) {n : ℤ} {x : V × W}
    (hx : x ∈ twoPiece V W n) :
    (n = 0 ∧ x.2 = 0) ∨ (n = 1 ∧ x.1 = 0) ∨ x = 0 := by
  rcases eq_or_ne n 0 with rfl | h0
  · exact Or.inl ⟨rfl, by simpa [twoPiece] using hx⟩
  rcases eq_or_ne n 1 with rfl | h1
  · exact Or.inr (Or.inl ⟨rfl, by simpa [twoPiece] using hx⟩)
  · exact Or.inr (Or.inr (by simpa [twoPiece, h0, h1] using hx))

private theorem concentrated_cases (V : ModuleCat K) {n : ℤ} {x : V}
    (hx : x ∈ (concentrated V).piece n) : n = 0 ∨ x = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl rfl
  · exact Or.inr (by simpa [concentratedPiece, hn] using hx)

private abbrev complexA : GradedComplex K where
  V := pair K
  piece := twoPiece (vec K) (vec K)
  grading := twoPiece_internal _ _
  d := 0
  d_grade _ := by simp
  d_squared _ := by simp

private def dB : Quad K →ₗ[K] Quad K :=
  (LinearMap.inr K (Pair K) (Pair K)).comp
    ((LinearMap.inr K K K).comp ((LinearMap.snd K K K).comp (LinearMap.fst K (Pair K) (Pair K))))

@[simp] private theorem dB_apply (x : Quad K) : dB K x = (0, (0, x.1.2)) := rfl

private abbrev complexB : GradedComplex K where
  V := ModuleCat.of K (Quad K)
  piece := twoPiece (pair K) (pair K)
  grading := twoPiece_internal _ _
  d := dB K
  d_grade := by
    intro n x hx
    rcases two_cases K (pair K) (pair K) hx with ⟨rfl, _⟩ | ⟨rfl, h⟩ | rfl
    · simp [twoPiece]
    · simp [twoPiece, h]
    · exact (map_zero (dB K)).symm ▸ Submodule.zero_mem _
  d_squared _ := rfl

private abbrev A : DgCat K where
  Obj := PUnit.{v + 1}
  hom _ _ := complexA K
  id _ := (1, 0)
  comp := pmul K
  id_grade _ := by simp [twoPiece]
  d_id _ := rfl
  comp_grade := by
    intro a b c n m x y hx hy
    rcases two_cases K (vec K) (vec K) hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | rfl <;>
      rcases two_cases K (vec K) (vec K) hy with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | rfl <;>
      first | exact (by simp only [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _) |
        simp_all [twoPiece]
  comp_id x := by simp
  id_comp x := by simp
  assoc x y z := by apply Prod.ext <;> simp <;> ring
  leibniz _ _ := by
    simp
    rfl

private abbrev B : DgCat K where
  Obj := PUnit.{v + 1}
  hom _ _ := complexB K
  id _ := ((1, 0), 0)
  comp := qmul K
  id_grade _ := by simp [twoPiece]
  d_id _ := rfl
  comp_grade := by
    intro a b c n m x y hx hy
    rcases two_cases K (pair K) (pair K) hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | rfl <;>
      rcases two_cases K (pair K) (pair K) hy with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | rfl <;>
      first | exact (by simp only [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _) |
        simp_all [twoPiece]
  comp_id x := by apply Prod.ext <;> simp
  id_comp x := by apply Prod.ext <;> simp
  assoc x y z := by apply Prod.ext <;> apply Prod.ext <;> simp <;> ring
  leibniz := by
    intro a b c n x y hx
    rcases two_cases K (pair K) (pair K) hx with ⟨rfl, _⟩ | ⟨rfl, hx0⟩ | rfl
    · apply Prod.ext <;> apply Prod.ext <;> simp [sign]; ring
    · simp [hx0, sign]
    · simp

private def inc : Pair K →ₗ[K] Quad K :=
  ((LinearMap.inl K K K).comp (LinearMap.fst K K K)).prod
    ((LinearMap.inl K K K).comp (LinearMap.snd K K K))

@[simp] private theorem inc_apply (x : Pair K) : inc K x = ((x.1, 0), (x.2, 0)) := rfl

private abbrev inclusion : DgFunctor (A K) (B K) where
  obj := id
  hom _ _ :=
    { lin := inc K
      grade := by
        intro n x hx
        rcases two_cases K (vec K) (vec K) hx with ⟨rfl, hx0⟩ | ⟨rfl, hx1⟩ | rfl
        · simp [twoPiece, hx0]
        · simp [twoPiece, hx1]
        · rw [map_zero]
          exact Submodule.zero_mem _
      comm _ := rfl }
  map_id _ := rfl
  map_comp _ _ := by simp

private theorem inclusion_inj (a b : (A K).Obj) :
    Function.Injective ((inclusion K).hom a b).lin := by
  intro x y h
  exact Prod.ext (congrArg (fun z : Quad K ↦ z.1.1) h) (congrArg (fun z : Quad K ↦ z.2.1) h)

open CategoryTheory

private def retraction : Quad K →ₗ[K] Pair K :=
  ((LinearMap.fst K K K).comp (LinearMap.fst K (Pair K) (Pair K))).prod
    ((LinearMap.fst K K K).comp (LinearMap.snd K (Pair K) (Pair K)))

@[simp] private theorem retraction_apply (x : Quad K) :
    retraction K x = (x.1.1, x.2.1) := rfl

private abbrev retractionMap : ChainMap (complexB K) (complexA K) where
  lin := retraction K
  grade := by
    intro n x hx
    rcases two_cases K (pair K) (pair K) hx with ⟨rfl, hx0⟩ | ⟨rfl, hx1⟩ | rfl
    · simp [twoPiece, hx0]
    · simp [twoPiece, hx1]
    · rw [map_zero]
      exact Submodule.zero_mem _
  comm _ := rfl

private def contract : Quad K →ₗ[K] Quad K :=
  (LinearMap.inl K (Pair K) (Pair K)).comp
    ((LinearMap.inr K K K).comp ((LinearMap.snd K K K).comp (LinearMap.snd K (Pair K) (Pair K))))

@[simp] private theorem contract_apply (x : Quad K) : contract K x = ((0, x.2.2), 0) := rfl

private theorem contract_grade {n : ℤ} {x : Quad K} (hx : x ∈ (complexB K).piece n) :
    contract K x ∈ (complexB K).piece (n - 1) := by
  rcases two_cases K (pair K) (pair K) hx with ⟨rfl, hx0⟩ | ⟨rfl, _⟩ | rfl
  · simp [twoPiece, hx0]
  · simp [twoPiece]
  · rw [map_zero]
    exact Submodule.zero_mem _

private def contractionComponents (i j : ℤ) :
    (complexB K).cochain.X i ⟶ (complexB K).cochain.X j :=
  if h : j + 1 = i then
    ModuleCat.ofHom ((contract K).comp ((complexB K).piece i).subtype |>.codRestrict _
      fun x ↦ by
        have he : i - 1 = j := by omega
        rw [← he]
        exact contract_grade K x.property)
  else 0

private theorem cochain_d_val {K : Type v} [CommRing K] (X : GradedComplex K)
    {i j : ℤ} (h : i + 1 = j) (x : X.piece i) :
    (X.cochain.d i j x).val = X.d x.val := by
  subst j
  change (CochainComplex.of.d _ X.componentD i (i + 1) x).val = _
  rw [CochainComplex.of_d]
  rfl

private theorem contractionComponents_val {i j : ℤ} (h : j + 1 = i)
    (x : (complexB K).piece i) : (contractionComponents K i j x).val = contract K x.val := by
  rw [contractionComponents, dif_pos h]
  rfl

private theorem inclusion_quasiIso (a b : (A K).Obj) :
    QuasiIso ((inclusion K).hom a b) := by
  let F := ((inclusion K).hom a b).cochainMap
  let G := (retractionMap K).cochainMap
  let e : HomotopyEquiv (complexA K).cochain (complexB K).cochain :=
    { hom := F
      inv := G
      homotopyHomInvId := Homotopy.ofEq (by
        apply HomologicalComplex.Hom.ext
        funext i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subtype.ext rfl)
      homotopyInvHomId := Homotopy.symm
        { hom := contractionComponents K
          zero := fun i j h ↦ dif_neg h
          comm := by
            intro i
            have hn : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
            have hp : (ComplexShape.up ℤ).Rel (i - 1) i := sub_add_cancel i 1
            rw [dNext_eq _ hn, prevD_eq _ hp]
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            apply Subtype.ext
            change x.val = (contractionComponents K (i + 1) i
                ((complexB K).cochain.d i (i + 1) x)).val +
              ((complexB K).cochain.d (i - 1) i
                (contractionComponents K i (i - 1) x)).val +
              inc K (retraction K x.val)
            rw [contractionComponents_val _ hn, cochain_d_val _ hn,
              cochain_d_val _ hp, contractionComponents_val _ hp]
            apply Prod.ext <;> apply Prod.ext <;> simp } }
  exact e.quasiIso_hom

private abbrev actionM : K →ₗ[K] Pair K →ₗ[K] K :=
  (LinearMap.mul K K).compl₂ (LinearMap.fst K K K)

private abbrev actionN : Pair K →ₗ[K] Quad K →ₗ[K] Pair K :=
  (pmul K).compl₂ (LinearMap.fst K (Pair K) (Pair K))

/-- The right A-module k, given by t ↦ 0. -/
private abbrev M : DgModule (A K) where
  val _ := concentrated (vec K)
  act := actionM K
  act_grade := by
    intro a b n m x y hx hy
    rcases concentrated_cases K (vec K) hx with rfl | rfl
    · rcases two_cases K (vec K) (vec K) hy with ⟨rfl, _⟩ | ⟨rfl, h⟩ | rfl
      · simp [concentratedPiece]
      · simp [concentratedPiece, h]
      · simp
    · simp
  act_id x := mul_one x
  act_assoc x f g := mul_assoc x f.1 g.1
  leibniz _ _ := by simp

/-- The right B-module B/tB, concentrated in degree zero. -/
private abbrev N : DgModule (B K) where
  val _ := concentrated (pair K)
  act := actionN K
  act_grade := by
    intro a b n m x y hx hy
    rcases concentrated_cases K (pair K) hx with rfl | rfl
    · rcases two_cases K (pair K) (pair K) hy with ⟨rfl, _⟩ | ⟨rfl, h⟩ | rfl
      · simp [concentratedPiece]
      · simp [concentratedPiece, h]
      · rw [map_zero]
        exact Submodule.zero_mem _
    · simp
  act_id x := by simp
  act_assoc x f g := by apply Prod.ext <;> simp <;> ring
  leibniz _ _ := by
    simp
    rfl

private abbrev eta : UnitMap (inclusion K) (M K) (N K) where
  lin _ := LinearMap.inl K K K
  grade := by
    intro a n x hx
    rcases concentrated_cases K (vec K) hx with rfl | rfl
    · simp [concentratedPiece]
    · change (0 : Pair K) ∈ _
      exact Submodule.zero_mem _
  act x f := by
    change (x * f.1, 0) = pmul K (x, 0) (f.1, 0)
    simp

private theorem eta_isInduction : IsInduction (inclusion K) (M K) (N K) (eta K) := by
  refine ⟨by intro a x; simp [homD], ?_⟩
  rintro ⟨⟩ W β
  let b : Quad K →ₗ[K] W.V := β.lin PUnit.unit (1 : K)
  have vanish (y : Pair K) : b (0, y) = 0 := by
    have h := β.balance (a := PUnit.unit) (b := PUnit.unit) (1 : K) (0, 1) (y, 0)
    change β.lin PUnit.unit (1 * 0 : K) (y, 0) =
      b (qmul K (inc K (0, 1)) (y, 0)) at h
    have ht : qmul K (inc K (0, 1)) (y, 0) = (0, y) := by
      apply Prod.ext <;> apply Prod.ext <;> simp
    simpa only [ht, mul_zero, map_zero, LinearMap.zero_apply] using h.symm
  have split (z : Quad K) : b z = b (z.1, 0) := by
    calc
      b z = b ((z.1, 0) + (0, z.2)) := by simp
      _ = _ := by rw [map_add, vanish, add_zero]
  have scale (x : K) (z : Quad K) : β.lin PUnit.unit x z = x • b z := by
    simpa using LinearMap.congr_fun (map_smul (β.lin PUnit.unit) x (1 : K)) z
  have act_formula (x : K) (z : Quad K) : actionN K (x, 0) z = x • z.1 := by
    apply Prod.ext <;> simp [smul_eq_mul]
  let l : GradedLinear ((N K).val PUnit.unit) W :=
    ⟨b.comp (LinearMap.inl K (Pair K) (Pair K)), by
      intro n x hx
      rcases concentrated_cases K (pair K) hx with rfl | rfl
      · have h1 : (1 : K) ∈ ((M K).val PUnit.unit).piece 0 := by simp [concentratedPiece]
        have h2 : ((x, 0) : Quad K) ∈ (complexB K).piece 0 := by simp [twoPiece]
        simpa using β.grade h1 h2
      · change (b.comp (LinearMap.inl K (Pair K) (Pair K))) 0 ∈ _
        rw [map_zero]
        exact Submodule.zero_mem _⟩
  refine ⟨l, ?_, ?_⟩
  · rintro ⟨⟩ x z
    change l.val (actionN K (x, 0) z) = β.lin PUnit.unit x z
    rw [act_formula, map_smul, scale, split]
    rfl
  · intro l' hl
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    have h := hl PUnit.unit (1 : K) (y, 0)
    change l'.val (actionN K (1, 0) (y, 0)) = b (y, 0) at h
    change l'.val y = b (y, 0)
    simpa only [act_formula, one_smul] using h

private abbrev regA : DgModule (A K) := representable PUnit.unit

private abbrev newClass : ModuleHom (regA K) (restrict (inclusion K) (N K)) 0 where
  lin _ := (LinearMap.inr K K K).comp (LinearMap.fst K K K)
  grade := by
    intro a n x hx
    rcases two_cases K (vec K) (vec K) hx with ⟨rfl, _⟩ | ⟨rfl, h⟩ | rfl
    · simp [concentratedPiece]
    · simp [concentratedPiece, h]
    · change (0 : Pair K) ∈ _
      exact Submodule.zero_mem _
  act x f := by
    change (0, (pmul K x f).1) = pmul K (0, x.1) (f.1, 0)
    simp

private theorem inclusion_not_qff [Nontrivial K] :
    ¬ InductionQuasiFullyFaithful (inclusion K) := by
  intro h
  have hq := h (regA K) (M K) (N K) (eta K) (eta_isInduction K)
  have hclosed : Closed (newClass K) := by
    intro a x
    simp [homD]
  obtain ⟨g, _, boundary, hb⟩ := (hq 0).2 (newClass K) hclosed
  have h₁ : (0 : Pair K) = (0, 1) - (g.lin PUnit.unit (1, 0), 0) := by
    simpa [homD] using hb PUnit.unit (1, 0)
  have hz : (1 : K) - 0 = 0 := congrArg Prod.snd h₁.symm
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa only [sub_zero] using hz)

end Counterexample
end
end OMA.S_mo_272565

open OMA.S_mo_272565 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272565.main) := by
  intro h
  exact inclusion_not_qff (ULift (ZMod 2)) <|
    h.2.1 _ _ _ (inclusion _) Function.injective_id (inclusion_inj _) (inclusion_quasiIso _)
