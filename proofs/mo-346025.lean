import OMAStatements.S_mo_346025

open CategoryTheory

namespace QuaternionWitness

open scoped MonoidAlgebra

noncomputable section

private abbrev K := ZMod 2
private abbrev Q := QuaternionGroup 2
private abbrev Phase := ZMod 4

/-- The order of the coordinates is 1, a, a², a³, x, xa, xa², xa³. -/
private def groupIndex : Q → ℕ
  | .a i => i.val
  | .xa i => 4 + i.val

private def freeRank (p : Phase) : ℕ :=
  if p.val = 1 ∨ p.val = 2 then 2 else 1

private abbrev Term (p : Phase) := Rep.free K Q (Fin (freeRank p))
private abbrev Coord (p : Phase) := Fin (freeRank p) × Q
private abbrev Triv := Rep.trivial K Q K

/-- Each entry is the support of one group-algebra coefficient in binary. -/
private def generatorMask (p : Phase) (src dst : ℕ) : ℕ :=
  match p.val with
  | 0 => if src = 0 then 0x03 else 0x11
  | 1 => if src = 0 then (if dst = 0 then 0x03 else 0x11)
      else (if dst = 0 then 0x81 else 0x03)
  | 2 => if dst = 0 then 0x30 else 0x12
  | _ => 0xff

private def coeff (p : Phase) (j : Fin (freeRank (p + 1))) (x : Coord p) : K :=
  if (generatorMask p j.val x.1.val).testBit (groupIndex x.2) then 1 else 0

private def coordinates (p : Phase) : (Term p : Type) ≃ₗ[K] (Coord p → K) :=
  (Finsupp.linearEquivFunOnFinite K (K[Q]) _).trans
    ((LinearEquiv.piCongrRight fun _ ↦ (MonoidAlgebra.coeffLinearEquiv K).trans
      (Finsupp.linearEquivFunOnFinite K K Q)).trans
        (LinearEquiv.curry K K (Fin (freeRank p)) Q).symm)

private lemma coordinates_apply (p : Phase) (v : Term p) (a : Coord p) :
    coordinates p v a = (v a.1).coeff a.2 := rfl

private lemma coordinates_single (p : Phase) (a : Coord p) :
    coordinates p (Finsupp.single a.1 (MonoidAlgebra.single a.2 1)) = Pi.single a 1 := by
  funext b
  rcases a with ⟨i, g⟩
  rcases b with ⟨j, t⟩
  change (Finsupp.single i (MonoidAlgebra.single g 1) j).coeff t =
    (Pi.single (i, g) 1 : Coord p → K) (j, t)
  simp only [Finsupp.single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h : i = j
  · subst j
    by_cases ht : g = t
    · subst t
      simp
    · simp [MonoidAlgebra.coeff_single, Ne.symm ht]
  · simp [h, Ne.symm h]

private def gen (p : Phase) (i : Fin (freeRank (p + 1))) : Term p :=
  (coordinates p).symm (coeff p i)

private def differential (p : Phase) : Term (p + 1) ⟶ Term p :=
  Rep.freeLift K Q (Term p) (gen p)

/-- The coefficient at a.2 is read at b.2⁻¹ * a.2 before translation by b.2. -/
private def differentialMatrix (p : Phase) : Matrix (Coord p) (Coord (p + 1)) K :=
  fun a b ↦ coeff p b.1 (a.1, b.2⁻¹ * a.2)

private lemma free_action (p : Phase) (g : Q) (v : Term p) (j : Fin (freeRank p)) :
    ((Term p).ρ g v) j = Representation.leftRegular K Q g (v j) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [map_add, hv, hw]
  | single i r =>
    change Representation.finsupp (Representation.leftRegular K Q) _ g (Finsupp.single i r) j =
      Representation.leftRegular K Q g (Finsupp.single i r j)
    rw [Representation.finsupp_single]
    by_cases h : i = j <;> simp [h]

private lemma differential_apply (p : Phase) (v : Term (p + 1)) :
    coordinates p ((differential p).hom v) =
      Matrix.toLin' (differentialMatrix p) (coordinates (p + 1) v) := by
  have h :
      ((coordinates p).toLinearMap.comp (differential p).hom.toLinearMap).comp
        (coordinates (p + 1)).symm.toLinearMap = Matrix.toLin' (differentialMatrix p) := by
    apply (Pi.basisFun K (Coord (p + 1))).ext
    intro b
    rw [Pi.basisFun_apply]
    have hb := (coordinates (p + 1)).symm_apply_eq.mpr (coordinates_single (p + 1) b).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hb, Matrix.toLin'_apply,
      Matrix.mulVec_single_one]
    change coordinates p ((Rep.freeLift K Q (Term p) (gen p)).hom
      (Finsupp.single b.1 (MonoidAlgebra.single b.2 1))) = _
    rw [show (Rep.freeLift K Q (Term p) (gen p)).hom
      (Finsupp.single b.1 (MonoidAlgebra.single b.2 1)) =
        (Term p).ρ b.2 (gen p b.1) by
      change Representation.freeLift (Term p).ρ (gen p)
        (Finsupp.single b.1 (MonoidAlgebra.single b.2 1)) = _
      rw [Representation.freeLift_single_single, one_smul]]
    funext a
    rw [coordinates_apply]
    rw [free_action, Representation.coeff_ofMulAction]
    change coordinates p (gen p b.1) (a.1, b.2⁻¹ * a.2) = _
    simp [gen, differentialMatrix, Matrix.col]
  simpa using congrArg (fun f : (Coord (p + 1) → K) →ₗ[K] (Coord p → K) =>
    f (coordinates (p + 1) v)) h

/-- Columns of a contracting homotopy over K for the underlying periodic complex.
Coordinates are ordered by free generator and then by group element. -/
private def homotopyColumns (p : Phase) : Array ℕ :=
  match p.val with
  | 0 => #[0x0000, 0x0001, 0x0003, 0x0007, 0x0100, 0x0110, 0x0130, 0x0170]
  | 1 => #[0x0000, 0x0000, 0x0000, 0x0344, 0x0000, 0x0000, 0x0000, 0x0311,
            0x0000, 0x0211, 0x0011, 0x017d, 0x0001, 0x0231, 0x0351, 0x0213]
  | 2 => #[0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x005a,
            0x0000, 0x0000, 0x0018, 0x007e, 0x0001, 0x0008, 0x0020, 0x0040]
  | _ => #[0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0000, 0x0001]

private def coordinateIndex {p : Phase} (a : Coord p) : ℕ :=
  8 * a.1.val + groupIndex a.2

private def homotopyMatrix (p : Phase) : Matrix (Coord (p + 1)) (Coord p) K :=
  fun a b ↦ if ((homotopyColumns p)[coordinateIndex b]?.getD 0).testBit (coordinateIndex a)
    then 1 else 0

private def zeroProductCertificate (p : Phase) : Prop :=
  ∀ (a : Coord p) (b : Coord (p + 1 + 1)),
    (differentialMatrix p * differentialMatrix (p + 1)) a b = 0

set_option maxRecDepth 1024 in
private lemma zero_product_phase_zero : zeroProductCertificate 0 := by
  unfold zeroProductCertificate
  decide

set_option maxRecDepth 1024 in
private lemma zero_product_phase_one : zeroProductCertificate 1 := by
  unfold zeroProductCertificate
  decide

set_option maxRecDepth 1024 in
private lemma zero_product_phase_two : zeroProductCertificate 2 := by
  unfold zeroProductCertificate
  decide

set_option maxRecDepth 1024 in
private lemma zero_product_phase_three : zeroProductCertificate 3 := by
  unfold zeroProductCertificate
  decide

private lemma zero_product_checked (p : Phase) : zeroProductCertificate p := by
  fin_cases p
  · exact zero_product_phase_zero
  · exact zero_product_phase_one
  · exact zero_product_phase_two
  · exact zero_product_phase_three

private def contractionCheck (p : Phase) (ab : Coord (p + 1) × Coord (p + 1)) : Bool :=
  decide ((differentialMatrix (p + 1) * homotopyMatrix (p + 1) +
    homotopyMatrix p * differentialMatrix p) ab.1 ab.2 =
      (if ab.1 = ab.2 then 1 else 0))

/-- Check one block of rows at a time to bound the kernel's reduction work. -/
private def contractionRow (p : Phase) (i : Fin (freeRank (p + 1))) : Prop :=
  ∀ (g : Q) (b : Coord (p + 1)), contractionCheck p ((i, g), b) = true

set_option maxRecDepth 2048 in
private lemma contraction_phase_zero_first : contractionRow 0 (0 : Fin 2) := by
  unfold contractionRow
  decide

set_option maxRecDepth 2048 in
private lemma contraction_phase_zero_second : contractionRow 0 (1 : Fin 2) := by
  unfold contractionRow
  decide

set_option maxRecDepth 2048 in
private lemma contraction_phase_one_first : contractionRow 1 (0 : Fin 2) := by
  unfold contractionRow
  decide

set_option maxRecDepth 2048 in
private lemma contraction_phase_one_second : contractionRow 1 (1 : Fin 2) := by
  unfold contractionRow
  decide

private lemma contraction_phase_zero (i : Fin (freeRank (0 + 1))) : contractionRow 0 i := by
  change Fin 2 at i
  fin_cases i
  · exact contraction_phase_zero_first
  · exact contraction_phase_zero_second

private lemma contraction_phase_one (i : Fin (freeRank (1 + 1))) : contractionRow 1 i := by
  change Fin 2 at i
  fin_cases i
  · exact contraction_phase_one_first
  · exact contraction_phase_one_second

set_option maxRecDepth 2048 in
private lemma contraction_phase_two : ∀ i, contractionRow 2 i := by
  unfold contractionRow
  decide

set_option maxRecDepth 2048 in
private lemma contraction_phase_three : ∀ i, contractionRow 3 i := by
  unfold contractionRow
  decide

private lemma contraction_checked (p : Phase) (ab : Coord (p + 1) × Coord (p + 1)) :
    contractionCheck p ab = true := by
  have h : ∀ i, contractionRow p i := by
    fin_cases p
    · exact contraction_phase_zero
    · exact contraction_phase_one
    · exact contraction_phase_two
    · exact contraction_phase_three
  exact h ab.1.1 ab.1.2 ab.2

private lemma differential_matrix_zero (p : Phase) :
    differentialMatrix p * differentialMatrix (p + 1) = 0 :=
  Matrix.ext (zero_product_checked p)

private lemma contraction (p : Phase) :
    (Matrix.toLin' (differentialMatrix (p + 1))).comp
        (Matrix.toLin' (homotopyMatrix (p + 1))) +
      (Matrix.toLin' (homotopyMatrix p)).comp
        (Matrix.toLin' (differentialMatrix p)) = LinearMap.id := by
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add, ← Matrix.toLin'_one]
  apply congrArg Matrix.toLin'
  ext a b
  rw [Matrix.one_apply]
  exact of_decide_eq_true (contraction_checked p (a, b))

private lemma differential_zero (p : Phase) :
    differential (p + 1) ≫ differential p = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply (coordinates p).injective
  change coordinates p ((differential p).hom ((differential (p + 1)).hom v)) =
    coordinates p 0
  rw [differential_apply, differential_apply, ← Matrix.toLin'_mul_apply,
    differential_matrix_zero, map_zero]
  simp

private lemma differential_exact (p : Phase) :
    (differential (p + 1)).hom.toLinearMap.range =
      (differential p).hom.toLinearMap.ker := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    change ((differential (p + 1) ≫ differential p).hom) w = 0
    rw [differential_zero]
    rfl
  · intro hv
    change (differential p).hom v = 0 at hv
    refine ⟨(coordinates (p + 1 + 1)).symm
      (Matrix.toLin' (homotopyMatrix (p + 1)) (coordinates (p + 1) v)), ?_⟩
    apply (coordinates (p + 1)).injective
    change coordinates (p + 1) ((differential (p + 1)).hom _) = _
    rw [differential_apply, LinearEquiv.apply_symm_apply]
    have hz : Matrix.toLin' (differentialMatrix p) (coordinates (p + 1) v) = 0 := by
      rw [← differential_apply, hv, map_zero]
    have h := LinearMap.congr_fun (contraction p) (coordinates (p + 1) v)
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, add_zero,
      LinearMap.id_apply] using h

private lemma evaluate (p : Phase) (f : Term p ⟶ Triv) (v : Term p) :
    f.hom v = ∑ a : Coord p, coordinates p v a •
      f.hom (Finsupp.single a.1 (MonoidAlgebra.single 1 1)) := by
  have hv : v = ∑ a : Coord p, coordinates p v a •
      Finsupp.single a.1 (MonoidAlgebra.single a.2 1) := by
    apply (coordinates p).injective
    rw [map_sum]
    have he := ((Pi.basisFun K (Coord p)).sum_equivFun (coordinates p v)).symm
    rw [Pi.basisFun_equivFun] at he
    refine he.trans (Finset.sum_congr rfl (fun a _ => ?_))
    rw [map_smul, coordinates_single p a, Pi.basisFun_apply]
    rfl
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul]
  have ht : (Term p).ρ a.2 (Finsupp.single a.1 (MonoidAlgebra.single 1 1)) =
      Finsupp.single a.1 (MonoidAlgebra.single a.2 1) := by
    simpa only [mul_one] using
      Representation.free_single_single (k := K) a.2 (1 : Q) a.1 (1 : K)
  rw [← ht, Rep.hom_comm_apply, Representation.isTrivial_apply]

private lemma coeff_sum : ∀ (p : Phase) (j : Fin (freeRank (p + 1))) (i : Fin (freeRank p)),
    (∑ g : Q, coeff p j (i,g)) = 0 := by
  decide

/-- Applying Hom into the trivial module kills each differential. -/
private lemma differential_comp_trivial (p : Phase) (f : Term p ⟶ Triv) :
    differential p ≫ f = 0 := by
  apply Rep.free_ext
  intro j
  change f.hom ((differential p).hom (Finsupp.single j (MonoidAlgebra.single 1 1))) = 0
  rw [show (differential p).hom (Finsupp.single j (MonoidAlgebra.single 1 1)) = gen p j by
    change Representation.freeLift (Term p).ρ (gen p)
      (Finsupp.single j (MonoidAlgebra.single 1 1)) = _
    rw [Representation.freeLift_single_single, one_smul, map_one, Module.End.one_apply]]
  rw [evaluate p f, Fintype.sum_prod_type]
  simp only [gen, LinearEquiv.apply_symm_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_smul, coeff_sum, zero_smul]

private def augmentation : Term 0 ⟶ Triv :=
  Rep.freeLift K Q Triv (fun _ ↦ (1 : K))

private lemma augmentation_basis (i : Fin (freeRank 0)) :
    augmentation.hom (Finsupp.single i (MonoidAlgebra.single 1 1)) = 1 := by
  change Representation.freeLift Triv.ρ (fun _ ↦ (1 : K))
    (Finsupp.single i (MonoidAlgebra.single 1 1)) = _
  rw [Representation.freeLift_single_single, one_smul, Representation.isTrivial_apply]

private lemma augmentation_apply (v : Term 0) :
    augmentation.hom v = ∑ a : Coord 0, coordinates 0 v a := by
  rw [evaluate 0 augmentation v]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [augmentation_basis a.1, smul_eq_mul, mul_one]

private lemma norm_entry (a : Coord 3) (b : Coord (3 + 1)) :
    differentialMatrix 3 a b = 1 := by
  have h : ∀ g : Q, (255 : ℕ).testBit (groupIndex g) = true := by decide
  change (if (255 : ℕ).testBit (groupIndex (b.2⁻¹ * a.2)) then 1 else 0) = (1 : K)
  simp only [h, if_true]

private lemma differential_norm (v : Term 0) :
    coordinates 3 ((differential 3).hom v) = fun _ ↦ augmentation.hom v := by
  rw [differential_apply]
  funext a
  rw [augmentation_apply, Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, norm_entry, one_mul]
  rfl

private lemma augmentation_exact :
    (differential 0).hom.toLinearMap.range = augmentation.hom.toLinearMap.ker := by
  have h : (differential 0).hom.toLinearMap.range = (differential 3).hom.toLinearMap.ker :=
    differential_exact 3
  rw [h]
  ext v
  change (differential 3).hom v = 0 ↔ augmentation.hom v = 0
  constructor
  · intro hv
    have he := congrFun (differential_norm v) ((⟨0, by decide⟩ : Fin (freeRank 3)), (1 : Q))
    rw [hv, map_zero] at he
    exact he.symm
  · intro hv
    apply (coordinates 3).injective
    rw [differential_norm, hv, map_zero]
    rfl

/-- Repeat the four terms at every nonnegative degree. -/
private def phase : ℕ → Phase
  | 0 => 0
  | n + 1 => phase n + 1

private def chainDifferential (n : ℕ) : Term (phase (n + 1)) ⟶ Term (phase n) :=
  differential (phase n)

private def chain : ChainComplex (Rep K Q) ℕ :=
  ChainComplex.of (fun n ↦ Term (phase n)) chainDifferential
    (fun n ↦ differential_zero (phase n))

private lemma chain_d (n : ℕ) : chain.d (n + 1) n = differential (phase n) :=
  ChainComplex.of_d (fun m ↦ Term (phase m)) chainDifferential n

private def chainAugmentation : chain ⟶ (ChainComplex.single₀ (Rep K Q)).obj Triv :=
  (chain.toSingle₀Equiv Triv).symm
    ⟨augmentation, by rw [chain_d]; exact differential_comp_trivial 0 augmentation⟩

private lemma chainAugmentation_f_zero : chainAugmentation.f 0 = augmentation := by
  unfold chainAugmentation
  exact ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private lemma chainAugmentation_quasiIso : QuasiIso chainAugmentation where
  quasiIsoAt m := by
    cases m with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      constructor
      · apply (forget₂ (Rep K Q) (ModuleCat K)).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        change (chain.d 1 0).hom.toLinearMap.range =
          (chainAugmentation.f 0).hom.toLinearMap.ker
        rw [chain_d, chainAugmentation_f_zero]
        exact augmentation_exact
      · change Epi (chainAugmentation.f 0)
        rw [chainAugmentation_f_zero]
        apply (Rep.epi_iff_surjective augmentation).2
        intro r
        let i : Fin (freeRank 0) := ⟨0, by decide⟩
        refine ⟨r • Finsupp.single i (MonoidAlgebra.single (1 : Q) 1), ?_⟩
        rw [map_smul, augmentation_basis i, smul_eq_mul, mul_one]
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
        HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
      apply (forget₂ (Rep K Q) (ModuleCat K)).reflects_exact_of_faithful
      rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
      change (chain.d (n + 1 + 1) (n + 1)).hom.toLinearMap.range =
        (chain.d (n + 1) n).hom.toLinearMap.ker
      rw [chain_d, chain_d]
      exact differential_exact (phase n)

private def resolution : ProjectiveResolution Triv where
  complex := chain
  projective n := inferInstanceAs (Projective (Term (phase n)))
  π := chainAugmentation
  quasiIso := chainAugmentation_quasiIso

private lemma yoneda_d (n : ℕ) : (chain.linearYonedaObj K Triv).d n (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change chain.d (n + 1) n ≫ f = 0
  rw [chain_d]
  exact differential_comp_trivial (phase n) f

private lemma ext_rank (n : ℕ) :
    Module.finrank K (((Ext K (Rep K Q) (n + 1)).obj (Opposite.op Triv)).obj Triv) =
      freeRank (phase (n + 1)) := by
  let C := chain.linearYonedaObj K Triv
  let S := C.sc' n (n + 1) (n + 2)
  have hf : S.f = 0 := yoneda_d n
  have hg : S.g = 0 := yoneda_d (n + 1)
  let e := resolution.isoExt (R := K) (n + 1) Triv ≪≫
    C.homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫
    (ShortComplex.LeftHomologyData.ofZeros S hf hg).homologyIso ≪≫
    (Rep.freeLiftLEquiv K Q (Fin (freeRank (phase (n + 1)))) Triv).toModuleIso
  exact e.toLinearEquiv.finrank_eq.trans (by rw [Module.finrank_pi, Fintype.card_fin])

private def endomorphismIso : (Rep.ihom Triv).obj Triv ≅ Triv :=
  Rep.mkIso (Representation.Equiv.mk (LinearMap.ringLmapEquivSelf K K K) (by
    intro g
    apply LinearMap.ext
    intro f
    change (Representation.linHom Triv.ρ Triv.ρ g f) 1 = Triv.ρ g (f 1)
    simp only [Representation.linHom_apply, LinearMap.comp_apply,
      Representation.isTrivial_apply]))

end

end QuaternionWitness

open QuaternionWitness in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346025.main) := by
  intro h
  have hle := h K Q Triv 4
  let e := (tateCohomologyFunctor (R := K) (G := Q) 4).mapIso endomorphismIso ≪≫
    (TateCohomology.isoGroupCohomology (R := K) (G := Q) 4).app Triv ≪≫
    groupCohomologyIsoExt Triv 4
  have h4 := e.toLinearEquiv.finrank_eq.trans (ext_rank 3)
  have h1 := ext_rank 0
  change Module.finrank K (tateCohomology ((Rep.ihom Triv).obj Triv) 4) = 1 at h4
  change Module.finrank K (((Ext K (Rep K Q) 1).obj (Opposite.op Triv)).obj Triv) = 2 at h1
  rw [h1, h4] at hle
  exact (by decide : ¬ 2 ≤ 1) hle
