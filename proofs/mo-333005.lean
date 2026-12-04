import OMAStatements.S_mo_333005

namespace OMA.S_mo_333005

open NumberField IntermediateField
open scoped Pointwise IsMulCommutative

universe u

/-- The cycle formula tests transfer on conjugates of powers of the element. -/
private theorem transfer_kills {G A : Type*} [Group G] [Finite G] [CommGroup A]
    {H I : Subgroup G} (f : H →* A) (g : G) (hg : g ∈ I)
    (h : ∀ (s : G) (x : H), (x : G) ∈ I.map (MulAut.conj s).toMonoidHom → f x = 1) :
    MonoidHom.transfer f g = 1 := by
  classical
  let : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) :=
    Fintype.ofFinite _
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  apply Finset.prod_eq_one
  intro q _
  let s : G := q.out.out
  apply h s⁻¹
  exact ⟨g ^ Function.minimalPeriod (g • ·) q.out,
    I.pow_mem hg _, by simp [s]⟩

private theorem inertia_conj {R G : Type*} [Ring R] [Group G] [MulSemiringAction G R]
    (P : Ideal R) (s : G) :
    (P.inertia G).map (MulAut.conj s).toMonoidHom ≤ (s • P).inertia G := by
  rintro _ ⟨g, hg, rfl⟩ x
  change (s * g * s⁻¹) • x - x ∈ s • P
  simpa [smul_sub, mul_smul] using
    Ideal.smul_mem_pointwise_smul s _ P (hg (s⁻¹ • x))

section Ramification

variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] (E : IntermediateField F L)

private theorem subgroup_card_fixing (I : Subgroup Gal(L/F)) :
    Nat.card (I ⊓ E.fixingSubgroup : Subgroup Gal(L/F)) = Nat.card I ↔
      I ≤ E.fixingSubgroup := by
  constructor
  · intro h
    have heq := Subgroup.eq_of_le_of_card_ge (inf_le_left : I ⊓ E.fixingSubgroup ≤ I) h.ge
    exact (inf_eq_left.mp heq)
  · intro h
    rw [inf_eq_left.mpr h]

private def inertiaEquivFixing (P : Ideal (𝓞 L)) :
    P.inertia Gal(L/E) ≃ (P.inertia Gal(L/F) ⊓ E.fixingSubgroup : Subgroup Gal(L/F)) where
  toFun g := ⟨E.fixingSubgroupEquiv.symm g.1, g.2, (E.fixingSubgroupEquiv.symm g.1).2⟩
  invFun g := ⟨E.fixingSubgroupEquiv ⟨g.1, g.2.2⟩, g.2.1⟩
  left_inv g := by
    apply Subtype.ext
    exact E.fixingSubgroupEquiv.apply_symm_apply g.1
  right_inv g := by
    apply Subtype.ext
    exact congrArg (fun a : E.fixingSubgroup => (a : Gal(L/F)))
      (E.fixingSubgroupEquiv.symm_apply_apply ⟨g.1, g.2.2⟩)

variable [IsGalois F L]

private theorem card_inertia_ringIntegers (P : Ideal (𝓞 L)) [P.IsMaximal] :
    Nat.card (P.inertia Gal(L/F)) = P.ramificationIdx (𝓞 F) := by
  let p := P.under (𝓞 F)
  let : p.IsMaximal := Ideal.IsMaximal.under (𝓞 F) P
  let : Finite p.ResidueField :=
    Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField p).surjective
  rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/F)) p P,
      Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(L/F)]

private theorem finite_ramification_iff (P : Ideal (𝓞 L)) [P.IsMaximal] :
    (P.under (𝓞 E)).ramificationIdx (𝓞 F) = 1 ↔ P.inertia Gal(L/F) ≤ E.fixingSubgroup := by
  let Q := P.under (𝓞 E)
  rw [← subgroup_card_fixing E, ← Nat.card_congr (inertiaEquivFixing E P)]
  rw [card_inertia_ringIntegers (F := E) P, card_inertia_ringIntegers (F := F) P]
  have h := Ideal.ramificationIdx_tower (R := 𝓞 F) Q P
  rw [h]
  constructor
  · intro hQ
    rw [show Q.ramificationIdx (𝓞 F) = 1 from hQ, one_mul]
  · intro hQ
    exact (Nat.mul_left_cancel (Ideal.ramificationIdx_pos P (𝓞 E)) (by
      simpa [Nat.mul_comm] using hQ.symm))

private def stabilizerEquivFixing (w : InfinitePlace L) :
    MulAction.stabilizer Gal(L/E) w ≃
      (MulAction.stabilizer Gal(L/F) w ⊓ E.fixingSubgroup : Subgroup Gal(L/F)) where
  toFun g := ⟨E.fixingSubgroupEquiv.symm g.1, g.2, (E.fixingSubgroupEquiv.symm g.1).2⟩
  invFun g := ⟨E.fixingSubgroupEquiv ⟨g.1, g.2.2⟩, g.2.1⟩
  left_inv g := by
    apply Subtype.ext
    exact E.fixingSubgroupEquiv.apply_symm_apply g.1
  right_inv g := by
    apply Subtype.ext
    exact congrArg (fun a : E.fixingSubgroup => (a : Gal(L/F)))
      (E.fixingSubgroupEquiv.symm_apply_apply ⟨g.1, g.2.2⟩)

private theorem infinite_ramification_iff (w : InfinitePlace L) :
    (w.comap (algebraMap E L)).IsUnramified F ↔
      MulAction.stabilizer Gal(L/F) w ≤ E.fixingSubgroup := by
  classical
  rw [← subgroup_card_fixing E, ← Nat.card_congr (stabilizerEquivFixing E w)]
  rw [InfinitePlace.card_stabilizer, InfinitePlace.card_stabilizer]
  have htower : (w.comap (algebraMap F L)) =
      (w.comap (algebraMap E L)).comap (algebraMap F E) := by
    rw [IsScalarTower.algebraMap_eq F E L, InfinitePlace.comap_comp]
  constructor
  · intro h
    have hiff : w.IsUnramified F ↔ w.IsUnramified E := by
      change (w.comap (algebraMap F L)).mult = w.mult ↔ _
      rw [htower, h.eq]
      rfl
    simp [hiff]
  · intro h
    by_cases hF : w.IsUnramified F
    · exact hF.comap E
    · have hE : ¬ w.IsUnramified E := by
        intro hunr
        simp [hF, hunr] at h
      by_contra! hFE
      have h₁ := InfinitePlace.isRamified_iff.mp hFE
      have h₂ := InfinitePlace.isRamified_iff.mp hE
      exact InfinitePlace.not_isReal_iff_isComplex.mpr h₁.1 h₂.2

end Ramification

section Descent

variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] [IsGalois F L]

private theorem restrict_ker_le_of_kills_inertia {A : Type*} [CommGroup A] (E : IntermediateField F L)
    [IsHilbertClassField F E] (f : Gal(L/F) →* A)
    (hfin : ∀ (P : Ideal (𝓞 L)) [P.IsMaximal], P.inertia Gal(L/F) ≤ f.ker)
    (hinf : ∀ (w : InfinitePlace L), MulAction.stabilizer Gal(L/F) w ≤ f.ker) :
    (AlgEquiv.restrictNormalHom E).ker ≤ f.ker := by
  -- The kernel fixes an everywhere unramified abelian extension.
  let T := IntermediateField.fixedField f.ker
  have hT : T.fixingSubgroup = f.ker := IntermediateField.fixingSubgroup_fixedField f.ker
  have hab : IsAbelianGalois F T := by
    refine { is_comm.comm := fun x y => ?_ }
    let equiv := IsGalois.normalAutEquivQuotient f.ker
    let intoA : Gal(T/F) →* A :=
      (QuotientGroup.kerLift f).comp equiv.symm.toMonoidHom
    have hinj : Function.Injective intoA :=
      (QuotientGroup.kerLift_injective f).comp equiv.symm.injective
    apply hinj
    rw [map_mul, map_mul, mul_comm]
  have hfinT (Q : Ideal (𝓞 T)) [Q.IsMaximal] : Q.ramificationIdx (𝓞 F) = 1 := by
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) Q
    rw [P.over_def Q]
    apply (finite_ramification_iff T P).mpr
    rw [hT]
    exact hfin P
  have hinfT : IsUnramifiedAtInfinitePlaces F T := by
    constructor
    intro v
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
    apply (infinite_ramification_iff T w).mpr
    rw [hT]
    exact hinf w
  obtain ⟨j⟩ := IsHilbertClassField.maximal (F := F) (E := E) T hab hfinT hinfT
  have hTE : T ≤ E := by
    rw [← AlgHom.fieldRange_of_normal (E.val.comp j)]
    intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact (j y).2
  rw [IntermediateField.restrictNormalHom_ker, ← hT]
  exact IntermediateField.fixingSubgroup_le hTE

end Descent
end OMA.S_mo_333005

open NumberField IntermediateField OMA.S_mo_333005
open scoped Pointwise IsMulCommutative

theorem OMA.solution : type_of% @OMA.S_mo_333005.main := by
  intro k L _ _ _ _ _ _ K Hk HK _ _
  let f := (AlgEquiv.restrictNormalHom HK).comp K.fixingSubgroupEquiv.toMonoidHom
  have hf : ambientTransfer K HK = MonoidHom.transfer f := rfl
  have hker : (AlgEquiv.restrictNormalHom Hk).ker ≤ (ambientTransfer K HK).ker := by
    apply restrict_ker_le_of_kills_inertia Hk
    · intro P _ g hg
      change ambientTransfer K HK g = 1
      rw [hf]
      apply transfer_kills f g hg
      intro s x hx
      have hs := inertia_conj P s hx
      have hi : K.fixingSubgroupEquiv x ∈ (s • P).inertia Gal(L/K) := hs
      have : (s • P).IsMaximal :=
        Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv Gal(L/k) (𝓞 L) s)
      have hram := IsHilbertClassField.unramifiedFinite (F := K) (E := HK)
        ((s • P).under (𝓞 HK))
      have hx' := (finite_ramification_iff HK (s • P)).mp hram hi
      have hx'' : K.fixingSubgroupEquiv x ∈ (AlgEquiv.restrictNormalHom HK).ker := by
        rwa [IntermediateField.restrictNormalHom_ker]
      exact hx''
    · intro w g hg
      change ambientTransfer K HK g = 1
      rw [hf]
      apply transfer_kills f g hg
      intro s x hx
      rw [← MulAction.stabilizer_smul_eq_stabilizer_map_conj] at hx
      have hi : K.fixingSubgroupEquiv x ∈ MulAction.stabilizer Gal(L/K) (s • w) := hx
      have hram := (IsHilbertClassField.unramifiedInfinite (F := K) (E := HK)).isUnramified
        ((s • w).comap (algebraMap HK L))
      have hx' := (infinite_ramification_iff HK (s • w)).mp hram hi
      have hx'' : K.fixingSubgroupEquiv x ∈ (AlgEquiv.restrictNormalHom HK).ker := by
        rwa [IntermediateField.restrictNormalHom_ker]
      exact hx''
  let hsurj : Function.Surjective (AlgEquiv.restrictNormalHom Hk : Gal(L/k) →* Gal(Hk/k)) :=
    AlgEquiv.restrictNormalHom_surjective L
  exact ⟨(AlgEquiv.restrictNormalHom Hk).liftOfSurjective hsurj ⟨_, hker⟩,
    MonoidHom.liftOfRightInverse_comp _ _ _ _⟩
