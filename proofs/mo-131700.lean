import OMAStatements.S_mo_131700

namespace OMA.S_mo_131700.Proof

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

section ShortNFReduction

variable {F : Type*} [Field F]

/-- The affine shear variable change `(1, r, s, t)` sends `(x, y)` to `(x - r, y - s*(x - r) - t)`. -/
def shearChange (r s t : F) : VariableChange F := ⟨1, r, s, t⟩

lemma shear_equation (W : WeierstrassCurve F) (r s t x y : F) :
    (shearChange r s t • W).toAffine.Equation (x - r) (y - s * (x - r) - t) ↔
      W.toAffine.Equation x y := by
  simp only [WeierstrassCurve.Affine.equation_iff', shearChange, variableChange_def,
    inv_one, Units.val_one]
  constructor <;> intro h <;> linear_combination h

lemma shear_negY (W : WeierstrassCurve F) (r s t x y : F) :
    (shearChange r s t • W).toAffine.negY (x - r) (y - s * (x - r) - t) =
      W.toAffine.negY x y - s * (x - r) - t := by
  simp only [WeierstrassCurve.Affine.negY, shearChange, variableChange_def,
    inv_one, Units.val_one]
  ring

lemma shear_slope [DecidableEq F] (W : WeierstrassCurve F) (r s t x₁ x₂ y₁ y₂ : F)
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (shearChange r s t • W).toAffine.slope (x₁ - r) (x₂ - r)
        (y₁ - s * (x₁ - r) - t) (y₂ - s * (x₂ - r) - t) =
      W.toAffine.slope x₁ x₂ y₁ y₂ - s := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy12 : y₁ = y₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx; subst hy12
    have hy' : y₁ - s * (x₁ - r) - t ≠
        (shearChange r s t • W).toAffine.negY (x₁ - r) (y₁ - s * (x₁ - r) - t) := by
      rw [shear_negY]
      intro heq
      apply hy
      linear_combination heq
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy]
    have hden : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hden' : (y₁ - s * (x₁ - r) - t) -
        (shearChange r s t • W).toAffine.negY (x₁ - r) (y₁ - s * (x₁ - r) - t) =
        y₁ - W.toAffine.negY x₁ y₁ := by
      rw [shear_negY]; ring
    rw [hden']
    simp only [shearChange, variableChange_def, inv_one, Units.val_one, negY] at hden ⊢
    have hden2 : y₁ - (-y₁ - W.a₁ * x₁ - W.a₃) ≠ 0 := hden
    rw [div_sub' hden2, div_eq_div_iff hden2 hden2]
    ring
  · have hx' : x₁ - r ≠ x₂ - r := fun h => hx (sub_left_inj.mp h)
    rw [slope_of_X_ne hx', slope_of_X_ne hx]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hsub' : (x₁ - r) - (x₂ - r) = x₁ - x₂ := by ring
    rw [hsub']
    field_simp [hsub]
    ring

lemma shear_addX (W : WeierstrassCurve F) (r s t x₁ x₂ ℓ : F) :
    (shearChange r s t • W).toAffine.addX (x₁ - r) (x₂ - r) (ℓ - s) =
      W.toAffine.addX x₁ x₂ ℓ - r := by
  simp only [addX, shearChange, variableChange_def, inv_one, Units.val_one]
  ring

lemma shear_addY (W : WeierstrassCurve F) (r s t x₁ x₂ y₁ ℓ : F) :
    (shearChange r s t • W).toAffine.addY (x₁ - r) (x₂ - r) (y₁ - s * (x₁ - r) - t) (ℓ - s) =
      W.toAffine.addY x₁ x₂ y₁ ℓ - s * (W.toAffine.addX x₁ x₂ ℓ - r) - t := by
  simp only [addY, negAddY, addX, negY, shearChange, variableChange_def, inv_one, Units.val_one]
  ring

/-- A shear variable change induces a group isomorphism on affine points of an elliptic curve. -/
noncomputable def shearPointEquiv [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (r s t : F) :
    W.toAffine.Point ≃+ (shearChange r s t • W).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h =>
        .some (x - r) (y - s * (x - r) - t)
          (equation_iff_nonsingular.mp ((shear_equation W r s t x y).mpr h.1))
  invFun
    | .zero => .zero
    | .some x' y' h' =>
        .some (x' + r) (y' + s * x' + t)
          (equation_iff_nonsingular.mp ((shear_equation W r s t (x' + r) (y' + s * x' + t)).mp (by
            convert h'.1 using 1 <;> ring)))
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [Point.some.injEq]
      constructor <;> ring
  right_inv P := by
    cases P with
    | zero => rfl
    | some x' y' h' =>
      simp only [Point.some.injEq]
      constructor <;> ring
  map_add' P Q := by
    cases P with
    | zero => cases Q <;> rfl
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
        · have hx' : x₁ - r = x₂ - r := congrArg (· - r) hxy.1
          have hy' : y₁ - s * (x₁ - r) - t =
              (shearChange r s t • W).toAffine.negY (x₂ - r) (y₂ - s * (x₂ - r) - t) := by
            rw [shear_negY, hxy.1, hxy.2]
          simp only [Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq hx' hy']
          rfl
        · have hxy' : ¬(x₁ - r = x₂ - r ∧ y₁ - s * (x₁ - r) - t =
              (shearChange r s t • W).toAffine.negY (x₂ - r) (y₂ - s * (x₂ - r) - t)) := by
            rintro ⟨hx', hy'⟩
            have hx : x₁ = x₂ := sub_left_inj.mp hx'
            rw [shear_negY, hx] at hy'
            apply hxy
            exact ⟨hx, by linear_combination hy'⟩
          rw [Point.add_some hxy, Point.add_some hxy']
          simp only [Point.some.injEq]
          rw [shear_slope W r s t x₁ x₂ y₁ y₂ h₁.1 h₂.1 hxy, shear_addX, shear_addY]
          exact ⟨rfl, rfl⟩

lemma exists_shear_isShortNF (W : WeierstrassCurve ℚ) :
    ∃ r s t : ℚ, (shearChange r s t • W).IsShortNF := by
  refine ⟨-W.b₂ / 12, -W.a₁ / 2, (W.a₁ * W.b₂ / 12 - W.a₃) / 2, ?_⟩
  constructor <;> simp only [shearChange, variableChange_def, b₂, inv_one, Units.val_one] <;> ring

end ShortNFReduction

section ShortWeierstrassDedekind

variable {K : Type*} [Field K]
variable (W : WeierstrassCurve K)

abbrev A (W : WeierstrassCurve K) := W.toAffine.CoordinateRing
abbrev F (W : WeierstrassCurve K) := W.toAffine.FunctionField

/-- The cubic polynomial `X^3 + a₄*X + a₆` for a short Weierstrass curve. -/
noncomputable def cubicPoly (W : WeierstrassCurve K) : K[X] :=
  X ^ 3 + C W.a₄ * X + C W.a₆

lemma short_a₁ [W.IsShortNF] : W.a₁ = 0 := W.a₁_of_isShortNF
lemma short_a₂ [W.IsShortNF] : W.a₂ = 0 := W.a₂_of_isShortNF
lemma short_a₃ [W.IsShortNF] : W.a₃ = 0 := W.a₃_of_isShortNF

lemma short_Δ [W.IsShortNF] : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, short_a₁, short_a₂, short_a₃]
  ring

lemma short_discr_ne_zero [W.IsElliptic] [W.IsShortNF] : 4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2 ≠ 0 := by
  intro h
  have hΔ : W.Δ ≠ 0 := W.Δ'.ne_zero
  rw [short_Δ, h, mul_zero] at hΔ
  exact hΔ rfl

lemma cubicPoly_isCoprime_derivative [W.IsElliptic] [W.IsShortNF] :
    IsCoprime (cubicPoly W) (cubicPoly W).derivative := by
  have hne : -(4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) ≠ 0 := neg_ne_zero.mpr (short_discr_ne_zero W)
  set c := (-(4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2))⁻¹
  refine ⟨C c * (C (18 * W.a₄) * X - C (27 * W.a₆)),
          C c * (-(C (6 * W.a₄) * X ^ 2 - C (9 * W.a₆) * X + C (4 * W.a₄ ^ 2))), ?_⟩
  have hder : (cubicPoly W).derivative = C 3 * X ^ 2 + C W.a₄ := by
    simp [cubicPoly, derivative_add, derivative_mul, derivative_C, derivative_X, map_ofNat]
    ring
  rw [hder, cubicPoly]
  have hpol : (C (18 * W.a₄) * X - C (27 * W.a₆)) * (X ^ 3 + C W.a₄ * X + C W.a₆) +
      (-(C (6 * W.a₄) * X ^ 2 - C (9 * W.a₆) * X + C (4 * W.a₄ ^ 2))) * (C 3 * X ^ 2 + C W.a₄) =
      C (-(4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) := by
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    ring
  calc C c * (C (18 * W.a₄) * X - C (27 * W.a₆)) * (X ^ 3 + C W.a₄ * X + C W.a₆) +
        C c * (-(C (6 * W.a₄) * X ^ 2 - C (9 * W.a₆) * X + C (4 * W.a₄ ^ 2))) *
          (C 3 * X ^ 2 + C W.a₄)
      = C c * ((C (18 * W.a₄) * X - C (27 * W.a₆)) * (X ^ 3 + C W.a₄ * X + C W.a₆) +
        (-(C (6 * W.a₄) * X ^ 2 - C (9 * W.a₆) * X + C (4 * W.a₄ ^ 2))) *
          (C 3 * X ^ 2 + C W.a₄)) := by ring
    _ = C c * C (-(4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) := by rw [hpol]
    _ = C (c * -(4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

lemma cubicPoly_squarefree [W.IsElliptic] [W.IsShortNF] : Squarefree (cubicPoly W) := by
  intro d hd
  have h1 : d ∣ cubicPoly W := dvd_trans (dvd_mul_left d d) hd
  have h2 : d ∣ (cubicPoly W).derivative := by
    rcases hd with ⟨q, hq⟩
    rw [hq, derivative_mul, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  exact (cubicPoly_isCoprime_derivative W).isUnit_of_dvd' h1 h2

lemma short_Y_sq [W.IsShortNF] :
    (CoordinateRing.mk W.toAffine Y) ^ 2 = CoordinateRing.mk W.toAffine (C (cubicPoly W)) := by
  apply AdjoinRoot.mk_eq_mk.mpr
  refine ⟨1, ?_⟩
  simp only [WeierstrassCurve.Affine.polynomial, cubicPoly, short_a₁, short_a₂, short_a₃,
    map_zero, zero_mul, add_zero, mul_one]

lemma short_norm [W.IsShortNF] (p q : K[X]) :
    Algebra.norm K[X] (p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y) =
      p ^ 2 - q ^ 2 * cubicPoly W := by
  rw [CoordinateRing.norm_smul_basis]
  simp only [short_a₁, short_a₂, short_a₃, cubicPoly, map_zero, zero_mul, add_zero,
    mul_zero, sub_zero]

lemma short_mul_conj [W.IsShortNF] (p q : K[X]) :
    (p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y) *
      (p • (1 : W.toAffine.CoordinateRing) - q • CoordinateRing.mk W.toAffine Y) =
      algebraMap K[X] W.toAffine.CoordinateRing (p ^ 2 - q ^ 2 * cubicPoly W) := by
  have hY : CoordinateRing.mk W.toAffine Y ^ 2 = algebraMap K[X] W.toAffine.CoordinateRing (cubicPoly W) :=
    short_Y_sq W
  simp only [Algebra.smul_def, mul_one, map_sub, map_pow, map_mul]
  linear_combination -(algebraMap K[X] W.toAffine.CoordinateRing q) ^ 2 * hY

/-- The negation involution `Y ↦ -Y` as an algebra endomorphism of `CoordinateRing`. -/
noncomputable def negInvAHom [W.IsShortNF] :
    W.toAffine.CoordinateRing →ₐ[K[X]] W.toAffine.CoordinateRing :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId K[X] W.toAffine.CoordinateRing)
    (-AdjoinRoot.root W.toAffine.polynomial) (by
      have hpoly : W.toAffine.polynomial = Y ^ 2 - C (cubicPoly W) := by
        simp only [WeierstrassCurve.Affine.polynomial, cubicPoly, short_a₁, short_a₂, short_a₃,
          map_zero, zero_mul, add_zero]
      conv_lhs => arg 3; rw [hpoly]
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, even_two.neg_pow]
      have hY := short_Y_sq W
      change (CoordinateRing.mk W.toAffine Y) ^ 2 -
        CoordinateRing.mk W.toAffine (C (cubicPoly W)) = 0
      rw [hY, sub_self])

lemma negInvAHom_Y [W.IsShortNF] :
    negInvAHom W (CoordinateRing.mk W.toAffine Y) = -CoordinateRing.mk W.toAffine Y :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma negInvAHom_comp [W.IsShortNF] :
    (negInvAHom W).comp (negInvAHom W) = AlgHom.id K[X] W.toAffine.CoordinateRing := by
  apply AdjoinRoot.algHom_ext
  change negInvAHom W (negInvAHom W (CoordinateRing.mk W.toAffine Y)) = CoordinateRing.mk W.toAffine Y
  rw [negInvAHom_Y, map_neg, negInvAHom_Y, neg_neg]

/-- The negation involution `Y ↦ -Y` on the affine coordinate ring of a short Weierstrass curve. -/
noncomputable def negInvA [W.IsShortNF] :
    W.toAffine.CoordinateRing ≃ₐ[K[X]] W.toAffine.CoordinateRing :=
  AlgEquiv.ofAlgHom (negInvAHom W) (negInvAHom W) (negInvAHom_comp W) (negInvAHom_comp W)

lemma negInvA_Y [W.IsShortNF] :
    negInvA W (CoordinateRing.mk W.toAffine Y) = -CoordinateRing.mk W.toAffine Y :=
  negInvAHom_Y W

/-- Helper map `CoordinateRing →ₐ[K[X]] FunctionField` twisting by `negInvA`. -/
noncomputable def negInvFMap [W.IsShortNF] :
    W.toAffine.CoordinateRing →ₐ[K[X]] W.toAffine.FunctionField :=
  (IsScalarTower.toAlgHom K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField).comp
    (negInvA W).toAlgHom

lemma negInvFMap_inj [W.IsShortNF] :
    Function.Injective (negInvFMap W : W.toAffine.CoordinateRing →+* W.toAffine.FunctionField) :=
  (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField).comp
    (negInvA W).injective

/-- The negation involution `Y ↦ -Y` as an algebra endomorphism of `FunctionField`. -/
noncomputable def negInvFHom [W.IsShortNF] :
    W.toAffine.FunctionField →ₐ[K[X]] W.toAffine.FunctionField :=
  IsFractionRing.liftAlgHom (g := negInvFMap W) (negInvFMap_inj W)

lemma negInvFHom_algebraMap [W.IsShortNF] (x : W.toAffine.CoordinateRing) :
    negInvFHom W (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField x) =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (negInvA W x) :=
  IsFractionRing.lift_algebraMap (negInvFMap_inj W) x

lemma negInvFHom_comp [W.IsShortNF] :
    (negInvFHom W).comp (negInvFHom W) = AlgHom.id K[X] W.toAffine.FunctionField := by
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext (A := W.toAffine.CoordinateRing)
  intro x
  change negInvFHom W (negInvFHom W (algebraMap _ _ x)) = algebraMap _ _ x
  rw [negInvFHom_algebraMap, negInvFHom_algebraMap]
  congr 1
  exact (negInvA W).symm_apply_apply x

/-- The negation involution `Y ↦ -Y` on the function field of a short Weierstrass curve. -/
noncomputable def negInvF [W.IsShortNF] :
    W.toAffine.FunctionField ≃ₐ[K[X]] W.toAffine.FunctionField :=
  AlgEquiv.ofAlgHom (negInvFHom W) (negInvFHom W) (negInvFHom_comp W) (negInvFHom_comp W)

lemma negInvF_algebraMap [W.IsShortNF] (x : W.toAffine.CoordinateRing) :
    negInvF W (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField x) =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (negInvA W x) :=
  negInvFHom_algebraMap W x

/-- `CoordinateRing` is a finite `K[X]`-module. -/
instance instModuleFinite : Module.Finite K[X] W.toAffine.CoordinateRing :=
  Module.Finite.of_basis (CoordinateRing.basis W.toAffine)

/-- `CoordinateRing` is a Noetherian ring. -/
instance instIsNoetherianRing : IsNoetherianRing W.toAffine.CoordinateRing :=
  IsNoetherianRing.of_finite K[X] W.toAffine.CoordinateRing

/-- Every nonzero prime ideal of `CoordinateRing` is `XYIdeal W x (C y)` for a unique affine point. -/
lemma existsUnique_xy_of_prime [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF]
    (p : Ideal W.toAffine.CoordinateRing) [hp : p.IsPrime]
    (hne : p ≠ ⊥) :
    ∃! xy : {q : K × K // W.toAffine.Nonsingular q.1 q.2},
      p = CoordinateRing.XYIdeal W.toAffine xy.1.1 (C xy.1.2) := by
  -- Contraction to K[X] is a nonzero prime ideal
  let φ : K[X] →+* W.toAffine.CoordinateRing := algebraMap K[X] W.toAffine.CoordinateRing
  set q := p.comap φ
  have hq_prime : q.IsPrime := Ideal.IsPrime.comap φ
  have hq_ne : q ≠ ⊥ := by
    intro hbot
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨a, b, rfl⟩ := CoordinateRing.exists_smul_basis_eq z
    have hnorm_mem : a ^ 2 - b ^ 2 * cubicPoly W ∈ q := by
      change φ (a ^ 2 - b ^ 2 * cubicPoly W) ∈ p
      have hmc := short_mul_conj W a b
      change _ * _ = φ (a ^ 2 - b ^ 2 * cubicPoly W) at hmc
      rw [← hmc]
      exact p.mul_mem_right _ hz_mem
    rw [hbot, Ideal.mem_bot] at hnorm_mem
    have hmul := short_mul_conj W a b
    rw [hnorm_mem, map_zero] at hmul
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hz_ne h1
    · rw [sub_eq_add_neg, ← neg_smul] at h2
      have h1 := CoordinateRing.smul_basis_eq_zero (W' := W.toAffine) h2
      apply hz_ne
      simp [h1.1, neg_eq_zero.mp h1.2]
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal q
  have hg_ne : g ≠ 0 := fun h => hq_ne (by rw [hg, h, Ideal.span_singleton_eq_bot])
  have hg_prime : (Ideal.span {g}).IsPrime := by
    have : Ideal.span {g} = q := hg.symm
    rw [this]; exact hq_prime
  have hg_irred : Irreducible g :=
    Prime.irreducible ((Ideal.span_singleton_prime hg_ne).mp hg_prime)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root g (fun h0 => hg_irred.not_isUnit
    (Polynomial.isUnit_iff_degree_eq_zero.mpr h0))
  have hx_mem : CoordinateRing.XClass W.toAffine x ∈ p := by
    have hdvd : X - C x ∣ g := Polynomial.dvd_iff_isRoot.mpr hx
    have hlin_irred : Irreducible (X - C x) := Polynomial.irreducible_X_sub_C x
    obtain ⟨u, hu⟩ := hdvd
    have hu_unit : IsUnit u := (hg_irred.isUnit_or_isUnit hu).resolve_left hlin_irred.not_isUnit
    obtain ⟨u', rfl⟩ := hu_unit
    have hmem_q : X - C x ∈ q := by
      rw [hg, Ideal.mem_span_singleton]
      exact ⟨(u'⁻¹ : K[X]ˣ), by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
    exact hmem_q
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + W.a₄ * x + W.a₆) (by norm_num : 0 < 2)
  have hprod_mem : CoordinateRing.YClass W.toAffine (C y₀) *
      CoordinateRing.YClass W.toAffine (C (-y₀)) ∈ p := by
    have hdiff : CoordinateRing.YClass W.toAffine (C y₀) *
        CoordinateRing.YClass W.toAffine (C (-y₀)) =
        φ (cubicPoly W - C (y₀ ^ 2)) := by
      simp only [CoordinateRing.YClass, ← map_mul]
      have hY := short_Y_sq W
      change CoordinateRing.mk W.toAffine ((Y - C (C y₀)) * (Y - C (C (-y₀)))) =
        CoordinateRing.mk W.toAffine (C (cubicPoly W - C (y₀ ^ 2)))
      have hpol : (Y - C (C y₀)) * (Y - C (C (-y₀))) = Y ^ 2 - C (C (y₀ ^ 2)) := by
        simp only [map_neg, map_pow]; ring
      rw [hpol, map_sub, map_pow, hY, ← map_sub, ← map_sub]
    rw [hdiff]
    have hroot : (cubicPoly W - C (y₀ ^ 2)).IsRoot x := by
      simp [Polynomial.IsRoot, cubicPoly, hy₀]
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rw [hr, map_mul]
    exact p.mul_mem_right _ hx_mem
  have hex : ∃ y : K, W.toAffine.Equation x y ∧
      CoordinateRing.YClass W.toAffine (C y) ∈ p := by
    rcases hp.mem_or_mem hprod_mem with h | h
    · refine ⟨y₀, ?_, h⟩
      rw [WeierstrassCurve.Affine.equation_iff, short_a₁, short_a₂, short_a₃]
      linear_combination hy₀
    · refine ⟨-y₀, ?_, h⟩
      rw [WeierstrassCurve.Affine.equation_iff, short_a₁, short_a₂, short_a₃]
      linear_combination hy₀
  obtain ⟨y, heq, hy_mem⟩ := hex
  have hns : W.toAffine.Nonsingular x y := equation_iff_nonsingular.mp heq
  have hle : CoordinateRing.XYIdeal W.toAffine x (C y) ≤ p := by
    rw [CoordinateRing.XYIdeal, Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hx_mem
    · exact hy_mem
  have hmax : (CoordinateRing.XYIdeal W.toAffine x (C y)).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hpol : (W.toAffine.polynomial.eval (C y)).eval x = 0 := heq
    exact (CoordinateRing.quotientXYIdealEquiv hpol).toRingEquiv.toMulEquiv.isField (Field.toIsField K)
  have heq_id : p = CoordinateRing.XYIdeal W.toAffine x (C y) :=
    (hmax.eq_of_le hp.ne_top hle).symm
  refine ⟨⟨(x, y), hns⟩, heq_id, ?_⟩
  rintro ⟨⟨x', y'⟩, hns'⟩ h'
  have hsame : CoordinateRing.XYIdeal W.toAffine x' (C y') =
      CoordinateRing.XYIdeal W.toAffine x (C y) := h'.symm.trans heq_id
  have hpol : (W.toAffine.polynomial.eval (C y)).eval x = 0 := hns.1
  let e := CoordinateRing.quotientXYIdealEquiv hpol
  have hx' : x' = x := by
    have hmem : CoordinateRing.XClass W.toAffine x' ∈
        CoordinateRing.XYIdeal W.toAffine x (C y) := by
      rw [← hsame]; exact Ideal.subset_span (by simp)
    have hsub : CoordinateRing.XClass W.toAffine x - CoordinateRing.XClass W.toAffine x' =
        algebraMap K W.toAffine.CoordinateRing (x' - x) := by
      rw [IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing]
      change CoordinateRing.mk W.toAffine (C (X - C x)) -
        CoordinateRing.mk W.toAffine (C (X - C x')) =
        CoordinateRing.mk W.toAffine (C (C (x' - x)))
      rw [← map_sub, ← map_sub]
      congr 2; simp only [map_sub]; ring
    have hmem_sub : algebraMap K W.toAffine.CoordinateRing (x' - x) ∈
        CoordinateRing.XYIdeal W.toAffine x (C y) := by
      rw [← hsub]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) hmem
    have h0' : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (x' - x))) = 0 := by
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem_sub, map_zero]
    have hcomm : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (x' - x))) = x' - x :=
      e.commutes (x' - x)
    exact sub_eq_zero.mp (hcomm.symm.trans h0')
  have hy' : y' = y := by
    have hmem : CoordinateRing.YClass W.toAffine (C y') ∈
        CoordinateRing.XYIdeal W.toAffine x (C y) := by
      rw [← hsame]; exact Ideal.subset_span (by simp)
    have hsub : CoordinateRing.YClass W.toAffine (C y) - CoordinateRing.YClass W.toAffine (C y') =
        algebraMap K W.toAffine.CoordinateRing (y' - y) := by
      rw [IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing]
      change CoordinateRing.mk W.toAffine (Y - C (C y)) -
        CoordinateRing.mk W.toAffine (Y - C (C y')) =
        CoordinateRing.mk W.toAffine (C (C (y' - y)))
      rw [← map_sub]
      congr 1; simp only [map_sub]; ring
    have hmem_sub : algebraMap K W.toAffine.CoordinateRing (y' - y) ∈
        CoordinateRing.XYIdeal W.toAffine x (C y) := by
      rw [← hsub]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) hmem
    have h0' : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (y' - y))) = 0 := by
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem_sub, map_zero]
    have hcomm : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (y' - y))) = y' - y :=
      e.commutes (y' - y)
    exact sub_eq_zero.mp (hcomm.symm.trans h0')
  ext <;> assumption

/-- `CoordinateRing` has Krull dimension at most 1. -/
instance instDimensionLEOne [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF] :
    Ring.DimensionLEOne W.toAffine.CoordinateRing where
  maximalOfPrime hne hp := by
    obtain ⟨⟨⟨x, y⟩, hns⟩, hp_eq, _⟩ := existsUnique_xy_of_prime W _ hne
    rw [hp_eq, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hpol : (W.toAffine.polynomial.eval (C y)).eval x = 0 := hns.1
    exact (CoordinateRing.quotientXYIdealEquiv hpol).toRingEquiv.toMulEquiv.isField (Field.toIsField K)

/-- `CoordinateRing` of a short elliptic curve over `K` is integrally closed. -/
instance instIsIntegrallyClosed [CharZero K] [W.IsElliptic] [W.IsShortNF] :
    IsIntegrallyClosed W.toAffine.CoordinateRing := by
  rw [isIntegrallyClosed_iff W.toAffine.FunctionField]
  intro z hz
  have : Algebra.IsIntegral K[X] W.toAffine.CoordinateRing :=
    Algebra.IsIntegral.of_finite K[X] W.toAffine.CoordinateRing
  have hz_int : IsIntegral K[X] z := isIntegral_trans z hz
  -- Write z = (p + q * Y) / d with p, q, d ∈ K[X], d ≠ 0
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) z
  obtain ⟨pa, qa, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  obtain ⟨pb, qb, rfl⟩ := CoordinateRing.exists_smul_basis_eq b
  have hnb_ne : pb ^ 2 - qb ^ 2 * cubicPoly W ≠ 0 := by
    intro h0
    have hmul := short_mul_conj W pb qb
    rw [h0, map_zero] at hmul
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact mem_nonZeroDivisors_iff_ne_zero.mp hb h1
    · rw [sub_eq_add_neg, ← neg_smul] at h2
      have h1 := CoordinateRing.smul_basis_eq_zero (W' := W.toAffine) h2
      apply mem_nonZeroDivisors_iff_ne_zero.mp hb
      simp [h1.1, neg_eq_zero.mp h1.2]
  -- Multiply top and bottom by pb - qb*Y
  set num := (pa • (1 : W.toAffine.CoordinateRing) + qa • CoordinateRing.mk W.toAffine Y) *
      (pb • (1 : W.toAffine.CoordinateRing) - qb • CoordinateRing.mk W.toAffine Y)
  set den : K[X] := pb ^ 2 - qb ^ 2 * cubicPoly W
  obtain ⟨p, q, hpq⟩ := CoordinateRing.exists_smul_basis_eq num
  have hz_eq : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (pa • 1 + qa • CoordinateRing.mk W.toAffine Y) /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (pb • 1 + qb • CoordinateRing.mk W.toAffine Y) =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (p • 1 + q • CoordinateRing.mk W.toAffine Y) /
      algebraMap K[X] W.toAffine.FunctionField den := by
    have hbF : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (pb • 1 + qb • CoordinateRing.mk W.toAffine Y) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hdenF : algebraMap K[X] W.toAffine.FunctionField den ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
      have h1 : algebraMap K[X] W.toAffine.CoordinateRing den ≠ 0 := by
        simpa using (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing).ne hnb_ne
      simpa using (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField).ne h1
    rw [div_eq_div_iff hbF hdenF, hpq]
    rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
      ← map_mul, ← map_mul]
    congr 1
    dsimp only [num, den]
    rw [← short_mul_conj W pb qb]
    ring
  rw [hz_eq] at hz_int ⊢
  -- Work in K(X) = FractionRing K[X] inside FunctionField
  -- Let's directly use polynomial integrality over K[X]:
  -- z satisfies X^2 - (2p/d) X + (p^2 - q^2 f)/d^2 = 0 in F.
  -- Since z is integral over K[X], its conjugate zbar = (p - qY)/d is ALSO integral over K[X]
  -- (by the involution Y ↦ -Y)!
  -- WAIT: THAT'S EVEN EASIER!! NO MINPOLY NEEDED!!
  -- Look: involution σ : A ≃ₐ[K[X]] A sending Y ↦ -Y lifts to σ_F : F ≃ₐ[K[X]] F!
  -- If z is integral over K[X], then σ_F z is integral over K[X]!
  -- So z + σ_F z = 2p/d and z * σ_F z = (p^2 - q^2 f)/d^2 are BOTH integral over K[X]!!
  -- Since they lie in Frac(K[X]) and K[X] is integrally closed, 2p/d ∈ K[X] and (p^2 - q^2 f)/d^2 ∈ K[X]!!
  have hpoly : W.toAffine.polynomial = Y ^ 2 - C (cubicPoly W) := by
    simp only [WeierstrassCurve.Affine.polynomial, cubicPoly, short_a₁, short_a₂, short_a₃,
      map_zero, zero_mul, add_zero]
  let σA : W.toAffine.CoordinateRing →ₐ[K[X]] W.toAffine.CoordinateRing :=
    AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId K[X] W.toAffine.CoordinateRing)
      (-AdjoinRoot.root W.toAffine.polynomial) (by
        conv_lhs => arg 3; rw [hpoly]
        rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, even_two.neg_pow]
        have hY := short_Y_sq W
        change (CoordinateRing.mk W.toAffine Y) ^ 2 -
          CoordinateRing.mk W.toAffine (C (cubicPoly W)) = 0
        rw [hY, sub_self])
  have hσA_root : σA (CoordinateRing.mk W.toAffine Y) = -CoordinateRing.mk W.toAffine Y :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hσA_inj : Function.Injective σA := by
    have hinv : σA.comp σA = AlgHom.id K[X] W.toAffine.CoordinateRing := by
      apply AdjoinRoot.algHom_ext
      change σA (σA (CoordinateRing.mk W.toAffine Y)) = CoordinateRing.mk W.toAffine Y
      rw [hσA_root, map_neg, hσA_root, neg_neg]
    exact Function.LeftInverse.injective (fun x => AlgHom.congr_fun hinv x)
  let g_hom : W.toAffine.CoordinateRing →ₐ[K[X]] W.toAffine.FunctionField :=
    (IsScalarTower.toAlgHom K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField).comp σA
  have hg_inj : Function.Injective (g_hom : W.toAffine.CoordinateRing →+* W.toAffine.FunctionField) :=
    (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField).comp hσA_inj
  let σF : W.toAffine.FunctionField →ₐ[K[X]] W.toAffine.FunctionField :=
    IsFractionRing.liftAlgHom (g := g_hom) hg_inj
  have hσF_map : ∀ x : W.toAffine.CoordinateRing,
      σF (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField x) =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (σA x) := fun x =>
    IsFractionRing.lift_algebraMap hg_inj x
  have hσ_z : σF (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (p • 1 + q • CoordinateRing.mk W.toAffine Y) /
        algebraMap K[X] W.toAffine.FunctionField den) =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (p • 1 - q • CoordinateRing.mk W.toAffine Y) /
        algebraMap K[X] W.toAffine.FunctionField den := by
    rw [map_div₀, AlgHom.commutes, hσF_map]
    congr 2
    rw [map_add, map_smul, map_one, map_smul, hσA_root, smul_neg, ← sub_eq_add_neg]
  set z' := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (p • 1 + q • CoordinateRing.mk W.toAffine Y) /
      algebraMap K[X] W.toAffine.FunctionField den
  have hσz_int : IsIntegral K[X] (σF z') := hz_int.map σF
  have hsum_int : IsIntegral K[X] (z' + σF z') := hz_int.add hσz_int
  have hmul_int : IsIntegral K[X] (z' * σF z') := hz_int.mul hσz_int
  -- Embed RatFunc K (FractionRing K[X]) into FunctionField
  have hinjKX : Function.Injective (algebraMap K[X] W.toAffine.FunctionField) := by
    rw [IsScalarTower.algebraMap_eq K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
    exact (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField).comp
      (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing)
  let emb : FractionRing K[X] →ₐ[K[X]] W.toAffine.FunctionField :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId K[X] W.toAffine.FunctionField) hinjKX
  have hemb_inj : Function.Injective emb := emb.injective
  have hsum_eq : z' + σF z' = emb (algebraMap K[X] (FractionRing K[X]) (2 * p) /
      algebraMap K[X] (FractionRing K[X]) den) := by
    rw [hσ_z, map_div₀, AlgHom.commutes, AlgHom.commutes]
    change _ + _ = algebraMap K[X] W.toAffine.FunctionField (2 * p) / _
    rw [← add_div, ← map_add]
    congr 1
    rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
    congr 1
    simp only [Algebra.smul_def, mul_one, map_mul, map_ofNat]
    ring
  have hmul_eq : z' * σF z' = emb (algebraMap K[X] (FractionRing K[X]) (p ^ 2 - q ^ 2 * cubicPoly W) /
      algebraMap K[X] (FractionRing K[X]) (den ^ 2)) := by
    rw [hσ_z, map_div₀, AlgHom.commutes, AlgHom.commutes]
    change _ * _ = algebraMap K[X] W.toAffine.FunctionField _ /
      algebraMap K[X] W.toAffine.FunctionField (den ^ 2)
    rw [div_mul_div_comm, ← map_mul, ← sq, ← map_pow, short_mul_conj W p q,
      ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
  rw [hsum_eq] at hsum_int
  rw [hmul_eq] at hmul_int
  have hsum_int' : IsIntegral K[X] (algebraMap K[X] (FractionRing K[X]) (2 * p) /
      algebraMap K[X] (FractionRing K[X]) den) :=
    (isIntegral_algHom_iff emb hemb_inj).mp hsum_int
  have hmul_int' : IsIntegral K[X] (algebraMap K[X] (FractionRing K[X]) (p ^ 2 - q ^ 2 * cubicPoly W) /
      algebraMap K[X] (FractionRing K[X]) (den ^ 2)) :=
    (isIntegral_algHom_iff emb hemb_inj).mp hmul_int
  obtain ⟨r₂, hr₂⟩ := (isIntegrallyClosed_iff (FractionRing K[X])).mp inferInstance hsum_int'
  obtain ⟨r₃, hr₃⟩ := (isIntegrallyClosed_iff (FractionRing K[X])).mp inferInstance hmul_int'
  have hden_fr_ne : algebraMap K[X] (FractionRing K[X]) den ≠ 0 := by
    simpa using (IsFractionRing.injective K[X] (FractionRing K[X])).ne hnb_ne
  have h2p_eq : 2 * p = den * r₂ := by
    apply IsFractionRing.injective K[X] (FractionRing K[X])
    rw [map_mul (algebraMap K[X] (FractionRing K[X])) den r₂, hr₂, mul_div_cancel₀ _ hden_fr_ne]
  have hp_dvd : den ∣ p := by
    refine ⟨C (2 : K)⁻¹ * r₂, ?_⟩
    have h2 : (2 : K[X]) = C 2 := (map_ofNat C 2).symm
    calc p = C (2 : K)⁻¹ * (2 * p) := by
          rw [h2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
      _ = C (2 : K)⁻¹ * (den * r₂) := by rw [h2p_eq]
      _ = den * (C (2 : K)⁻¹ * r₂) := by ring
  obtain ⟨p₀, hp₀⟩ := hp_dvd
  have hnorm_eq : p ^ 2 - q ^ 2 * cubicPoly W = den ^ 2 * r₃ := by
    apply IsFractionRing.injective K[X] (FractionRing K[X])
    have hden2 : algebraMap K[X] (FractionRing K[X]) (den ^ 2) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero 2 hden_fr_ne
    rw [map_mul (algebraMap K[X] (FractionRing K[X])) (den ^ 2) r₃, hr₃,
      mul_div_cancel₀ _ hden2]
  have hq2f_dvd : den ^ 2 ∣ q ^ 2 * cubicPoly W := by
    refine ⟨p₀ ^ 2 - r₃, ?_⟩
    linear_combination -hnorm_eq + (p + den * p₀) * hp₀
  -- Now prove den ∣ q using cubicPoly_squarefree!
  have hq_dvd : den ∣ q := by
    classical
    set g := EuclideanDomain.gcd den q
    have hg_den : g ∣ den := EuclideanDomain.gcd_dvd_left den q
    have hg_q : g ∣ q := EuclideanDomain.gcd_dvd_right den q
    obtain ⟨d', hd'⟩ := hg_den
    obtain ⟨q', hq'⟩ := hg_q
    have hg_ne : g ≠ 0 := fun h => hnb_ne (by rw [hd', h, zero_mul])
    have hcop : IsCoprime d' q' := by
      have := EuclideanDomain.gcd_eq_gcd_ab den q
      refine ⟨EuclideanDomain.gcdA den q, EuclideanDomain.gcdB den q, ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc g * (EuclideanDomain.gcdA den q * d' + EuclideanDomain.gcdB den q * q')
          = (g * d') * EuclideanDomain.gcdA den q + (g * q') * EuclideanDomain.gcdB den q := by ring
        _ = den * EuclideanDomain.gcdA den q + q * EuclideanDomain.gcdB den q := by rw [← hd', ← hq']
        _ = g := this.symm
        _ = g * 1 := (mul_one g).symm
    have hd'2_dvd : d' ^ 2 ∣ q' ^ 2 * cubicPoly W := by
      rcases hq2f_dvd with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 hg_ne)
      calc g ^ 2 * (q' ^ 2 * cubicPoly W) = (g * q') ^ 2 * cubicPoly W := by ring
        _ = q ^ 2 * cubicPoly W := by rw [← hq']
        _ = den ^ 2 * w := hw
        _ = (g * d') ^ 2 * w := by rw [hd']
        _ = g ^ 2 * (d' ^ 2 * w) := by ring
    have hd'2_f : d' ^ 2 ∣ cubicPoly W :=
      (hcop.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left hd'2_dvd
    have hd'_unit : IsUnit d' := cubicPoly_squarefree W d' (sq d' ▸ hd'2_f)
    obtain ⟨u, hu⟩ := hd'_unit
    refine ⟨(u⁻¹ : K[X]ˣ) * q', ?_⟩
    rw [hd', hq', ← hu]
    symm
    calc g * (u : K[X]) * ((u⁻¹ : K[X]ˣ) * q')
        = g * ((u : K[X]) * (u⁻¹ : K[X]ˣ)) * q' := by ring
      _ = g * 1 * q' := by rw [Units.mul_inv]
      _ = g * q' := by rw [mul_one]
  obtain ⟨q₀, hq₀⟩ := hq_dvd
  refine ⟨p₀ • 1 + q₀ • CoordinateRing.mk W.toAffine Y, ?_⟩
  have hdenF : algebraMap K[X] W.toAffine.FunctionField den ≠ 0 := by
    simpa using hinjKX.ne hnb_ne
  rw [eq_div_iff hdenF]
  rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
    ← map_mul]
  congr 1
  simp only [hp₀, hq₀, Algebra.smul_def, mul_one, map_mul]
  ring

/-- The affine coordinate ring of a short elliptic curve over `K` is a Dedekind domain. -/
instance instIsDedekindDomain [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF] :
    IsDedekindDomain W.toAffine.CoordinateRing :=
  (isDedekindDomain_iff W.toAffine.CoordinateRing W.toAffine.FunctionField).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} => (isIntegrallyClosed_iff W.toAffine.FunctionField).mp inferInstance⟩

/-- Every nonzero prime ideal of `CoordinateRing` is `XYIdeal W x (C y)` for a unique affine point. -/
lemma existsUnique_xy_of_heightOne [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF]
    (v : IsDedekindDomain.HeightOneSpectrum W.toAffine.CoordinateRing) :
    ∃! xy : {p : K × K // W.toAffine.Nonsingular p.1 p.2},
      v.asIdeal = CoordinateRing.XYIdeal W.toAffine xy.1.1 (C xy.1.2) :=
  @existsUnique_xy_of_prime K _ W _ _ _ v.asIdeal v.isPrime v.ne_bot

end ShortWeierstrassDedekind

section Valuations

open IsDedekindDomain

variable {K : Type*} [Field K]
variable (W : WeierstrassCurve K)

/-- The coordinate function `X` in `W.toAffine.CoordinateRing`. -/
noncomputable def XA : W.toAffine.CoordinateRing :=
  algebraMap K[X] W.toAffine.CoordinateRing X

/-- The coordinate function `Y` in `W.toAffine.CoordinateRing`. -/
noncomputable def YA : W.toAffine.CoordinateRing :=
  CoordinateRing.mk W.toAffine Y

/-- The coordinate function `X` in `W.toAffine.FunctionField`. -/
noncomputable def XF : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (XA W)

/-- The coordinate function `Y` in `W.toAffine.FunctionField`. -/
noncomputable def YF : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (YA W)

lemma YF_sq [W.IsShortNF] :
    YF W ^ 2 = XF W ^ 3 + algebraMap K _ W.a₄ * XF W + algebraMap K _ W.a₆ := by
  have h := short_Y_sq W
  have hF := congrArg (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) h
  simp only [map_pow] at hF
  change YF W ^ 2 = algebraMap K[X] W.toAffine.FunctionField (cubicPoly W) at hF
  rw [hF, cubicPoly]
  simp only [map_add, map_pow, map_mul, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply K K[X] W.toAffine.FunctionField]
  rfl

lemma XA_sub_C (x : K) :
    XA W - algebraMap K W.toAffine.CoordinateRing x = CoordinateRing.XClass W.toAffine x := by
  rw [XA, IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing, ← map_sub]
  rfl

lemma YA_sub_C (y : K) :
    YA W - algebraMap K W.toAffine.CoordinateRing y = CoordinateRing.YClass W.toAffine (C y) := by
  rw [YA, IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing]
  change CoordinateRing.mk W.toAffine Y - CoordinateRing.mk W.toAffine (C (C y)) =
    CoordinateRing.mk W.toAffine (Y - C (C y))
  rw [← map_sub]

/-- The height-one prime spectrum point corresponding to an affine nonsingular point `(x, y)`. -/
noncomputable def heightOneOfXY [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF]
    {x y : K} (h : W.toAffine.Nonsingular x y) :
    HeightOneSpectrum W.toAffine.CoordinateRing where
  asIdeal := CoordinateRing.XYIdeal W.toAffine x (C y)
  isPrime := by
    have hmax : (CoordinateRing.XYIdeal W.toAffine x (C y)).IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      have hpol : (W.toAffine.polynomial.eval (C y)).eval x = 0 := h.1
      exact (CoordinateRing.quotientXYIdealEquiv hpol).toRingEquiv.toMulEquiv.isField
        (Field.toIsField K)
    exact hmax.isPrime
  ne_bot := by
    intro hbot
    have hmem : CoordinateRing.XClass W.toAffine x ∈ CoordinateRing.XYIdeal W.toAffine x (C y) :=
      Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at hmem
    exact CoordinateRing.XClass_ne_zero x hmem

lemma heightOneOfXY_injective [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF]
    {x₁ y₁ x₂ y₂ : K} {h₁ : W.toAffine.Nonsingular x₁ y₁}
    {h₂ : W.toAffine.Nonsingular x₂ y₂}
    (heq : heightOneOfXY W h₁ = heightOneOfXY W h₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hu := existsUnique_xy_of_heightOne W (heightOneOfXY W h₁)
  have h1 := hu.unique (y₁ := ⟨(x₁, y₁), h₁⟩) (y₂ := ⟨(x₂, y₂), h₂⟩) rfl
    (congrArg HeightOneSpectrum.asIdeal heq)
  exact ⟨congrArg (fun p => p.1.1) h1, congrArg (fun p => p.1.2) h1⟩

/-- Norm-based multiplicative valuation on `CoordinateRing` at the point at infinity. -/
noncomputable def valInfA (a : W.toAffine.CoordinateRing) : WithZero (Multiplicative ℤ) :=
  letI := Classical.decEq W.toAffine.CoordinateRing
  if a = 0 then 0 else WithZero.exp ((Algebra.norm K[X] a).natDegree : ℤ)

lemma norm_ne_zero_of_ne_zero [W.IsShortNF] {a : W.toAffine.CoordinateRing} (ha : a ≠ 0) :
    Algebra.norm K[X] a ≠ 0 := by
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  rw [short_norm W p q]
  intro h0
  have hmul := short_mul_conj W p q
  rw [h0, map_zero] at hmul
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact ha h1
  · rw [sub_eq_add_neg, ← neg_smul] at h2
    have h1 := CoordinateRing.smul_basis_eq_zero (W' := W.toAffine) h2
    apply ha
    simp [h1.1, neg_eq_zero.mp h1.2]

lemma valInfA_zero : valInfA W 0 = 0 := by simp [valInfA]

lemma valInfA_ne_zero {a : W.toAffine.CoordinateRing} (ha : a ≠ 0) : valInfA W a ≠ 0 := by
  simp [valInfA, ha]

lemma valInfA_one : valInfA W 1 = 1 := by
  simp [valInfA, map_one, WithZero.exp_zero]

lemma valInfA_mul [W.IsShortNF] (a b : W.toAffine.CoordinateRing) :
    valInfA W (a * b) = valInfA W a * valInfA W b := by
  by_cases ha : a = 0
  · simp [ha, valInfA_zero]
  by_cases hb : b = 0
  · simp [hb, valInfA_zero]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [valInfA, if_neg ha, if_neg hb, if_neg hab, map_mul,
    Polynomial.natDegree_mul (norm_ne_zero_of_ne_zero W ha) (norm_ne_zero_of_ne_zero W hb),
    Nat.cast_add, WithZero.exp_add]

lemma natDegree_norm_add_le (a b : W.toAffine.CoordinateRing) :
    (Algebra.norm K[X] (a + b)).degree ≤
      max (Algebra.norm K[X] a).degree (Algebra.norm K[X] b).degree := by
  obtain ⟨p₁, q₁, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  obtain ⟨p₂, q₂, rfl⟩ := CoordinateRing.exists_smul_basis_eq b
  have hadd : (p₁ • (1 : W.toAffine.CoordinateRing) + q₁ • CoordinateRing.mk W.toAffine Y) +
      (p₂ • (1 : W.toAffine.CoordinateRing) + q₂ • CoordinateRing.mk W.toAffine Y) =
      (p₁ + p₂) • (1 : W.toAffine.CoordinateRing) +
        (q₁ + q₂) • CoordinateRing.mk W.toAffine Y := by
    simp only [add_smul]; abel
  rw [hadd, CoordinateRing.degree_norm_smul_basis, CoordinateRing.degree_norm_smul_basis,
    CoordinateRing.degree_norm_smul_basis]
  apply max_le
  · calc 2 • (p₁ + p₂).degree
        ≤ 2 • max p₁.degree p₂.degree :=
          nsmul_le_nsmul_right (Polynomial.degree_add_le p₁ p₂) 2
      _ = max (2 • p₁.degree) (2 • p₂.degree) := by
          rcases le_total p₁.degree p₂.degree with h | h
          · rw [max_eq_right h, max_eq_right (nsmul_le_nsmul_right h 2)]
          · rw [max_eq_left h, max_eq_left (nsmul_le_nsmul_right h 2)]
      _ ≤ max (max (2 • p₁.degree) (2 • q₁.degree + 3)) (max (2 • p₂.degree) (2 • q₂.degree + 3)) :=
          max_le_max (le_max_left _ _) (le_max_left _ _)
  · calc 2 • (q₁ + q₂).degree + 3
        ≤ 2 • max q₁.degree q₂.degree + 3 :=
          add_le_add (nsmul_le_nsmul_right (Polynomial.degree_add_le q₁ q₂) 2) le_rfl
      _ = max (2 • q₁.degree + 3) (2 • q₂.degree + 3) := by
          rcases le_total q₁.degree q₂.degree with h | h
          · rw [max_eq_right h, max_eq_right (add_le_add (nsmul_le_nsmul_right h 2) le_rfl)]
          · rw [max_eq_left h, max_eq_left (add_le_add (nsmul_le_nsmul_right h 2) le_rfl)]
      _ ≤ max (max (2 • p₁.degree) (2 • q₁.degree + 3)) (max (2 • p₂.degree) (2 • q₂.degree + 3)) :=
          max_le_max (le_max_right _ _) (le_max_right _ _)

lemma valInfA_add_le_max [W.IsShortNF] (a b : W.toAffine.CoordinateRing) :
    valInfA W (a + b) ≤ max (valInfA W a) (valInfA W b) := by
  by_cases hab : a + b = 0
  · simp [hab, valInfA_zero]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp only [valInfA, if_neg hab, if_neg ha, if_neg hb]
  have hdeg := natDegree_norm_add_le W a b
  rw [Polynomial.degree_eq_natDegree (norm_ne_zero_of_ne_zero W hab),
    Polynomial.degree_eq_natDegree (norm_ne_zero_of_ne_zero W ha),
    Polynomial.degree_eq_natDegree (norm_ne_zero_of_ne_zero W hb)] at hdeg
  rcases le_max_iff.mp hdeg with h | h
  · exact le_max_of_le_left (WithZero.exp_le_exp.mpr (Nat.cast_le.mpr (WithBot.coe_le_coe.mp h)))
  · exact le_max_of_le_right (WithZero.exp_le_exp.mpr (Nat.cast_le.mpr (WithBot.coe_le_coe.mp h)))

noncomputable def valInfFun (x : W.toAffine.FunctionField) : WithZero (Multiplicative ℤ) :=
  let h := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) x
  valInfA W h.choose / valInfA W h.choose_spec.choose

lemma valInfFun_div [W.IsShortNF] {a b : W.toAffine.CoordinateRing} (hb : b ≠ 0) :
    valInfFun W (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b) =
      valInfA W a / valInfA W b := by
  dsimp only [valInfFun]
  set h := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing)
    (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b)
  have hb0 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b ≠ 0 := by
    simpa using (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField).ne hb
  have hd0 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField h.choose_spec.choose ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors h.choose_spec.choose_spec.1
  have hcross : h.choose * b = a * h.choose_spec.choose := by
    apply IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField
    rw [map_mul, map_mul, ← div_eq_div_iff hd0 hb0]
    exact h.choose_spec.choose_spec.2
  have hv := congrArg (valInfA W) hcross
  rw [valInfA_mul, valInfA_mul] at hv
  exact (div_eq_div_iff (valInfA_ne_zero W (mem_nonZeroDivisors_iff_ne_zero.mp
    h.choose_spec.choose_spec.1)) (valInfA_ne_zero W hb)).mpr hv

/-- The valuation at infinity `0 : W.toAffine.Point` on `W.toAffine.FunctionField`. -/
noncomputable def valInf [W.IsShortNF] :
    Valuation W.toAffine.FunctionField (WithZero (Multiplicative ℤ)) where
  toFun := valInfFun W
  map_zero' := by
    have h0 : (0 : W.toAffine.FunctionField) =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField 0 /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField 1 := by simp
    rw [h0, valInfFun_div W one_ne_zero, valInfA_zero, zero_div]
  map_one' := by
    have h1 : (1 : W.toAffine.FunctionField) =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField 1 /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField 1 := by simp
    rw [h1, valInfFun_div W one_ne_zero, valInfA_one, div_one]
  map_mul' x y := by
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) y
    have hb₁0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁
    have hb₂0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂
    rw [div_mul_div_comm, ← map_mul, ← map_mul, valInfFun_div W (mul_ne_zero hb₁0 hb₂0),
      valInfFun_div W hb₁0, valInfFun_div W hb₂0, valInfA_mul, valInfA_mul, div_mul_div_comm]
  map_add_le_max' x y := by
    obtain ⟨a₁, b₁, hb₁, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) x
    obtain ⟨a₂, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) y
    have hb₁0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁
    have hb₂0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₂
    have hb₁F := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := W.toAffine.FunctionField) hb₁
    have hb₂F := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := W.toAffine.FunctionField) hb₂
    rw [div_add_div _ _ hb₁F hb₂F, ← map_mul, ← map_mul, ← map_add, ← map_mul,
      valInfFun_div W (mul_ne_zero hb₁0 hb₂0), valInfFun_div W hb₁0, valInfFun_div W hb₂0,
      valInfA_mul]
    have hv1 : 0 < valInfA W b₁ := zero_lt_iff.mpr (valInfA_ne_zero W hb₁0)
    have hv2 : 0 < valInfA W b₂ := zero_lt_iff.mpr (valInfA_ne_zero W hb₂0)
    rcases le_max_iff.mp (valInfA_add_le_max W (a₁ * b₂) (b₁ * a₂)) with h | h
    · apply le_max_of_le_left
      rw [div_le_div_iff₀ (mul_pos hv1 hv2) hv1]
      rw [valInfA_mul] at h
      calc valInfA W (a₁ * b₂ + b₁ * a₂) * valInfA W b₁
          ≤ (valInfA W a₁ * valInfA W b₂) * valInfA W b₁ := mul_le_mul_of_nonneg_right h hv1.le
        _ = valInfA W a₁ * (valInfA W b₁ * valInfA W b₂) := by rw [mul_assoc, mul_comm (valInfA W b₂)]
    · apply le_max_of_le_right
      rw [div_le_div_iff₀ (mul_pos hv1 hv2) hv2]
      rw [valInfA_mul] at h
      calc valInfA W (a₁ * b₂ + b₁ * a₂) * valInfA W b₂
          ≤ (valInfA W b₁ * valInfA W a₂) * valInfA W b₂ := mul_le_mul_of_nonneg_right h hv2.le
        _ = valInfA W a₂ * (valInfA W b₁ * valInfA W b₂) := by
            rw [mul_comm (valInfA W b₁), mul_assoc, mul_comm (valInfA W a₂), mul_assoc,
              mul_comm (valInfA W b₂), ← mul_assoc]

lemma valInf_algebraMap [W.IsShortNF] (a : W.toAffine.CoordinateRing) :
    valInf W (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a) = valInfA W a := by
  change valInfFun W _ = _
  have ha : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField 1 := by simp
  rw [ha, valInfFun_div W one_ne_zero, valInfA_one, div_one]

lemma valInf_XF [W.IsShortNF] : valInf W (XF W) = WithZero.exp (2 : ℤ) := by
  rw [XF, valInf_algebraMap]
  have hne : XA W ≠ 0 := by
    have := CoordinateRing.XClass_ne_zero (W' := W.toAffine) (0 : K)
    rw [← XA_sub_C, map_zero, sub_zero] at this
    exact this
  simp only [valInfA, if_neg hne]
  have hXA : XA W = (X : K[X]) • (1 : W.toAffine.CoordinateRing) +
      (0 : K[X]) • CoordinateRing.mk W.toAffine Y := by
    simp [XA, Algebra.smul_def]
  rw [hXA, short_norm]
  simp

lemma valInf_YF [W.IsShortNF] : valInf W (YF W) = WithZero.exp (3 : ℤ) := by
  rw [YF, valInf_algebraMap]
  have hne : YA W ≠ 0 := by
    have := CoordinateRing.YClass_ne_zero (W' := W.toAffine) (0 : K[X])
    simpa [YA, CoordinateRing.YClass] using this
  simp only [valInfA, if_neg hne]
  have hYA : YA W = (0 : K[X]) • (1 : W.toAffine.CoordinateRing) +
      (1 : K[X]) • CoordinateRing.mk W.toAffine Y := by
    simp [YA]
  rw [hYA, short_norm]
  simp only [zero_pow two_ne_zero, one_pow, one_mul, zero_sub, Polynomial.natDegree_neg]
  have hdeg : (cubicPoly W).natDegree = 3 := by
    rw [cubicPoly]
    have h1 : (C W.a₄ * X + C W.a₆).natDegree < (X ^ 3 : K[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc (C W.a₄ * X + C W.a₆).natDegree
          ≤ max (C W.a₄ * X).natDegree (C W.a₆).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (by
            calc (C W.a₄ * X).natDegree ≤ (C W.a₄).natDegree + X.natDegree :=
                  Polynomial.natDegree_mul_le
              _ = 1 := by simp) (by simp)
        _ < 3 := by decide
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  rw [hdeg]; rfl

variable [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF]

/-- The normalized discrete valuation on `W.toAffine.FunctionField` at any point `P : W.toAffine.Point`. -/
noncomputable def ptVal (P : W.toAffine.Point) :
    Valuation W.toAffine.FunctionField (WithZero (Multiplicative ℤ)) :=
  match P with
  | .zero => valInf W
  | .some _ _ h => (heightOneOfXY W h).valuation W.toAffine.FunctionField

/-- The integer order of vanishing `ord_P(f) ∈ ℤ` (for nonzero `f`; `0` for `f = 0`). -/
noncomputable def ord (P : W.toAffine.Point) (f : W.toAffine.FunctionField) : ℤ :=
  -WithZero.log (ptVal W P f)

lemma ptVal_algebraMap_K (P : W.toAffine.Point) {c : K} (hc : c ≠ 0) :
    ptVal W P (algebraMap K W.toAffine.FunctionField c) = 1 := by
  cases P with
  | zero =>
    change valInf W (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (algebraMap K W.toAffine.CoordinateRing c)) = 1
    rw [valInf_algebraMap]
    have hne : algebraMap K W.toAffine.CoordinateRing c ≠ 0 := by
      simpa using (FaithfulSMul.algebraMap_injective K W.toAffine.CoordinateRing).ne hc
    simp only [valInfA, if_neg hne]
    have hcA : algebraMap K W.toAffine.CoordinateRing c =
        (C c) • (1 : W.toAffine.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W.toAffine Y := by
      simp [Algebra.smul_def, IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing]
    rw [hcA, short_norm]
    simp [Polynomial.natDegree_C, WithZero.exp_zero]
  | some x y h =>
    change (heightOneOfXY W h).valuation W.toAffine.FunctionField
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (algebraMap K W.toAffine.CoordinateRing c)) = 1
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hmem
    have h1 : (1 : W.toAffine.CoordinateRing) ∈ (heightOneOfXY W h).asIdeal := by
      have : (1 : W.toAffine.CoordinateRing) =
          algebraMap K W.toAffine.CoordinateRing c⁻¹ * algebraMap K W.toAffine.CoordinateRing c := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      rw [this]
      exact Ideal.mul_mem_left _ _ hmem
    exact (heightOneOfXY W h).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

lemma ord_ne_zero_iff (P : W.toAffine.Point) {f : W.toAffine.FunctionField} (hf : f ≠ 0) :
    ptVal W P f = WithZero.exp (-ord W P f) := by
  rw [ord, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hf)]

lemma ord_mul (P : W.toAffine.Point) {f g : W.toAffine.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord W P (f * g) = ord W P f + ord W P g := by
  simp only [ord, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hf) ((Valuation.ne_zero_iff _).mpr hg)]
  ring

lemma ord_inv (P : W.toAffine.Point) {f : W.toAffine.FunctionField} (hf : f ≠ 0) :
    ord W P f⁻¹ = -ord W P f := by
  have h1 : ord W P (f * f⁻¹) = ord W P f + ord W P f⁻¹ := ord_mul W P hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, ord, map_one, WithZero.log_one, neg_zero] at h1
  linarith

lemma ord_div (P : W.toAffine.Point) {f g : W.toAffine.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord W P (f / g) = ord W P f - ord W P g := by
  rw [div_eq_mul_inv, ord_mul W P hf (inv_ne_zero hg), ord_inv W P hg, sub_eq_add_neg]

lemma ord_pow (P : W.toAffine.Point) {f : W.toAffine.FunctionField} (hf : f ≠ 0) (n : ℕ) :
    ord W P (f ^ n) = n * ord W P f := by
  induction n with
  | zero => simp [ord, WithZero.log_one]
  | succ k ih =>
    rw [pow_succ, ord_mul W P (pow_ne_zero k hf) hf, ih, Nat.cast_succ]
    ring

lemma ord_algebraMap_K (P : W.toAffine.Point) {c : K} (hc : c ≠ 0) :
    ord W P (algebraMap K W.toAffine.FunctionField c) = 0 := by
  rw [ord, ptVal_algebraMap_K W P hc, WithZero.log_one, neg_zero]

lemma ord_add_eq_left_of_lt (P : W.toAffine.Point) {f g : W.toAffine.FunctionField}
    (hf : f ≠ 0) (hg : g ≠ 0) (hlt : ord W P f < ord W P g) :
    f + g ≠ 0 ∧ ord W P (f + g) = ord W P f := by
  have hvlt : ptVal W P g < ptVal W P f := by
    rw [ord_ne_zero_iff W P hf, ord_ne_zero_iff W P hg]
    exact WithZero.exp_lt_exp.mpr (neg_lt_neg hlt)
  have heq : ptVal W P (f + g) = ptVal W P f := Valuation.map_add_eq_of_lt_left (ptVal W P) hvlt
  have hfg : f + g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at heq
    exact ((Valuation.ne_zero_iff _).mpr hf) heq.symm
  exact ⟨hfg, by simp only [ord, heq]⟩

/-- Constant function criterion: a nonzero function with valuation `1` at every affine point is in `K`. -/
lemma eq_algebraMap_of_ptVal_affine_eq_one {f : W.toAffine.FunctionField} (hf : f ≠ 0)
    (h1 : ∀ (x y : K) (h : W.toAffine.Nonsingular x y), ptVal W (.some x y h) f = 1) :
    ∃ c : K, algebraMap K W.toAffine.FunctionField c = f := by
  have hmemA : ∀ x : W.toAffine.FunctionField,
      (∀ (v : HeightOneSpectrum W.toAffine.CoordinateRing), v.valuation W.toAffine.FunctionField x ≤ 1) →
      ∃ a : W.toAffine.CoordinateRing, algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a = x := by
    intro x hx
    exact HeightOneSpectrum.mem_integers_of_valuation_le_one W.toAffine.FunctionField x hx
  have hv_all : ∀ v : HeightOneSpectrum W.toAffine.CoordinateRing,
      v.valuation W.toAffine.FunctionField f = 1 := by
    intro v
    obtain ⟨⟨⟨x, y⟩, hns⟩, hv_eq, _⟩ := existsUnique_xy_of_heightOne W v
    have hveq : v = heightOneOfXY W hns := HeightOneSpectrum.ext hv_eq
    rw [hveq]
    exact h1 x y hns
  obtain ⟨a, ha⟩ := hmemA f (fun v => (hv_all v).le)
  obtain ⟨b, hb⟩ := hmemA f⁻¹ (fun v => by rw [map_inv₀, hv_all v, inv_one])
  have hab : a * b = 1 := by
    apply IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField
    rw [map_mul, ha, hb, mul_inv_cancel₀ hf, map_one]
  have hnorm1 : Algebra.norm K[X] a * Algebra.norm K[X] b = 1 := by
    rw [← map_mul, hab, map_one]
  have hdeg0 : (Algebra.norm K[X] a).degree = 0 := by
    have hunit : IsUnit (Algebra.norm K[X] a) := isUnit_iff_exists_inv.mpr ⟨_, hnorm1⟩
    exact Polynomial.isUnit_iff_degree_eq_zero.mp hunit
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  rw [CoordinateRing.degree_norm_smul_basis] at hdeg0
  have hq0 : q = 0 := by
    by_contra hq
    have hq_ge : (0 : WithBot ℕ) ≤ q.degree := by
      rcases hqd : q.degree with _ | d
      · exact absurd (Polynomial.degree_eq_bot.mp hqd) hq
      · exact WithBot.coe_le_coe.mpr (Nat.zero_le d)
    have hgt : (0 : WithBot ℕ) < 2 • q.degree + 3 := by
      rcases hqd : q.degree with _ | d
      · exact absurd (Polynomial.degree_eq_bot.mp hqd) hq
      · exact WithBot.coe_lt_coe.mpr (by dsimp; omega)
    have hle : 2 • q.degree + 3 ≤ (0 : WithBot ℕ) := (le_max_right _ _).trans hdeg0.le
    exact not_lt_of_ge hle hgt
  rw [hq0, zero_smul, add_zero] at ha
  rw [hq0, Polynomial.degree_zero] at hdeg0
  have hpnd : p.natDegree = 0 := by
    have hmax : max (2 • p.degree) (2 • (⊥ : WithBot ℕ) + 3) = 2 • p.degree := max_eq_left bot_le
    rw [hmax] at hdeg0
    rcases hpd : p.degree with _ | d
    · rw [hpd] at hdeg0; exact absurd hdeg0 (by decide)
    · rw [hpd] at hdeg0
      have hd : 2 * d = 0 := WithBot.coe_inj.mp hdeg0
      have hd0 : d = 0 := by omega
      exact Polynomial.natDegree_eq_of_degree_eq_some (hpd.trans (congrArg WithBot.some hd0))
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hpnd
  refine ⟨c, ?_⟩
  rw [← ha, ← hc]
  simp [Algebra.smul_def, IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing,
    IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing W.toAffine.FunctionField]

/-- Explicit uniformizer at an affine point `(x, y)` with `y ≠ 0`: `ord_P(X - x) = 1`. -/
lemma ptVal_X_sub_of_y_ne_zero {x y : K} (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ptVal W (.some x y h) (XF W - algebraMap K _ x) = WithZero.exp (-1 : ℤ) := by
  have hneg : W.toAffine.negY x y = -y := by
    simp [WeierstrassCurve.Affine.negY]
  have hns_neg : W.toAffine.Nonsingular x (-y) := by
    rw [← hneg]; exact (nonsingular_neg x y).mpr h
  have hmul := CoordinateRing.XYIdeal_neg_mul h
  rw [hneg] at hmul
  have hv_ne : heightOneOfXY W h ≠ heightOneOfXY W hns_neg := by
    intro heq
    have h2 := (heightOneOfXY_injective W heq).2
    have h2y : (2 : K) * y = 0 := by linear_combination h2
    exact hy ((mul_eq_zero.mp h2y).resolve_left two_ne_zero)
  have hX_eq : XF W - algebraMap K _ x =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.XClass W.toAffine x) := by
    rw [← XA_sub_C, map_sub, XF, IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing]
  rw [hX_eq]
  change (heightOneOfXY W h).valuation W.toAffine.FunctionField
    (algebraMap _ _ (CoordinateRing.XClass W.toAffine x)) = WithZero.exp (-1 : ℤ)
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  have hspan : Ideal.span {CoordinateRing.XClass W.toAffine x} =
      (heightOneOfXY W hns_neg).asIdeal * (heightOneOfXY W h).asIdeal := hmul.symm
  have hle1 : (heightOneOfXY W h).intValuation (CoordinateRing.XClass W.toAffine x) ≤
      WithZero.exp (-(1 : ℕ) : ℤ) := by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_dvd, hspan, pow_one]
    exact dvd_mul_left _ _
  have hnotle2 : ¬ (heightOneOfXY W h).intValuation (CoordinateRing.XClass W.toAffine x) ≤
      WithZero.exp (-(2 : ℕ) : ℤ) := by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_dvd, hspan, sq]
    rintro ⟨J, hJ⟩
    have hcancel : (heightOneOfXY W hns_neg).asIdeal = (heightOneOfXY W h).asIdeal * J := by
      have hne : (heightOneOfXY W h).asIdeal ≠ 0 := (heightOneOfXY W h).ne_bot
      exact mul_right_cancel₀ hne (by rw [hJ, mul_right_comm])
    have hle_id : (heightOneOfXY W hns_neg).asIdeal ≤ (heightOneOfXY W h).asIdeal := by
      rw [hcancel]; exact Ideal.mul_le_right (I := J) (J := (heightOneOfXY W h).asIdeal) |> fun h => by
        rw [mul_comm]; exact h
    have hmax : (heightOneOfXY W hns_neg).asIdeal.IsMaximal :=
      (heightOneOfXY W hns_neg).isPrime.isMaximal (heightOneOfXY W hns_neg).ne_bot
    exact hv_ne (HeightOneSpectrum.ext (hmax.eq_of_le (heightOneOfXY W h).isPrime.ne_top hle_id).symm)
  have hne0 : (heightOneOfXY W h).intValuation (CoordinateRing.XClass W.toAffine x) ≠ 0 :=
    HeightOneSpectrum.intValuation_ne_zero _ _ (CoordinateRing.XClass_ne_zero x)
  rw [← WithZero.exp_log hne0] at hle1 hnotle2 ⊢
  congr 1
  have h1 := WithZero.exp_le_exp.mp hle1
  have h2 : ¬ WithZero.log ((heightOneOfXY W h).intValuation (CoordinateRing.XClass W.toAffine x)) ≤ -2 :=
    fun h => hnotle2 (WithZero.exp_le_exp.mpr h)
  omega

/-- Explicit valuation of `X - x` and uniformizer `Y` at a 2-torsion affine point `(x, 0)`. -/
lemma ptVal_Y_of_y_eq_zero {x : K} (h : W.toAffine.Nonsingular x 0) :
    ptVal W (.some x 0 h) (XF W - algebraMap K _ x) = WithZero.exp (-2 : ℤ) ∧
    ptVal W (.some x 0 h) (YF W) = WithZero.exp (-1 : ℤ) := by
  have hneg : W.toAffine.negY x 0 = 0 := by
    simp [WeierstrassCurve.Affine.negY]
  have hmul := CoordinateRing.XYIdeal_neg_mul h
  rw [hneg] at hmul
  have hX_eq : XF W - algebraMap K _ x =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.XClass W.toAffine x) := by
    rw [← XA_sub_C, map_sub, XF, IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing]
  have hvalX : ptVal W (.some x 0 h) (XF W - algebraMap K _ x) = WithZero.exp (-2 : ℤ) := by
    rw [hX_eq]
    change (heightOneOfXY W h).valuation W.toAffine.FunctionField
      (algebraMap _ _ (CoordinateRing.XClass W.toAffine x)) = WithZero.exp (-2 : ℤ)
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    have hspan : Ideal.span {CoordinateRing.XClass W.toAffine x} =
        (heightOneOfXY W h).asIdeal ^ 2 := by rw [sq]; exact hmul.symm
    have hle2 : (heightOneOfXY W h).intValuation (CoordinateRing.XClass W.toAffine x) ≤
        WithZero.exp (-(2 : ℕ) : ℤ) := by
      rw [HeightOneSpectrum.intValuation_le_pow_iff_dvd, hspan]
    have hnotle3 : ¬ (heightOneOfXY W h).intValuation (CoordinateRing.XClass W.toAffine x) ≤
        WithZero.exp (-(3 : ℕ) : ℤ) := by
      rw [HeightOneSpectrum.intValuation_le_pow_iff_dvd, hspan]
      rintro ⟨J, hJ⟩
      have hne2 : (heightOneOfXY W h).asIdeal ^ 2 ≠ 0 := pow_ne_zero 2 (heightOneOfXY W h).ne_bot
      have h1 : (1 : Ideal W.toAffine.CoordinateRing) = (heightOneOfXY W h).asIdeal * J := by
        apply mul_left_cancel₀ hne2
        rw [mul_one, ← mul_assoc, ← pow_succ]
        exact hJ
      have htop : (heightOneOfXY W h).asIdeal = ⊤ :=
        eq_top_iff.mpr (by rw [← Ideal.one_eq_top, h1, mul_comm]; exact Ideal.mul_le_right)
      exact (heightOneOfXY W h).isPrime.ne_top htop
    have hne0 : (heightOneOfXY W h).intValuation (CoordinateRing.XClass W.toAffine x) ≠ 0 :=
      HeightOneSpectrum.intValuation_ne_zero _ _ (CoordinateRing.XClass_ne_zero x)
    rw [← WithZero.exp_log hne0] at hle2 hnotle3 ⊢
    congr 1
    have h2 := WithZero.exp_le_exp.mp hle2
    have h3 : ¬ WithZero.log ((heightOneOfXY W h).intValuation (CoordinateRing.XClass W.toAffine x)) ≤ -3 :=
      fun h => hnotle3 (WithZero.exp_le_exp.mpr h)
    omega
  refine ⟨hvalX, ?_⟩
  -- Factor cubicPoly W = (X - C x) * q where q(x) = 3 x^2 + a₄ ≠ 0
  have hroot : (cubicPoly W).IsRoot x := by
    have heq := (WeierstrassCurve.Affine.equation_iff x 0).mp h.1
    simp only [short_a₁, short_a₂, short_a₃, zero_pow two_ne_zero, mul_zero, add_zero, zero_mul] at heq
    simp [Polynomial.IsRoot, cubicPoly, ← heq]
  set q : K[X] := X ^ 2 + C x * X + C (x ^ 2 + W.a₄)
  have hfac : cubicPoly W = (X - C x) * q := by
    have h0 : x ^ 3 + W.a₄ * x + W.a₆ = 0 := by simpa [Polynomial.IsRoot, cubicPoly] using hroot
    rw [cubicPoly]
    dsimp only [q]
    have : C (x ^ 3 + W.a₄ * x + W.a₆) = 0 := by rw [h0, map_zero]
    simp only [map_add, map_mul, map_pow] at this ⊢
    linear_combination this
  have hqx : q.eval x ≠ 0 := by
    have hder : (cubicPoly W).derivative.eval x = q.eval x := by
      rw [hfac, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub,
        eval_X, eval_C, sub_self, zero_mul, add_zero]
    rw [← hder]
    intro h0
    have hcop := cubicPoly_isCoprime_derivative W
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congrArg (Polynomial.eval x) huv
    simp only [eval_add, eval_mul, eval_one, hroot.eq_zero, h0, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hqA_notMem : algebraMap K[X] W.toAffine.CoordinateRing q ∉ (heightOneOfXY W h).asIdeal := by
    intro hmem
    have hpol : (W.toAffine.polynomial.eval (C 0)).eval x = 0 := h.1
    let e := CoordinateRing.quotientXYIdealEquiv hpol
    have hq_diff : algebraMap K[X] W.toAffine.CoordinateRing q -
        algebraMap K W.toAffine.CoordinateRing (q.eval x) ∈ (heightOneOfXY W h).asIdeal := by
      have hroot' : (q - C (q.eval x)).IsRoot x := by simp [Polynomial.IsRoot]
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot'
      rw [IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing,
        Polynomial.algebraMap_eq, ← map_sub, hr, map_mul]
      refine Ideal.mul_mem_right _ _ ?_
      change CoordinateRing.XClass W.toAffine x ∈ CoordinateRing.XYIdeal W.toAffine x (C 0)
      exact Ideal.subset_span (by simp)
    have hconst_mem : algebraMap K W.toAffine.CoordinateRing (q.eval x) ∈
        CoordinateRing.XYIdeal W.toAffine x (C 0) := by
      change algebraMap K W.toAffine.CoordinateRing (q.eval x) ∈ (heightOneOfXY W h).asIdeal
      have := Ideal.sub_mem _ hmem hq_diff
      simpa only [sub_sub_cancel] using this
    have h0' : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (q.eval x))) = 0 := by
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hconst_mem, map_zero]
    exact hqx ((e.commutes (q.eval x)).symm.trans h0')
  have hvalq : ptVal W (.some x 0 h) (algebraMap K[X] W.toAffine.FunctionField q) = 1 := by
    rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr hqA_notMem
  have hY2 : YF W ^ 2 = (XF W - algebraMap K _ x) * algebraMap K[X] W.toAffine.FunctionField q := by
    have h1 := YF_sq W
    have h2 : algebraMap K[X] W.toAffine.FunctionField (cubicPoly W) =
        XF W ^ 3 + algebraMap K _ W.a₄ * XF W + algebraMap K _ W.a₆ := by
      rw [cubicPoly]
      simp only [map_add, map_pow, map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K K[X] W.toAffine.FunctionField]
      rfl
    rw [h1, ← h2, hfac, map_mul]
    congr 1
    rw [map_sub, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K K[X] W.toAffine.FunctionField]
    rfl
  have hsq := congrArg (ptVal W (.some x 0 h)) hY2
  rw [map_pow, map_mul, hvalX, hvalq, mul_one] at hsq
  have hYne : YF W ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_pow two_ne_zero] at hsq
    exact absurd hsq.symm WithZero.exp_ne_zero
  have hlog := congrArg WithZero.log hsq
  rw [WithZero.log_pow, WithZero.log_exp] at hlog
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hlog
  have hlogY : WithZero.log (ptVal W (.some x 0 h) (YF W)) = -1 := by omega
  have hY_val_ne : ptVal W (.some x 0 h) (YF W) ≠ 0 := (Valuation.ne_zero_iff _).mpr hYne
  rw [← WithZero.exp_log hY_val_ne, hlogY]

/-- Valuation Classification Theorem: any nontrivial `ℤᵐ⁰`-valuation on `W.toAffine.FunctionField`
trivial on `K` is a positive integer multiple of `ptVal W P` for a unique `P : W.toAffine.Point`. -/
lemma existsUnique_ptVal_of_valuation
    (w : Valuation W.toAffine.FunctionField (WithZero (Multiplicative ℤ)))
    (hwK : ∀ c : K, c ≠ 0 → w (algebraMap K W.toAffine.FunctionField c) = 1)
    (hwNT : ∃ f : W.toAffine.FunctionField, f ≠ 0 ∧ w f ≠ 1) :
    ∃! Pe : W.toAffine.Point × {e : ℕ // 0 < e},
      ∀ f : W.toAffine.FunctionField, f ≠ 0 →
        WithZero.log (w f) = (Pe.2.1 : ℤ) * WithZero.log (ptVal W Pe.1 f) := by
  have hex : ∃ Pe : W.toAffine.Point × {e : ℕ // 0 < e},
      ∀ f : W.toAffine.FunctionField, f ≠ 0 →
        WithZero.log (w f) = (Pe.2.1 : ℤ) * WithZero.log (ptVal W Pe.1 f) := by
    by_cases hX : w (XF W) ≤ 1
    · -- Case 1: w(X) ≤ 1, so w ≤ 1 on CoordinateRing
      have hY : w (YF W) ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have h1 : w (YF W ^ 2) > 1 := by
          rw [map_pow, sq]
          exact one_lt_mul'' hgt hgt
        have h2 : w (XF W ^ 3 + algebraMap K _ W.a₄ * XF W + algebraMap K _ W.a₆) ≤ 1 := by
          have hX3 : w (XF W ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hX 3
          have ha4 : w (algebraMap K _ W.a₄ * XF W) ≤ 1 := by
            by_cases h0 : W.a₄ = 0
            · simp [h0]
            · rw [map_mul, hwK W.a₄ h0, one_mul]; exact hX
          have ha6 : w (algebraMap K _ W.a₆) ≤ 1 := by
            by_cases h0 : W.a₆ = 0
            · simp [h0]
            · rw [hwK W.a₆ h0]
          exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le hX3 ha4)) ha6)
        rw [← YF_sq W] at h2
        exact not_lt_of_ge h2 h1
      have hwA : ∀ a : W.toAffine.CoordinateRing,
          w (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a) ≤ 1 := by
        intro a
        obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
        have hpoly_le : ∀ r : K[X],
            w (algebraMap K[X] W.toAffine.FunctionField r) ≤ 1 := by
          intro r
          induction r using Polynomial.induction_on' with
          | add r₁ r₂ ih₁ ih₂ =>
            rw [map_add]; exact (w.map_add _ _).trans (max_le ih₁ ih₂)
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul]
            have hc : w (algebraMap K[X] W.toAffine.FunctionField (C c)) ≤ 1 := by
              rw [← Polynomial.algebraMap_eq,
                ← IsScalarTower.algebraMap_apply K K[X] W.toAffine.FunctionField]
              by_cases h0 : c = 0
              · simp [h0]
              · rw [hwK c h0]
            have hXn : w (algebraMap K[X] W.toAffine.FunctionField X ^ n) ≤ 1 := by
              rw [map_pow]; exact pow_le_one' hX n
            exact mul_le_one' hc hXn
        rw [map_add, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul]
        have hp' := hpoly_le p
        have hq' := hpoly_le q
        rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField] at hp' hq'
        exact (w.map_add _ _).trans (max_le hp' (by rw [map_mul]; exact mul_le_one' hq' hY))
      let p : Ideal W.toAffine.CoordinateRing :=
        { carrier := {a | w (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a) < 1}
          add_mem' := fun ha hb => by
            change w (algebraMap _ _ (_ + _)) < 1
            rw [map_add]
            exact (w.map_add _ _).trans_lt (max_lt ha hb)
          zero_mem' := by simp
          smul_mem' := fun r a ha => by
            change w (algebraMap _ _ (r * a)) < 1
            rw [map_mul]
            calc w (algebraMap _ _ r * algebraMap _ _ a)
                = w (algebraMap _ _ r) * w (algebraMap _ _ a) := map_mul w _ _
              _ ≤ 1 * w (algebraMap _ _ a) := mul_le_mul_of_nonneg_right (hwA r) zero_le
              _ = w (algebraMap _ _ a) := one_mul _
              _ < 1 := ha }
      have hp_prime : p.IsPrime := by
        refine ⟨?_, fun {a b} hab => ?_⟩
        · intro htop
          have h1 : (1 : W.toAffine.CoordinateRing) ∈ p := htop ▸ Submodule.mem_top
          change w (algebraMap _ _ 1) < 1 at h1
          rw [map_one, map_one] at h1
          exact lt_irrefl _ h1
        · change w (algebraMap _ _ (a * b)) < 1 at hab
          rw [map_mul, map_mul] at hab
          by_contra h
          push Not at h
          have ha : w (algebraMap _ _ a) = 1 := le_antisymm (hwA a) (not_lt.mp h.1)
          have hb : w (algebraMap _ _ b) = 1 := le_antisymm (hwA b) (not_lt.mp h.2)
          rw [ha, hb, mul_one] at hab
          exact lt_irrefl _ hab
      have hp_ne : p ≠ ⊥ := by
        intro hbot
        obtain ⟨f, hf, hwf⟩ := hwNT
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) f
        have ha : a ≠ 0 := by
          intro h0; apply hf; simp [h0]
        have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
        have hwa : w (algebraMap _ _ a) = 1 := by
          apply le_antisymm (hwA a)
          by_contra hlt; push Not at hlt
          have hmem : a ∈ p := hlt
          rw [hbot, Ideal.mem_bot] at hmem
          exact ha hmem
        have hwb : w (algebraMap _ _ b) = 1 := by
          apply le_antisymm (hwA b)
          by_contra hlt; push Not at hlt
          have hmem : b ∈ p := hlt
          rw [hbot, Ideal.mem_bot] at hmem
          exact hb0 hmem
        apply hwf
        rw [map_div₀, hwa, hwb, div_one]
      obtain ⟨⟨⟨x, y⟩, hns⟩, hp_eq, _⟩ := @existsUnique_xy_of_prime K _ W _ _ _ p hp_prime hp_ne
      set v := heightOneOfXY W hns
      obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer' W.toAffine.FunctionField
      have hπ_mem : π ∈ p := by
        rw [hp_eq]
        exact (v.valuation_lt_one_iff_mem (K := W.toAffine.FunctionField) π).mp (by
          rw [hπ]; exact WithZero.exp_lt_exp.mpr (by decide))
      have hπ_ne : π ≠ 0 := by
        intro h0
        simp only [h0, map_zero] at hπ
        exact absurd hπ.symm WithZero.exp_ne_zero
      have hwπ_lt : w (algebraMap _ _ π) < 1 := hπ_mem
      have hwπ_ne : w (algebraMap _ _ π) ≠ 0 :=
        (Valuation.ne_zero_iff w).mpr (fun h0 => hπ_ne
          (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField
            (h0.trans (map_zero _).symm)))
      have hlog_neg : WithZero.log (w (algebraMap _ _ π)) < 0 :=
        WithZero.exp_lt_exp.mp (by rw [WithZero.exp_log hwπ_ne, WithZero.exp_zero]; exact hwπ_lt)
      set e : ℕ := (-WithZero.log (w (algebraMap _ _ π))).toNat
      have he_pos : 0 < e := by omega
      have he_eq : (e : ℤ) = -WithZero.log (w (algebraMap _ _ π)) := by omega
      refine ⟨⟨.some x y hns, ⟨e, he_pos⟩⟩, fun f hf => ?_⟩
      set m : ℤ := -WithZero.log (v.valuation W.toAffine.FunctionField f)
      set πF : W.toAffine.FunctionField := algebraMap _ _ π
      have hπF_ne : πF ≠ 0 := fun h0 => hπ_ne
        (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField
          (h0.trans (map_zero _).symm))
      set u : W.toAffine.FunctionField := f * πF ^ (-m)
      have hvu : v.valuation W.toAffine.FunctionField u = 1 := by
        have hvf_ne : v.valuation W.toAffine.FunctionField f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
        have h1 : v.valuation W.toAffine.FunctionField f = WithZero.exp (-m) := by
          simp only [m, neg_neg, WithZero.exp_log hvf_ne]
        rw [map_mul, map_zpow₀, h1, hπ, ← WithZero.exp_zsmul]
        rw [← WithZero.exp_add]
        have : -m + (-m) • (-1 : ℤ) = 0 := by simp
        rw [this, WithZero.exp_zero]
      -- u ∈ valuationSubringAtPrime F v = Localization at v.asIdeal.primeCompl
      have hu_mem : u ∈ HeightOneSpectrum.valuationSubringAtPrime W.toAffine.FunctionField v := by
        rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
        exact hvu.le
      obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj v.asIdeal.primeCompl
        (⟨u, hu_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime W.toAffine.FunctionField v)
      have habF : u * algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b =
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a := by
        have hsub := congrArg Subtype.val hab
        exact hsub
      have hb_notMem : b ∉ p := by rw [hp_eq]; exact hb
      have ha_notMem : a ∉ p := by
        rw [hp_eq]
        intro ha_mem
        have hvb : v.valuation W.toAffine.FunctionField (algebraMap _ _ b) = 1 :=
          (v.valuation_eq_one_iff_notMem).mpr hb
        have hva : v.valuation W.toAffine.FunctionField (algebraMap _ _ a) < 1 :=
          (v.valuation_lt_one_iff_mem a).mpr ha_mem
        have hmul := congrArg (v.valuation W.toAffine.FunctionField) habF
        rw [map_mul, hvu, hvb, one_mul] at hmul
        rw [← hmul] at hva
        exact lt_irrefl 1 hva
      have hwb : w (algebraMap _ _ b) = 1 := le_antisymm (hwA b) (not_lt.mp hb_notMem)
      have hwa : w (algebraMap _ _ a) = 1 := le_antisymm (hwA a) (not_lt.mp ha_notMem)
      have hwu : w u = 1 := by
        have hmul := congrArg w habF
        rw [map_mul, hwb, hwa, mul_one] at hmul
        exact hmul
      have hwf : w f = w (πF ^ m) := by
        have hfu : f = u * πF ^ m := by
          simp only [u, mul_assoc, ← zpow_add₀ hπF_ne, neg_add_cancel, zpow_zero, mul_one]
        rw [hfu, map_mul, hwu, one_mul]
      rw [hwf, map_zpow₀, WithZero.log_zpow]
      change m * WithZero.log (w πF) = (e : ℤ) * WithZero.log (v.valuation W.toAffine.FunctionField f)
      rw [he_eq]
      dsimp only [m]
      ring
    · -- Case 2: 1 < w(X), so w is a multiple of valInf
      push Not at hX
      have hX_ne : XF W ≠ 0 := by
        intro h0; rw [h0, map_zero] at hX; exact not_lt_of_ge (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ 1) hX
      have hwX_ne : w (XF W) ≠ 0 := (Valuation.ne_zero_iff w).mpr hX_ne
      have hlogX_pos : 0 < WithZero.log (w (XF W)) :=
        WithZero.exp_lt_exp.mp (by rw [WithZero.exp_zero, WithZero.exp_log hwX_ne]; exact hX)
      -- Compare w(Y^2) = w(X^3 + a4 X + a6) = w(X^3)
      have hwX3 : w (XF W ^ 3 + algebraMap K _ W.a₄ * XF W + algebraMap K _ W.a₆) = w (XF W ^ 3) := by
        have hlt1 : w (algebraMap K _ W.a₄ * XF W) < w (XF W ^ 3) := by
          by_cases h0 : W.a₄ = 0
          · simp [h0, map_pow]
            exact zero_lt_iff.mpr (pow_ne_zero 3 hwX_ne)
          · rw [map_mul, hwK W.a₄ h0, one_mul, map_pow]
            rw [← WithZero.exp_log hwX_ne, ← WithZero.exp_nsmul]
            exact WithZero.exp_lt_exp.mpr (by simp; omega)
        have hlt2 : w (algebraMap K _ W.a₆) < w (XF W ^ 3) := by
          by_cases h0 : W.a₆ = 0
          · simp [h0]; exact zero_lt_iff.mpr (pow_ne_zero 3 hwX_ne)
          · rw [hwK W.a₆ h0, map_pow, ← WithZero.exp_log hwX_ne, ← WithZero.exp_nsmul,
              ← WithZero.exp_zero]
            exact WithZero.exp_lt_exp.mpr (by simp; omega)
        have h12 : w (XF W ^ 3 + algebraMap K _ W.a₄ * XF W) = w (XF W ^ 3) :=
          Valuation.map_add_eq_of_lt_left w hlt1
        rw [Valuation.map_add_eq_of_lt_left w (h12.symm ▸ hlt2), h12]
      have hY2_eq : w (YF W) ^ 2 = w (XF W) ^ 3 := by
        rw [← map_pow, ← map_pow, YF_sq W, hwX3]
      have hwY_ne : w (YF W) ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hY2_eq
        exact pow_ne_zero 3 hwX_ne hY2_eq.symm
      have h23 : 2 * WithZero.log (w (YF W)) = 3 * WithZero.log (w (XF W)) := by
        have h := congrArg WithZero.log hY2_eq
        rw [WithZero.log_pow, WithZero.log_pow] at h
        simpa [nsmul_eq_mul] using h
      set e : ℕ := (WithZero.log (w (YF W)) - WithZero.log (w (XF W))).toNat
      have he_pos : 0 < e := by omega
      have hlogX : WithZero.log (w (XF W)) = 2 * (e : ℤ) := by omega
      have hlogY : WithZero.log (w (YF W)) = 3 * (e : ℤ) := by omega
      -- Compute w on K[X]
      have hw_poly : ∀ r : K[X], r ≠ 0 →
          w (algebraMap K[X] W.toAffine.FunctionField r) =
            WithZero.exp (2 * (e : ℤ) * (r.natDegree : ℤ)) := by
        intro r
        induction hr : r.natDegree using Nat.strong_induction_on generalizing r with
        | h d ih =>
          intro hr0
          by_cases hd0 : d = 0
          · have hrdeg : r.natDegree = 0 := hr.trans hd0
            obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hrdeg
            have hc0 : c ≠ 0 := fun h0 => hr0 (by rw [← hc, h0, map_zero])
            rw [← hc, ← Polynomial.algebraMap_eq,
              ← IsScalarTower.algebraMap_apply K K[X] W.toAffine.FunctionField,
              hwK c hc0, hd0]
            simp [WithZero.exp_zero]
          · have hsplit : r = Polynomial.eraseLead r + Polynomial.C r.leadingCoeff * X ^ d := by
              rw [← hr, Polynomial.eraseLead_add_C_mul_X_pow]
            have hlc0 : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr0
            have hlead_val : w (algebraMap K[X] W.toAffine.FunctionField
                (C r.leadingCoeff * X ^ d)) = WithZero.exp (2 * (e : ℤ) * (d : ℤ)) := by
              rw [map_mul, ← Polynomial.algebraMap_eq,
                ← IsScalarTower.algebraMap_apply K K[X] W.toAffine.FunctionField,
                map_mul, hwK _ hlc0, one_mul, map_pow, map_pow]
              change w (XF W) ^ d = _
              rw [← WithZero.exp_log hwX_ne, hlogX, ← WithZero.exp_nsmul]
              congr 1; simp; ring
            by_cases hel : Polynomial.eraseLead r = 0
            · rw [hsplit, hel, zero_add, hlead_val]
            · have hel_lt : (Polynomial.eraseLead r).natDegree < d := by
                rw [← hr]; exact Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero r |>.resolve_right hel
              have hel_val := ih _ hel_lt _ rfl hel
              have hlt : w (algebraMap K[X] W.toAffine.FunctionField (Polynomial.eraseLead r)) <
                  w (algebraMap K[X] W.toAffine.FunctionField (C r.leadingCoeff * X ^ d)) := by
                rw [hel_val, hlead_val]
                exact WithZero.exp_lt_exp.mpr (by nlinarith)
              rw [hsplit, map_add, Valuation.map_add_eq_of_lt_right w hlt, hlead_val]
      -- Compute w on CoordinateRing
      have hw_coord : ∀ a : W.toAffine.CoordinateRing, a ≠ 0 →
          WithZero.log (w (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a)) =
            (e : ℤ) * WithZero.log (valInfA W a) := by
        intro a ha
        obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
        have hnorm_deg : (Algebra.norm K[X] (p • (1 : W.toAffine.CoordinateRing) +
            q • CoordinateRing.mk W.toAffine Y)).degree =
            max (2 • p.degree) (2 • q.degree + 3) :=
          CoordinateRing.degree_norm_smul_basis p q
        have hlog_valInf : WithZero.log (valInfA W (p • 1 + q • CoordinateRing.mk W.toAffine Y)) =
            ((Algebra.norm K[X] (p • 1 + q • CoordinateRing.mk W.toAffine Y)).natDegree : ℤ) := by
          simp only [valInfA, if_neg ha, WithZero.log_exp]
        rw [hlog_valInf]
        have hmap : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (p • 1 + q • CoordinateRing.mk W.toAffine Y) =
            algebraMap K[X] W.toAffine.FunctionField p +
            algebraMap K[X] W.toAffine.FunctionField q * YF W := by
          rw [map_add, Algebra.smul_def, mul_one, Algebra.smul_def, map_mul,
            ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
          rfl
        rw [hmap]
        by_cases hp0 : p = 0
        · have hq0 : q ≠ 0 := fun h => ha (by simp [hp0, h])
          rw [hp0, map_zero, zero_add, map_mul, hw_poly q hq0, ← WithZero.exp_log hwY_ne, hlogY,
            ← WithZero.exp_add, WithZero.log_exp]
          rw [hp0] at hnorm_deg
          rw [zero_smul, zero_add] at hnorm_deg ⊢
          rw [Polynomial.degree_zero] at hnorm_deg
          have hdq : (Algebra.norm K[X] (q • CoordinateRing.mk W.toAffine Y)).natDegree =
              2 * q.natDegree + 3 := by
            have hqY_ne : q • CoordinateRing.mk W.toAffine Y ≠ 0 := by
              intro h0; apply ha; rw [hp0, zero_smul, zero_add]; exact h0
            have hne := norm_ne_zero_of_ne_zero W hqY_ne
            rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hq0] at hnorm_deg
            have hbot : max (2 • (⊥ : WithBot ℕ)) (2 • (q.natDegree : WithBot ℕ) + 3) =
                2 • (q.natDegree : WithBot ℕ) + 3 := max_eq_right bot_le
            rw [hbot] at hnorm_deg
            exact WithBot.coe_inj.mp hnorm_deg
          rw [hdq]; push_cast; ring
        · by_cases hq0 : q = 0
          · rw [hq0, map_zero, zero_mul, add_zero, hw_poly p hp0, WithZero.log_exp]
            rw [hq0] at hnorm_deg
            rw [zero_smul, add_zero] at hnorm_deg ⊢
            rw [Polynomial.degree_zero] at hnorm_deg
            have hdp : (Algebra.norm K[X] (p • (1 : W.toAffine.CoordinateRing))).natDegree =
                2 * p.natDegree := by
              have hp1_ne : p • (1 : W.toAffine.CoordinateRing) ≠ 0 := by
                intro h0; apply ha; rw [hq0, zero_smul, add_zero]; exact h0
              have hne := norm_ne_zero_of_ne_zero W hp1_ne
              rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hp0] at hnorm_deg
              have hbot : max (2 • (p.natDegree : WithBot ℕ)) (2 • (⊥ : WithBot ℕ) + 3) =
                  2 • (p.natDegree : WithBot ℕ) := max_eq_left bot_le
              rw [hbot] at hnorm_deg
              exact WithBot.coe_inj.mp hnorm_deg
            rw [hdp]; push_cast; ring
          · have hwp := hw_poly p hp0
            have hwqY : w (algebraMap K[X] W.toAffine.FunctionField q * YF W) =
                WithZero.exp ((e : ℤ) * (2 * (q.natDegree : ℤ) + 3)) := by
              rw [map_mul, hw_poly q hq0, ← WithZero.exp_log hwY_ne, hlogY, ← WithZero.exp_add]
              congr 1; ring
            have hne_norm := norm_ne_zero_of_ne_zero W ha
            rw [Polynomial.degree_eq_natDegree hne_norm, Polynomial.degree_eq_natDegree hp0,
              Polynomial.degree_eq_natDegree hq0] at hnorm_deg
            have hnd : (Algebra.norm K[X] (p • 1 + q • CoordinateRing.mk W.toAffine Y)).natDegree =
                max (2 * p.natDegree) (2 * q.natDegree + 3) :=
              WithBot.coe_inj.mp hnorm_deg
            rw [hnd]
            rcases lt_or_gt_of_ne (show 2 * p.natDegree ≠ 2 * q.natDegree + 3 by omega) with hlt | hgt
            · have hvlt : w (algebraMap K[X] W.toAffine.FunctionField p) <
                  w (algebraMap K[X] W.toAffine.FunctionField q * YF W) := by
                rw [hwp, hwqY]
                exact WithZero.exp_lt_exp.mpr (by nlinarith)
              rw [Valuation.map_add_eq_of_lt_right w hvlt, hwqY, WithZero.log_exp,
                max_eq_right hlt.le]
              push_cast; ring
            · have hvlt : w (algebraMap K[X] W.toAffine.FunctionField q * YF W) <
                  w (algebraMap K[X] W.toAffine.FunctionField p) := by
                rw [hwp, hwqY]
                exact WithZero.exp_lt_exp.mpr (by nlinarith)
              rw [Valuation.map_add_eq_of_lt_left w hvlt, hwp, WithZero.log_exp,
                max_eq_left hgt.le]
              push_cast; ring
      refine ⟨⟨.zero, ⟨e, he_pos⟩⟩, fun f hf => ?_⟩
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) f
      have ha0 : a ≠ 0 := fun h => hf (by simp [h])
      have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      have haF : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a ≠ 0 :=
        fun h0 => ha0 (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField
          (h0.trans (map_zero _).symm))
      have hbF : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := W.toAffine.FunctionField) hb
      change WithZero.log (w (algebraMap _ _ a / algebraMap _ _ b)) =
        (e : ℤ) * WithZero.log (valInf W (algebraMap _ _ a / algebraMap _ _ b))
      rw [map_div₀, map_div₀, WithZero.log_div ((Valuation.ne_zero_iff w).mpr haF)
        ((Valuation.ne_zero_iff w).mpr hbF),
        WithZero.log_div ((Valuation.ne_zero_iff _).mpr haF) ((Valuation.ne_zero_iff _).mpr hbF),
        valInf_algebraMap, valInf_algebraMap, hw_coord a ha0, hw_coord b hb0]
      ring
  obtain ⟨Pe, hPe⟩ := hex
  refine ⟨Pe, hPe, ?_⟩
  rintro ⟨P', e'⟩ hPe'
  have heq_log : ∀ f : W.toAffine.FunctionField, f ≠ 0 →
      (e'.1 : ℤ) * WithZero.log (ptVal W P' f) = (Pe.2.1 : ℤ) * WithZero.log (ptVal W Pe.1 f) :=
    fun f hf => (hPe' f hf).symm.trans (hPe f hf)
  have hPeq : P' = Pe.1 := by
    cases P' with
    | zero =>
      cases hP1 : Pe.1 with
      | zero => rfl
      | some x y h =>
        have hX_ne : XF W ≠ 0 := by
          intro h0
          have := valInf_XF W
          rw [h0, map_zero] at this
          exact absurd this.symm WithZero.exp_ne_zero
        have hlog := heq_log (XF W) hX_ne
        rw [hP1] at hlog
        have hpos : 0 < (e'.1 : ℤ) * WithZero.log (ptVal W .zero (XF W)) := by
          change 0 < (e'.1 : ℤ) * WithZero.log (valInf W (XF W))
          rw [valInf_XF W, WithZero.log_exp]
          have := e'.2; positivity
        have hle : WithZero.log (ptVal W (.some x y h) (XF W)) ≤ 0 := by
          have hv : ptVal W (.some x y h) (XF W) ≤ 1 :=
            (heightOneOfXY W h).valuation_le_one (K := W.toAffine.FunctionField) (XA W)
          exact WithZero.exp_le_exp.mp (by
            rw [WithZero.exp_zero, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hX_ne)]
            exact hv)
        have hnonpos : (Pe.2.1 : ℤ) * WithZero.log (ptVal W (.some x y h) (XF W)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
        linarith
    | some x' y' h' =>
      cases hP1 : Pe.1 with
      | zero =>
        have hX_ne : XF W ≠ 0 := by
          intro h0
          have := valInf_XF W
          rw [h0, map_zero] at this
          exact absurd this.symm WithZero.exp_ne_zero
        have hlog := heq_log (XF W) hX_ne
        rw [hP1] at hlog
        have hpos : 0 < (Pe.2.1 : ℤ) * WithZero.log (ptVal W .zero (XF W)) := by
          change 0 < (Pe.2.1 : ℤ) * WithZero.log (valInf W (XF W))
          rw [valInf_XF W, WithZero.log_exp]
          have := Pe.2.2; positivity
        have hle : WithZero.log (ptVal W (.some x' y' h') (XF W)) ≤ 0 := by
          have hv : ptVal W (.some x' y' h') (XF W) ≤ 1 :=
            (heightOneOfXY W h').valuation_le_one (K := W.toAffine.FunctionField) (XA W)
          exact WithZero.exp_le_exp.mp (by
            rw [WithZero.exp_zero, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hX_ne)]
            exact hv)
        have hnonpos : (e'.1 : ℤ) * WithZero.log (ptVal W (.some x' y' h') (XF W)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
        linarith
      | some x y h =>
        rw [hP1] at heq_log
        have heq_v : heightOneOfXY W h' = heightOneOfXY W h := by
          apply HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := W.toAffine.FunctionField)
          rw [Valuation.isEquiv_iff_val_lt_one]
          intro f
          by_cases hf : f = 0
          · simp [hf]
          have hlog := heq_log f hf
          have h1 : (heightOneOfXY W h').valuation W.toAffine.FunctionField f < 1 ↔
              WithZero.log (ptVal W (.some x' y' h') f) < 0 := by
            change ptVal W (.some x' y' h') f < 1 ↔ _
            have hne1 : ptVal W (.some x' y' h') f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
            rw [← WithZero.exp_log hne1, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.log_exp]
          have h2 : (heightOneOfXY W h).valuation W.toAffine.FunctionField f < 1 ↔
              WithZero.log (ptVal W (.some x y h) f) < 0 := by
            change ptVal W (.some x y h) f < 1 ↔ _
            have hne2 : ptVal W (.some x y h) f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
            rw [← WithZero.exp_log hne2, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.log_exp]
          rw [h1, h2]
          have he1 : (0 : ℤ) < e'.1 := Nat.cast_pos.mpr e'.2
          have he2 : (0 : ℤ) < Pe.2.1 := Nat.cast_pos.mpr Pe.2.2
          constructor <;> intro hlt <;> nlinarith
        obtain ⟨rfl, rfl⟩ := heightOneOfXY_injective W heq_v
        rfl
  subst hPeq
  -- Show e' = Pe.2 using a uniformizer at Pe.1
  have hex_unif : ∃ π : W.toAffine.FunctionField, π ≠ 0 ∧ ptVal W Pe.1 π = WithZero.exp (-1 : ℤ) := by
    cases hP1 : Pe.1 with
    | zero =>
      refine ⟨XF W / YF W, ?_, ?_⟩
      · have hX : XF W ≠ 0 := fun h0 => absurd (by rw [← valInf_XF W, h0, map_zero]) WithZero.exp_ne_zero
        have hY : YF W ≠ 0 := fun h0 => absurd (by rw [← valInf_YF W, h0, map_zero]) WithZero.exp_ne_zero
        exact div_ne_zero hX hY
      · change valInf W (XF W / YF W) = _
        rw [map_div₀, valInf_XF, valInf_YF, ← WithZero.exp_sub]; rfl
    | some x y h =>
      obtain ⟨π, hπ⟩ := (heightOneOfXY W h).valuation_exists_uniformizer W.toAffine.FunctionField
      exact ⟨π, fun h0 => absurd (by rw [← hπ, h0, map_zero]) WithZero.exp_ne_zero, hπ⟩
  obtain ⟨π, hπ0, hπ⟩ := hex_unif
  have hlog := heq_log π hπ0
  rw [hπ, WithZero.log_exp] at hlog
  have hee : e'.1 = Pe.2.1 := by omega
  ext
  · rfl
  · exact hee

private lemma wz_div_le_one_iff {a b : WithZero (Multiplicative ℤ)} (hb : b ≠ 0) :
    a / b ≤ 1 ↔ a ≤ b := by
  induction b with
  | zero => exact absurd rfl hb
  | coe b =>
    induction a with
    | zero => simp
    | coe a =>
      change WithZero.coe (a / b) ≤ WithZero.coe (1 : Multiplicative ℤ) ↔
        WithZero.coe a ≤ WithZero.coe b
      rw [WithZero.coe_le_coe, WithZero.coe_le_coe,
        ← Multiplicative.toAdd_le, ← Multiplicative.toAdd_le, toAdd_div, toAdd_one]
      omega

private lemma wz_div_lt_one_iff {a b : WithZero (Multiplicative ℤ)} (hb : b ≠ 0) :
    a / b < 1 ↔ a < b := by
  induction b with
  | zero => exact absurd rfl hb
  | coe b =>
    induction a with
    | zero =>
      simp only [zero_div]
      exact ⟨fun _ => WithZero.zero_lt_coe b, fun _ => WithZero.zero_lt_coe 1⟩
    | coe a =>
      change WithZero.coe (a / b) < WithZero.coe (1 : Multiplicative ℤ) ↔
        WithZero.coe a < WithZero.coe b
      rw [WithZero.coe_lt_coe, WithZero.coe_lt_coe,
        ← Multiplicative.toAdd_lt, ← Multiplicative.toAdd_lt, toAdd_div, toAdd_one]
      omega

/-- Residue field of every point `P` is `K`: if `ptVal W P f ≤ 1`, then `ptVal W P (f - c) < 1`
for some `c : K`. -/
lemma exists_sub_algebraMap_lt_one (P : W.toAffine.Point) {f : W.toAffine.FunctionField}
    (hf : ptVal W P f ≤ 1) :
    ∃ c : K, ptVal W P (f - algebraMap K W.toAffine.FunctionField c) < 1 := by
  cases P with
  | zero =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) f
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hbF : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := W.toAffine.FunctionField) hb
    by_cases ha0 : a = 0
    · refine ⟨0, ?_⟩; simp [ha0]
    have hval_le : valInfA W a ≤ valInfA W b := by
      change valInf W (algebraMap _ _ a / algebraMap _ _ b) ≤ 1 at hf
      rw [map_div₀, valInf_algebraMap, valInf_algebraMap,
        wz_div_le_one_iff (valInfA_ne_zero W hb0)] at hf
      exact hf
    by_cases hlt : valInfA W a < valInfA W b
    · refine ⟨0, ?_⟩
      rw [map_zero]
      change valInf W (algebraMap _ _ a / algebraMap _ _ b - 0) < 1
      rw [sub_zero, map_div₀, valInf_algebraMap, valInf_algebraMap,
        wz_div_lt_one_iff (valInfA_ne_zero W hb0)]
      exact hlt
    have heq_v : valInfA W a = valInfA W b := le_antisymm hval_le (not_lt.mp hlt)
    have hnd_eq : (Algebra.norm K[X] a).natDegree = (Algebra.norm K[X] b).natDegree := by
      simp only [valInfA, if_neg ha0, if_neg hb0] at heq_v
      exact Nat.cast_injective (WithZero.exp_injective heq_v)
    obtain ⟨p₁, q₁, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
    obtain ⟨p₂, q₂, rfl⟩ := CoordinateRing.exists_smul_basis_eq b
    have hdeg1 := CoordinateRing.degree_norm_smul_basis (W' := W.toAffine) p₁ q₁
    have hdeg2 := CoordinateRing.degree_norm_smul_basis (W' := W.toAffine) p₂ q₂
    have hdeg_eq : (Algebra.norm K[X] (p₁ • (1 : W.toAffine.CoordinateRing) +
        q₁ • CoordinateRing.mk W.toAffine Y)).degree =
        (Algebra.norm K[X] (p₂ • (1 : W.toAffine.CoordinateRing) +
        q₂ • CoordinateRing.mk W.toAffine Y)).degree := by
      rw [Polynomial.degree_eq_natDegree (norm_ne_zero_of_ne_zero W ha0),
        Polynomial.degree_eq_natDegree (norm_ne_zero_of_ne_zero W hb0), hnd_eq]
    -- Parity of natDegree (norm) determines whether p or q dominates
    set N := (Algebra.norm K[X] (p₂ • (1 : W.toAffine.CoordinateRing) +
        q₂ • CoordinateRing.mk W.toAffine Y)).natDegree
    have hmax1 : max (2 • p₁.degree) (2 • q₁.degree + 3) = (N : WithBot ℕ) := by
      rw [← hdeg1, hdeg_eq, Polynomial.degree_eq_natDegree (norm_ne_zero_of_ne_zero W hb0)]
    have hmax2 : max (2 • p₂.degree) (2 • q₂.degree + 3) = (N : WithBot ℕ) := by
      rw [← hdeg2, Polynomial.degree_eq_natDegree (norm_ne_zero_of_ne_zero W hb0)]
    have h_even_or_odd := Nat.even_or_odd N
    rcases h_even_or_odd with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- N = 2m (even): p₁, p₂ have degree m, and 2 * deg q_i + 3 < 2m
      have hp_deg : ∀ p q : K[X], max (2 • p.degree) (2 • q.degree + 3) = (N : WithBot ℕ) →
          p.degree = (m : WithBot ℕ) ∧ 2 • q.degree + 3 < (N : WithBot ℕ) := by
        intro p q hmax
        have hq_ne : 2 • q.degree + 3 ≠ (N : WithBot ℕ) := by
          by_cases hq0 : q = 0
          · rw [hq0, Polynomial.degree_zero]; simp
          · rw [Polynomial.degree_eq_natDegree hq0]
            intro h
            have heq : 2 * q.natDegree + 3 = N := WithBot.coe_inj.mp h
            omega
        have hq_lt : 2 • q.degree + 3 < (N : WithBot ℕ) :=
          lt_of_le_of_ne ((le_max_right _ _).trans hmax.le) hq_ne
        have hp_eq : 2 • p.degree = (N : WithBot ℕ) := by
          rcases max_choice (2 • p.degree) (2 • q.degree + 3) with h | h
          · exact h.symm.trans hmax
          · exact absurd (h.symm.trans hmax) hq_ne
        by_cases hp0 : p = 0
        · rw [hp0, Polynomial.degree_zero] at hp_eq; simp at hp_eq
        · rw [Polynomial.degree_eq_natDegree hp0] at hp_eq ⊢
          have hdp : 2 * p.natDegree = N := WithBot.coe_inj.mp hp_eq
          have : p.natDegree = m := by omega
          exact ⟨congrArg ((↑) : ℕ → WithBot ℕ) this, hq_lt⟩
      obtain ⟨hp1, hq1⟩ := hp_deg p₁ q₁ hmax1
      obtain ⟨hp2, hq2⟩ := hp_deg p₂ q₂ hmax2
      have hp2_ne : p₂ ≠ 0 := fun h => by rw [h, Polynomial.degree_zero] at hp2; simp at hp2
      set c : K := p₁.leadingCoeff / p₂.leadingCoeff
      refine ⟨c, ?_⟩
      have hdiff_eq : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (p₁ • 1 + q₁ • CoordinateRing.mk W.toAffine Y) /
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (p₂ • 1 + q₂ • CoordinateRing.mk W.toAffine Y) -
          algebraMap K W.toAffine.FunctionField c =
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            ((p₁ - C c * p₂) • 1 + (q₁ - C c * q₂) • CoordinateRing.mk W.toAffine Y) /
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (p₂ • 1 + q₂ • CoordinateRing.mk W.toAffine Y) := by
        rw [div_sub' hbF]
        congr 1
        rw [IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing W.toAffine.FunctionField,
          ← map_mul, ← map_sub]
        congr 1
        simp only [Algebra.smul_def, mul_one, map_sub, map_mul,
          IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing, Polynomial.algebraMap_eq]
        ring
      rw [hdiff_eq]
      change valInf W (_ / _) < 1
      rw [map_div₀, valInf_algebraMap, valInf_algebraMap,
        wz_div_lt_one_iff (valInfA_ne_zero W hb0)]
      set d_elem : W.toAffine.CoordinateRing :=
        (p₁ - C c * p₂) • 1 + (q₁ - C c * q₂) • CoordinateRing.mk W.toAffine Y
      by_cases hd0 : d_elem = 0
      · rw [hd0, valInfA_zero]; exact lt_of_le_of_ne zero_le (valInfA_ne_zero W hb0).symm
      simp only [valInfA, if_neg hd0, if_neg hb0]
      apply WithZero.exp_lt_exp.mpr
      suffices (Algebra.norm K[X] d_elem).degree < (N : WithBot ℕ) by
        rw [Polynomial.degree_eq_natDegree (norm_ne_zero_of_ne_zero W hd0)] at this
        exact Nat.cast_lt.mpr (WithBot.coe_lt_coe.mp this)
      rw [CoordinateRing.degree_norm_smul_basis]
      apply max_lt
      · have hsub_lt : (p₁ - C c * p₂).degree < (m : WithBot ℕ) := by
          have hp1_nd : p₁.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hp1
          have hp2_nd : p₂.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hp2
          have hdeg_le : (p₁ - C c * p₂).degree ≤ (m : WithBot ℕ) :=
            (Polynomial.degree_sub_le _ _).trans (max_le hp1.le
              ((Polynomial.degree_mul_le _ _).trans (by
                have hC : (C c).degree ≤ 0 := Polynomial.degree_C_le
                calc (C c).degree + p₂.degree ≤ 0 + (m : WithBot ℕ) := add_le_add hC hp2.le
                  _ = (m : WithBot ℕ) := zero_add _)))
          refine lt_of_le_of_ne hdeg_le ?_
          intro hdeg_eq'
          have hcoeff0 : (p₁ - C c * p₂).coeff m = 0 := by
            have hp1_c : p₁.coeff m = p₁.leadingCoeff := by rw [← hp1_nd, Polynomial.coeff_natDegree]
            have hp2_c : p₂.coeff m = p₂.leadingCoeff := by rw [← hp2_nd, Polynomial.coeff_natDegree]
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hp1_c, hp2_c]
            dsimp only [c]
            rw [div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hp2_ne), sub_self]
          have hne_sub : p₁ - C c * p₂ ≠ 0 := fun h => by rw [h, Polynomial.degree_zero] at hdeg_eq'; simp at hdeg_eq'
          have hnd_sub : (p₁ - C c * p₂).natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq'
          exact Polynomial.leadingCoeff_ne_zero.mpr hne_sub (by rw [Polynomial.leadingCoeff, hnd_sub]; exact hcoeff0)
        by_cases hsub0 : p₁ - C c * p₂ = 0
        · rw [hsub0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe N
        · rw [Polynomial.degree_eq_natDegree hsub0] at hsub_lt ⊢
          have hlt' : (p₁ - C c * p₂).natDegree < m := WithBot.coe_lt_coe.mp hsub_lt
          exact WithBot.coe_lt_coe.mpr (by dsimp; omega)
      · have hq_sub : (q₁ - C c * q₂).degree ≤ max q₁.degree q₂.degree :=
          (Polynomial.degree_sub_le _ _).trans (max_le (le_max_left _ _)
            ((Polynomial.degree_mul_le _ _).trans (by
              calc (C c).degree + q₂.degree ≤ 0 + q₂.degree := add_le_add Polynomial.degree_C_le le_rfl
                _ = q₂.degree := zero_add _
                _ ≤ max q₁.degree q₂.degree := le_max_right _ _)))
        have hlt_max : 2 • max q₁.degree q₂.degree + 3 < (N : WithBot ℕ) := by
          rcases le_total q₁.degree q₂.degree with h | h
          · rw [max_eq_right h]; exact hq2
          · rw [max_eq_left h]; exact hq1
        exact lt_of_le_of_lt (add_le_add (nsmul_le_nsmul_right hq_sub 2) le_rfl) hlt_max
    · -- N = 2m + 1 (odd): q₁, q₂ have degree m - 1, and 2 * deg p_i < N
      have hN_ge : 3 ≤ N := by
        rcases max_choice (2 • p₂.degree) (2 • q₂.degree + 3) with h | h
        · have hp_eq : 2 • p₂.degree = (N : WithBot ℕ) := h.symm.trans hmax2
          by_cases hp0 : p₂ = 0
          · rw [hp0, Polynomial.degree_zero] at hp_eq; simp at hp_eq
          · rw [Polynomial.degree_eq_natDegree hp0] at hp_eq
            have : 2 * p₂.natDegree = N := WithBot.coe_inj.mp hp_eq
            omega
        · have hq_eq : 2 • q₂.degree + 3 = (N : WithBot ℕ) := h.symm.trans hmax2
          by_cases hq0 : q₂ = 0
          · rw [hq0, Polynomial.degree_zero] at hq_eq; simp at hq_eq
          · rw [Polynomial.degree_eq_natDegree hq0] at hq_eq
            have : 2 * q₂.natDegree + 3 = N := WithBot.coe_inj.mp hq_eq
            omega
      have hq_deg : ∀ p q : K[X], max (2 • p.degree) (2 • q.degree + 3) = (N : WithBot ℕ) →
          q.degree = ((m - 1 : ℕ) : WithBot ℕ) ∧ 2 • p.degree < (N : WithBot ℕ) := by
        intro p q hmax
        have hp_ne : 2 • p.degree ≠ (N : WithBot ℕ) := by
          by_cases hp0 : p = 0
          · rw [hp0, Polynomial.degree_zero]; simp
          · rw [Polynomial.degree_eq_natDegree hp0]
            intro h
            have heq : 2 * p.natDegree = N := WithBot.coe_inj.mp h
            omega
        have hp_lt : 2 • p.degree < (N : WithBot ℕ) :=
          lt_of_le_of_ne ((le_max_left _ _).trans hmax.le) hp_ne
        have hq_eq : 2 • q.degree + 3 = (N : WithBot ℕ) := by
          rcases max_choice (2 • p.degree) (2 • q.degree + 3) with h | h
          · exact absurd (h.symm.trans hmax) hp_ne
          · exact h.symm.trans hmax
        by_cases hq0 : q = 0
        · rw [hq0, Polynomial.degree_zero] at hq_eq; simp at hq_eq
        · rw [Polynomial.degree_eq_natDegree hq0] at hq_eq ⊢
          have hdq : 2 * q.natDegree + 3 = N := WithBot.coe_inj.mp hq_eq
          have : q.natDegree = m - 1 := by omega
          exact ⟨congrArg ((↑) : ℕ → WithBot ℕ) this, hp_lt⟩
      obtain ⟨hq1, hp1⟩ := hq_deg p₁ q₁ hmax1
      obtain ⟨hq2, hp2⟩ := hq_deg p₂ q₂ hmax2
      have hq2_ne : q₂ ≠ 0 := fun h => by rw [h, Polynomial.degree_zero] at hq2; simp at hq2
      set c : K := q₁.leadingCoeff / q₂.leadingCoeff
      refine ⟨c, ?_⟩
      have hdiff_eq : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (p₁ • 1 + q₁ • CoordinateRing.mk W.toAffine Y) /
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (p₂ • 1 + q₂ • CoordinateRing.mk W.toAffine Y) -
          algebraMap K W.toAffine.FunctionField c =
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            ((p₁ - C c * p₂) • 1 + (q₁ - C c * q₂) • CoordinateRing.mk W.toAffine Y) /
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (p₂ • 1 + q₂ • CoordinateRing.mk W.toAffine Y) := by
        rw [div_sub' hbF]
        congr 1
        rw [IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing W.toAffine.FunctionField,
          ← map_mul, ← map_sub]
        congr 1
        simp only [Algebra.smul_def, mul_one, map_sub, map_mul,
          IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing, Polynomial.algebraMap_eq]
        ring
      rw [hdiff_eq]
      change valInf W (_ / _) < 1
      rw [map_div₀, valInf_algebraMap, valInf_algebraMap,
        wz_div_lt_one_iff (valInfA_ne_zero W hb0)]
      set d_elem : W.toAffine.CoordinateRing :=
        (p₁ - C c * p₂) • 1 + (q₁ - C c * q₂) • CoordinateRing.mk W.toAffine Y
      by_cases hd0 : d_elem = 0
      · rw [hd0, valInfA_zero]; exact lt_of_le_of_ne zero_le (valInfA_ne_zero W hb0).symm
      simp only [valInfA, if_neg hd0, if_neg hb0]
      apply WithZero.exp_lt_exp.mpr
      suffices (Algebra.norm K[X] d_elem).degree < (N : WithBot ℕ) by
        rw [Polynomial.degree_eq_natDegree (norm_ne_zero_of_ne_zero W hd0)] at this
        exact Nat.cast_lt.mpr (WithBot.coe_lt_coe.mp this)
      rw [CoordinateRing.degree_norm_smul_basis]
      apply max_lt
      · have hp_sub : (p₁ - C c * p₂).degree ≤ max p₁.degree p₂.degree :=
          (Polynomial.degree_sub_le _ _).trans (max_le (le_max_left _ _)
            ((Polynomial.degree_mul_le _ _).trans (by
              calc (C c).degree + p₂.degree ≤ 0 + p₂.degree := add_le_add Polynomial.degree_C_le le_rfl
                _ = p₂.degree := zero_add _
                _ ≤ max p₁.degree p₂.degree := le_max_right _ _)))
        have hlt_max : 2 • max p₁.degree p₂.degree < (N : WithBot ℕ) := by
          rcases le_total p₁.degree p₂.degree with h | h
          · rw [max_eq_right h]; exact hp2
          · rw [max_eq_left h]; exact hp1
        exact lt_of_le_of_lt (nsmul_le_nsmul_right hp_sub 2) hlt_max
      · have hsub_lt : (q₁ - C c * q₂).degree < ((m - 1 : ℕ) : WithBot ℕ) := by
          have hq1_nd : q₁.natDegree = m - 1 := Polynomial.natDegree_eq_of_degree_eq_some hq1
          have hq2_nd : q₂.natDegree = m - 1 := Polynomial.natDegree_eq_of_degree_eq_some hq2
          have hdeg_le : (q₁ - C c * q₂).degree ≤ ((m - 1 : ℕ) : WithBot ℕ) :=
            (Polynomial.degree_sub_le _ _).trans (max_le hq1.le
              ((Polynomial.degree_mul_le _ _).trans (by
                calc (C c).degree + q₂.degree ≤ 0 + ((m - 1 : ℕ) : WithBot ℕ) :=
                      add_le_add Polynomial.degree_C_le hq2.le
                  _ = ((m - 1 : ℕ) : WithBot ℕ) := zero_add _)))
          refine lt_of_le_of_ne hdeg_le ?_
          intro hdeg_eq'
          have hcoeff0 : (q₁ - C c * q₂).coeff (m - 1) = 0 := by
            have hq1_c : q₁.coeff (m - 1) = q₁.leadingCoeff := by rw [← hq1_nd, Polynomial.coeff_natDegree]
            have hq2_c : q₂.coeff (m - 1) = q₂.leadingCoeff := by rw [← hq2_nd, Polynomial.coeff_natDegree]
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hq1_c, hq2_c]
            dsimp only [c]
            rw [div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hq2_ne), sub_self]
          have hne_sub : q₁ - C c * q₂ ≠ 0 := fun h => by rw [h, Polynomial.degree_zero] at hdeg_eq'; simp at hdeg_eq'
          have hnd_sub : (q₁ - C c * q₂).natDegree = m - 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq'
          exact Polynomial.leadingCoeff_ne_zero.mpr hne_sub (by rw [Polynomial.leadingCoeff, hnd_sub]; exact hcoeff0)
        by_cases hsub0 : q₁ - C c * q₂ = 0
        · rw [hsub0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe N
        · rw [Polynomial.degree_eq_natDegree hsub0] at hsub_lt ⊢
          have hlt' : (q₁ - C c * q₂).natDegree < m - 1 := WithBot.coe_lt_coe.mp hsub_lt
          exact WithBot.coe_lt_coe.mpr (by dsimp; omega)
  | some x y h =>
    set v := heightOneOfXY W h
    have hf_mem : f ∈ HeightOneSpectrum.valuationSubringAtPrime W.toAffine.FunctionField v := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hf
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj v.asIdeal.primeCompl
      (⟨f, hf_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime W.toAffine.FunctionField v)
    have habF : f * algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a := congrArg Subtype.val hab
    have hpol : (W.toAffine.polynomial.eval (C y)).eval x = 0 := h.1
    let e := CoordinateRing.quotientXYIdealEquiv hpol
    set ca : K := e (Ideal.Quotient.mk _ a)
    set cb : K := e (Ideal.Quotient.mk _ b)
    have hcb : cb ≠ 0 := by
      intro h0
      apply hb
      change b ∈ CoordinateRing.XYIdeal W.toAffine x (C y)
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact e.injective (h0.trans (map_zero e).symm)
    refine ⟨ca / cb, ?_⟩
    have hdiff_mem : a - algebraMap K W.toAffine.CoordinateRing (ca / cb) * b ∈ v.asIdeal := by
      change a - algebraMap K W.toAffine.CoordinateRing (ca / cb) * b ∈
        CoordinateRing.XYIdeal W.toAffine x (C y)
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply e.injective
      rw [map_zero, map_sub, map_mul, map_sub, map_mul]
      have hcomm : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (ca / cb))) =
          ca / cb := e.commutes (ca / cb)
      rw [hcomm]
      change ca - (ca / cb) * cb = 0
      rw [div_mul_cancel₀ _ hcb, sub_self]
    have hvb : ptVal W (.some x y h) (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b) = 1 :=
      (v.valuation_eq_one_iff_notMem).mpr hb
    have hbF : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b ≠ 0 :=
      fun h0 => by rw [h0, map_zero] at hvb; exact zero_ne_one hvb
    have hsub_eq : f - algebraMap K W.toAffine.FunctionField (ca / cb) =
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (a - algebraMap K W.toAffine.CoordinateRing (ca / cb) * b) /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b := by
      rw [eq_div_iff hbF, sub_mul, habF, map_sub, map_mul,
        IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing W.toAffine.FunctionField]
    rw [hsub_eq, map_div₀, hvb, div_one]
    exact (v.valuation_lt_one_iff_mem _).mpr hdiff_mem

/-- `XF W` is not in the image of `algebraMap K FunctionField`. -/
lemma XF_notMem_K (c : K) : XF W ≠ algebraMap K W.toAffine.FunctionField c := by
  intro heq
  by_cases hc : c = 0
  · have := valInf_XF W
    rw [heq, hc, map_zero, map_zero] at this
    exact absurd this.symm WithZero.exp_ne_zero
  · have h1 := ptVal_algebraMap_K W .zero hc
    change valInf W _ = 1 at h1
    rw [← heq, valInf_XF W] at h1
    have h2 : (2 : ℤ) = 0 := WithZero.exp_injective (h1.trans WithZero.exp_zero.symm)
    omega

/-- Pullback of a point valuation along any `K`-algebra endomorphism `α : F →ₐ[K] F` is nontrivial. -/
lemma comap_ptVal_nontrivial (α : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (P : W.toAffine.Point) :
    ∃ f : W.toAffine.FunctionField, f ≠ 0 ∧ ptVal W P (α f) ≠ 1 := by
  by_cases h1 : ptVal W P (α (XF W)) = 1
  · obtain ⟨c, hc⟩ := exists_sub_algebraMap_lt_one W P h1.le
    refine ⟨XF W - algebraMap K W.toAffine.FunctionField c, sub_ne_zero.mpr (XF_notMem_K W c), ?_⟩
    rw [map_sub, AlgHom.commutes]
    exact ne_of_lt hc
  · have hX : XF W ≠ 0 := fun h0 => XF_notMem_K W 0 (by rw [h0, map_zero])
    exact ⟨XF W, hX, h1⟩

/-- The image point `φ(P)` and ramification index `e_φ(P) > 0` induced by `α : F →ₐ[K] F`. -/
noncomputable def pullbackData (α : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (P : W.toAffine.Point) : W.toAffine.Point × {e : ℕ // 0 < e} :=
  (existsUnique_ptVal_of_valuation W ((ptVal W P).comap α.toRingHom)
    (fun c hc => by
      change ptVal W P (α (algebraMap K _ c)) = 1
      rw [AlgHom.commutes]
      exact ptVal_algebraMap_K W P hc)
    (comap_ptVal_nontrivial W α P)).choose

noncomputable def pullbackPt (α : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (P : W.toAffine.Point) : W.toAffine.Point :=
  (pullbackData W α P).1

noncomputable def pullbackIdx (α : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (P : W.toAffine.Point) : ℕ :=
  (pullbackData W α P).2.1

lemma pullbackIdx_pos (α : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (P : W.toAffine.Point) : 0 < pullbackIdx W α P :=
  (pullbackData W α P).2.2

lemma ord_pullback (α : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (P : W.toAffine.Point) {f : W.toAffine.FunctionField} (hf : f ≠ 0) :
    ord W P (α f) = (pullbackIdx W α P : ℤ) * ord W (pullbackPt W α P) f := by
  have hspec := (existsUnique_ptVal_of_valuation W ((ptVal W P).comap α.toRingHom)
    (fun c hc => by
      change ptVal W P (α (algebraMap K _ c)) = 1
      rw [AlgHom.commutes]
      exact ptVal_algebraMap_K W P hc)
    (comap_ptVal_nontrivial W α P)).choose_spec.1 f hf
  change WithZero.log (ptVal W P (α f)) =
    (pullbackIdx W α P : ℤ) * WithZero.log (ptVal W (pullbackPt W α P) f) at hspec
  simp only [ord, hspec]
  ring

lemma pullbackData_unique (α : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (P Q : W.toAffine.Point) (e : ℕ) (he : 0 < e)
    (h : ∀ f : W.toAffine.FunctionField, f ≠ 0 → ord W P (α f) = (e : ℤ) * ord W Q f) :
    pullbackPt W α P = Q ∧ pullbackIdx W α P = e := by
  have hu := (existsUnique_ptVal_of_valuation W ((ptVal W P).comap α.toRingHom)
    (fun c hc => by
      change ptVal W P (α (algebraMap K _ c)) = 1
      rw [AlgHom.commutes]
      exact ptVal_algebraMap_K W P hc)
    (comap_ptVal_nontrivial W α P))
  have hlog : ∀ f : W.toAffine.FunctionField, f ≠ 0 →
      WithZero.log (ptVal W P (α f)) = (e : ℤ) * WithZero.log (ptVal W Q f) := fun f hf => by
    have h1 := h f hf
    simp only [ord] at h1
    linarith
  have heq : pullbackData W α P = (Q, ⟨e, he⟩) :=
    hu.unique hu.choose_spec.1 hlog
  exact ⟨congrArg Prod.fst heq, congrArg (fun p => p.2.1) heq⟩

lemma pullback_id (P : W.toAffine.Point) :
    pullbackPt W (AlgHom.id K W.toAffine.FunctionField) P = P ∧
    pullbackIdx W (AlgHom.id K W.toAffine.FunctionField) P = 1 :=
  pullbackData_unique W (AlgHom.id K W.toAffine.FunctionField) P P 1 one_pos
    (fun f _ => by simp)

lemma pullback_comp (β α : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (P : W.toAffine.Point) :
    pullbackPt W (β.comp α) P = pullbackPt W α (pullbackPt W β P) ∧
    pullbackIdx W (β.comp α) P = pullbackIdx W β P * pullbackIdx W α (pullbackPt W β P) := by
  apply pullbackData_unique W (β.comp α) P (pullbackPt W α (pullbackPt W β P))
    (pullbackIdx W β P * pullbackIdx W α (pullbackPt W β P))
    (Nat.mul_pos (pullbackIdx_pos W β P) (pullbackIdx_pos W α _))
  intro f hf
  have hαf : α f ≠ 0 := fun h0 => hf (α.injective (h0.trans (map_zero α).symm))
  rw [AlgHom.comp_apply, ord_pullback W β P hαf, ord_pullback W α (pullbackPt W β P) hf,
    Nat.cast_mul, mul_assoc]

lemma pullbackIdx_of_algEquiv (α : W.toAffine.FunctionField ≃ₐ[K] W.toAffine.FunctionField)
    (P : W.toAffine.Point) :
    pullbackIdx W α.toAlgHom P = 1 := by
  have hcomp := (pullback_comp W α.toAlgHom α.symm.toAlgHom P).2
  have hid : α.toAlgHom.comp α.symm.toAlgHom = AlgHom.id K W.toAffine.FunctionField :=
    AlgEquiv.comp_symm α
  rw [hid, (pullback_id W P).2] at hcomp
  exact Nat.eq_one_of_mul_eq_one_right hcomp.symm

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] in
/-- Negation involution `negInvA` maps `XYIdeal x (C y)` to `XYIdeal x (C (-y))`. -/
lemma negInvA_map_XYIdeal (x y : K) :
    Ideal.map (negInvA W).toRingHom (CoordinateRing.XYIdeal W.toAffine x (C y)) =
      CoordinateRing.XYIdeal W.toAffine x (C (-y)) := by
  rw [CoordinateRing.XYIdeal, CoordinateRing.XYIdeal, Ideal.map_span]
  have hX : negInvA W (CoordinateRing.XClass W.toAffine x) = CoordinateRing.XClass W.toAffine x :=
    (negInvA W).commutes (X - C x)
  have hY : negInvA W (CoordinateRing.YClass W.toAffine (C y)) =
      -CoordinateRing.YClass W.toAffine (C (-y)) := by
    change negInvA W (CoordinateRing.mk W.toAffine Y -
      algebraMap K[X] W.toAffine.CoordinateRing (C y)) =
      -(CoordinateRing.mk W.toAffine Y -
        algebraMap K[X] W.toAffine.CoordinateRing (C (-y)))
    rw [map_sub, negInvA_Y, (negInvA W).commutes, map_neg, map_neg]
    ring
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · change negInvA W (CoordinateRing.XClass W.toAffine x) ∈ _
      rw [hX]
      exact Ideal.subset_span (by simp)
    · change negInvA W (CoordinateRing.YClass W.toAffine (C y)) ∈ _
      rw [hY]
      exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact Ideal.subset_span ⟨CoordinateRing.XClass W.toAffine x, by simp, hX⟩
    · rw [← neg_neg (CoordinateRing.YClass W.toAffine (C (-y)))]
      exact Submodule.neg_mem _ (Ideal.subset_span ⟨CoordinateRing.YClass W.toAffine (C y), by simp, hY⟩)

/-- `negInvF` acts on point valuations by negating the point: `ptVal P (negInvF f) = ptVal (-P) f`. -/
lemma ptVal_negInvF (P : W.toAffine.Point) (f : W.toAffine.FunctionField) :
    ptVal W P (negInvF W f) = ptVal W (-P) f := by
  cases P with
  | zero =>
    change ptVal W Point.zero (negInvF W f) = ptVal W Point.zero f
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) f
    change valInf W (negInvF W (algebraMap _ _ a / algebraMap _ _ b)) =
      valInf W (algebraMap _ _ a / algebraMap _ _ b)
    rw [map_div₀, negInvF_algebraMap, negInvF_algebraMap, map_div₀, map_div₀,
      valInf_algebraMap, valInf_algebraMap, valInf_algebraMap, valInf_algebraMap]
    have hnorm : ∀ c : W.toAffine.CoordinateRing, valInfA W (negInvA W c) = valInfA W c := by
      intro c
      obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq c
      have hneg_c : negInvA W (p • (1 : W.toAffine.CoordinateRing) +
          q • CoordinateRing.mk W.toAffine Y) =
          p • (1 : W.toAffine.CoordinateRing) + (-q) • CoordinateRing.mk W.toAffine Y := by
        rw [map_add, map_smul, map_one, map_smul, negInvA_Y, smul_neg, neg_smul]
      by_cases hc : p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y = 0
      · rw [hc, map_zero]
      · have hnc : negInvA W (p • (1 : W.toAffine.CoordinateRing) +
            q • CoordinateRing.mk W.toAffine Y) ≠ 0 := by
          intro h0; exact hc ((negInvA W).injective (h0.trans (map_zero _).symm))
        simp only [valInfA, if_neg hnc, if_neg hc]
        rw [hneg_c, short_norm, short_norm, neg_sq]
    rw [hnorm, hnorm]
  | some x y h =>
    have hneg_y : W.toAffine.negY x y = -y := by simp [WeierstrassCurve.Affine.negY]
    have hns_neg : W.toAffine.Nonsingular x (-y) := by
      rw [← hneg_y]; exact (nonsingular_neg x y).mpr h
    have hneg_pt : -(Point.some x y h) = Point.some x (-y) hns_neg := by
      change Point.some x (W.toAffine.negY x y) _ = Point.some x (-y) hns_neg
      simp
    rw [hneg_pt]
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) f
    rw [map_div₀, negInvF_algebraMap, negInvF_algebraMap, map_div₀, map_div₀]
    have hint : ∀ c : W.toAffine.CoordinateRing,
        ptVal W (.some x y h) (algebraMap _ _ (negInvA W c)) =
        ptVal W (.some x (-y) hns_neg) (algebraMap _ _ c) := by
      intro c
      by_cases hc0 : c = 0
      · simp [hc0]
      have hnc0 : negInvA W c ≠ 0 := fun h0 => hc0 ((negInvA W).injective (h0.trans (map_zero _).symm))
      change (heightOneOfXY W h).valuation W.toAffine.FunctionField (algebraMap _ _ (negInvA W c)) =
        (heightOneOfXY W hns_neg).valuation W.toAffine.FunctionField (algebraMap _ _ c)
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
      have hle_iff : ∀ n : ℕ,
          (heightOneOfXY W h).intValuation (negInvA W c) ≤ WithZero.exp (-(n : ℤ)) ↔
          (heightOneOfXY W hns_neg).intValuation c ≤ WithZero.exp (-(n : ℤ)) := by
        intro n
        rw [HeightOneSpectrum.intValuation_le_pow_iff_dvd, HeightOneSpectrum.intValuation_le_pow_iff_dvd]
        have hmap_id : Ideal.map (negInvA W).toRingHom ((heightOneOfXY W hns_neg).asIdeal ^ n) =
            (heightOneOfXY W h).asIdeal ^ n := by
          rw [Ideal.map_pow]
          congr 1
          change Ideal.map (negInvA W).toRingHom (CoordinateRing.XYIdeal W.toAffine x (C (-y))) =
            CoordinateRing.XYIdeal W.toAffine x (C y)
          rw [negInvA_map_XYIdeal, neg_neg]
        have hmap_span : Ideal.map (negInvA W).toRingHom (Ideal.span {c}) =
            Ideal.span {negInvA W c} := by
          rw [Ideal.map_span, Set.image_singleton]; rfl
        constructor
        · rintro ⟨J, hJ⟩
          refine ⟨Ideal.map (negInvA W).symm.toRingHom J, ?_⟩
          have h1 := congrArg (Ideal.map (negInvA W).symm.toRingHom) hJ
          rw [← hmap_span, ← hmap_id, Ideal.map_mul, Ideal.map_map, Ideal.map_map] at h1
          have hcomp : (negInvA W).symm.toRingHom.comp (negInvA W).toRingHom = RingHom.id _ :=
            RingHom.ext fun z => (negInvA W).symm_apply_apply z
          rw [hcomp, Ideal.map_id, Ideal.map_id] at h1
          exact h1
        · rintro ⟨J, hJ⟩
          refine ⟨Ideal.map (negInvA W).toRingHom J, ?_⟩
          rw [← hmap_span, ← hmap_id, ← Ideal.map_mul, hJ]
      have hv1 : (heightOneOfXY W h).intValuation (negInvA W c) ≠ 0 :=
        HeightOneSpectrum.intValuation_ne_zero _ _ hnc0
      have hv2 : (heightOneOfXY W hns_neg).intValuation c ≠ 0 :=
        HeightOneSpectrum.intValuation_ne_zero _ _ hc0
      have hle1 : (heightOneOfXY W h).intValuation (negInvA W c) ≤ 1 :=
        HeightOneSpectrum.intValuation_le_one _ _
      have hle2 : (heightOneOfXY W hns_neg).intValuation c ≤ 1 :=
        HeightOneSpectrum.intValuation_le_one _ _
      rw [← WithZero.exp_log hv1] at hle1 hle_iff ⊢
      rw [← WithZero.exp_log hv2] at hle2 hle_iff ⊢
      congr 1
      have hm1 : WithZero.log ((heightOneOfXY W h).intValuation (negInvA W c)) ≤ 0 := by
        rw [← WithZero.exp_zero] at hle1; exact WithZero.exp_le_exp.mp hle1
      have hm2 : WithZero.log ((heightOneOfXY W hns_neg).intValuation c) ≤ 0 := by
        rw [← WithZero.exp_zero] at hle2; exact WithZero.exp_le_exp.mp hle2
      set n1 : ℕ := (-WithZero.log ((heightOneOfXY W h).intValuation (negInvA W c))).toNat
      set n2 : ℕ := (-WithZero.log ((heightOneOfXY W hns_neg).intValuation c)).toNat
      have hn1 : -(n1 : ℤ) = WithZero.log ((heightOneOfXY W h).intValuation (negInvA W c)) := by
        dsimp only [n1]; omega
      have hn2 : -(n2 : ℤ) = WithZero.log ((heightOneOfXY W hns_neg).intValuation c) := by
        dsimp only [n2]; omega
      have h12 : WithZero.log ((heightOneOfXY W hns_neg).intValuation c) ≤ -(n1 : ℤ) :=
        WithZero.exp_le_exp.mp ((hle_iff n1).mp (WithZero.exp_le_exp.mpr hn1.ge))
      have h21 : WithZero.log ((heightOneOfXY W h).intValuation (negInvA W c)) ≤ -(n2 : ℤ) :=
        WithZero.exp_le_exp.mp ((hle_iff n2).mpr (WithZero.exp_le_exp.mpr hn2.ge))
      omega
    rw [hint a, hint b]

lemma ord_negInvF (P : W.toAffine.Point) (f : W.toAffine.FunctionField) :
    ord W P (negInvF W f) = ord W (-P) f := by
  simp only [ord, ptVal_negInvF]

/-- Only finitely many points have nonzero order for any nonzero `a : CoordinateRing`. -/
lemma finite_support_ord_coord {a : W.toAffine.CoordinateRing} (ha : a ≠ 0) :
    (Function.support (fun P : W.toAffine.Point =>
      ord W P (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a))).Finite := by
  classical
  set N : K[X] := Algebra.norm K[X] a
  have hN : N ≠ 0 := norm_ne_zero_of_ne_zero W ha
  have hsub : Function.support (fun P : W.toAffine.Point =>
      ord W P (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a)) ⊆
      {(0 : W.toAffine.Point)} ∪
      ⋃ x ∈ (N.roots.toFinset : Set K),
        {P : W.toAffine.Point | ∃ y h, P = Point.some x y h} := by
    intro P hP
    simp only [Function.mem_support] at hP
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      right
      simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hN,
        Set.mem_ofPred_eq]
      refine ⟨x, ?_, y, h, rfl⟩
      have hmem : a ∈ (heightOneOfXY W h).asIdeal := by
        by_contra hnot
        have hv1 : ptVal W (.some x y h)
            (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a) = 1 :=
          (heightOneOfXY W h).valuation_eq_one_iff_notMem.mpr hnot
        apply hP
        simp [ord, hv1, WithZero.log_one]
      have hnorm_mem : algebraMap K[X] W.toAffine.CoordinateRing N ∈ (heightOneOfXY W h).asIdeal := by
        obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
        have hmc : (p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y) *
            (p • (1 : W.toAffine.CoordinateRing) - q • CoordinateRing.mk W.toAffine Y) =
            algebraMap K[X] W.toAffine.CoordinateRing N := by
          dsimp only [N]
          rw [short_norm, short_mul_conj]
        rw [← hmc]
        exact Ideal.mul_mem_right _ _ hmem
      have hpol : (W.toAffine.polynomial.eval (C y)).eval x = 0 := h.1
      let e := CoordinateRing.quotientXYIdealEquiv hpol
      have hdiff : algebraMap K[X] W.toAffine.CoordinateRing N -
          algebraMap K W.toAffine.CoordinateRing (N.eval x) ∈ (heightOneOfXY W h).asIdeal := by
        have hroot' : (N - C (N.eval x)).IsRoot x := by simp [Polynomial.IsRoot]
        obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot'
        rw [IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing,
          Polynomial.algebraMap_eq, ← map_sub, hr, map_mul]
        refine Ideal.mul_mem_right _ _ ?_
        change CoordinateRing.XClass W.toAffine x ∈ CoordinateRing.XYIdeal W.toAffine x (C y)
        exact Ideal.subset_span (by simp)
      have hev_mem : algebraMap K W.toAffine.CoordinateRing (N.eval x) ∈ (heightOneOfXY W h).asIdeal := by
        have : algebraMap K W.toAffine.CoordinateRing (N.eval x) =
            algebraMap K[X] W.toAffine.CoordinateRing N -
            (algebraMap K[X] W.toAffine.CoordinateRing N -
              algebraMap K W.toAffine.CoordinateRing (N.eval x)) := by ring
        rw [this]
        exact Ideal.sub_mem _ hnorm_mem hdiff
      have h0 : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (N.eval x))) = 0 := by
        change algebraMap K W.toAffine.CoordinateRing (N.eval x) ∈
          CoordinateRing.XYIdeal W.toAffine x (C y) at hev_mem
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hev_mem, map_zero]
      have hcomm : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (N.eval x))) =
          N.eval x := e.commutes (N.eval x)
      exact hcomm.symm.trans h0
  refine Set.Finite.subset ?_ hsub
  refine (Set.finite_singleton _).union ?_
  refine (Finset.finite_toSet _).biUnion ?_
  intro x _
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + W.a₄ * x + W.a₆) (by norm_num : 0 < 2)
  have heq₀ : W.toAffine.Equation x y₀ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [short_a₁, short_a₂, short_a₃, zero_mul, add_zero]
    exact hy₀
  have hns₀ : W.toAffine.Nonsingular x y₀ := equation_iff_nonsingular.mp heq₀
  have hns₀' : W.toAffine.Nonsingular x (-y₀) := by
    have : W.toAffine.negY x y₀ = -y₀ := by simp [WeierstrassCurve.Affine.negY]
    rw [← this]; exact (nonsingular_neg x y₀).mpr hns₀
  refine Set.Finite.subset (Set.toFinite ({Point.some x y₀ hns₀, Point.some x (-y₀) hns₀'} : Set _)) ?_
  rintro P ⟨y, h, rfl⟩
  have heq : y ^ 2 = y₀ ^ 2 := by
    have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
    simp only [short_a₁, short_a₂, short_a₃, zero_mul, add_zero] at h1
    rw [h1, hy₀]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Only finitely many points have nonzero order for any nonzero `f : FunctionField`. -/
lemma finite_support_ord {f : W.toAffine.FunctionField} (hf : f ≠ 0) :
    (Function.support (fun P : W.toAffine.Point => ord W P f)).Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) f
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbF : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have haF : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a ≠ 0 :=
    fun h0 => hf (by rw [h0, zero_div])
  have ha0 : a ≠ 0 := fun h0 => haF (by rw [h0, map_zero])
  refine Set.Finite.subset ((finite_support_ord_coord W ha0).union (finite_support_ord_coord W hb0)) ?_
  intro P hP
  simp only [Function.mem_support, ord_div W P haF hbF] at hP
  simp only [Set.mem_union, Function.mem_support]
  by_contra h
  push Not at h
  exact hP (by rw [h.1, h.2, sub_self])

/-- At an affine point `(x, y)` with `x ≠ x₀`, `ord_P(X - x₀) = 0`. -/
lemma ord_affine_X_sub_eq_zero_of_ne {x y x₀ : K} (h : W.toAffine.Nonsingular x y) (hne : x ≠ x₀) :
    ord W (.some x y h) (XF W - algebraMap K _ x₀) = 0 := by
  have hX_eq : XF W - algebraMap K _ x₀ =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.XClass W.toAffine x₀) := by
    rw [← XA_sub_C, map_sub, XF, IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing]
  rw [hX_eq]
  have hnotMem : CoordinateRing.XClass W.toAffine x₀ ∉ (heightOneOfXY W h).asIdeal := by
    intro hmem
    have hpol : (W.toAffine.polynomial.eval (C y)).eval x = 0 := h.1
    let e := CoordinateRing.quotientXYIdealEquiv hpol
    have hdiff : CoordinateRing.XClass W.toAffine x - CoordinateRing.XClass W.toAffine x₀ =
        algebraMap K W.toAffine.CoordinateRing (x₀ - x) := by
      rw [← XA_sub_C, ← XA_sub_C, map_sub]; ring
    have hmem_c : algebraMap K W.toAffine.CoordinateRing (x₀ - x) ∈ (heightOneOfXY W h).asIdeal := by
      rw [← hdiff]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) hmem
    have h0 : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (x₀ - x))) = 0 := by
      change algebraMap K W.toAffine.CoordinateRing (x₀ - x) ∈
        CoordinateRing.XYIdeal W.toAffine x (C y) at hmem_c
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem_c, map_zero]
    have hcomm : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (x₀ - x))) =
        x₀ - x := e.commutes (x₀ - x)
    exact hne (sub_eq_zero.mp (hcomm.symm.trans h0)).symm
  have hv1 : ptVal W (.some x y h)
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.XClass W.toAffine x₀)) = 1 :=
    (heightOneOfXY W h).valuation_eq_one_iff_notMem.mpr hnotMem
  simp [ord, hv1, WithZero.log_one]

/-- Sum of orders of `X - x₀` over all points of `W` is `0`. -/
lemma finsum_ord_X_sub (x₀ : K) :
    ∑ᶠ P : W.toAffine.Point, ord W P (XF W - algebraMap K _ x₀) = 0 := by
  classical
  have hord0 : ord W 0 (XF W - algebraMap K _ x₀) = -2 := by
    by_cases hx0 : x₀ = 0
    · rw [hx0, map_zero, sub_zero]
      change -WithZero.log (valInf W (XF W)) = -2
      rw [valInf_XF W, WithZero.log_exp]
    · have hXne : XF W ≠ 0 := fun h0 => XF_notMem_K W 0 (by rw [h0, map_zero])
      have hcne : -algebraMap K W.toAffine.FunctionField x₀ ≠ 0 :=
        neg_ne_zero.mpr (by simpa using (FaithfulSMul.algebraMap_injective K W.toAffine.FunctionField).ne hx0)
      have hordX : ord W 0 (XF W) = -2 := by
        change -WithZero.log (valInf W (XF W)) = -2
        rw [valInf_XF W, WithZero.log_exp]
      have hordc : ord W 0 (-algebraMap K W.toAffine.FunctionField x₀) = 0 := by
        rw [← map_neg]
        exact ord_algebraMap_K W 0 (neg_ne_zero.mpr hx0)
      rw [sub_eq_add_neg, (ord_add_eq_left_of_lt W 0 hXne hcne (by omega)).2, hordX]
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq (x₀ ^ 3 + W.a₄ * x₀ + W.a₆) (by norm_num : 0 < 2)
  have heq₀ : W.toAffine.Equation x₀ y₀ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [short_a₁, short_a₂, short_a₃, zero_mul, add_zero]
    exact hy₀
  have hns₀ : W.toAffine.Nonsingular x₀ y₀ := equation_iff_nonsingular.mp heq₀
  by_cases hy : y₀ = 0
  · subst hy
    set P₀ : W.toAffine.Point := Point.some x₀ 0 hns₀
    have hP0_ne : (0 : W.toAffine.Point) ≠ P₀ := by simp [P₀]
    have hsupp : Function.support (fun P : W.toAffine.Point => ord W P (XF W - algebraMap K _ x₀)) ⊆
        ({0, P₀} : Finset W.toAffine.Point) := by
      intro P hP
      simp only [Function.mem_support] at hP
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      cases P with
      | zero => exact Or.inl rfl
      | some x y h =>
        right
        by_cases hx : x = x₀
        · subst hx
          have hy' : y = 0 := by
            have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
            simp only [short_a₁, short_a₂, short_a₃, zero_mul, add_zero] at h1
            have : y ^ 2 = 0 := by rw [h1, ← hy₀, zero_pow two_ne_zero]
            exact sq_eq_zero_iff.mp this
          subst hy'
          rfl
        · exact absurd (ord_affine_X_sub_eq_zero_of_ne W h hx) hP
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair hP0_ne, hord0]
    have hordP0 : ord W P₀ (XF W - algebraMap K _ x₀) = 2 := by
      simp only [ord, P₀, (ptVal_Y_of_y_eq_zero W hns₀).1, WithZero.log_exp, neg_neg]
    rw [hordP0]; ring
  · have hns₀' : W.toAffine.Nonsingular x₀ (-y₀) := by
      have : W.toAffine.negY x₀ y₀ = -y₀ := by simp [WeierstrassCurve.Affine.negY]
      rw [← this]; exact (nonsingular_neg x₀ y₀).mpr hns₀
    set P₁ : W.toAffine.Point := Point.some x₀ y₀ hns₀
    set P₂ : W.toAffine.Point := Point.some x₀ (-y₀) hns₀'
    have h01 : (0 : W.toAffine.Point) ≠ P₁ := by simp [P₁]
    have h02 : (0 : W.toAffine.Point) ≠ P₂ := by simp [P₂]
    have h12 : P₁ ≠ P₂ := by
      intro h
      have h2y : y₀ = -y₀ := by injection h
      have : (2 : K) * y₀ = 0 := by linear_combination h2y
      exact hy ((mul_eq_zero.mp this).resolve_left two_ne_zero)
    have hsupp : Function.support (fun P : W.toAffine.Point => ord W P (XF W - algebraMap K _ x₀)) ⊆
        ({0, P₁, P₂} : Finset W.toAffine.Point) := by
      intro P hP
      simp only [Function.mem_support] at hP
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      cases P with
      | zero => exact Or.inl rfl
      | some x y h =>
        right
        by_cases hx : x = x₀
        · subst hx
          have hy' : y ^ 2 = y₀ ^ 2 := by
            have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
            simp only [short_a₁, short_a₂, short_a₃, zero_mul, add_zero] at h1
            rw [h1, hy₀]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy' with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact absurd (ord_affine_X_sub_eq_zero_of_ne W h hx) hP
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hnotmem1 : (0 : W.toAffine.Point) ∉ ({P₁, P₂} : Finset W.toAffine.Point) := by
      simp [h01, h02]
    rw [Finset.sum_insert hnotmem1, Finset.sum_pair h12, hord0]
    have hord1 : ord W P₁ (XF W - algebraMap K _ x₀) = 1 := by
      simp only [ord, P₁, ptVal_X_sub_of_y_ne_zero W hns₀ hy, WithZero.log_exp, neg_neg]
    have hord2 : ord W P₂ (XF W - algebraMap K _ x₀) = 1 := by
      simp only [ord, P₂, ptVal_X_sub_of_y_ne_zero W hns₀' (neg_ne_zero.mpr hy), WithZero.log_exp,
        neg_neg]
    rw [hord1, hord2]; ring

lemma finsum_ord_mul {f g : W.toAffine.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    (∑ᶠ P : W.toAffine.Point, ord W P (f * g)) =
      (∑ᶠ P : W.toAffine.Point, ord W P f) + (∑ᶠ P : W.toAffine.Point, ord W P g) := by
  have heq : (fun P : W.toAffine.Point => ord W P (f * g)) =
      (fun P => ord W P f + ord W P g) := funext (fun P => ord_mul W P hf hg)
  rw [heq]
  exact finsum_add_distrib (finite_support_ord W hf) (finite_support_ord W hg)

lemma finsum_ord_poly (p : K[X]) (hp : p ≠ 0) :
    ∑ᶠ P : W.toAffine.Point, ord W P (algebraMap K[X] W.toAffine.FunctionField p) = 0 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases hd0 : d = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (hn.trans hd0)
      have hc : c ≠ 0 := fun h0 => hp (by rw [h0, map_zero])
      have hmap : algebraMap K[X] W.toAffine.FunctionField (C c) =
          algebraMap K W.toAffine.FunctionField c := by
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X] W.toAffine.FunctionField]
      rw [hmap]
      simp [ord_algebraMap_K W _ hc]
    · have hdeg : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp, hn]
        exact fun h => hd0 (WithBot.coe_inj.mp h)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq0 : q ≠ 0 := fun h0 => hp (by rw [hq, h0, mul_zero])
      have hXr0 : (X - C r : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hinj : Function.Injective (algebraMap K[X] W.toAffine.FunctionField) := by
        rw [IsScalarTower.algebraMap_eq K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
        exact (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField).comp
          (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing)
      have hq_deg : q.natDegree < d := by
        rw [← hn, hq, Polynomial.natDegree_mul hXr0 hq0, Polynomial.natDegree_X_sub_C]
        omega
      rw [hq, map_mul, finsum_ord_mul W (by simpa using hinj.ne hXr0) (by simpa using hinj.ne hq0)]
      have hX_map : algebraMap K[X] W.toAffine.FunctionField (X - C r) =
          XF W - algebraMap K W.toAffine.FunctionField r := by
        rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
        change algebraMap _ _ (CoordinateRing.XClass W.toAffine r) = _
        rw [← XA_sub_C, map_sub, XF, ← IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing]
      rw [hX_map, finsum_ord_X_sub W r, ih q.natDegree hq_deg q hq0 rfl, add_zero]

/-- For every nonzero rational function `f` on `W`, the sum of orders `∑_P ord_P(f)` is `0`. -/
lemma finsum_ord_eq_zero {f : W.toAffine.FunctionField} (hf : f ≠ 0) :
    ∑ᶠ P : W.toAffine.Point, ord W P f = 0 := by
  have hcoord : ∀ a : W.toAffine.CoordinateRing, a ≠ 0 →
      ∑ᶠ P : W.toAffine.Point,
        ord W P (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a) = 0 := by
    intro a ha
    set fA := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a
    have hfA : fA ≠ 0 := by
      simpa [fA] using (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField).ne ha
    have hnfA : negInvF W fA ≠ 0 :=
      fun h0 => hfA ((negInvF W).injective (h0.trans (map_zero _).symm))
    have hprod : fA * negInvF W fA =
        algebraMap K[X] W.toAffine.FunctionField (Algebra.norm K[X] a) := by
      dsimp only [fA]
      rw [negInvF_algebraMap, ← map_mul,
        IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
      congr 1
      obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
      rw [short_norm, ← short_mul_conj]
      congr 1
      rw [map_add, map_smul, map_one, map_smul, negInvA_Y, smul_neg, ← sub_eq_add_neg]
    have hsum0 : (∑ᶠ P : W.toAffine.Point, ord W P fA) +
        (∑ᶠ P : W.toAffine.Point, ord W P (negInvF W fA)) = 0 := by
      rw [← finsum_ord_mul W hfA hnfA, hprod]
      exact finsum_ord_poly W _ (norm_ne_zero_of_ne_zero W ha)
    have hneg_eq : (∑ᶠ P : W.toAffine.Point, ord W P (negInvF W fA)) =
        ∑ᶠ P : W.toAffine.Point, ord W P fA := by
      have h1 : (fun P : W.toAffine.Point => ord W P (negInvF W fA)) =
          (fun P => ord W (-P) fA) := funext (fun P => ord_negInvF W P fA)
      rw [h1]
      exact finsum_comp_equiv (Equiv.neg W.toAffine.Point) (f := fun P => ord W P fA)
    linarith
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) f
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbF : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have haF : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a ≠ 0 :=
    fun h0 => hf (by rw [h0, zero_div])
  have ha0 : a ≠ 0 := fun h0 => haF (by rw [h0, map_zero])
  have hmul := finsum_ord_mul W hf hbF
  rw [div_mul_cancel₀ _ hbF, hcoord a ha0, hcoord b hb0] at hmul
  linarith

/-- Order at infinity of a polynomial `p(X)` is `-2 * p.natDegree`. -/
lemma ord_zero_poly (p : K[X]) (hp : p ≠ 0) :
    ord W 0 (algebraMap K[X] W.toAffine.FunctionField p) = -2 * (p.natDegree : ℤ) := by
  have hpA : algebraMap K[X] W.toAffine.CoordinateRing p ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing).ne hp
  change -WithZero.log (valInf W (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
    (algebraMap K[X] W.toAffine.CoordinateRing p))) = _
  rw [valInf_algebraMap]
  simp only [valInfA, if_neg hpA]
  have hp_smul : algebraMap K[X] W.toAffine.CoordinateRing p =
      p • (1 : W.toAffine.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W.toAffine Y := by
    simp [Algebra.smul_def]
  rw [hp_smul, short_norm, zero_pow two_ne_zero, zero_mul, sub_zero,
    Polynomial.natDegree_pow, WithZero.log_exp]
  push_cast
  ring

/-- Sum of orders of `p(X)` over all affine points is `2 * p.natDegree`. -/
lemma finsum_ord_affine_poly [DecidableEq K] (p : K[X]) (hp : p ≠ 0) :
    ∑ᶠ P : W.toAffine.Point,
      (if P = 0 then (0 : ℤ) else ord W P (algebraMap K[X] W.toAffine.FunctionField p)) =
      2 * (p.natDegree : ℤ) := by
  classical
  have hinj : Function.Injective (algebraMap K[X] W.toAffine.FunctionField) := by
    rw [IsScalarTower.algebraMap_eq K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
    exact (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField).comp
      (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing)
  have hpF : algebraMap K[X] W.toAffine.FunctionField p ≠ 0 := by simpa using hinj.ne hp
  have hsplit : (fun P : W.toAffine.Point => ord W P (algebraMap K[X] W.toAffine.FunctionField p)) =
      (fun P => (if P = 0 then ord W 0 (algebraMap K[X] W.toAffine.FunctionField p) else 0) +
        (if P = 0 then 0 else ord W P (algebraMap K[X] W.toAffine.FunctionField p))) := by
    ext P; split_ifs with h <;> simp [h]
  have hfin1 : (Function.support (fun P : W.toAffine.Point =>
      if P = 0 then ord W 0 (algebraMap K[X] W.toAffine.FunctionField p) else 0)).Finite :=
    Set.Finite.subset (Set.finite_singleton 0) (fun P hP => by
      simp only [Function.mem_support] at hP
      by_contra hne
      exact hP (if_neg hne))
  have hfin2 : (Function.support (fun P : W.toAffine.Point =>
      if P = 0 then (0 : ℤ) else ord W P (algebraMap K[X] W.toAffine.FunctionField p))).Finite :=
    Set.Finite.subset (finite_support_ord W hpF) (fun P hP => by
      simp only [Function.mem_support] at hP ⊢
      split_ifs at hP with h
      · exact absurd rfl hP
      · exact hP)
  have htot := finsum_ord_poly W p hp
  rw [hsplit, finsum_add_distrib hfin1 hfin2, finsum_eq_single _ 0 (fun P hP => if_neg hP),
    if_pos rfl, ord_zero_poly W p hp] at htot
  linarith

end Valuations

-- Module 3a: Generic point, endomorphisms, and translations

section EndomorphismsAndTranslations

open scoped Classical
open IsDedekindDomain

variable {K : Type*} [Field K] (W : WeierstrassCurve K)
variable [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF]

/-- Base change of an elliptic curve to a field extension is elliptic. -/
instance instIsEllipticBaseChange (L : Type*) [Field L] [Algebra K L] :
    (W.baseChange L).IsElliptic :=
  ⟨by
    change IsUnit (W.map (algebraMap K L)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact W.isUnit_Δ.map (algebraMap K L)⟩

/-- Base change of a short Weierstrass curve is short. -/
instance instIsShortNFBaseChange (L : Type*) [Field L] [Algebra K L] :
    (W.baseChange L).IsShortNF where
  a₁ := by change algebraMap K L W.a₁ = 0; rw [short_a₁, map_zero]
  a₂ := by change algebraMap K L W.a₂ = 0; rw [short_a₂, map_zero]
  a₃ := by change algebraMap K L W.a₃ = 0; rw [short_a₃, map_zero]

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] in
lemma equation_P_gen :
    (W.toAffine.baseChange W.toAffine.FunctionField).Equation (XF W) (YF W) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  have ha1 : (W.toAffine.baseChange W.toAffine.FunctionField).a₁ = 0 := by
    change algebraMap K _ W.a₁ = 0; rw [short_a₁, map_zero]
  have ha2 : (W.toAffine.baseChange W.toAffine.FunctionField).a₂ = 0 := by
    change algebraMap K _ W.a₂ = 0; rw [short_a₂, map_zero]
  have ha3 : (W.toAffine.baseChange W.toAffine.FunctionField).a₃ = 0 := by
    change algebraMap K _ W.a₃ = 0; rw [short_a₃, map_zero]
  rw [ha1, ha2, ha3]
  simp only [zero_mul, add_zero]
  exact YF_sq W

omit [CharZero K] [IsAlgClosed K] in
lemma nonsingular_P_gen :
    (W.toAffine.baseChange W.toAffine.FunctionField).Nonsingular (XF W) (YF W) := by
  have : (W.baseChange W.toAffine.FunctionField).IsElliptic :=
    instIsEllipticBaseChange W W.toAffine.FunctionField
  exact equation_iff_nonsingular.mp (equation_P_gen W)

/-- The generic point `(X, Y)` on `W` over `W.toAffine.FunctionField`. -/
noncomputable def P_gen : (W.toAffine.baseChange W.toAffine.FunctionField).Point :=
  Point.some (XF W) (YF W) (nonsingular_P_gen W)

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF] in
/-- Two `K`-algebra endomorphisms of `FunctionField` agreeing on `XF` and `YF` are equal. -/
lemma endOfPoint_ext {α β : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField}
    (hX : α (XF W) = β (XF W)) (hY : α (YF W) = β (YF W)) : α = β := by
  have hKX : ∀ p : K[X], α (algebraMap K[X] W.toAffine.FunctionField p) =
      β (algebraMap K[X] W.toAffine.FunctionField p) := by
    have hcomp : α.comp (IsScalarTower.toAlgHom K K[X] W.toAffine.FunctionField) =
        β.comp (IsScalarTower.toAlgHom K K[X] W.toAffine.FunctionField) := by
      apply Polynomial.algHom_ext
      change α (algebraMap K[X] W.toAffine.FunctionField X) =
        β (algebraMap K[X] W.toAffine.FunctionField X)
      have hX_eq : algebraMap K[X] W.toAffine.FunctionField X = XF W := by
        rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
        rfl
      rw [hX_eq, hX]
    intro p
    exact AlgHom.congr_fun hcomp p
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext (A := W.toAffine.CoordinateRing)
  intro a
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  change α (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField _) =
    β (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField _)
  have ha_eq : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (p • (1 : W.toAffine.CoordinateRing) + q • CoordinateRing.mk W.toAffine Y) =
      algebraMap K[X] W.toAffine.FunctionField p +
        algebraMap K[X] W.toAffine.FunctionField q * YF W := by
    rw [map_add, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul,
      ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
    rfl
  rw [ha_eq, map_add, map_mul, map_add, map_mul, hKX p, hKX q, hY]

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] in
lemma coordHomOfPoint_zero (xQ yQ : W.toAffine.FunctionField)
    (heq : yQ ^ 2 = xQ ^ 3 + algebraMap K _ W.a₄ * xQ + algebraMap K _ W.a₆) :
    eval₂ (Polynomial.aeval xQ).toRingHom yQ W.toAffine.polynomial = 0 := by
  have hpoly : W.toAffine.polynomial = Y ^ 2 - C (cubicPoly W) := by
    simp only [WeierstrassCurve.Affine.polynomial, cubicPoly, short_a₁, short_a₂, short_a₃,
      map_zero, zero_mul, add_zero]
  conv_lhs => arg 3; rw [hpoly]
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  change yQ ^ 2 - Polynomial.aeval xQ (X ^ 3 + C W.a₄ * X + C W.a₆) = 0
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
  rw [heq, sub_self]

/-- Helper `CoordinateRing →ₐ[K] FunctionField` induced by an affine `F`-point `(xQ, yQ)`. -/
noncomputable def coordHomOfPoint (xQ yQ : W.toAffine.FunctionField)
    (heq : yQ ^ 2 = xQ ^ 3 + algebraMap K _ W.a₄ * xQ + algebraMap K _ W.a₆) :
    W.toAffine.CoordinateRing →ₐ[K] W.toAffine.FunctionField :=
  { toRingHom := AdjoinRoot.lift (Polynomial.aeval xQ).toRingHom yQ (coordHomOfPoint_zero W xQ yQ heq)
    commutes' := fun c => by
      change AdjoinRoot.lift (f := W.toAffine.polynomial) (Polynomial.aeval xQ).toRingHom yQ
        (coordHomOfPoint_zero W xQ yQ heq)
        (AdjoinRoot.of W.toAffine.polynomial (C c)) = algebraMap K _ c
      rw [AdjoinRoot.lift_of]
      change Polynomial.aeval xQ (C c) = algebraMap K _ c
      exact Polynomial.aeval_C xQ c }

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] in
lemma coordHomOfPoint_XA (xQ yQ : W.toAffine.FunctionField)
    (heq : yQ ^ 2 = xQ ^ 3 + algebraMap K _ W.a₄ * xQ + algebraMap K _ W.a₆) :
    coordHomOfPoint W xQ yQ heq (XA W) = xQ := by
  change AdjoinRoot.lift (f := W.toAffine.polynomial) (Polynomial.aeval xQ).toRingHom yQ
    (coordHomOfPoint_zero W xQ yQ heq)
    (AdjoinRoot.of W.toAffine.polynomial X) = xQ
  rw [AdjoinRoot.lift_of]
  change Polynomial.aeval xQ X = xQ
  exact Polynomial.aeval_X xQ

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] in
lemma coordHomOfPoint_YA (xQ yQ : W.toAffine.FunctionField)
    (heq : yQ ^ 2 = xQ ^ 3 + algebraMap K _ W.a₄ * xQ + algebraMap K _ W.a₆) :
    coordHomOfPoint W xQ yQ heq (YA W) = yQ := by
  change AdjoinRoot.lift (f := W.toAffine.polynomial) (Polynomial.aeval xQ).toRingHom yQ
    (coordHomOfPoint_zero W xQ yQ heq)
    (AdjoinRoot.root W.toAffine.polynomial) = yQ
  exact AdjoinRoot.lift_root _

omit [CharZero K] in
lemma coordHomOfPoint_injective (xQ yQ : W.toAffine.FunctionField)
    (heq : yQ ^ 2 = xQ ^ 3 + algebraMap K _ W.a₄ * xQ + algebraMap K _ W.a₆)
    (hxQ : ∀ c : K, xQ ≠ algebraMap K W.toAffine.FunctionField c) :
    Function.Injective (coordHomOfPoint W xQ yQ heq : W.toAffine.CoordinateRing →+* W.toAffine.FunctionField) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hne
  have hprime : (RingHom.ker (coordHomOfPoint W xQ yQ heq : W.toAffine.CoordinateRing →+*
      W.toAffine.FunctionField)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨⟨⟨x₀, y₀⟩, _⟩, hker_eq, _⟩ := existsUnique_xy_of_prime W _ hne
  have hmem : CoordinateRing.XClass W.toAffine x₀ ∈
      RingHom.ker (coordHomOfPoint W xQ yQ heq : W.toAffine.CoordinateRing →+* W.toAffine.FunctionField) := by
    rw [hker_eq]
    exact Ideal.subset_span (by simp)
  rw [RingHom.mem_ker, ← XA_sub_C] at hmem
  change coordHomOfPoint W xQ yQ heq (XA W - algebraMap K _ x₀) = 0 at hmem
  rw [map_sub, coordHomOfPoint_XA, AlgHom.commutes] at hmem
  exact hxQ x₀ (sub_eq_zero.mp hmem)

/-- Construct a `K`-algebra endomorphism `F →ₐ[K] F` sending `XF ↦ xQ, YF ↦ yQ` from a nonconstant
affine `F`-point `(xQ, yQ)`. -/
noncomputable def endOfPoint (xQ yQ : W.toAffine.FunctionField)
    (heq : yQ ^ 2 = xQ ^ 3 + algebraMap K _ W.a₄ * xQ + algebraMap K _ W.a₆)
    (hxQ : ∀ c : K, xQ ≠ algebraMap K W.toAffine.FunctionField c) :
    W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField :=
  IsFractionRing.liftAlgHom (g := coordHomOfPoint W xQ yQ heq)
    (coordHomOfPoint_injective W xQ yQ heq hxQ)

omit [CharZero K] in
lemma endOfPoint_XF (xQ yQ : W.toAffine.FunctionField)
    (heq : yQ ^ 2 = xQ ^ 3 + algebraMap K _ W.a₄ * xQ + algebraMap K _ W.a₆)
    (hxQ : ∀ c : K, xQ ≠ algebraMap K W.toAffine.FunctionField c) :
    endOfPoint W xQ yQ heq hxQ (XF W) = xQ :=
  (IsFractionRing.lift_algebraMap (coordHomOfPoint_injective W xQ yQ heq hxQ) (XA W)).trans
    (coordHomOfPoint_XA W xQ yQ heq)

omit [CharZero K] in
lemma endOfPoint_YF (xQ yQ : W.toAffine.FunctionField)
    (heq : yQ ^ 2 = xQ ^ 3 + algebraMap K _ W.a₄ * xQ + algebraMap K _ W.a₆)
    (hxQ : ∀ c : K, xQ ≠ algebraMap K W.toAffine.FunctionField c) :
    endOfPoint W xQ yQ heq hxQ (YF W) = yQ :=
  (IsFractionRing.lift_algebraMap (coordHomOfPoint_injective W xQ yQ heq hxQ) (YA W)).trans
    (coordHomOfPoint_YA W xQ yQ heq)

omit [CharZero K] [IsAlgClosed K] in
omit [CharZero K] [IsAlgClosed K] in
/-- Equality of two `K`-endomorphisms from equality of their action on `P_gen`. -/
lemma endOfPoint_ext_of_map_P_gen {α β : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField}
    (h : Point.map α (P_gen W) = Point.map β (P_gen W)) : α = β := by
  simp only [P_gen, Point.map_some, Point.some.injEq] at h
  exact endOfPoint_ext W h.1 h.2

/-- Embed a `K`-point of `W` into `W(F)` via `algebraMap K F`. -/
noncomputable def ptToF :
    W.toAffine.Point →+ (W.toAffine.baseChange W.toAffine.FunctionField).Point :=
  Point.baseChange (W' := W.toAffine) K W.toAffine.FunctionField

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF] in
lemma point_map_ptToF (α : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)
    (S : W.toAffine.Point) :
    Point.map (W' := W.toAffine) α (ptToF W S) = ptToF W S :=
  Point.map_baseChange (W' := W.toAffine) α S

/-- Coordinates of `P_gen + ptToF S` for an affine point `S = (a, b)`, and proof that
`ord (-S) x' = -2` (giving both `x' ∉ K` and `pullbackPt (transHom S) (-S) = 0`). -/
lemma trans_affine_coords {a b : K} (hS : W.toAffine.Nonsingular a b) :
    let aF := algebraMap K W.toAffine.FunctionField a
    let bF := algebraMap K W.toAffine.FunctionField b
    let ℓ := (YF W - bF) / (XF W - aF)
    let x' := ℓ ^ 2 - XF W - aF
    let y' := -(ℓ * (x' - XF W) + YF W)
    (∃ h' : (W.toAffine.baseChange W.toAffine.FunctionField).Nonsingular x' y',
      P_gen W + ptToF W (Point.some a b hS) =
        Point.some x' y' h') ∧
    y' ^ 2 = x' ^ 3 + algebraMap K _ W.a₄ * x' + algebraMap K _ W.a₆ ∧
    ord W (-Point.some a b hS) x' = -2 ∧
    (∀ c : K, x' ≠ algebraMap K W.toAffine.FunctionField c) := by
  intro aF bF ℓ x' y'
  have hxne : XF W ≠ aF := XF_notMem_K W a
  have hS_F : (W.toAffine.baseChange W.toAffine.FunctionField).Nonsingular aF bF :=
    (W.toAffine.baseChange_nonsingular (Algebra.ofId K W.toAffine.FunctionField).injective a b).mpr hS
  have hadd := Point.add_of_X_ne (h₁ := nonsingular_P_gen W) (h₂ := hS_F) hxne
  have ha1 : (W.toAffine.baseChange W.toAffine.FunctionField).a₁ = 0 := by
    change algebraMap K _ W.a₁ = 0; rw [short_a₁, map_zero]
  have ha2 : (W.toAffine.baseChange W.toAffine.FunctionField).a₂ = 0 := by
    change algebraMap K _ W.a₂ = 0; rw [short_a₂, map_zero]
  have ha3 : (W.toAffine.baseChange W.toAffine.FunctionField).a₃ = 0 := by
    change algebraMap K _ W.a₃ = 0; rw [short_a₃, map_zero]
  have hslope : (W.toAffine.baseChange W.toAffine.FunctionField).slope (XF W) aF (YF W) bF = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxne]
  have haddX : (W.toAffine.baseChange W.toAffine.FunctionField).addX (XF W) aF ℓ = x' := by
    simp only [WeierstrassCurve.Affine.addX, ha1, ha2, zero_mul, add_zero, sub_zero, x']
  have haddY : (W.toAffine.baseChange W.toAffine.FunctionField).addY (XF W) aF (YF W) ℓ = y' := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, haddX, ha1, ha3]
    simp only [zero_mul, sub_zero, y']
  have hns' : (W.toAffine.baseChange W.toAffine.FunctionField).Nonsingular x' y' := by
    rw [← haddX, ← haddY, ← hslope]
    exact nonsingular_add (nonsingular_P_gen W) hS_F (fun h => hxne h.1)
  have hpt : P_gen W + ptToF W (Point.some a b hS) =
      Point.some x' y' hns' := by
    change Point.some (XF W) (YF W) (nonsingular_P_gen W) +
      Point.some aF bF hS_F = Point.some x' y' hns'
    simpa only [hslope, haddX, haddY] using hadd
  have heq' : y' ^ 2 = x' ^ 3 + algebraMap K _ W.a₄ * x' + algebraMap K _ W.a₆ := by
    have h1 := (WeierstrassCurve.Affine.equation_iff x' y').mp hns'.1
    rw [ha1, ha2, ha3] at h1
    simp only [zero_mul, add_zero] at h1
    exact h1
  -- Compute ord (-S) x' = -2
  have hneg_y : W.toAffine.negY a b = -b := by simp [WeierstrassCurve.Affine.negY]
  have hns_neg : W.toAffine.Nonsingular a (-b) := by
    rw [← hneg_y]; exact (nonsingular_neg a b).mpr hS
  have hnegS : -(Point.some a b hS) = Point.some a (-b) hns_neg := by
    change Point.some a (W.toAffine.negY a b) _ = Point.some a (-b) hns_neg
    simp
  have hXsub_ne : XF W - aF ≠ 0 := sub_ne_zero.mpr hxne
  have hord_ℓ : ord W (-Point.some a b hS) ℓ = -1 ∧ ℓ ≠ 0 := by
    rw [hnegS]
    by_cases hb0 : b = 0
    · subst hb0
      have hbF0 : bF = 0 := map_zero _
      have hℓ_eq : ℓ = YF W / (XF W - aF) := by simp [ℓ, hbF0]
      have hYne : YF W ≠ 0 := by
        intro h0
        have := valInf_YF W
        rw [h0, map_zero] at this
        exact absurd this.symm WithZero.exp_ne_zero
      have hY_val := ptVal_Y_of_y_eq_zero W hS
      have hordX : ord W (.some a 0 hS) (XF W - aF) = 2 := by
        simp only [ord, aF, hY_val.1, WithZero.log_exp, neg_neg]
      have hordY : ord W (.some a 0 hS) (YF W) = 1 := by
        simp only [ord, hY_val.2, WithZero.log_exp, neg_neg]
      have hpt_eq : Point.some a (-0) hns_neg = Point.some a 0 hS := by simp
      rw [hpt_eq, hℓ_eq, ord_div W _ hYne hXsub_ne, hordY, hordX]
      exact ⟨by omega, div_ne_zero hYne hXsub_ne⟩
    · have hX_val := ptVal_X_sub_of_y_ne_zero W hns_neg (neg_ne_zero.mpr hb0)
      have hordX : ord W (.some a (-b) hns_neg) (XF W - aF) = 1 := by
        simp only [ord, aF, hX_val, WithZero.log_exp, neg_neg]
      -- YF - b = (YF + b) + (-2b), with ord (YF + b) ≥ 1 and ord (-2b) = 0
      have hYplus_mem : CoordinateRing.YClass W.toAffine (C (-b)) ∈ (heightOneOfXY W hns_neg).asIdeal :=
        Ideal.subset_span (by simp)
      have hYplus_lt : ptVal W (.some a (-b) hns_neg) (YF W + bF) < 1 := by
        have h1 : YF W + bF = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (CoordinateRing.YClass W.toAffine (C (-b))) := by
          change YF W + algebraMap K _ b =
            algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
              (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C (-b)))
          rw [map_sub, ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing,
            ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X],
            map_neg, sub_neg_eq_add]
          rfl
        rw [h1]
        exact ((heightOneOfXY W hns_neg).valuation_lt_one_iff_mem _).mpr hYplus_mem
      have h2b_ne : (-2 * b : K) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hb0
      have h2b_val : ptVal W (.some a (-b) hns_neg) (algebraMap K _ (-2 * b)) = 1 :=
        ptVal_algebraMap_K W _ h2b_ne
      have hsplit : YF W - bF = algebraMap K _ (-2 * b) + (YF W + bF) := by
        simp only [bF, map_mul, map_neg, map_ofNat]; ring
      have hval_num : ptVal W (.some a (-b) hns_neg) (YF W - bF) = 1 := by
        rw [hsplit, Valuation.map_add_eq_of_lt_left _ (by rw [h2b_val]; exact hYplus_lt), h2b_val]
      have hnum_ne : YF W - bF ≠ 0 := by
        intro h0; rw [h0, map_zero] at hval_num; exact zero_ne_one hval_num
      have hord_num : ord W (.some a (-b) hns_neg) (YF W - bF) = 0 := by
        simp [ord, hval_num, WithZero.log_one]
      rw [ord_div W _ hnum_ne hXsub_ne, hord_num, hordX]
      exact ⟨by omega, div_ne_zero hnum_ne hXsub_ne⟩
  have hord_x' : ord W (-Point.some a b hS) x' = -2 := by
    have hℓsq_ne : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hord_ℓ.2
    have hord_ℓsq : ord W (-Point.some a b hS) (ℓ ^ 2) = -2 := by
      rw [ord_pow W _ hord_ℓ.2 2, hord_ℓ.1]; ring
    have hge0 : ∀ f : W.toAffine.CoordinateRing,
        ptVal W (.some a (-b) hns_neg)
          (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f) ≤ 1 := fun f => by
      change (heightOneOfXY W hns_neg).valuation W.toAffine.FunctionField (algebraMap _ _ f) ≤ 1
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_le_one _ _
    have hrest_le : ptVal W (-Point.some a b hS) (-(XF W + aF)) ≤ 1 := by
      rw [hnegS, Valuation.map_neg]
      have h1 : XF W + aF = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (XA W + algebraMap K _ a) := by
        rw [map_add, ← IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing]; rfl
      rw [h1]
      exact hge0 _
    have hlt_rest : ptVal W (-Point.some a b hS) (-(XF W + aF)) <
        ptVal W (-Point.some a b hS) (ℓ ^ 2) := by
      rw [ord_ne_zero_iff W _ hℓsq_ne, hord_ℓsq]
      calc ptVal W (-Point.some a b hS) (-(XF W + aF)) ≤ 1 := hrest_le
        _ = WithZero.exp (0 : ℤ) := WithZero.exp_zero.symm
        _ < WithZero.exp (-(-2) : ℤ) := WithZero.exp_lt_exp.mpr (by omega)
    have hx'_eq : x' = ℓ ^ 2 + (-(XF W + aF)) := by dsimp only [x']; ring
    have hval_x' : ptVal W (-Point.some a b hS) x' = ptVal W (-Point.some a b hS) (ℓ ^ 2) := by
      rw [hx'_eq]
      exact Valuation.map_add_eq_of_lt_left _ hlt_rest
    simp only [ord, hval_x']
    exact hord_ℓsq
  have hx'_notK : ∀ c : K, x' ≠ algebraMap K W.toAffine.FunctionField c := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0, map_zero] at hc
      rw [hc, ord, map_zero, WithZero.log_zero] at hord_x'
      omega
    · have h0 := ord_algebraMap_K W (-Point.some a b hS) hc0
      rw [← hc, hord_x'] at h0
      omega
  exact ⟨⟨hns', hpt⟩, heq', hord_x', hx'_notK⟩

/-- The translation `K`-algebra endomorphism `τ_S^* : F →ₐ[K] F` corresponding to `P ↦ P + S`. -/
noncomputable def transHom (S : W.toAffine.Point) :
    W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField :=
  match S with
  | .zero => AlgHom.id K W.toAffine.FunctionField
  | .some a b hS =>
      let aF := algebraMap K W.toAffine.FunctionField a
      let bF := algebraMap K W.toAffine.FunctionField b
      let ℓ := (YF W - bF) / (XF W - aF)
      let x' := ℓ ^ 2 - XF W - aF
      let y' := -(ℓ * (x' - XF W) + YF W)
      endOfPoint W x' y' (trans_affine_coords W hS).2.1 (trans_affine_coords W hS).2.2.2

lemma transHom_zero : transHom W 0 = AlgHom.id K W.toAffine.FunctionField := rfl

lemma point_map_transHom_P_gen (S : W.toAffine.Point) :
    Point.map (W' := W.toAffine) (transHom W S) (P_gen W) =
      P_gen W + ptToF W S := by
  cases S with
  | zero =>
    change Point.map (W' := W.toAffine) (AlgHom.id K W.toAffine.FunctionField) (P_gen W) =
      P_gen W + 0
    rw [add_zero]
    exact Point.map_id (P_gen W)
  | some a b hS =>
    have hc := trans_affine_coords W hS
    obtain ⟨h', hpt⟩ := hc.1
    rw [hpt]
    change Point.some (transHom W (.some a b hS) (XF W)) (transHom W (.some a b hS) (YF W)) _ =
      Point.some _ _ h'
    simp only [transHom, endOfPoint_XF, endOfPoint_YF]

lemma transHom_comp (S₁ S₂ : W.toAffine.Point) :
    (transHom W S₁).comp (transHom W S₂) = transHom W (S₁ + S₂) := by
  apply endOfPoint_ext_of_map_P_gen W
  rw [← Point.map_map, point_map_transHom_P_gen, map_add, point_map_transHom_P_gen,
    point_map_ptToF, add_assoc, ← map_add, point_map_transHom_P_gen]

/-- The translation `K`-algebra automorphism `τ_S^* : F ≃ₐ[K] F`. -/
noncomputable def transAut (S : W.toAffine.Point) :
    W.toAffine.FunctionField ≃ₐ[K] W.toAffine.FunctionField :=
  AlgEquiv.ofAlgHom (transHom W S) (transHom W (-S))
    (by rw [transHom_comp, add_neg_cancel, transHom_zero])
    (by rw [transHom_comp, neg_add_cancel, transHom_zero])

/-- Translation has ramification index `1` at every point. -/
lemma pullbackIdx_transHom (S P : W.toAffine.Point) :
    pullbackIdx W (transHom W S) P = 1 :=
  pullbackIdx_of_algEquiv W (transAut W S) P

/-- Translation acts on points by `pullbackPt (transHom S) P = P + S`. -/
lemma pullbackPt_transHom (S P : W.toAffine.Point) :
    pullbackPt W (transHom W S) P = P + S := by
  cases S with
  | zero =>
    rw [← Point.zero_def, add_zero, transHom_zero]
    exact (pullback_id W P).1
  | some a b hS =>
    -- First show pullbackPt (transHom S) (-S) = 0 for ANY affine point S
    have h_neg : ∀ (a₁ b₁ : K) (h₁ : W.toAffine.Nonsingular a₁ b₁),
        pullbackPt W (transHom W (.some a₁ b₁ h₁)) (-Point.some a₁ b₁ h₁) = 0 := by
      intro a₁ b₁ h₁
      have hord_neg2 : ord W (-Point.some a₁ b₁ h₁) (transHom W (.some a₁ b₁ h₁) (XF W)) = -2 := by
        simpa only [transHom, endOfPoint_XF] using (trans_affine_coords W h₁).2.2.1
      have hXne : XF W ≠ 0 := fun h0 => XF_notMem_K W 0 (by rw [h0, map_zero])
      have hpb := ord_pullback W (transHom W (.some a₁ b₁ h₁)) (-Point.some a₁ b₁ h₁) hXne
      rw [pullbackIdx_transHom, Nat.cast_one, one_mul, hord_neg2] at hpb
      cases hQ : pullbackPt W (transHom W (.some a₁ b₁ h₁)) (-Point.some a₁ b₁ h₁) with
      | zero => rfl
      | some xQ yQ hQ_ns =>
        rw [hQ] at hpb
        have hle1 : ptVal W (.some xQ yQ hQ_ns) (XF W) ≤ 1 := by
          change (heightOneOfXY W hQ_ns).valuation W.toAffine.FunctionField (algebraMap _ _ (XA W)) ≤ 1
          rw [HeightOneSpectrum.valuation_of_algebraMap]
          exact HeightOneSpectrum.intValuation_le_one _ _
        have hge0 : 0 ≤ ord W (.some xQ yQ hQ_ns) (XF W) := by
          rw [ord_ne_zero_iff W _ hXne, ← WithZero.exp_zero] at hle1
          have := WithZero.exp_le_exp.mp hle1
          omega
        omega
    -- Second show pullbackPt (transHom S) P = P + S for all P ≠ S
    have h_ne : ∀ Q : W.toAffine.Point, Q ≠ Point.some a b hS →
        pullbackPt W (transHom W (.some a b hS)) Q = Q + Point.some a b hS := by
      intro Q hQne
      by_cases hQneg : Q = -Point.some a b hS
      · rw [hQneg, neg_add_cancel]
        exact h_neg a b hS
      cases Q with
      | zero =>
        rw [← Point.zero_def, zero_add]
        have hneg_y : W.toAffine.negY a b = -b := by simp [WeierstrassCurve.Affine.negY]
        have hns_neg : W.toAffine.Nonsingular a (-b) := by
          rw [← hneg_y]; exact (nonsingular_neg a b).mpr hS
        have hnegS : -(Point.some a b hS) = Point.some a (-b) hns_neg := by
          change Point.some a (W.toAffine.negY a b) _ = Point.some a (-b) hns_neg; simp
        have hcomp := (pullback_comp W (transHom W (-Point.some a b hS))
          (transHom W (.some a b hS)) (Point.some a b hS)).1
        rw [transHom_comp, neg_add_cancel, transHom_zero, (pullback_id W _).1] at hcomp
        have h0 : pullbackPt W (transHom W (-Point.some a b hS)) (Point.some a b hS) = 0 := by
          have hnn : Point.some a b hS = -Point.some a (-b) hns_neg := by
            rw [← hnegS, neg_neg]
          rw [hnegS, hnn]
          exact h_neg a (-b) hns_neg
        rw [h0] at hcomp
        exact hcomp.symm
      | some x y hQ =>
        have hxne : x ≠ a := by
          intro hxa
          rcases Point.X_eq_iff.mp hxa with h1 | h2
          · exact hQne h1
          · exact hQneg h2
        -- Evaluate transHom S on (XF - x₃) and (YF - y₃) at Q = (x, y)
        set aF := algebraMap K W.toAffine.FunctionField a
        set bF := algebraMap K W.toAffine.FunctionField b
        set xF := algebraMap K W.toAffine.FunctionField x
        set yF := algebraMap K W.toAffine.FunctionField y
        set ℓF := (YF W - bF) / (XF W - aF)
        set x' := ℓF ^ 2 - XF W - aF
        set y' := -(ℓF * (x' - XF W) + YF W)
        set ℓ₀ : K := (y - b) / (x - a)
        set x₃ : K := ℓ₀ ^ 2 - x - a
        set y₃ : K := -(ℓ₀ * (x₃ - x) + y)
        have hns₃ : W.toAffine.Nonsingular x₃ y₃ := by
          have h1 := nonsingular_add hQ hS (fun h => hxne h.1)
          have hs : W.toAffine.slope x a y b = ℓ₀ := WeierstrassCurve.Affine.slope_of_X_ne hxne
          have hx3 : W.toAffine.addX x a ℓ₀ = x₃ := by
            simp [WeierstrassCurve.Affine.addX, x₃]
          have hy3 : W.toAffine.addY x a y ℓ₀ = y₃ := by
            rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
              WeierstrassCurve.Affine.negAddY, hx3]
            simp [y₃]
          rwa [hs, hx3, hy3] at h1
        have haddQ : Point.some x y hQ + Point.some a b hS = Point.some x₃ y₃ hns₃ := by
          have h1 := Point.add_of_X_ne (h₁ := hQ) (h₂ := hS) hxne
          have hs : W.toAffine.slope x a y b = ℓ₀ := WeierstrassCurve.Affine.slope_of_X_ne hxne
          have hx3 : W.toAffine.addX x a ℓ₀ = x₃ := by simp [WeierstrassCurve.Affine.addX, x₃]
          have hy3 : W.toAffine.addY x a y ℓ₀ = y₃ := by
            rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
              WeierstrassCurve.Affine.negAddY, hx3]
            simp [y₃]
          simpa only [hs, hx3, hy3] using h1
        rw [haddQ]
        set P₃ := Point.some x₃ y₃ hns₃
        -- Key valuation bounds at Q = (x, y)
        have hv_Xsub : ptVal W (.some x y hQ) (XF W - xF) < 1 := by
          have h1 : XF W - xF = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
              (CoordinateRing.XClass W.toAffine x) := by
            rw [← XA_sub_C, map_sub, XF, ← IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing]
          rw [h1]
          exact ((heightOneOfXY W hQ).valuation_lt_one_iff_mem _).mpr (Ideal.subset_span (by simp))
        have hv_Ysub : ptVal W (.some x y hQ) (YF W - yF) < 1 := by
          have h1 : YF W - yF = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
              (CoordinateRing.YClass W.toAffine (C y)) := by
            change YF W - algebraMap K _ y =
              algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
                (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C y))
            rw [map_sub, ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing,
              ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X]]
            rfl
          rw [h1]
          exact ((heightOneOfXY W hQ).valuation_lt_one_iff_mem _).mpr (Ideal.subset_span (by simp))
        have hv_den : ptVal W (.some x y hQ) (XF W - aF) = 1 := by
          have hord0 := ord_affine_X_sub_eq_zero_of_ne W hQ hxne
          rw [ord_ne_zero_iff W _ (sub_ne_zero.mpr (XF_notMem_K W a)), hord0, neg_zero,
            WithZero.exp_zero]
        have hv_K_le : ∀ c : K, ptVal W (.some x y hQ) (algebraMap K _ c) ≤ 1 := fun c => by
          by_cases hc : c = 0
          · simp [hc]
          · rw [ptVal_algebraMap_K W _ hc]
        have hv_ℓ_diff : ptVal W (.some x y hQ) (ℓF - algebraMap K _ ℓ₀) < 1 := by
          have hXneF : XF W - aF ≠ 0 := sub_ne_zero.mpr (XF_notMem_K W a)
          have hdiff : ℓF - algebraMap K _ ℓ₀ =
              ((YF W - yF) - algebraMap K _ ℓ₀ * (XF W - xF)) / (XF W - aF) := by
            dsimp only [ℓF]
            rw [div_sub' hXneF]
            congr 1
            have hℓ_mul : algebraMap K W.toAffine.FunctionField ℓ₀ * (xF - aF) = yF - bF := by
              simp only [xF, aF, yF, bF, ← map_sub, ← map_mul, ℓ₀]
              rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxne)]
            linear_combination -hℓ_mul
          rw [hdiff, map_div₀, hv_den, div_one]
          refine lt_of_le_of_lt ((ptVal W (.some x y hQ)).map_sub _ _) (max_lt hv_Ysub ?_)
          rw [map_mul]
          calc ptVal W (.some x y hQ) (algebraMap K _ ℓ₀) * ptVal W (.some x y hQ) (XF W - xF)
              ≤ 1 * ptVal W (.some x y hQ) (XF W - xF) :=
                mul_le_mul_of_nonneg_right (hv_K_le ℓ₀) zero_le
            _ = ptVal W (.some x y hQ) (XF W - xF) := one_mul _
            _ < 1 := hv_Xsub
        have hv_ℓ_le : ptVal W (.some x y hQ) ℓF ≤ 1 := by
          have : ℓF = (ℓF - algebraMap K _ ℓ₀) + algebraMap K _ ℓ₀ := by ring
          rw [this]
          exact ((ptVal W (.some x y hQ)).map_add _ _).trans (max_le hv_ℓ_diff.le (hv_K_le ℓ₀))
        have hv_x'_diff : ptVal W (.some x y hQ) (x' - algebraMap K _ x₃) < 1 := by
          have hdiff : x' - algebraMap K _ x₃ =
              (ℓF - algebraMap K _ ℓ₀) * (ℓF + algebraMap K _ ℓ₀) - (XF W - xF) := by
            dsimp only [x', x₃, xF, aF]
            simp only [map_sub, map_pow]; ring
          rw [hdiff]
          refine lt_of_le_of_lt ((ptVal W (.some x y hQ)).map_sub _ _) (max_lt ?_ hv_Xsub)
          rw [map_mul]
          have hsum_le : ptVal W (.some x y hQ) (ℓF + algebraMap K _ ℓ₀) ≤ 1 :=
            ((ptVal W (.some x y hQ)).map_add _ _).trans (max_le hv_ℓ_le (hv_K_le ℓ₀))
          calc ptVal W (.some x y hQ) (ℓF - algebraMap K _ ℓ₀) *
                ptVal W (.some x y hQ) (ℓF + algebraMap K _ ℓ₀)
              ≤ ptVal W (.some x y hQ) (ℓF - algebraMap K _ ℓ₀) * 1 :=
                mul_le_mul_of_nonneg_left hsum_le zero_le
            _ = ptVal W (.some x y hQ) (ℓF - algebraMap K _ ℓ₀) := mul_one _
            _ < 1 := hv_ℓ_diff
        have hv_x'_le : ptVal W (.some x y hQ) x' ≤ 1 := by
          have : x' = (x' - algebraMap K _ x₃) + algebraMap K _ x₃ := by ring
          rw [this]
          exact ((ptVal W (.some x y hQ)).map_add _ _).trans (max_le hv_x'_diff.le (hv_K_le x₃))
        have hv_XF_le : ptVal W (.some x y hQ) (XF W) ≤ 1 := by
          change (heightOneOfXY W hQ).valuation W.toAffine.FunctionField (algebraMap _ _ (XA W)) ≤ 1
          rw [HeightOneSpectrum.valuation_of_algebraMap]
          exact HeightOneSpectrum.intValuation_le_one _ _
        have hv_y'_diff : ptVal W (.some x y hQ) (y' - algebraMap K _ y₃) < 1 := by
          have hdiff : y' - algebraMap K _ y₃ =
              -((ℓF - algebraMap K _ ℓ₀) * (x' - XF W) +
                algebraMap K _ ℓ₀ * ((x' - algebraMap K _ x₃) - (XF W - xF)) +
                (YF W - yF)) := by
            dsimp only [y', y₃, xF, yF]
            simp only [map_neg, map_add, map_mul, map_sub]; ring
          rw [hdiff, Valuation.map_neg]
          refine lt_of_le_of_lt ((ptVal W (.some x y hQ)).map_add _ _) (max_lt ?_ hv_Ysub)
          refine lt_of_le_of_lt ((ptVal W (.some x y hQ)).map_add _ _) (max_lt ?_ ?_)
          · rw [map_mul]
            have hle : ptVal W (.some x y hQ) (x' - XF W) ≤ 1 :=
              ((ptVal W (.some x y hQ)).map_sub _ _).trans (max_le hv_x'_le hv_XF_le)
            calc ptVal W (.some x y hQ) (ℓF - algebraMap K _ ℓ₀) *
                  ptVal W (.some x y hQ) (x' - XF W)
                ≤ ptVal W (.some x y hQ) (ℓF - algebraMap K _ ℓ₀) * 1 :=
                  mul_le_mul_of_nonneg_left hle zero_le
              _ = ptVal W (.some x y hQ) (ℓF - algebraMap K _ ℓ₀) := mul_one _
              _ < 1 := hv_ℓ_diff
          · rw [map_mul]
            have hlt : ptVal W (.some x y hQ) ((x' - algebraMap K _ x₃) - (XF W - xF)) < 1 :=
              lt_of_le_of_lt ((ptVal W (.some x y hQ)).map_sub _ _) (max_lt hv_x'_diff hv_Xsub)
            calc ptVal W (.some x y hQ) (algebraMap K _ ℓ₀) *
                  ptVal W (.some x y hQ) ((x' - algebraMap K _ x₃) - (XF W - xF))
                ≤ 1 * ptVal W (.some x y hQ) ((x' - algebraMap K _ x₃) - (XF W - xF)) :=
                  mul_le_mul_of_nonneg_right (hv_K_le ℓ₀) zero_le
              _ = ptVal W (.some x y hQ) ((x' - algebraMap K _ x₃) - (XF W - xF)) := one_mul _
              _ < 1 := hlt
        -- Now deduce pullbackPt (transHom S) Q = P₃ from ord > 0 on XF - x₃ and YF - y₃
        have hX3_ne : XF W - algebraMap K _ x₃ ≠ 0 := sub_ne_zero.mpr (XF_notMem_K W x₃)
        have hY3_ne : YF W - algebraMap K _ y₃ ≠ 0 := by
          intro h0
          have hY_eq : YF W = algebraMap K _ y₃ := sub_eq_zero.mp h0
          by_cases hy3 : y₃ = 0
          · have := valInf_YF W
            rw [hY_eq, hy3, map_zero, map_zero] at this
            exact absurd this.symm WithZero.exp_ne_zero
          · have := ptVal_algebraMap_K W .zero hy3
            change valInf W _ = 1 at this
            rw [← hY_eq, valInf_YF W] at this
            have h30 : (3 : ℤ) = 0 := WithZero.exp_injective (this.trans WithZero.exp_zero.symm)
            omega
        have hpbX := ord_pullback W (transHom W (.some a b hS)) (.some x y hQ) hX3_ne
        have hpbY := ord_pullback W (transHom W (.some a b hS)) (.some x y hQ) hY3_ne
        rw [pullbackIdx_transHom, Nat.cast_one, one_mul, map_sub, AlgHom.commutes] at hpbX hpbY
        have hx'_eq_tf : transHom W (.some a b hS) (XF W) = x' := by
          dsimp only [transHom]; exact endOfPoint_XF W _ _ _ _
        have hy'_eq_tf : transHom W (.some a b hS) (YF W) = y' := by
          dsimp only [transHom]; exact endOfPoint_YF W _ _ _ _
        rw [hx'_eq_tf] at hpbX
        rw [hy'_eq_tf] at hpbY
        have hordX_pos : 0 < ord W (pullbackPt W (transHom W (.some a b hS)) (.some x y hQ))
            (XF W - algebraMap K _ x₃) := by
          rw [← hpbX]
          have hne : x' - algebraMap K _ x₃ ≠ 0 := by
            rw [← hx'_eq_tf, ← AlgHom.commutes (transHom W (.some a b hS)) x₃, ← map_sub]
            exact fun h0 => hX3_ne ((transHom W (.some a b hS)).injective (h0.trans (map_zero _).symm))
          rw [ord_ne_zero_iff W _ hne, ← WithZero.exp_zero] at hv_x'_diff
          have := WithZero.exp_lt_exp.mp hv_x'_diff
          omega
        have hordY_pos : 0 < ord W (pullbackPt W (transHom W (.some a b hS)) (.some x y hQ))
            (YF W - algebraMap K _ y₃) := by
          rw [← hpbY]
          have hne : y' - algebraMap K _ y₃ ≠ 0 := by
            rw [← hy'_eq_tf, ← AlgHom.commutes (transHom W (.some a b hS)) y₃, ← map_sub]
            exact fun h0 => hY3_ne ((transHom W (.some a b hS)).injective (h0.trans (map_zero _).symm))
          rw [ord_ne_zero_iff W _ hne, ← WithZero.exp_zero] at hv_y'_diff
          have := WithZero.exp_lt_exp.mp hv_y'_diff
          omega
        cases hR : pullbackPt W (transHom W (.some a b hS)) (.some x y hQ) with
        | zero =>
          rw [hR] at hordX_pos
          have hord0 : ord W 0 (XF W - algebraMap K _ x₃) = -2 := by
            by_cases hx30 : x₃ = 0
            · rw [hx30, map_zero, sub_zero]
              change -WithZero.log (valInf W (XF W)) = -2
              rw [valInf_XF W, WithZero.log_exp]
            · have hXne' : XF W ≠ 0 := fun h0 => XF_notMem_K W 0 (by rw [h0, map_zero])
              have hcne : -algebraMap K W.toAffine.FunctionField x₃ ≠ 0 :=
                neg_ne_zero.mpr (by simpa using (FaithfulSMul.algebraMap_injective K W.toAffine.FunctionField).ne hx30)
              have hordX0 : ord W 0 (XF W) = -2 := by
                change -WithZero.log (valInf W (XF W)) = -2
                rw [valInf_XF W, WithZero.log_exp]
              have hordc0 : ord W 0 (-algebraMap K W.toAffine.FunctionField x₃) = 0 := by
                rw [← map_neg]; exact ord_algebraMap_K W 0 (neg_ne_zero.mpr hx30)
              rw [sub_eq_add_neg, (ord_add_eq_left_of_lt W 0 hXne' hcne (by omega)).2, hordX0]
          change 0 < ord W 0 _ at hordX_pos
          omega
        | some xR yR hR_ns =>
          rw [hR] at hordX_pos hordY_pos
          have hxR : xR = x₃ := by
            by_contra hne
            have := ord_affine_X_sub_eq_zero_of_ne W hR_ns hne
            omega
          have hyR : yR = y₃ := by
            have hlt1 : ptVal W (.some xR yR hR_ns) (YF W - algebraMap K _ y₃) < 1 := by
              rw [ord_ne_zero_iff W _ hY3_ne, ← WithZero.exp_zero]
              exact WithZero.exp_lt_exp.mpr (by omega)
            have hY_eq : YF W - algebraMap K _ y₃ =
                algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
                  (CoordinateRing.YClass W.toAffine (C y₃)) := by
              change YF W - algebraMap K _ y₃ =
                algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
                  (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C y₃))
              rw [map_sub, ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing,
                ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X]]
              rfl
            rw [hY_eq] at hlt1
            have hmem : CoordinateRing.YClass W.toAffine (C y₃) ∈
                CoordinateRing.XYIdeal W.toAffine xR (C yR) :=
              ((heightOneOfXY W hR_ns).valuation_lt_one_iff_mem _).mp hlt1
            have hpol : (W.toAffine.polynomial.eval (C yR)).eval xR = 0 := hR_ns.1
            let e := CoordinateRing.quotientXYIdealEquiv hpol
            have hsub : CoordinateRing.YClass W.toAffine (C yR) -
                CoordinateRing.YClass W.toAffine (C y₃) =
                algebraMap K W.toAffine.CoordinateRing (y₃ - yR) := by
              change (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C yR)) -
                (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C y₃)) = _
              rw [IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing,
                Polynomial.algebraMap_eq, map_sub, map_sub]; ring
            have hmem_c : algebraMap K W.toAffine.CoordinateRing (y₃ - yR) ∈
                CoordinateRing.XYIdeal W.toAffine xR (C yR) := by
              rw [← hsub]
              exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) hmem
            have h0 : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (y₃ - yR))) = 0 := by
              rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem_c, map_zero]
            have hcomm : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (y₃ - yR))) =
                y₃ - yR := e.commutes (y₃ - yR)
            exact (sub_eq_zero.mp (hcomm.symm.trans h0)).symm
          subst hxR; subst hyR
          rfl
    -- Finally handle P = S using bijectivity of pullbackPt (transHom S)!
    by_cases hPS : P = Point.some a b hS
    · subst hPS
      set f := pullbackPt W (transHom W (.some a b hS))
      have hf_inj : Function.Injective f := by
        intro Q₁ Q₂ hQeq
        have hc1 := (pullback_comp W (transHom W (.some a b hS)) (transHom W (-Point.some a b hS)) Q₁).1
        have hc2 := (pullback_comp W (transHom W (.some a b hS)) (transHom W (-Point.some a b hS)) Q₂).1
        rw [transHom_comp, add_neg_cancel, transHom_zero, (pullback_id W _).1] at hc1 hc2
        change Q₁ = pullbackPt W (transHom W (-Point.some a b hS)) (f Q₁) at hc1
        change Q₂ = pullbackPt W (transHom W (-Point.some a b hS)) (f Q₂) at hc2
        rw [hc1, hc2, hQeq]
      set R := f (Point.some a b hS) - Point.some a b hS
      have hR_eq : R = Point.some a b hS := by
        by_contra hRne
        have h1 : f R = R + Point.some a b hS := h_ne R hRne
        rw [sub_add_cancel] at h1
        exact hRne (hf_inj h1)
      calc f (Point.some a b hS) = R + Point.some a b hS := (sub_add_cancel _ _).symm
        _ = Point.some a b hS + Point.some a b hS := by rw [hR_eq]
    · exact h_ne P hPS

end EndomorphismsAndTranslations

-- Module 3b: Degree identity `∑_{φ(P)=Q} e_φ(P) = [F : α(F)]`

section DegreeIdentity

open scoped Classical
open IsDedekindDomain

variable {K : Type*} [Field K] (W : WeierstrassCurve K)
variable [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF]

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] in
/-- Every element of `FunctionField` can be written `(p(X) + q(X) Y) / d(X)` with `d ≠ 0`. -/
lemma exists_basis_div_poly (z : W.toAffine.FunctionField) :
    ∃ p q d : K[X], d ≠ 0 ∧
      z = (algebraMap K[X] W.toAffine.FunctionField p +
            algebraMap K[X] W.toAffine.FunctionField q * YF W) /
          algebraMap K[X] W.toAffine.FunctionField d := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) z
  obtain ⟨pa, qa, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  obtain ⟨pb, qb, rfl⟩ := CoordinateRing.exists_smul_basis_eq b
  have hb0 : pb • (1 : W.toAffine.CoordinateRing) + qb • CoordinateRing.mk W.toAffine Y ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hd_ne : pb ^ 2 - qb ^ 2 * cubicPoly W ≠ 0 := by
    have := norm_ne_zero_of_ne_zero W hb0
    rwa [short_norm] at this
  set num := (pa • (1 : W.toAffine.CoordinateRing) + qa • CoordinateRing.mk W.toAffine Y) *
      (pb • (1 : W.toAffine.CoordinateRing) - qb • CoordinateRing.mk W.toAffine Y)
  obtain ⟨p, q, hpq⟩ := CoordinateRing.exists_smul_basis_eq num
  refine ⟨p, q, pb ^ 2 - qb ^ 2 * cubicPoly W, hd_ne, ?_⟩
  have hbF : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (pb • 1 + qb • CoordinateRing.mk W.toAffine Y) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hinjKX : Function.Injective (algebraMap K[X] W.toAffine.FunctionField) := by
    rw [IsScalarTower.algebraMap_eq K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
    exact (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField).comp
      (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing)
  have hdF : algebraMap K[X] W.toAffine.FunctionField (pb ^ 2 - qb ^ 2 * cubicPoly W) ≠ 0 := by
    simpa using hinjKX.ne hd_ne
  rw [div_eq_div_iff hbF hdF]
  have hrhs : algebraMap K[X] W.toAffine.FunctionField p +
      algebraMap K[X] W.toAffine.FunctionField q * YF W =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField num := by
    rw [← hpq, map_add, Algebra.smul_def, Algebra.smul_def, mul_one, map_mul,
      ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
    rfl
  rw [hrhs, IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField,
    ← map_mul, ← map_mul]
  congr 1
  dsimp only [num]
  rw [← short_mul_conj W pb qb]
  ring

/-- Type copy of `W.toAffine.FunctionField` viewed as an algebra over itself via `α : F →ₐ[K] F`. -/
def ExtF (W : WeierstrassCurve K)
    (_α : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField) : Type _ :=
  W.toAffine.FunctionField

section ExtFInstances

variable (α : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField)

noncomputable local instance instFieldExtF : Field (ExtF W α) :=
  inferInstanceAs (Field W.toAffine.FunctionField)

/-- Ring isomorphism identifying `ExtF W α` with `W.toAffine.FunctionField`. -/
noncomputable def extFToF : ExtF W α ≃+* W.toAffine.FunctionField :=
  RingEquiv.refl _

local instance instCharZeroF : CharZero W.toAffine.FunctionField :=
  charZero_of_injective_algebraMap (algebraMap K W.toAffine.FunctionField).injective

local instance instCharZeroExtF : CharZero (ExtF W α) :=
  inferInstanceAs (CharZero W.toAffine.FunctionField)

noncomputable local instance instAlgebraFExtF : Algebra W.toAffine.FunctionField (ExtF W α) :=
  RingHom.toAlgebra ((extFToF W α).symm.toRingHom.comp α.toRingHom)

noncomputable local instance instAlgebraAExtF : Algebra W.toAffine.CoordinateRing (ExtF W α) :=
  RingHom.toAlgebra
    ((algebraMap W.toAffine.FunctionField (ExtF W α)).comp
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField))

local instance instTowerAFExtF :
    IsScalarTower W.toAffine.CoordinateRing W.toAffine.FunctionField (ExtF W α) :=
  IsScalarTower.of_algebraMap_eq' rfl

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF] in
lemma extFToF_algebraMap_F (f : W.toAffine.FunctionField) :
    extFToF W α (algebraMap W.toAffine.FunctionField (ExtF W α) f) = α f := rfl

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF] in
lemma extFToF_algebraMap_A (a : W.toAffine.CoordinateRing) :
    extFToF W α (algebraMap W.toAffine.CoordinateRing (ExtF W α) a) =
      α (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField a) := rfl

omit [IsAlgClosed K] [W.IsElliptic] in
/-- `ExtF W α` is finite-dimensional over `W.toAffine.FunctionField`. -/
lemma finiteDimensional_extF :
    FiniteDimensional W.toAffine.FunctionField (ExtF W α) := by
  set xE : ExtF W α := (extFToF W α).symm (XF W)
  set yE : ExtF W α := (extFToF W α).symm (YF W)
  -- Helper: evaluate a polynomial from K[X] mapped to F[X] at xE
  have haeval_map : ∀ r : K[X],
      Polynomial.aeval xE (r.map (algebraMap K W.toAffine.FunctionField)) =
        (extFToF W α).symm (algebraMap K[X] W.toAffine.FunctionField r) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp only [Polynomial.map_add, map_add, ihp, ihq]
    | monomial n c =>
      simp only [Polynomial.map_monomial, Polynomial.aeval_monomial]
      apply (extFToF W α).injective
      rw [map_mul, map_pow, extFToF_algebraMap_F, AlgHom.commutes, (extFToF W α).apply_symm_apply,
        (extFToF W α).apply_symm_apply]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X]]
      have hX_eq : algebraMap K[X] W.toAffine.FunctionField X = XF W := by
        rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
        rfl
      rw [hX_eq]
  -- Step 1: xE is algebraic over F
  obtain ⟨p, q, d, hd0, hαX⟩ := exists_basis_div_poly W (α (XF W))
  let ι : K →+* W.toAffine.FunctionField := algebraMap K W.toAffine.FunctionField
  set P : W.toAffine.FunctionField[X] :=
    (d.map ι * C (XF W) - p.map ι) ^ 2 - (q.map ι) ^ 2 * (cubicPoly W).map ι
  have hP_eval : Polynomial.aeval xE P = 0 := by
    dsimp only [P, ι]
    simp only [map_sub, map_pow, map_mul, haeval_map, Polynomial.aeval_C]
    apply (extFToF W α).injective
    simp only [map_sub, map_pow, map_mul, map_zero, extFToF_algebraMap_F,
      (extFToF W α).apply_symm_apply]
    have hinjKX : Function.Injective (algebraMap K[X] W.toAffine.FunctionField) := by
      rw [IsScalarTower.algebraMap_eq K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
      exact (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField).comp
        (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing)
    have hdF : algebraMap K[X] W.toAffine.FunctionField d ≠ 0 := by simpa using hinjKX.ne hd0
    have hmul : algebraMap K[X] W.toAffine.FunctionField d * α (XF W) -
        algebraMap K[X] W.toAffine.FunctionField p =
        algebraMap K[X] W.toAffine.FunctionField q * YF W := by
      rw [hαX, mul_div_cancel₀ _ hdF, add_sub_cancel_left]
    rw [hmul, mul_pow, YF_sq W]
    have hcub : algebraMap K[X] W.toAffine.FunctionField (cubicPoly W) =
        XF W ^ 3 + algebraMap K _ W.a₄ * XF W + algebraMap K _ W.a₆ := by
      rw [cubicPoly]
      simp only [map_add, map_mul, map_pow, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K K[X]]
      have hX_eq : algebraMap K[X] W.toAffine.FunctionField X = XF W := by
        rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
        rfl
      rw [hX_eq]
    rw [hcub, sub_self]
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hP_exp : P = C (XF W ^ 2) * (d ^ 2).map ι + C (XF W) * (-(2 : K[X]) * d * p).map ι +
        (p ^ 2 - q ^ 2 * cubicPoly W).map ι := by
      dsimp only [P]
      simp only [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_neg,
        Polynomial.map_ofNat, map_pow]
      ring
    set i := (d ^ 2).natDegree
    have hcoeff0 : P.coeff i = 0 := by rw [hP0, Polynomial.coeff_zero]
    rw [hP_exp] at hcoeff0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map] at hcoeff0
    set a := (d ^ 2).coeff i
    set b := (-(2 : K[X]) * d * p).coeff i
    set c := (p ^ 2 - q ^ 2 * cubicPoly W).coeff i
    have hpoly_zero : algebraMap K[X] W.toAffine.FunctionField
        (C a * X ^ 2 + C b * X + C c) = 0 := by
      simp only [map_add, map_mul, map_pow, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K K[X]]
      have hX_eq : algebraMap K[X] W.toAffine.FunctionField X = XF W := by
        rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
        rfl
      rw [hX_eq]
      linear_combination hcoeff0
    have hinjKX : Function.Injective (algebraMap K[X] W.toAffine.FunctionField) := by
      rw [IsScalarTower.algebraMap_eq K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
      exact (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField).comp
        (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing)
    have hq0 : (C a * X ^ 2 + C b * X + C c : K[X]) = 0 := hinjKX (by simpa using hpoly_zero)
    have ha0 : a = 0 := by
      have h2 := congrArg (fun r : K[X] => r.coeff 2) hq0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h2
      simpa using h2
    have hdsq_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd0
    exact Polynomial.leadingCoeff_ne_zero.mpr hdsq_ne ha0
  have hx_int : _root_.IsIntegral W.toAffine.FunctionField xE :=
    IsAlgebraic.isIntegral ⟨P, hP_ne, hP_eval⟩
  -- Step 2: yE^2 is integral over F, hence yE is integral over F
  have hy_sq : yE ^ 2 = xE ^ 3 + algebraMap W.toAffine.FunctionField (ExtF W α) (ι W.a₄) * xE +
      algebraMap W.toAffine.FunctionField (ExtF W α) (ι W.a₆) := by
    apply (extFToF W α).injective
    simp only [map_add, map_mul, map_pow, extFToF_algebraMap_F, AlgHom.commutes,
      (extFToF W α).apply_symm_apply, xE, yE, ι]
    exact YF_sq W
  have hy_sq_int : _root_.IsIntegral W.toAffine.FunctionField (yE ^ 2) := by
    rw [hy_sq]
    exact ((hx_int.pow 3).add (isIntegral_algebraMap.mul hx_int)).add isIntegral_algebraMap
  have hy_int : _root_.IsIntegral W.toAffine.FunctionField yE := by
    obtain ⟨g, hg_monic, hg_eval⟩ := hy_sq_int
    refine ⟨g.comp (X ^ 2), hg_monic.comp (Polynomial.monic_X_pow 2) (by simp), ?_⟩
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]
    exact hg_eval
  -- Step 3: IntermediateField.adjoin F {xE, yE} = ⊤
  have hadj_top : IntermediateField.adjoin W.toAffine.FunctionField ({xE, yE} : Set (ExtF W α)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p', q', d', _, hz⟩ := exists_basis_div_poly W (extFToF W α z)
    have hmem_poly : ∀ r : K[X],
        (extFToF W α).symm (algebraMap K[X] W.toAffine.FunctionField r) ∈
          IntermediateField.adjoin W.toAffine.FunctionField ({xE, yE} : Set (ExtF W α)) := by
      intro r
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ =>
        rw [map_add, map_add]
        exact add_mem ih₁ ih₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X]]
        have hX_eq : algebraMap K[X] W.toAffine.FunctionField X = XF W := by
          rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]
          rfl
        rw [hX_eq, map_mul, map_pow]
        have hxE_mem : xE ∈ IntermediateField.adjoin W.toAffine.FunctionField ({xE, yE} : Set (ExtF W α)) :=
          IntermediateField.subset_adjoin W.toAffine.FunctionField ({xE, yE} : Set (ExtF W α)) (by simp)
        refine mul_mem ?_ (pow_mem hxE_mem n)
        have hc_eq : (extFToF W α).symm (algebraMap K W.toAffine.FunctionField c) =
            algebraMap W.toAffine.FunctionField (ExtF W α) (algebraMap K W.toAffine.FunctionField c) := by
          apply (extFToF W α).injective
          rw [(extFToF W α).apply_symm_apply, extFToF_algebraMap_F, AlgHom.commutes]
        rw [hc_eq]
        exact IntermediateField.algebraMap_mem _ _
    have hz_eq : z =
        ((extFToF W α).symm (algebraMap K[X] W.toAffine.FunctionField p') +
          (extFToF W α).symm (algebraMap K[X] W.toAffine.FunctionField q') * yE) /
        (extFToF W α).symm (algebraMap K[X] W.toAffine.FunctionField d') := by
      apply (extFToF W α).injective
      simp only [map_div₀, map_add, map_mul, (extFToF W α).apply_symm_apply, yE]
      exact hz
    rw [hz_eq]
    exact div_mem (add_mem (hmem_poly p')
      (mul_mem (hmem_poly q') (IntermediateField.subset_adjoin _ _ (by simp))))
      (hmem_poly d')
  have hfd_adj : FiniteDimensional W.toAffine.FunctionField
      (IntermediateField.adjoin W.toAffine.FunctionField ({xE, yE} : Set (ExtF W α))) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro u (rfl | rfl)
      · exact hx_int
      · exact hy_int)
  let e_top : IntermediateField.adjoin W.toAffine.FunctionField ({xE, yE} : Set (ExtF W α)) ≃ₗ[W.toAffine.FunctionField]
      ExtF W α :=
    (IntermediateField.equivOfEq hadj_top).toLinearEquiv.trans IntermediateField.topEquiv.toLinearEquiv
  exact Module.Finite.equiv e_top

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF] in
lemma finrank_extF_eq_finrank_fieldRange :
    Module.finrank W.toAffine.FunctionField (ExtF W α) =
      Module.finrank α.toRingHom.fieldRange W.toAffine.FunctionField := by
  let e₁ : W.toAffine.FunctionField ≃+* α.toRingHom.fieldRange :=
    RingEquiv.ofBijective α.toRingHom.rangeRestrict
      ⟨fun x y h => α.injective (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  exact Algebra.finrank_eq_of_equiv_equiv e₁ (extFToF W α) (RingHom.ext fun _ => rfl)

omit [IsAlgClosed K] [W.IsElliptic] in
lemma finiteDimensional_fieldRange :
    FiniteDimensional α.toRingHom.fieldRange W.toAffine.FunctionField := by
  have := finiteDimensional_extF W α
  have hpos : 0 < Module.finrank α.toRingHom.fieldRange W.toAffine.FunctionField := by
    rw [← finrank_extF_eq_finrank_fieldRange W α]
    exact Module.finrank_pos
  exact FiniteDimensional.of_finrank_pos hpos

/-- If every function vanishing at `P'` also vanishes at `P`, then `P' = P`. -/
lemma eq_of_ptVal_lt_one_imp {P' P : W.toAffine.Point}
    (hlt_imp : ∀ z : W.toAffine.FunctionField, ptVal W P' z < 1 → ptVal W P z < 1) :
    P' = P := by
  by_contra hne
  cases P' with
  | zero =>
    cases P with
    | zero => exact hne rfl
    | some x y h =>
      have hXne : XF W - algebraMap K W.toAffine.FunctionField x ≠ 0 :=
        sub_ne_zero.mpr (XF_notMem_K W x)
      have hlt0 : ptVal W .zero (XF W - algebraMap K W.toAffine.FunctionField x)⁻¹ < 1 := by
        have hord0 : ord W 0 (XF W - algebraMap K W.toAffine.FunctionField x) = -2 := by
          by_cases hx0 : x = 0
          · rw [hx0, map_zero, sub_zero]
            change -WithZero.log (valInf W (XF W)) = -2
            rw [valInf_XF W, WithZero.log_exp]
          · have hXne' : XF W ≠ 0 := fun h0 => XF_notMem_K W 0 (by rw [h0, map_zero])
            have hcne : -algebraMap K W.toAffine.FunctionField x ≠ 0 :=
              neg_ne_zero.mpr (by simpa using (FaithfulSMul.algebraMap_injective K W.toAffine.FunctionField).ne hx0)
            have hordX0 : ord W 0 (XF W) = -2 := by
              change -WithZero.log (valInf W (XF W)) = -2
              rw [valInf_XF W, WithZero.log_exp]
            have hordc0 : ord W 0 (-algebraMap K W.toAffine.FunctionField x) = 0 := by
              rw [← map_neg]; exact ord_algebraMap_K W 0 (neg_ne_zero.mpr hx0)
            rw [sub_eq_add_neg, (ord_add_eq_left_of_lt W 0 hXne' hcne (by omega)).2, hordX0]
        rw [ord_ne_zero_iff W _ (inv_ne_zero hXne), ord_inv W _ hXne]
        change WithZero.exp (- -ord W 0 (XF W - algebraMap K W.toAffine.FunctionField x)) < 1
        rw [hord0, ← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.mpr (by omega)
      have hltP := hlt_imp _ hlt0
      have hX_ltP : ptVal W (.some x y h) (XF W - algebraMap K W.toAffine.FunctionField x) < 1 := by
        have h1 : XF W - algebraMap K W.toAffine.FunctionField x =
            algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
              (CoordinateRing.XClass W.toAffine x) := by
          rw [← XA_sub_C, map_sub, XF, ← IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing]
        rw [h1]
        exact ((heightOneOfXY W h).valuation_lt_one_iff_mem _).mpr (Ideal.subset_span (by simp))
      have hprod : ptVal W (.some x y h)
          ((XF W - algebraMap K W.toAffine.FunctionField x) *
            (XF W - algebraMap K W.toAffine.FunctionField x)⁻¹) < 1 := by
        rw [map_mul]
        calc ptVal W (.some x y h) (XF W - algebraMap K W.toAffine.FunctionField x) *
              ptVal W (.some x y h) (XF W - algebraMap K W.toAffine.FunctionField x)⁻¹
            ≤ 1 * ptVal W (.some x y h) (XF W - algebraMap K W.toAffine.FunctionField x)⁻¹ :=
              mul_le_mul_of_nonneg_right hX_ltP.le zero_le
          _ = ptVal W (.some x y h) (XF W - algebraMap K W.toAffine.FunctionField x)⁻¹ := one_mul _
          _ < 1 := hltP
      rw [mul_inv_cancel₀ hXne, map_one] at hprod
      exact lt_irrefl _ hprod
  | some x' y' h' =>
    have hX_lt' : ptVal W (.some x' y' h') (XF W - algebraMap K W.toAffine.FunctionField x') < 1 := by
      have h1 : XF W - algebraMap K W.toAffine.FunctionField x' =
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (CoordinateRing.XClass W.toAffine x') := by
        rw [← XA_sub_C, map_sub, XF, ← IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing]
      rw [h1]
      exact ((heightOneOfXY W h').valuation_lt_one_iff_mem _).mpr (Ideal.subset_span (by simp))
    have hX_ltP := hlt_imp _ hX_lt'
    cases P with
    | zero =>
      have hXne : XF W - algebraMap K W.toAffine.FunctionField x' ≠ 0 :=
        sub_ne_zero.mpr (XF_notMem_K W x')
      have hord0 : ord W 0 (XF W - algebraMap K W.toAffine.FunctionField x') = -2 := by
        by_cases hx0 : x' = 0
        · rw [hx0, map_zero, sub_zero]
          change -WithZero.log (valInf W (XF W)) = -2
          rw [valInf_XF W, WithZero.log_exp]
        · have hXne' : XF W ≠ 0 := fun h0 => XF_notMem_K W 0 (by rw [h0, map_zero])
          have hcne : -algebraMap K W.toAffine.FunctionField x' ≠ 0 :=
            neg_ne_zero.mpr (by simpa using (FaithfulSMul.algebraMap_injective K W.toAffine.FunctionField).ne hx0)
          have hordX0 : ord W 0 (XF W) = -2 := by
            change -WithZero.log (valInf W (XF W)) = -2
            rw [valInf_XF W, WithZero.log_exp]
          have hordc0 : ord W 0 (-algebraMap K W.toAffine.FunctionField x') = 0 := by
            rw [← map_neg]; exact ord_algebraMap_K W 0 (neg_ne_zero.mpr hx0)
          rw [sub_eq_add_neg, (ord_add_eq_left_of_lt W 0 hXne' hcne (by omega)).2, hordX0]
      rw [ord_ne_zero_iff W _ hXne] at hX_ltP
      change WithZero.exp (-ord W 0 (XF W - algebraMap K W.toAffine.FunctionField x')) < 1 at hX_ltP
      rw [hord0, ← WithZero.exp_zero] at hX_ltP
      have := WithZero.exp_lt_exp.mp hX_ltP
      omega
    | some x y h =>
      by_cases hxx : x = x'
      · subst hxx
        have hyy : y ≠ y' := fun hy => hne (by subst hy; rfl)
        have hY_eq : YF W - algebraMap K W.toAffine.FunctionField y' =
            algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
              (CoordinateRing.YClass W.toAffine (C y')) := by
          change YF W - algebraMap K W.toAffine.FunctionField y' =
            algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
              (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C y'))
          rw [map_sub, ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing,
            ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X]]
          rfl
        have hY_lt' : ptVal W (.some x y' h') (YF W - algebraMap K W.toAffine.FunctionField y') < 1 := by
          rw [hY_eq]
          exact ((heightOneOfXY W h').valuation_lt_one_iff_mem _).mpr (Ideal.subset_span (by simp))
        have hY_ltP := hlt_imp _ hY_lt'
        rw [hY_eq] at hY_ltP
        have hmem : CoordinateRing.YClass W.toAffine (C y') ∈
            CoordinateRing.XYIdeal W.toAffine x (C y) :=
          ((heightOneOfXY W h).valuation_lt_one_iff_mem _).mp hY_ltP
        have hpol : (W.toAffine.polynomial.eval (C y)).eval x = 0 := h.1
        let e := CoordinateRing.quotientXYIdealEquiv hpol
        have hsub : CoordinateRing.YClass W.toAffine (C y) -
            CoordinateRing.YClass W.toAffine (C y') =
            algebraMap K W.toAffine.CoordinateRing (y' - y) := by
          change (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C y)) -
            (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C y')) = _
          rw [IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing,
            Polynomial.algebraMap_eq, map_sub, map_sub]; ring
        have hmem_c : algebraMap K W.toAffine.CoordinateRing (y' - y) ∈
            CoordinateRing.XYIdeal W.toAffine x (C y) := by
          rw [← hsub]; exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) hmem
        have h0 : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (y' - y))) = 0 := by
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem_c, map_zero]
        have hcomm : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (y' - y))) =
            y' - y := e.commutes (y' - y)
        exact hyy (sub_eq_zero.mp (hcomm.symm.trans h0)).symm
      · have hord0 := ord_affine_X_sub_eq_zero_of_ne W h hxx
        rw [ord_ne_zero_iff W _ (sub_ne_zero.mpr (XF_notMem_K W x')), hord0, neg_zero,
          WithZero.exp_zero] at hX_ltP
        exact lt_irrefl _ hX_ltP

set_option maxHeartbeats 800000 in
/-- Degree identity at an affine point `Q = (xQ, yQ)`: the fiber `{P | pullbackPt α P = Q}` is
finite and `∑_{pullbackPt α P = Q} pullbackIdx α P = [F : α(F)]`. -/
lemma sum_pullbackIdx_eq_finrank_affine {xQ yQ : K} (hQ : W.toAffine.Nonsingular xQ yQ) :
    ∃ S : Finset W.toAffine.Point,
      (∀ P : W.toAffine.Point, P ∈ S ↔ pullbackPt W α P = Point.some xQ yQ hQ) ∧
      ∑ P ∈ S, pullbackIdx W α P =
        Module.finrank α.toRingHom.fieldRange W.toAffine.FunctionField := by
  set A := W.toAffine.CoordinateRing
  set F := W.toAffine.FunctionField
  set R := integralClosure W.toAffine.CoordinateRing (ExtF W α)
  have : FiniteDimensional F (ExtF W α) := finiteDimensional_extF W α
  have : Algebra.IsAlgebraic F (ExtF W α) := Algebra.IsAlgebraic.of_finite F (ExtF W α)
  have : Algebra.IsSeparable F (ExtF W α) := inferInstance
  have : IsFractionRing R (ExtF W α) :=
    IsIntegralClosure.isFractionRing_of_finite_extension W.toAffine.CoordinateRing F (ExtF W α) R
  have : IsDedekindDomain R :=
    integralClosure.isDedekindDomain W.toAffine.CoordinateRing F (ExtF W α)
  have : Module.Finite W.toAffine.CoordinateRing R :=
    IsIntegralClosure.finite W.toAffine.CoordinateRing F (ExtF W α) R
  have : Module.IsTorsionFree W.toAffine.CoordinateRing (ExtF W α) :=
    .trans_faithfulSMul W.toAffine.CoordinateRing F (ExtF W α)
  have : Module.IsTorsionFree W.toAffine.CoordinateRing R :=
    IsIntegralClosure.isTorsionFree W.toAffine.CoordinateRing (ExtF W α)
  have : Module.Flat W.toAffine.CoordinateRing R := inferInstance
  set p : Ideal W.toAffine.CoordinateRing := (heightOneOfXY W hQ).asIdeal
  have hp_prime : p.IsPrime := (heightOneOfXY W hQ).isPrime
  have hp_ne : p ≠ ⊥ := (heightOneOfXY W hQ).ne_bot
  have hp_max : p.IsMaximal := hp_prime.isMaximal hp_ne
  -- Helper: algebraMap A R is injective
  have hAR_inj : Function.Injective (algebraMap W.toAffine.CoordinateRing R) :=
    FaithfulSMul.algebraMap_injective W.toAffine.CoordinateRing R
  have hRE_inj : Function.Injective (algebraMap R (ExtF W α)) :=
    IsFractionRing.injective R (ExtF W α)
  -- Each q ∈ p.primesOver R is nonzero and corresponds to a unique point P_q
  have hq_ne_bot : ∀ q : p.primesOver R, q.1 ≠ ⊥ := by
    intro q hbot
    have hX_mem : CoordinateRing.XClass W.toAffine xQ ∈ p := Ideal.subset_span (by simp)
    have hX_q : algebraMap W.toAffine.CoordinateRing R (CoordinateRing.XClass W.toAffine xQ) ∈ q.1 := by
      have := q.2.2
      rw [Ideal.over_def q.1 p] at hX_mem
      exact hX_mem
    rw [hbot, Ideal.mem_bot] at hX_q
    exact CoordinateRing.XClass_ne_zero xQ (hAR_inj (hX_q.trans (map_zero _).symm))
  -- For each q ∈ p.primesOver R, its adic valuation equals ptVal W P for a unique P
  have hq_pt : ∀ q : p.primesOver R,
      ∃! P : W.toAffine.Point, ∀ f : F,
        (HeightOneSpectrum.valuation (ExtF W α) ⟨q.1, q.2.1, hq_ne_bot q⟩) ((extFToF W α).symm f) =
          ptVal W P f := by
    intro q
    set vq : HeightOneSpectrum R := ⟨q.1, q.2.1, hq_ne_bot q⟩
    let w : Valuation F (WithZero (Multiplicative ℤ)) :=
      (vq.valuation (ExtF W α)).comap (extFToF W α).symm.toRingHom
    have hw_K : ∀ c : K, c ≠ 0 → w (algebraMap K F c) = 1 := by
      intro c hc
      change vq.valuation (ExtF W α) ((extFToF W α).symm (algebraMap K F c)) = 1
      have hcR : (extFToF W α).symm (algebraMap K F c) =
          algebraMap R (ExtF W α) (algebraMap W.toAffine.CoordinateRing R (algebraMap K _ c)) := by
        apply (extFToF W α).injective
        rw [(extFToF W α).apply_symm_apply, ← IsScalarTower.algebraMap_apply W.toAffine.CoordinateRing R,
          extFToF_algebraMap_A, ← IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing,
          AlgHom.commutes]
      rw [hcR, vq.valuation_eq_one_iff_notMem]
      intro hmem
      have h1 : (1 : R) ∈ vq.asIdeal := by
        have hmul : algebraMap W.toAffine.CoordinateRing R (algebraMap K _ c⁻¹) *
            algebraMap W.toAffine.CoordinateRing R (algebraMap K _ c) = 1 := by
          rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
        rw [← hmul]
        exact Ideal.mul_mem_left _ _ hmem
      exact vq.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hw_nontriv : ∃ f : F, f ≠ 0 ∧ w f ≠ 1 := by
      obtain ⟨π, hπ⟩ := vq.intValuation_exists_uniformizer
      have hπ0 : π ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hπ; exact absurd hπ.symm WithZero.exp_ne_zero
      refine ⟨extFToF W α (algebraMap R (ExtF W α) π), ?_, ?_⟩
      · intro h0
        have h1 : algebraMap R (ExtF W α) π = 0 :=
          (extFToF W α).injective (h0.trans (map_zero _).symm)
        exact hπ0 (hRE_inj (h1.trans (map_zero _).symm))
      · change vq.valuation (ExtF W α) ((extFToF W α).symm (extFToF W α (algebraMap R (ExtF W α) π))) ≠ 1
        rw [(extFToF W α).symm_apply_apply, HeightOneSpectrum.valuation_of_algebraMap, hπ]
        intro h1
        have : (-1 : ℤ) = 0 := WithZero.exp_injective (h1.trans WithZero.exp_zero.symm)
        omega
    obtain ⟨⟨P, ⟨e, he⟩⟩, hspec, huniq⟩ := existsUnique_ptVal_of_valuation W w hw_K hw_nontriv
    -- Uniformizer forces e = 1
    have he1 : e = 1 := by
      obtain ⟨π, hπ⟩ := vq.intValuation_exists_uniformizer
      have hπ0 : π ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hπ; exact absurd hπ.symm WithZero.exp_ne_zero
      set fπ : F := extFToF W α (algebraMap R (ExtF W α) π)
      have hfπ0 : fπ ≠ 0 := fun h0 => hπ0 (hRE_inj ((extFToF W α).injective
        (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm))
      have hlog := hspec fπ hfπ0
      have hwπ : w fπ = WithZero.exp (-1 : ℤ) := by
        change vq.valuation (ExtF W α) ((extFToF W α).symm (extFToF W α (algebraMap R (ExtF W α) π))) = _
        rw [(extFToF W α).symm_apply_apply, HeightOneSpectrum.valuation_of_algebraMap, hπ]
      rw [hwπ, WithZero.log_exp] at hlog
      have hdvd : (e : ℤ) ∣ -1 := ⟨WithZero.log (ptVal W P fπ), hlog⟩
      have hdvd1 : (e : ℤ) ∣ 1 := dvd_neg.mp hdvd
      have hle : e ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd one_pos hdvd1)
      omega
    have hval_eq : ∀ f : F, w f = ptVal W P f := by
      intro f
      by_cases hf : f = 0
      · simp [hf]
      have hlog := hspec f hf
      dsimp only at hlog
      rw [he1, Nat.cast_one, one_mul] at hlog
      rw [← WithZero.exp_log ((Valuation.ne_zero_iff w).mpr hf),
        ← WithZero.exp_log ((Valuation.ne_zero_iff (ptVal W P)).mpr hf), hlog]
    refine ⟨P, hval_eq, ?_⟩
    intro P' hP'
    have h1 : ∀ f : F, f ≠ 0 → WithZero.log (w f) = ((1 : ℕ) : ℤ) * WithZero.log (ptVal W P' f) := by
      intro f _
      change WithZero.log (vq.valuation (ExtF W α) ((extFToF W α).symm f)) = _
      rw [hP' f, Nat.cast_one, one_mul]
    have h2 : ∀ f : F, f ≠ 0 → WithZero.log (w f) = ((1 : ℕ) : ℤ) * WithZero.log (ptVal W P f) := by
      intro f _; rw [hval_eq f, Nat.cast_one, one_mul]
    have heq := (huniq (P', ⟨1, one_pos⟩) h1).trans (huniq (P, ⟨1, one_pos⟩) h2).symm
    exact congrArg Prod.fst heq
  -- Choose the point P_q for each q ∈ p.primesOver R
  let P_of : p.primesOver R → W.toAffine.Point := fun q => (hq_pt q).choose
  have hP_of_val : ∀ (q : p.primesOver R) (f : F),
      (HeightOneSpectrum.valuation (ExtF W α) ⟨q.1, q.2.1, hq_ne_bot q⟩) ((extFToF W α).symm f) =
        ptVal W (P_of q) f := fun q => (hq_pt q).choose_spec.1
  -- Key properties of P_of q: pullbackPt = Q, ramificationIdx = pullbackIdx, inertiaDeg = 1
  have hP_of_pb : ∀ q : p.primesOver R, pullbackPt W α (P_of q) = Point.some xQ yQ hQ := by
    intro q
    set vq : HeightOneSpectrum R := ⟨q.1, q.2.1, hq_ne_bot q⟩
    have hlt_of_mem : ∀ a : W.toAffine.CoordinateRing, a ∈ p →
        ptVal W (P_of q) (α (algebraMap W.toAffine.CoordinateRing F a)) < 1 := by
      intro a ha
      rw [← hP_of_val q]
      have ha_eq : (extFToF W α).symm (α (algebraMap W.toAffine.CoordinateRing F a)) =
          algebraMap R (ExtF W α) (algebraMap W.toAffine.CoordinateRing R a) := by
        apply (extFToF W α).injective
        rw [(extFToF W α).apply_symm_apply, ← IsScalarTower.algebraMap_apply W.toAffine.CoordinateRing R,
          extFToF_algebraMap_A]
      rw [ha_eq]
      refine (vq.valuation_lt_one_iff_mem _).mpr ?_
      have := q.2.2
      rw [Ideal.over_def q.1 p] at ha
      exact ha
    have hX_ne : XF W - algebraMap K F xQ ≠ 0 := sub_ne_zero.mpr (XF_notMem_K W xQ)
    have hY_ne : YF W - algebraMap K F yQ ≠ 0 := by
      intro h0
      have hY_eq : YF W = algebraMap K F yQ := sub_eq_zero.mp h0
      by_cases hy0 : yQ = 0
      · have := valInf_YF W
        rw [hY_eq, hy0, map_zero, map_zero] at this
        exact absurd this.symm WithZero.exp_ne_zero
      · have := ptVal_algebraMap_K W .zero hy0
        change valInf W _ = 1 at this
        rw [← hY_eq, valInf_YF W] at this
        have h30 : (3 : ℤ) = 0 := WithZero.exp_injective (this.trans WithZero.exp_zero.symm)
        omega
    have hX_lt : ptVal W (P_of q) (α (XF W - algebraMap K F xQ)) < 1 := by
      have hX_eq : XF W - algebraMap K F xQ =
          algebraMap W.toAffine.CoordinateRing F (CoordinateRing.XClass W.toAffine xQ) := by
        rw [← XA_sub_C, map_sub, XF, ← IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing]
      rw [hX_eq]
      exact hlt_of_mem _ (Ideal.subset_span (by simp))
    have hY_lt : ptVal W (P_of q) (α (YF W - algebraMap K F yQ)) < 1 := by
      have hY_eq : YF W - algebraMap K F yQ =
          algebraMap W.toAffine.CoordinateRing F (CoordinateRing.YClass W.toAffine (C yQ)) := by
        change YF W - algebraMap K F yQ =
          algebraMap W.toAffine.CoordinateRing F
            (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C yQ))
        rw [map_sub, ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing,
          ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X]]
        rfl
      rw [hY_eq]
      exact hlt_of_mem _ (Ideal.subset_span (by simp))
    have hαX_ne : α (XF W - algebraMap K F xQ) ≠ 0 :=
      fun h0 => hX_ne (α.injective (h0.trans (map_zero α).symm))
    have hαY_ne : α (YF W - algebraMap K F yQ) ≠ 0 :=
      fun h0 => hY_ne (α.injective (h0.trans (map_zero α).symm))
    have hordX_pos : 0 < ord W (pullbackPt W α (P_of q)) (XF W - algebraMap K F xQ) := by
      have h1 : 0 < ord W (P_of q) (α (XF W - algebraMap K F xQ)) := by
        rw [ord_ne_zero_iff W _ hαX_ne, ← WithZero.exp_zero] at hX_lt
        have := WithZero.exp_lt_exp.mp hX_lt; omega
      rw [ord_pullback W α (P_of q) hX_ne] at h1
      have he_pos : (0 : ℤ) < (pullbackIdx W α (P_of q) : ℤ) :=
        Int.natCast_pos.mpr (pullbackIdx_pos W α (P_of q))
      nlinarith
    have hordY_pos : 0 < ord W (pullbackPt W α (P_of q)) (YF W - algebraMap K F yQ) := by
      have h1 : 0 < ord W (P_of q) (α (YF W - algebraMap K F yQ)) := by
        rw [ord_ne_zero_iff W _ hαY_ne, ← WithZero.exp_zero] at hY_lt
        have := WithZero.exp_lt_exp.mp hY_lt; omega
      rw [ord_pullback W α (P_of q) hY_ne] at h1
      have he_pos : (0 : ℤ) < (pullbackIdx W α (P_of q) : ℤ) :=
        Int.natCast_pos.mpr (pullbackIdx_pos W α (P_of q))
      nlinarith
    cases hR : pullbackPt W α (P_of q) with
    | zero =>
      rw [hR] at hordX_pos
      have hord0 : ord W 0 (XF W - algebraMap K F xQ) = -2 := by
        by_cases hx0 : xQ = 0
        · rw [hx0, map_zero, sub_zero]
          change -WithZero.log (valInf W (XF W)) = -2
          rw [valInf_XF W, WithZero.log_exp]
        · have hXne' : XF W ≠ 0 := fun h0 => XF_notMem_K W 0 (by rw [h0, map_zero])
          have hcne : -algebraMap K F xQ ≠ 0 :=
            neg_ne_zero.mpr (by simpa using (FaithfulSMul.algebraMap_injective K F).ne hx0)
          have hordX0 : ord W 0 (XF W) = -2 := by
            change -WithZero.log (valInf W (XF W)) = -2
            rw [valInf_XF W, WithZero.log_exp]
          have hordc0 : ord W 0 (-algebraMap K F xQ) = 0 := by
            rw [← map_neg]; exact ord_algebraMap_K W 0 (neg_ne_zero.mpr hx0)
          rw [sub_eq_add_neg, (ord_add_eq_left_of_lt W 0 hXne' hcne (by omega)).2, hordX0]
      change 0 < ord W 0 _ at hordX_pos
      omega
    | some xR yR hR_ns =>
      rw [hR] at hordX_pos hordY_pos
      have hxR : xR = xQ := by
        by_contra hne
        have h0 := ord_affine_X_sub_eq_zero_of_ne W hR_ns hne
        dsimp only [F] at hordX_pos
        omega
      have hyR : yR = yQ := by
        have hlt1 : ptVal W (.some xR yR hR_ns) (YF W - algebraMap K F yQ) < 1 := by
          rw [ord_ne_zero_iff W _ hY_ne, ← WithZero.exp_zero]
          exact WithZero.exp_lt_exp.mpr (by omega)
        have hY_eq : YF W - algebraMap K F yQ =
            algebraMap W.toAffine.CoordinateRing F (CoordinateRing.YClass W.toAffine (C yQ)) := by
          change YF W - algebraMap K F yQ =
            algebraMap W.toAffine.CoordinateRing F
              (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C yQ))
          rw [map_sub, ← IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing,
            ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X]]
          rfl
        rw [hY_eq] at hlt1
        have hmem : CoordinateRing.YClass W.toAffine (C yQ) ∈
            CoordinateRing.XYIdeal W.toAffine xR (C yR) :=
          ((heightOneOfXY W hR_ns).valuation_lt_one_iff_mem _).mp hlt1
        have hpol : (W.toAffine.polynomial.eval (C yR)).eval xR = 0 := hR_ns.1
        let e := CoordinateRing.quotientXYIdealEquiv hpol
        have hsub : CoordinateRing.YClass W.toAffine (C yR) -
            CoordinateRing.YClass W.toAffine (C yQ) =
            algebraMap K W.toAffine.CoordinateRing (yQ - yR) := by
          change (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C yR)) -
            (CoordinateRing.mk W.toAffine Y - algebraMap K[X] _ (C yQ)) = _
          rw [IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing,
            Polynomial.algebraMap_eq, map_sub, map_sub]; ring
        have hmem_c : algebraMap K W.toAffine.CoordinateRing (yQ - yR) ∈
            CoordinateRing.XYIdeal W.toAffine xR (C yR) := by
          rw [← hsub]
          exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) hmem
        have h0 : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (yQ - yR))) = 0 := by
          rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem_c, map_zero]
        have hcomm : e (Ideal.Quotient.mk _ (algebraMap K W.toAffine.CoordinateRing (yQ - yR))) =
            yQ - yR := e.commutes (yQ - yR)
        exact (sub_eq_zero.mp (hcomm.symm.trans h0)).symm
      subst hxR; subst hyR
      rfl
  -- Ramification index equals pullbackIdx
  have hP_of_ram : ∀ q : p.primesOver R,
      q.1.ramificationIdx W.toAffine.CoordinateRing = pullbackIdx W α (P_of q) := by
    intro q
    have : q.1.IsPrime := q.2.1
    have : q.1.LiesOver p := q.2.2
    set vq : HeightOneSpectrum R := ⟨q.1, q.2.1, hq_ne_bot q⟩
    have hpR_ne : p.map (algebraMap W.toAffine.CoordinateRing R) ≠ ⊥ := by
      intro hbot
      have hX_mem : CoordinateRing.XClass W.toAffine xQ ∈ p := Ideal.subset_span (by simp)
      have hmem : algebraMap W.toAffine.CoordinateRing R (CoordinateRing.XClass W.toAffine xQ) ∈
          p.map (algebraMap W.toAffine.CoordinateRing R) := Ideal.mem_map_of_mem _ hX_mem
      rw [hbot, Ideal.mem_bot] at hmem
      exact CoordinateRing.XClass_ne_zero xQ (hAR_inj (hmem.trans (map_zero _).symm))
    have hram_eq : q.1.ramificationIdx W.toAffine.CoordinateRing =
        multiplicity q.1 (p.map (algebraMap W.toAffine.CoordinateRing R)) :=
      Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p q.1 hpR_ne
    have hq_prime_el : Prime q.1 := Ideal.prime_of_isPrime (hq_ne_bot q) q.2.1
    have hfin_p : FiniteMultiplicity q.1 (p.map (algebraMap W.toAffine.CoordinateRing R)) :=
      FiniteMultiplicity.of_prime_left hq_prime_el hpR_ne
    set xR : R := algebraMap W.toAffine.CoordinateRing R (CoordinateRing.XClass W.toAffine xQ)
    have hxR_ne : xR ≠ 0 := fun h0 =>
      CoordinateRing.XClass_ne_zero xQ (hAR_inj (h0.trans (map_zero _).symm))
    have hxR_span : Ideal.span {xR} =
        (Ideal.span {CoordinateRing.XClass W.toAffine xQ}).map
          (algebraMap W.toAffine.CoordinateRing R) := by
      rw [Ideal.map_span, Set.image_singleton]
    -- Compute ord W (P_of q) (α (XF - xQ)) in terms of emultiplicity q.1 (Ideal.span {xR})
    have hX_ne : XF W - algebraMap K F xQ ≠ 0 := sub_ne_zero.mpr (XF_notMem_K W xQ)
    have hαX_ne : α (XF W - algebraMap K F xQ) ≠ 0 :=
      fun h0 => hX_ne (α.injective (h0.trans (map_zero α).symm))
    have hval_xR : vq.intValuation xR = ptVal W (P_of q) (α (XF W - algebraMap K F xQ)) := by
      rw [← hP_of_val q, ← HeightOneSpectrum.valuation_of_algebraMap (K := ExtF W α)]
      congr 1
      apply (extFToF W α).injective
      rw [(extFToF W α).apply_symm_apply]
      dsimp only [xR]
      change extFToF W α (algebraMap R (ExtF W α)
        (algebraMap W.toAffine.CoordinateRing R (CoordinateRing.XClass W.toAffine xQ))) = _
      rw [← IsScalarTower.algebraMap_apply W.toAffine.CoordinateRing R, extFToF_algebraMap_A]
      congr 1
      rw [← XA_sub_C, map_sub, XF, ← IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing]
    have hord_emult : ∀ m : ℕ, emultiplicity q.1 (Ideal.span {xR}) = (m : ℕ∞) →
        ord W (P_of q) (α (XF W - algebraMap K F xQ)) = (m : ℤ) := by
      intro m hm
      have hle : vq.intValuation xR ≤ WithZero.exp (-(m : ℤ)) :=
        (vq.intValuation_le_exp_iff_le_emultiplicity).mpr (by rw [hm])
      have hge : WithZero.exp (-(m : ℤ)) ≤ vq.intValuation xR :=
        (vq.exp_le_intValuation_iff_emultiplicity_le).mpr (by rw [hm])
      have heq_v : ptVal W (P_of q) (α (XF W - algebraMap K F xQ)) = WithZero.exp (-(m : ℤ)) :=
        hval_xR.symm.trans (le_antisymm hle hge)
      simp only [ord, heq_v, WithZero.log_exp, neg_neg]
    have hpb_eq : ord W (P_of q) (α (XF W - algebraMap K F xQ)) =
        (pullbackIdx W α (P_of q) : ℤ) * ord W (.some xQ yQ hQ) (XF W - algebraMap K F xQ) := by
      rw [ord_pullback W α (P_of q) hX_ne, hP_of_pb q]
    have hneg_y : W.toAffine.negY xQ yQ = -yQ := by simp [WeierstrassCurve.Affine.negY]
    have hmul_ideal := CoordinateRing.XYIdeal_neg_mul hQ
    rw [hneg_y] at hmul_ideal
    by_cases hy0 : yQ = 0
    · subst hy0
      have hspan_p2 : Ideal.span {xR} = (p.map (algebraMap W.toAffine.CoordinateRing R)) ^ 2 := by
        rw [hxR_span, ← Ideal.map_pow, sq]
        congr 1
        simpa [p, heightOneOfXY, CoordinateRing.XIdeal] using hmul_ideal.symm
      have hem : emultiplicity q.1 (Ideal.span {xR}) =
          ((2 * q.1.ramificationIdx W.toAffine.CoordinateRing : ℕ) : ℕ∞) := by
        rw [hspan_p2, emultiplicity_pow hq_prime_el, hram_eq, hfin_p.emultiplicity_eq_multiplicity]
        norm_cast
      have hord1 := hord_emult _ hem
      have hordQ : ord W (.some xQ 0 hQ) (XF W - algebraMap K F xQ) = 2 := by
        simp only [ord, F, (ptVal_Y_of_y_eq_zero W hQ).1, WithZero.log_exp, neg_neg]
      rw [hord1, hordQ] at hpb_eq
      push_cast at hpb_eq
      omega
    · have hns_neg : W.toAffine.Nonsingular xQ (-yQ) := by
        rw [← hneg_y]; exact (nonsingular_neg xQ yQ).mpr hQ
      set p' : Ideal W.toAffine.CoordinateRing := (heightOneOfXY W hns_neg).asIdeal
      have hp'_ne_p : p' ≠ p := by
        intro heq
        have h2 := (heightOneOfXY_injective W (HeightOneSpectrum.ext heq)).2
        have h2y : (2 : K) * yQ = 0 := by linear_combination -h2
        exact hy0 ((mul_eq_zero.mp h2y).resolve_left two_ne_zero)
      have hspan_prod : Ideal.span {xR} =
          p'.map (algebraMap W.toAffine.CoordinateRing R) *
          p.map (algebraMap W.toAffine.CoordinateRing R) := by
        rw [hxR_span, ← Ideal.map_mul]
        congr 1
        simpa [p, p', heightOneOfXY, CoordinateRing.XIdeal] using hmul_ideal.symm
      have hnot_dvd : ¬ q.1 ∣ p'.map (algebraMap W.toAffine.CoordinateRing R) := by
        rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
        intro hle
        have hcomap : q.1.comap (algebraMap W.toAffine.CoordinateRing R) = p :=
          (Ideal.over_def q.1 p).symm
        rw [hcomap] at hle
        have hp'_max : p'.IsMaximal := (heightOneOfXY W hns_neg).isPrime.isMaximal (heightOneOfXY W hns_neg).ne_bot
        exact hp'_ne_p (hp'_max.eq_of_le hp_prime.ne_top hle)
      have hem_p' : emultiplicity q.1 (p'.map (algebraMap W.toAffine.CoordinateRing R)) = 0 :=
        emultiplicity_eq_zero.mpr hnot_dvd
      have hem : emultiplicity q.1 (Ideal.span {xR}) =
          ((q.1.ramificationIdx W.toAffine.CoordinateRing : ℕ) : ℕ∞) := by
        rw [hspan_prod, emultiplicity_mul hq_prime_el, hem_p', zero_add, hram_eq,
          hfin_p.emultiplicity_eq_multiplicity]
      have hord1 := hord_emult _ hem
      have hordQ : ord W (.some xQ yQ hQ) (XF W - algebraMap K F xQ) = 1 := by
        simp only [ord, F, ptVal_X_sub_of_y_ne_zero W hQ hy0, WithZero.log_exp, neg_neg]
      rw [hord1, hordQ] at hpb_eq
      omega
  -- Inertia degree is 1 for every q ∈ p.primesOver R
  have hP_of_inert : ∀ q : p.primesOver R, q.1.inertiaDeg W.toAffine.CoordinateRing = 1 := by
    intro q
    have : q.1.IsPrime := q.2.1
    have : q.1.LiesOver p := q.2.2
    have hq_max : q.1.IsMaximal := q.2.1.isMaximal (hq_ne_bot q)
    rw [Ideal.inertiaDeg_eq_of_isMaximal p q.1]
    let _ : Field (W.toAffine.CoordinateRing ⧸ p) := Ideal.Quotient.field p
    let _ : Field (R ⧸ q.1) := Ideal.Quotient.field q.1
    have hsurj : Function.Surjective (algebraMap (W.toAffine.CoordinateRing ⧸ p) (R ⧸ q.1)) := by
      intro z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      set vq : HeightOneSpectrum R := ⟨q.1, q.2.1, hq_ne_bot q⟩
      have hv_le : ptVal W (P_of q) (extFToF W α (algebraMap R (ExtF W α) r)) ≤ 1 := by
        rw [← hP_of_val q, (extFToF W α).symm_apply_apply, HeightOneSpectrum.valuation_of_algebraMap]
        exact HeightOneSpectrum.intValuation_le_one _ _
      obtain ⟨c, hc⟩ := exists_sub_algebraMap_lt_one W (P_of q) hv_le
      refine ⟨Ideal.Quotient.mk p (algebraMap K W.toAffine.CoordinateRing c), ?_⟩
      change Ideal.Quotient.mk q.1 (algebraMap W.toAffine.CoordinateRing R
        (algebraMap K W.toAffine.CoordinateRing c)) = Ideal.Quotient.mk q.1 r
      symm
      rw [Ideal.Quotient.eq]
      rw [← hP_of_val q] at hc
      have hdiff_eq : (extFToF W α).symm
          (extFToF W α (algebraMap R (ExtF W α) r) - algebraMap K F c) =
          algebraMap R (ExtF W α)
            (r - algebraMap W.toAffine.CoordinateRing R (algebraMap K W.toAffine.CoordinateRing c)) := by
        apply (extFToF W α).injective
        rw [(extFToF W α).apply_symm_apply, map_sub, map_sub,
          ← IsScalarTower.algebraMap_apply W.toAffine.CoordinateRing R, extFToF_algebraMap_A,
          ← IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing, AlgHom.commutes]
      rw [hdiff_eq] at hc
      exact (vq.valuation_lt_one_iff_mem _).mp hc
    have hbij : Function.Bijective (algebraMap (W.toAffine.CoordinateRing ⧸ p) (R ⧸ q.1)) :=
      ⟨RingHom.injective _, hsurj⟩
    let eQ : (W.toAffine.CoordinateRing ⧸ p) ≃ₗ[W.toAffine.CoordinateRing ⧸ p] (R ⧸ q.1) :=
      LinearEquiv.ofBijective (Algebra.linearMap _ _) hbij
    rw [← eQ.finrank_eq, Module.finrank_self]
  -- P_of is injective
  have hP_of_inj : Function.Injective P_of := by
    intro q₁ q₂ hPe
    apply Subtype.ext
    ext r
    set vq₁ : HeightOneSpectrum R := ⟨q₁.1, q₁.2.1, hq_ne_bot q₁⟩
    set vq₂ : HeightOneSpectrum R := ⟨q₂.1, q₂.2.1, hq_ne_bot q₂⟩
    have h1 : r ∈ q₁.1 ↔ ptVal W (P_of q₁) (extFToF W α (algebraMap R (ExtF W α) r)) < 1 := by
      rw [← hP_of_val q₁, (extFToF W α).symm_apply_apply]
      exact (vq₁.valuation_lt_one_iff_mem r).symm
    have h2 : r ∈ q₂.1 ↔ ptVal W (P_of q₂) (extFToF W α (algebraMap R (ExtF W α) r)) < 1 := by
      rw [← hP_of_val q₂, (extFToF W α).symm_apply_apply]
      exact (vq₂.valuation_lt_one_iff_mem r).symm
    rw [h1, h2, hPe]
  -- P_of is surjective onto {P | pullbackPt W α P = Q}
  have hP_of_surj : ∀ P : W.toAffine.Point, pullbackPt W α P = Point.some xQ yQ hQ →
      ∃ q : p.primesOver R, P_of q = P := by
    intro P hP
    -- First show ptVal W P (extFToF r) ≤ 1 for all r ∈ R
    have hR_le : ∀ r : R, ptVal W P (extFToF W α (algebraMap R (ExtF W α) r)) ≤ 1 := by
      intro r
      obtain ⟨g, hg_monic, hg_eval⟩ := r.2
      by_contra hgt
      push Not at hgt
      set v := ptVal W P
      set x := extFToF W α (algebraMap R (ExtF W α) r)
      have hx_gt : 1 < v x := hgt
      have hαA_le : ∀ a : W.toAffine.CoordinateRing,
          v (α (algebraMap W.toAffine.CoordinateRing F a)) ≤ 1 := by
        intro a
        by_cases ha0 : a = 0
        · simp [ha0]
        have haF : algebraMap W.toAffine.CoordinateRing F a ≠ 0 := by
          simpa using (IsFractionRing.injective W.toAffine.CoordinateRing F).ne ha0
        have hαa : α (algebraMap W.toAffine.CoordinateRing F a) ≠ 0 :=
          fun h0 => haF (α.injective (h0.trans (map_zero α).symm))
        have hleQ : ptVal W (.some xQ yQ hQ) (algebraMap W.toAffine.CoordinateRing F a) ≤ 1 := by
          change (heightOneOfXY W hQ).valuation F (algebraMap _ _ a) ≤ 1
          rw [HeightOneSpectrum.valuation_of_algebraMap]
          exact HeightOneSpectrum.intValuation_le_one _ _
        have hordQ : 0 ≤ ord W (.some xQ yQ hQ) (algebraMap W.toAffine.CoordinateRing F a) := by
          rw [ord_ne_zero_iff W _ haF, ← WithZero.exp_zero] at hleQ
          have := WithZero.exp_le_exp.mp hleQ; omega
        have hordP : 0 ≤ ord W P (α (algebraMap W.toAffine.CoordinateRing F a)) := by
          rw [ord_pullback W α P haF, hP]
          exact mul_nonneg (Int.natCast_nonneg _) hordQ
        rw [ord_ne_zero_iff W _ hαa, ← WithZero.exp_zero]
        exact WithZero.exp_le_exp.mpr (by omega)
      -- From g(r) = 0, x^n = - ∑_{i < n} α(g.coeff i) x^i, impossible since v(x^n) > v(each term)
      have heval_F : Polynomial.eval₂
          (α.toRingHom.comp (algebraMap W.toAffine.CoordinateRing F)) x g = 0 := by
        have h1 := congrArg (extFToF W α) hg_eval
        rw [map_zero] at h1
        rw [← h1, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, map_pow, extFToF_algebraMap_A]
        rfl
      set n := g.natDegree
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hg_monic.coeff_natDegree,
        map_one, one_mul] at heval_F
      have hxpow_eq : x ^ n = -(∑ i ∈ Finset.range n,
          α (algebraMap W.toAffine.CoordinateRing F (g.coeff i)) * x ^ i) :=
        eq_neg_of_add_eq_zero_right heval_F
      have hlt_sum : v (∑ i ∈ Finset.range n,
          α (algebraMap W.toAffine.CoordinateRing F (g.coeff i)) * x ^ i) < v (x ^ n) := by
        have h0lt1 : (0 : WithZero (Multiplicative ℤ)) < 1 := WithZero.zero_lt_coe 1
        have hterm : ∀ i ∈ Finset.range n,
            v (α (algebraMap W.toAffine.CoordinateRing F (g.coeff i)) * x ^ i) < v (x ^ n) := by
          intro i hi
          have hin : i < n := Finset.mem_range.mp hi
          rw [map_mul, map_pow, map_pow]
          have hxi_lt : v x ^ i < v x ^ n := by
            have hvx_ne : v x ≠ 0 := ne_of_gt (lt_trans h0lt1 hx_gt)
            rw [← WithZero.exp_log hvx_ne] at hx_gt ⊢
            have hlog_pos : 0 < WithZero.log (v x) := by
              rw [← WithZero.exp_zero] at hx_gt; exact WithZero.exp_lt_exp.mp hx_gt
            rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
            exact WithZero.exp_lt_exp.mpr (by simp only [nsmul_eq_mul]; nlinarith)
          calc v (α (algebraMap W.toAffine.CoordinateRing F (g.coeff i))) * v x ^ i
              ≤ 1 * v x ^ i := mul_le_mul_of_nonneg_right (hαA_le _) zero_le
            _ = v x ^ i := one_mul _
            _ < v x ^ n := hxi_lt
        have hsup : ∀ s : Finset ℕ, (∀ i ∈ s,
            v (α (algebraMap W.toAffine.CoordinateRing F (g.coeff i)) * x ^ i) < v (x ^ n)) →
            v (∑ i ∈ s, α (algebraMap W.toAffine.CoordinateRing F (g.coeff i)) * x ^ i) < v (x ^ n) := by
          intro s hs
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty, map_zero]
            have h1le : (1 : WithZero (Multiplicative ℤ)) ≤ v x ^ n := by
              have hvx_ne : v x ≠ 0 := ne_of_gt (lt_trans h0lt1 hx_gt)
              rw [← WithZero.exp_log hvx_ne] at hx_gt ⊢
              have hlog_pos : 0 < WithZero.log (v x) := by
                rw [← WithZero.exp_zero] at hx_gt; exact WithZero.exp_lt_exp.mp hx_gt
              rw [← WithZero.exp_nsmul, ← WithZero.exp_zero]
              exact WithZero.exp_le_exp.mpr (by simp only [nsmul_eq_mul]; nlinarith)
            rw [map_pow]
            exact lt_of_lt_of_le h0lt1 h1le
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact lt_of_le_of_lt (v.map_add _ _) (max_lt (hs a (Finset.mem_insert_self a s))
              (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))))
        exact hsup (Finset.range n) hterm
      rw [hxpow_eq, Valuation.map_neg] at hlt_sum
      exact lt_irrefl _ hlt_sum
    -- Form prime ideal q_ideal = {r ∈ R | ptVal W P r < 1} lying over p
    let q_ideal : Ideal R :=
      { carrier := {r : R | ptVal W P (extFToF W α (algebraMap R (ExtF W α) r)) < 1}
        add_mem' := fun {a b} ha hb => by
          show ptVal W P _ < 1
          rw [map_add, map_add]
          exact lt_of_le_of_lt ((ptVal W P).map_add _ _) (max_lt ha hb)
        zero_mem' := by
          show ptVal W P _ < 1
          simp only [map_zero]
          exact WithZero.zero_lt_coe 1
        smul_mem' := fun c {x} hx => by
          show ptVal W P _ < 1
          rw [smul_eq_mul, map_mul, map_mul, map_mul]
          calc ptVal W P (extFToF W α (algebraMap R (ExtF W α) c)) *
                ptVal W P (extFToF W α (algebraMap R (ExtF W α) x))
              ≤ 1 * ptVal W P (extFToF W α (algebraMap R (ExtF W α) x)) :=
                mul_le_mul_of_nonneg_right (hR_le c) zero_le
            _ = ptVal W P (extFToF W α (algebraMap R (ExtF W α) x)) := one_mul _
            _ < 1 := hx }
    have hq_prime : q_ideal.IsPrime := by
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : R) ∈ q_ideal := htop.symm ▸ Submodule.mem_top
        change ptVal W P (extFToF W α (algebraMap R (ExtF W α) 1)) < 1 at h1
        simp only [map_one] at h1
        exact lt_irrefl _ h1
      · intro a b hab
        by_contra hnot
        push Not at hnot
        have ha1 : ptVal W P (extFToF W α (algebraMap R (ExtF W α) a)) = 1 :=
          le_antisymm (hR_le a) (not_lt.mp hnot.1)
        have hb1 : ptVal W P (extFToF W α (algebraMap R (ExtF W α) b)) = 1 :=
          le_antisymm (hR_le b) (not_lt.mp hnot.2)
        change ptVal W P (extFToF W α (algebraMap R (ExtF W α) (a * b))) < 1 at hab
        rw [map_mul, map_mul, map_mul, ha1, hb1, mul_one] at hab
        exact lt_irrefl _ hab
    have hq_over : q_ideal.LiesOver p := by
      rw [Ideal.liesOver_iff, Ideal.under]
      ext a
      simp only [Ideal.mem_comap]
      rw [Iff.comm]
      change ptVal W P (extFToF W α (algebraMap R (ExtF W α)
        (algebraMap W.toAffine.CoordinateRing R a))) < 1 ↔ a ∈ p
      rw [← IsScalarTower.algebraMap_apply W.toAffine.CoordinateRing R, extFToF_algebraMap_A]
      by_cases ha0 : a = 0
      · subst ha0; simp
      have haF : algebraMap W.toAffine.CoordinateRing F a ≠ 0 := by
        simpa using (IsFractionRing.injective W.toAffine.CoordinateRing F).ne ha0
      have hαa : α (algebraMap W.toAffine.CoordinateRing F a) ≠ 0 :=
        fun h0 => haF (α.injective (h0.trans (map_zero α).symm))
      have he_pos : (0 : ℤ) < (pullbackIdx W α P : ℤ) :=
        Int.natCast_pos.mpr (pullbackIdx_pos W α P)
      constructor
      · intro hlt
        have hordP : 0 < ord W P (α (algebraMap W.toAffine.CoordinateRing F a)) := by
          rw [ord_ne_zero_iff W _ hαa, ← WithZero.exp_zero] at hlt
          have := WithZero.exp_lt_exp.mp hlt; omega
        rw [ord_pullback W α P haF, hP] at hordP
        have hordQ : 0 < ord W (.some xQ yQ hQ) (algebraMap W.toAffine.CoordinateRing F a) := by
          nlinarith
        have hltQ : ptVal W (.some xQ yQ hQ) (algebraMap W.toAffine.CoordinateRing F a) < 1 := by
          rw [ord_ne_zero_iff W _ haF, ← WithZero.exp_zero]
          exact WithZero.exp_lt_exp.mpr (by omega)
        exact ((heightOneOfXY W hQ).valuation_lt_one_iff_mem a).mp hltQ
      · intro hmem
        have hltQ : ptVal W (.some xQ yQ hQ) (algebraMap W.toAffine.CoordinateRing F a) < 1 :=
          ((heightOneOfXY W hQ).valuation_lt_one_iff_mem a).mpr hmem
        have hordQ : 0 < ord W (.some xQ yQ hQ) (algebraMap W.toAffine.CoordinateRing F a) := by
          rw [ord_ne_zero_iff W _ haF, ← WithZero.exp_zero] at hltQ
          have := WithZero.exp_lt_exp.mp hltQ; omega
        have hordP : 0 < ord W P (α (algebraMap W.toAffine.CoordinateRing F a)) := by
          rw [ord_pullback W α P haF, hP]
          nlinarith
        rw [ord_ne_zero_iff W _ hαa, ← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.mpr (by omega)
    set q : p.primesOver R := ⟨q_ideal, hq_prime, hq_over⟩
    refine ⟨q, ?_⟩
    -- Prove P_of q = P by showing ∀ z, ptVal W (P_of q) z < 1 → ptVal W P z < 1
    have hlt_imp : ∀ z : F, ptVal W (P_of q) z < 1 → ptVal W P z < 1 := by
      intro z hz
      set vq : HeightOneSpectrum R := ⟨q.1, q.2.1, hq_ne_bot q⟩
      have hz_mem : (extFToF W α).symm z ∈ HeightOneSpectrum.valuationSubringAtPrime (ExtF W α) vq := by
        rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
        show vq.valuation (ExtF W α) ((extFToF W α).symm z) ≤ 1
        rw [hP_of_val q]
        exact hz.le
      have : IsLocalization vq.asIdeal.primeCompl (HeightOneSpectrum.valuationSubringAtPrime (ExtF W α) vq) :=
        Localization.subalgebra.isLocalization_ofField (ExtF W α) vq.asIdeal.primeCompl
          vq.asIdeal.primeCompl_le_nonZeroDivisors
      obtain ⟨⟨r₁, ⟨r₂, hr₂⟩⟩, hr12⟩ := IsLocalization.surj vq.asIdeal.primeCompl
        (⟨(extFToF W α).symm z, hz_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime (ExtF W α) vq)
      have hr12_E : (extFToF W α).symm z * algebraMap R (ExtF W α) r₂ = algebraMap R (ExtF W α) r₁ :=
        congrArg Subtype.val hr12
      have hr₂_val1 : ptVal W P (extFToF W α (algebraMap R (ExtF W α) r₂)) = 1 :=
        le_antisymm (hR_le r₂) (not_lt.mp hr₂)
      have hr₁_mem : r₁ ∈ q_ideal := by
        have hv2 : vq.valuation (ExtF W α) (algebraMap R (ExtF W α) r₂) = 1 :=
          (vq.valuation_eq_one_iff_notMem).mpr hr₂
        have hv1 : vq.valuation (ExtF W α) (algebraMap R (ExtF W α) r₁) < 1 := by
          rw [← hr12_E, map_mul, hv2, mul_one, hP_of_val q]
          exact hz
        exact (vq.valuation_lt_one_iff_mem r₁).mp hv1
      have hr12_F : z * extFToF W α (algebraMap R (ExtF W α) r₂) =
          extFToF W α (algebraMap R (ExtF W α) r₁) := by
        have h1 := congrArg (extFToF W α) hr12_E
        rwa [map_mul, (extFToF W α).apply_symm_apply] at h1
      have hmul := congrArg (ptVal W P) hr12_F
      rw [map_mul, hr₂_val1, mul_one] at hmul
      rw [hmul]
      exact hr₁_mem
    exact eq_of_ptVal_lt_one_imp W hlt_imp
  -- Assemble the Finset S and apply Ideal.sum_ramification_inertia_eq_finrank!
  refine ⟨Finset.univ.image P_of, ?_, ?_⟩
  · intro P
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q, hq⟩ => hq ▸ hP_of_pb q, hP_of_surj P⟩
  · rw [Finset.sum_image (fun q₁ _ q₂ _ h => hP_of_inj h)]
    have hsum := Ideal.sum_ramification_inertia_eq_finrank p R
    have hfinrank : Module.finrank W.toAffine.CoordinateRing R =
        Module.finrank α.toRingHom.fieldRange F := by
      rw [← IsFractionRing.finrank_eq W.toAffine.CoordinateRing F R (ExtF W α),
        finrank_extF_eq_finrank_fieldRange W α]
    rw [hfinrank] at hsum
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro q _
    rw [hP_of_ram q, hP_of_inert q, mul_one]

/-- Degree identity at ANY point `Q : W.toAffine.Point` (including `Q = 0`). -/
lemma sum_pullbackIdx_eq_finrank (Q : W.toAffine.Point) :
    ∃ S : Finset W.toAffine.Point,
      (∀ P : W.toAffine.Point, P ∈ S ↔ pullbackPt W α P = Q) ∧
      ∑ P ∈ S, pullbackIdx W α P =
        Module.finrank α.toRingHom.fieldRange W.toAffine.FunctionField := by
  cases Q with
  | some xQ yQ hQ => exact sum_pullbackIdx_eq_finrank_affine W α hQ
  | zero =>
    -- Compose α with translation by a 2-torsion point T = (r, 0)
    have hdeg3 : (cubicPoly W).degree ≠ 0 := by
      rw [cubicPoly]
      have h1 : (C W.a₄ * X + C W.a₆).natDegree < (X ^ 3 : K[X]).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        calc (C W.a₄ * X + C W.a₆).natDegree
            ≤ max (C W.a₄ * X).natDegree (C W.a₆).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max (by
              calc (C W.a₄ * X).natDegree ≤ (C W.a₄).natDegree + X.natDegree :=
                    Polynomial.natDegree_mul_le
                _ = 1 := by simp) (by simp)
          _ < 3 := by decide
      have hne : X ^ 3 + (C W.a₄ * X + C W.a₆) ≠ 0 := by
        intro h0
        have := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow,
          Polynomial.natDegree_zero] at this
        omega
      rw [add_assoc, Polynomial.degree_eq_natDegree hne,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
      simp
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (cubicPoly W) hdeg3
    have heqT : W.toAffine.Equation r 0 := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [short_a₁, short_a₂, short_a₃, zero_pow two_ne_zero, zero_mul, mul_zero, add_zero]
      have h0 : r ^ 3 + W.a₄ * r + W.a₆ = 0 := by simpa [Polynomial.IsRoot, cubicPoly] using hr
      exact h0.symm
    have hnsT : W.toAffine.Nonsingular r 0 := equation_iff_nonsingular.mp heqT
    set T : W.toAffine.Point := Point.some r 0 hnsT
    set β : W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField := α.comp (transHom W T)
    obtain ⟨S, hS_mem, hS_sum⟩ := sum_pullbackIdx_eq_finrank_affine W β hnsT
    have hrange_eq : β.toRingHom.fieldRange = α.toRingHom.fieldRange := by
      ext z
      change (∃ x, α (transHom W T x) = z) ↔ (∃ y, α y = z)
      constructor
      · rintro ⟨x, hx⟩; exact ⟨transHom W T x, hx⟩
      · rintro ⟨y, hy⟩
        exact ⟨transHom W (-T) y, by
          have := AlgHom.congr_fun (transHom_comp W T (-T)) y
          simp only [AlgHom.comp_apply, add_neg_cancel, transHom_zero, AlgHom.id_apply] at this
          rw [this, hy]⟩
    have hpb_eq : ∀ P : W.toAffine.Point,
        pullbackPt W β P = pullbackPt W α P + T ∧ pullbackIdx W β P = pullbackIdx W α P := by
      intro P
      have hc := pullback_comp W α (transHom W T) P
      rw [pullbackPt_transHom, pullbackIdx_transHom, mul_one] at hc
      exact hc
    have hfr_eq : Module.finrank β.toRingHom.fieldRange W.toAffine.FunctionField =
        Module.finrank α.toRingHom.fieldRange W.toAffine.FunctionField := by
      let eR : β.toRingHom.fieldRange ≃+* α.toRingHom.fieldRange :=
        RingEquiv.ofBijective
          ({ toFun := fun z => ⟨z.1, hrange_eq ▸ z.2⟩
             map_one' := rfl
             map_mul' := fun _ _ => rfl
             map_zero' := rfl
             map_add' := fun _ _ => rfl } : β.toRingHom.fieldRange →+* α.toRingHom.fieldRange)
          ⟨fun a b h => Subtype.ext (congrArg (Subtype.val : α.toRingHom.fieldRange → _) h),
           fun z => ⟨⟨z.1, hrange_eq.symm ▸ z.2⟩, rfl⟩⟩
      exact Algebra.finrank_eq_of_equiv_equiv eR (RingEquiv.refl _) (RingHom.ext fun _ => rfl)
    refine ⟨S, ?_, ?_⟩
    · intro P
      rw [hS_mem P, (hpb_eq P).1]
      change pullbackPt W α P + T = T ↔ pullbackPt W α P = 0
      exact add_eq_right
    · rw [← hfr_eq, ← hS_sum]
      apply Finset.sum_congr rfl
      intro P _
      exact (hpb_eq P).2.symm

end ExtFInstances

end DegreeIdentity

-- Module 4: Multiplication-by-`n` and `|E[n]| = n^2`

section MultiplicationAndTorsionCard

open scoped Classical
open IsDedekindDomain

variable {K : Type*} [Field K] (W : WeierstrassCurve K)
variable [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF]

private lemma ptVal_zero_K_le (c : K) :
    ptVal W 0 (algebraMap K W.toAffine.FunctionField c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [ptVal_algebraMap_K W 0 hc]

private lemma ptVal_zero_XF :
    ptVal W 0 (XF W) = WithZero.exp (2 : ℤ) := valInf_XF W

private lemma ptVal_zero_YF :
    ptVal W 0 (YF W) = WithZero.exp (3 : ℤ) := valInf_YF W

private lemma XF_ne_zero : XF W ≠ 0 :=
  fun h0 => XF_notMem_K W 0 (by rw [h0, map_zero])

omit [CharZero K] [IsAlgClosed K] [W.IsElliptic] in
private lemma YF_ne_zero : YF W ≠ 0 := by
  intro h0
  have h := valInf_YF W
  rw [h0, map_zero] at h
  exact absurd h.symm WithZero.exp_ne_zero

private lemma wz_mul_exp_le {a b : WithZero (Multiplicative ℤ)} {m n : ℤ}
    (ha : a ≤ WithZero.exp m) (hb : b ≤ WithZero.exp n) :
    a * b ≤ WithZero.exp (m + n) := by
  rw [WithZero.exp_add]
  calc a * b ≤ WithZero.exp m * b := mul_le_mul_of_nonneg_right ha zero_le
    _ ≤ WithZero.exp m * WithZero.exp n := mul_le_mul_of_nonneg_left hb zero_le

private lemma wz_div_exp_le {a : WithZero (Multiplicative ℤ)} {m n : ℤ}
    (ha : a ≤ WithZero.exp m) :
    a / WithZero.exp n ≤ WithZero.exp (m - n) := by
  rw [div_eq_mul_inv, ← WithZero.exp_neg, sub_eq_add_neg]
  exact wz_mul_exp_le ha le_rfl

omit [IsAlgClosed K] in
private lemma nat_sq_inv_sub_one_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    ((m : K) ^ 2)⁻¹ - 1 ≠ 0 := by
  intro h0
  have h1 : (m : K) ^ 2 = 1 := by
    have : ((m : K) ^ 2)⁻¹ = 1 := sub_eq_zero.mp h0
    rw [← inv_inv ((m : K) ^ 2), this, inv_one]
  have h2 : ((m * m : ℕ) : K) = ((1 : ℕ) : K) := by push_cast; linear_combination h1
  have h3 : m * m = 1 := Nat.cast_injective h2
  nlinarith

set_option maxHeartbeats 800000 in
/-- Formal-group leading asymptotics at `0` for `k • P_gen` (`k ≥ 1`):
`k • P_gen = (x_k, y_k)` with `ptVal 0 (x_k - k⁻² X) ≤ exp 1` and `ptVal 0 (y_k - k⁻³ Y) ≤ exp 2`. -/
lemma nsmul_P_gen_coords (k : ℕ) (hk : 1 ≤ k) :
    ∃ (x y : W.toAffine.FunctionField)
      (h : (W.toAffine.baseChange W.toAffine.FunctionField).Nonsingular x y),
      k • P_gen W = Point.some x y h ∧
      ptVal W 0 (x - algebraMap K W.toAffine.FunctionField (((k : K) ^ 2)⁻¹) * XF W) ≤
        WithZero.exp (1 : ℤ) ∧
      ptVal W 0 (y - algebraMap K W.toAffine.FunctionField (((k : K) ^ 3)⁻¹) * YF W) ≤
        WithZero.exp (2 : ℤ) := by
  set F := W.toAffine.FunctionField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set v := ptVal W 0
  have hXne : XF W ≠ 0 := XF_ne_zero W
  have hYne : YF W ≠ 0 := YF_ne_zero W
  have hvX : v (XF W) = WithZero.exp (2 : ℤ) := ptVal_zero_XF W
  have hvY : v (YF W) = WithZero.exp (3 : ℤ) := ptVal_zero_YF W
  have ha1 : (W.toAffine.baseChange F).a₁ = 0 := by
    change algebraMap K F W.a₁ = 0; rw [short_a₁, map_zero]
  have ha2 : (W.toAffine.baseChange F).a₂ = 0 := by
    change algebraMap K F W.a₂ = 0; rw [short_a₂, map_zero]
  have ha3 : (W.toAffine.baseChange F).a₃ = 0 := by
    change algebraMap K F W.a₃ = 0; rw [short_a₃, map_zero]
  have ha4 : (W.toAffine.baseChange F).a₄ = algebraMap K F W.a₄ := rfl
  have ha6 : (W.toAffine.baseChange F).a₆ = algebraMap K F W.a₆ := rfl
  have hv_a4X_a6 : v (algebraMap K F W.a₄ * XF W + algebraMap K F W.a₆) ≤ WithZero.exp (2 : ℤ) := by
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, hvX]
      calc v (algebraMap K F W.a₄) * WithZero.exp (2 : ℤ)
          ≤ 1 * WithZero.exp (2 : ℤ) := mul_le_mul_of_nonneg_right (ptVal_zero_K_le W W.a₄) zero_le
        _ = WithZero.exp (2 : ℤ) := one_mul _
    · exact (ptVal_zero_K_le W W.a₆).trans (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega))
  -- Induction starting from k = 1, handling k = 2 via doubling and k ≥ 2 via addition
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨XF W, YF W, nonsingular_P_gen W, one_nsmul _, ?_, ?_⟩ <;>
        simp [zero_le]
    by_cases hm1 : m = 1
    · subst hm1
      -- Case k = 2: doubling P_gen + P_gen
      have hY_ne_neg : YF W ≠ (W.toAffine.baseChange F).negY (XF W) (YF W) := by
        rw [WeierstrassCurve.Affine.negY, ha1, ha3]
        simp only [zero_mul, sub_zero]
        intro h0
        have h2Y : (2 : F) * YF W = 0 := by linear_combination h0
        exact hYne ((mul_eq_zero.mp h2Y).resolve_left two_ne_zero)
      have h2P := Point.add_self_of_Y_ne (h₁ := nonsingular_P_gen W) hY_ne_neg
      set ℓ := (3 * XF W ^ 2 + algebraMap K F W.a₄) / (2 * YF W)
      set x₂ := ℓ ^ 2 - 2 * XF W
      set y₂ := -(ℓ * (x₂ - XF W) + YF W)
      have hslope2 : (W.toAffine.baseChange F).slope (XF W) (XF W) (YF W) (YF W) = ℓ := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hY_ne_neg, WeierstrassCurve.Affine.negY,
          ha1, ha2, ha3, ha4]
        simp only [zero_mul, sub_zero, sub_neg_eq_add]
        dsimp only [ℓ]; ring
      have haddX2 : (W.toAffine.baseChange F).addX (XF W) (XF W) ℓ = x₂ := by
        simp only [WeierstrassCurve.Affine.addX, ha1, ha2, zero_mul, add_zero, sub_zero, x₂]; ring
      have haddY2 : (W.toAffine.baseChange F).addY (XF W) (XF W) (YF W) ℓ = y₂ := by
        rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, haddX2, ha1, ha3]
        simp only [zero_mul, sub_zero, y₂]
      have hns2 : (W.toAffine.baseChange F).Nonsingular x₂ y₂ := by
        rw [← haddX2, ← haddY2, ← hslope2]
        exact nonsingular_add (nonsingular_P_gen W) (nonsingular_P_gen W) (fun h => hY_ne_neg h.2)
      have h2P_eq : 2 • P_gen W = Point.some x₂ y₂ hns2 := by
        rw [two_nsmul]
        change Point.some (XF W) (YF W) (nonsingular_P_gen W) +
          Point.some (XF W) (YF W) (nonsingular_P_gen W) = Point.some x₂ y₂ hns2
        dsimp only [F] at hslope2 haddX2 haddY2
        simpa only [hslope2, haddX2, haddY2] using h2P
      -- Valuation bounds for ℓ, x₂, y₂
      have h2ne : (2 : F) ≠ 0 := two_ne_zero
      have hv2 : v (2 : F) = 1 := by
        have h : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
        rw [h]; exact ptVal_algebraMap_K W 0 two_ne_zero
      have h3ne : (3 : K) ≠ 0 := by norm_num
      have hv_ℓ_diff : v (ℓ - algebraMap K F ((3 : K) / 2) * (XF W ^ 2 / YF W)) ≤ WithZero.exp (0 : ℤ) := by
        have hdiff : ℓ - algebraMap K F ((3 : K) / 2) * (XF W ^ 2 / YF W) =
            algebraMap K F W.a₄ / (2 * YF W) := by
          dsimp only [ℓ]
          simp only [map_div₀, map_ofNat]
          field_simp [hYne, h2ne]; ring
        rw [hdiff, map_div₀, map_mul, hv2, one_mul, hvY]
        exact (wz_div_exp_le ((ptVal_zero_K_le W W.a₄).trans (by rw [← WithZero.exp_zero]))).trans
          (WithZero.exp_le_exp.mpr (by omega))
      have hv_X2Y : v (XF W ^ 2 / YF W) = WithZero.exp (1 : ℤ) := by
        rw [map_div₀, map_pow, hvX, hvY, ← WithZero.exp_nsmul, ← WithZero.exp_sub]
        rfl
      have hv_32 : v (algebraMap K F ((3 : K) / 2)) = 1 :=
        ptVal_algebraMap_K W 0 (div_ne_zero h3ne two_ne_zero)
      have hv_ℓ_le : v ℓ ≤ WithZero.exp (1 : ℤ) := by
        have hsplit : ℓ = (ℓ - algebraMap K F ((3 : K) / 2) * (XF W ^ 2 / YF W)) +
            algebraMap K F ((3 : K) / 2) * (XF W ^ 2 / YF W) := by ring
        rw [hsplit]
        refine (v.map_add _ _).trans (max_le (hv_ℓ_diff.trans (WithZero.exp_le_exp.mpr (by omega))) ?_)
        rw [map_mul, hv_32, one_mul, hv_X2Y]
      have hv_X4Y2 : v (XF W ^ 4 / YF W ^ 2 - XF W) ≤ WithZero.exp (1 : ℤ) := by
        have hdiff : XF W ^ 4 / YF W ^ 2 - XF W =
            -(XF W * (algebraMap K F W.a₄ * XF W + algebraMap K F W.a₆)) / YF W ^ 2 := by
          field_simp [hYne]
          rw [YF_sq W]; ring
        rw [hdiff, map_div₀, Valuation.map_neg, map_mul, hvX, map_pow, hvY, ← WithZero.exp_nsmul]
        have hnum : WithZero.exp (2 : ℤ) * v (algebraMap K F W.a₄ * XF W + algebraMap K F W.a₆) ≤
            WithZero.exp (4 : ℤ) := wz_mul_exp_le le_rfl hv_a4X_a6
        exact (wz_div_exp_le hnum).trans (WithZero.exp_le_exp.mpr (by norm_num))
      have hv_x2 : v (x₂ - algebraMap K F ((((1 + 1 : ℕ) : K) ^ 2)⁻¹) * XF W) ≤ WithZero.exp (1 : ℤ) := by
        set tℓ := algebraMap K F ((3 : K) / 2) * (XF W ^ 2 / YF W)
        have hsplit : x₂ - algebraMap K F ((((1 + 1 : ℕ) : K) ^ 2)⁻¹) * XF W =
            (ℓ - tℓ) * (ℓ + tℓ) +
            algebraMap K F ((9 : K) / 4) * (XF W ^ 4 / YF W ^ 2 - XF W) := by
          dsimp only [x₂, tℓ]
          have h11 : ((1 + 1 : ℕ) : K) = 2 := by norm_num
          rw [h11]
          simp only [map_inv₀, map_pow, map_div₀, map_ofNat]
          field_simp [hYne, h2ne]; ring
        rw [hsplit]
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          have hsum_le : v (ℓ + tℓ) ≤ WithZero.exp (1 : ℤ) :=
            (v.map_add _ _).trans (max_le hv_ℓ_le (by rw [map_mul, hv_32, one_mul, hv_X2Y]))
          exact (wz_mul_exp_le hv_ℓ_diff hsum_le).trans (WithZero.exp_le_exp.mpr (by omega))
        · rw [map_mul]
          calc v (algebraMap K F ((9 : K) / 4)) * v (XF W ^ 4 / YF W ^ 2 - XF W)
              ≤ 1 * v (XF W ^ 4 / YF W ^ 2 - XF W) :=
                mul_le_mul_of_nonneg_right (ptVal_zero_K_le W _) zero_le
            _ = v (XF W ^ 4 / YF W ^ 2 - XF W) := one_mul _
            _ ≤ WithZero.exp (1 : ℤ) := hv_X4Y2
      have hv_X3Y : v (XF W ^ 3 / YF W - YF W) ≤ WithZero.exp (2 : ℤ) := by
        have hdiff : XF W ^ 3 / YF W - YF W =
            -(algebraMap K F W.a₄ * XF W + algebraMap K F W.a₆) / YF W := by
          rw [div_sub' hYne, ← sq, YF_sq W]; ring
        rw [hdiff, map_div₀, Valuation.map_neg, hvY]
        exact (wz_div_exp_le hv_a4X_a6).trans (WithZero.exp_le_exp.mpr (by omega))
      have hv_y2 : v (y₂ - algebraMap K F ((((1 + 1 : ℕ) : K) ^ 3)⁻¹) * YF W) ≤ WithZero.exp (2 : ℤ) := by
        set tℓ := algebraMap K F ((3 : K) / 2) * (XF W ^ 2 / YF W)
        set δℓ := ℓ - tℓ
        set δx := x₂ - algebraMap K F ((((1 + 1 : ℕ) : K) ^ 2)⁻¹) * XF W
        have hsplit : y₂ - algebraMap K F ((((1 + 1 : ℕ) : K) ^ 3)⁻¹) * YF W =
            -(tℓ * δx + δℓ * (algebraMap K F (-(3 : K) / 4) * XF W) + δℓ * δx +
              algebraMap K F (-(9 : K) / 8) * (XF W ^ 3 / YF W - YF W)) := by
          dsimp only [y₂, δℓ, δx, tℓ]
          have h11 : ((1 + 1 : ℕ) : K) = 2 := by norm_num
          rw [h11]
          simp only [map_inv₀, map_pow, map_div₀, map_neg, map_ofNat]
          field_simp [hYne, h2ne]; ring
        rw [hsplit, Valuation.map_neg]
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · refine (v.map_add _ _).trans (max_le ?_ ?_)
          · refine (v.map_add _ _).trans (max_le ?_ ?_)
            · rw [map_mul]
              have hvtℓ : v tℓ ≤ WithZero.exp (1 : ℤ) := by
                dsimp only [tℓ]; rw [map_mul, hv_32, one_mul, hv_X2Y]
              exact (wz_mul_exp_le hvtℓ hv_x2).trans (WithZero.exp_le_exp.mpr (by omega))
            · rw [map_mul, map_mul, hvX]
              have h34 : v (algebraMap K F (-(3 : K) / 4)) * WithZero.exp (2 : ℤ) ≤ WithZero.exp (2 : ℤ) := by
                calc v (algebraMap K F (-(3 : K) / 4)) * WithZero.exp (2 : ℤ)
                    ≤ 1 * WithZero.exp (2 : ℤ) := mul_le_mul_of_nonneg_right (ptVal_zero_K_le W _) zero_le
                  _ = WithZero.exp (2 : ℤ) := one_mul _
              exact (wz_mul_exp_le hv_ℓ_diff h34).trans (WithZero.exp_le_exp.mpr (by omega))
          · rw [map_mul]
            exact (wz_mul_exp_le hv_ℓ_diff hv_x2).trans (WithZero.exp_le_exp.mpr (by omega))
        · rw [map_mul]
          calc v (algebraMap K F (-(9 : K) / 8)) * v (XF W ^ 3 / YF W - YF W)
              ≤ 1 * v (XF W ^ 3 / YF W - YF W) :=
                mul_le_mul_of_nonneg_right (ptVal_zero_K_le W _) zero_le
            _ = v (XF W ^ 3 / YF W - YF W) := one_mul _
            _ ≤ WithZero.exp (2 : ℤ) := hv_X3Y
      exact ⟨x₂, y₂, hns2, h2P_eq, hv_x2, hv_y2⟩
    · -- Case k = m + 1 with m ≥ 2
      have hm2 : 2 ≤ m := by omega
      obtain ⟨xm, ym, hm_ns, hm_pt, hv_xm, hv_ym⟩ := ih (by omega)
      have hm_K_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1_K_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_sq_sub_ne : ((m : K) ^ 2)⁻¹ - 1 ≠ 0 := nat_sq_inv_sub_one_ne_zero (K := K) hm2
      -- Show v (xm - XF) = exp 2, hence xm ≠ XF
      have hv_xm_sub_X : v (xm - XF W) = WithZero.exp (2 : ℤ) := by
        have hsplit : xm - XF W =
            algebraMap K F (((m : K) ^ 2)⁻¹ - 1) * XF W +
            (xm - algebraMap K F (((m : K) ^ 2)⁻¹) * XF W) := by
          rw [map_sub, map_one]; ring
        have hlead : v (algebraMap K F (((m : K) ^ 2)⁻¹ - 1) * XF W) = WithZero.exp (2 : ℤ) := by
          rw [map_mul, ptVal_algebraMap_K W 0 hm_sq_sub_ne, one_mul, hvX]
        have hlt : v (xm - algebraMap K F (((m : K) ^ 2)⁻¹) * XF W) <
            v (algebraMap K F (((m : K) ^ 2)⁻¹ - 1) * XF W) := by
          rw [hlead]
          exact lt_of_le_of_lt hv_xm (WithZero.exp_lt_exp.mpr (by omega))
        rw [hsplit, Valuation.map_add_eq_of_lt_left v hlt, hlead]
      have hxm_ne_X : xm ≠ XF W := by
        intro h0
        rw [h0, sub_self, map_zero] at hv_xm_sub_X
        exact absurd hv_xm_sub_X.symm WithZero.exp_ne_zero
      -- Add m • P_gen + P_gen
      have hadd := Point.add_of_X_ne (h₁ := hm_ns) (h₂ := nonsingular_P_gen W) hxm_ne_X
      set ℓ := (ym - YF W) / (xm - XF W)
      set x' := ℓ ^ 2 - xm - XF W
      set y' := -(ℓ * (x' - xm) + ym)
      have hslope : (W.toAffine.baseChange F).slope xm (XF W) ym (YF W) = ℓ :=
        WeierstrassCurve.Affine.slope_of_X_ne hxm_ne_X
      have haddX : (W.toAffine.baseChange F).addX xm (XF W) ℓ = x' := by
        simp only [WeierstrassCurve.Affine.addX, ha1, ha2, zero_mul, add_zero, sub_zero, x']
      have haddY : (W.toAffine.baseChange F).addY xm (XF W) ym ℓ = y' := by
        rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, haddX, ha1, ha3]
        simp only [zero_mul, sub_zero, y']
      have hns' : (W.toAffine.baseChange F).Nonsingular x' y' := by
        rw [← haddX, ← haddY, ← hslope]
        exact nonsingular_add hm_ns (nonsingular_P_gen W) (fun h => hxm_ne_X h.1)
      have hpt' : (m + 1) • P_gen W = Point.some x' y' hns' := by
        rw [add_nsmul, one_nsmul, hm_pt]
        change Point.some xm ym hm_ns + Point.some (XF W) (YF W) (nonsingular_P_gen W) =
          Point.some x' y' hns'
        dsimp only [F] at hslope haddX haddY
        simpa only [hslope, haddX, haddY] using hadd
      -- Key rational identities in K for c_m = ((m : K)⁻³ - 1) / ((m : K)⁻² - 1)
      set cm : K := (((m : K) ^ 3)⁻¹ - 1) / (((m : K) ^ 2)⁻¹ - 1)
      have hcm_mul : cm * (((m : K) ^ 2)⁻¹ - 1) = ((m : K) ^ 3)⁻¹ - 1 :=
        div_mul_cancel₀ _ hm_sq_sub_ne
      have hcm_sq : cm ^ 2 - ((m : K) ^ 2)⁻¹ - 1 = (((m + 1 : ℕ) : K) ^ 2)⁻¹ := by
        have hm1_eq : ((m + 1 : ℕ) : K) = (m : K) + 1 := by push_cast; ring
        have hm1' : (m : K) + 1 ≠ 0 := by rwa [← hm1_eq]
        have hm_sub1 : (m : K) - 1 ≠ 0 := by
          intro h0
          have h1 : ((m : ℕ) : K) = ((1 : ℕ) : K) := by simpa using sub_eq_zero.mp h0
          have : m = 1 := Nat.cast_injective h1
          omega
        have hden : (1 - (m : K) ^ 2) ≠ 0 := by
          intro h0; apply hm_sq_sub_ne; field_simp [hm_K_ne]; simp [h0]
        have hcm_alt : cm = ((m : K) ^ 2 + (m : K) + 1) / ((m : K) * ((m : K) + 1)) := by
          dsimp only [cm]
          field_simp [hm_K_ne, hm_sq_sub_ne, hm1', hm_sub1, hden]; ring
        rw [hcm_alt, hm1_eq]
        field_simp [hm_K_ne, hm1']; ring
      have hv_YX : v (YF W / XF W) = WithZero.exp (1 : ℤ) := by
        rw [map_div₀, hvY, hvX, ← WithZero.exp_sub]; rfl
      set δx := xm - algebraMap K F (((m : K) ^ 2)⁻¹) * XF W
      set δy := ym - algebraMap K F (((m : K) ^ 3)⁻¹) * YF W
      have hv_ℓ_diff : v (ℓ - algebraMap K F cm * (YF W / XF W)) ≤ WithZero.exp (0 : ℤ) := by
        have hdiff : ℓ - algebraMap K F cm * (YF W / XF W) =
            (δy - algebraMap K F cm * (YF W / XF W) * δx) / (xm - XF W) := by
          dsimp only [ℓ, δx, δy]
          have hcmF : algebraMap K F (((m : K) ^ 3)⁻¹) =
              algebraMap K F cm * (algebraMap K F (((m : K) ^ 2)⁻¹) - 1) + 1 := by
            have := congrArg (algebraMap K F) hcm_mul
            simp only [map_mul, map_sub, map_one] at this
            linear_combination -this
          rw [hcmF]
          have hsub : xm - XF W ≠ 0 := sub_ne_zero.mpr hxm_ne_X
          field_simp [hXne, hsub]; ring
        rw [hdiff, map_div₀, hv_xm_sub_X]
        have hnum : v (δy - algebraMap K F cm * (YF W / XF W) * δx) ≤ WithZero.exp (2 : ℤ) := by
          refine (v.map_sub _ _).trans (max_le hv_ym ?_)
          rw [map_mul, map_mul, hv_YX]
          have h1 : v (algebraMap K F cm) * WithZero.exp (1 : ℤ) ≤ WithZero.exp (1 : ℤ) := by
            calc v (algebraMap K F cm) * WithZero.exp (1 : ℤ)
                ≤ 1 * WithZero.exp (1 : ℤ) := mul_le_mul_of_nonneg_right (ptVal_zero_K_le W cm) zero_le
              _ = WithZero.exp (1 : ℤ) := one_mul _
          exact (wz_mul_exp_le h1 hv_xm).trans (WithZero.exp_le_exp.mpr (by omega))
        exact (wz_div_exp_le hnum).trans (WithZero.exp_le_exp.mpr (by omega))
      have hv_cmYX_le : v (algebraMap K F cm * (YF W / XF W)) ≤ WithZero.exp (1 : ℤ) := by
        rw [map_mul, hv_YX]
        calc v (algebraMap K F cm) * WithZero.exp (1 : ℤ)
            ≤ 1 * WithZero.exp (1 : ℤ) := mul_le_mul_of_nonneg_right (ptVal_zero_K_le W cm) zero_le
          _ = WithZero.exp (1 : ℤ) := one_mul _
      have hv_ℓ_le : v ℓ ≤ WithZero.exp (1 : ℤ) := by
        have hsplit : ℓ = (ℓ - algebraMap K F cm * (YF W / XF W)) +
            algebraMap K F cm * (YF W / XF W) := by ring
        rw [hsplit]
        exact (v.map_add _ _).trans (max_le (hv_ℓ_diff.trans (WithZero.exp_le_exp.mpr (by omega))) hv_cmYX_le)
      have hv_Y2X2 : v (YF W ^ 2 / XF W ^ 2 - XF W) ≤ WithZero.exp (1 : ℤ) := by
        have hdiff : YF W ^ 2 / XF W ^ 2 - XF W =
            (algebraMap K F W.a₄ * XF W + algebraMap K F W.a₆) / XF W ^ 2 := by
          rw [div_sub' (pow_ne_zero 2 hXne), YF_sq W]; ring
        rw [hdiff, map_div₀, map_pow, hvX, ← WithZero.exp_nsmul]
        exact (wz_div_exp_le hv_a4X_a6).trans (WithZero.exp_le_exp.mpr (by norm_num))
      have hv_x' : v (x' - algebraMap K F ((((m + 1 : ℕ) : K) ^ 2)⁻¹) * XF W) ≤ WithZero.exp (1 : ℤ) := by
        set tℓ := algebraMap K F cm * (YF W / XF W)
        have hsplit : x' - algebraMap K F ((((m + 1 : ℕ) : K) ^ 2)⁻¹) * XF W =
            (ℓ - tℓ) * (ℓ + tℓ) +
            algebraMap K F (cm ^ 2) * (YF W ^ 2 / XF W ^ 2 - XF W) - δx := by
          dsimp only [x', tℓ, δx]
          rw [← hcm_sq, map_sub, map_sub, map_pow, map_one]
          field_simp [hXne]; ring
        rw [hsplit]
        refine (v.map_sub _ _).trans (max_le ?_ hv_xm)
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · rw [map_mul]
          have hsum : v (ℓ + tℓ) ≤ WithZero.exp (1 : ℤ) := (v.map_add _ _).trans (max_le hv_ℓ_le hv_cmYX_le)
          exact (wz_mul_exp_le hv_ℓ_diff hsum).trans (WithZero.exp_le_exp.mpr (by omega))
        · rw [map_mul]
          calc v (algebraMap K F (cm ^ 2)) * v (YF W ^ 2 / XF W ^ 2 - XF W)
              ≤ 1 * v (YF W ^ 2 / XF W ^ 2 - XF W) :=
                mul_le_mul_of_nonneg_right (ptVal_zero_K_le W _) zero_le
            _ = v (YF W ^ 2 / XF W ^ 2 - XF W) := one_mul _
            _ ≤ WithZero.exp (1 : ℤ) := hv_Y2X2
      have hv_y' : v (y' - algebraMap K F ((((m + 1 : ℕ) : K) ^ 3)⁻¹) * YF W) ≤ WithZero.exp (2 : ℤ) := by
        have hy'_alt : y' = -(ℓ * (x' - XF W) + YF W) := by
          dsimp only [y', ℓ]
          have hsub : xm - XF W ≠ 0 := sub_ne_zero.mpr hxm_ne_X
          field_simp [hsub]; ring
        have hcm_y : -(cm * ((((m + 1 : ℕ) : K) ^ 2)⁻¹ - 1) + 1) = (((m + 1 : ℕ) : K) ^ 3)⁻¹ := by
          have hm1_eq : ((m + 1 : ℕ) : K) = (m : K) + 1 := by push_cast; ring
          have hm1' : (m : K) + 1 ≠ 0 := by rwa [← hm1_eq]
          have hm_sub1 : (m : K) - 1 ≠ 0 := by
            intro h0
            have h1 : ((m : ℕ) : K) = ((1 : ℕ) : K) := by simpa using sub_eq_zero.mp h0
            have : m = 1 := Nat.cast_injective h1
            omega
          have hden : (1 - (m : K) ^ 2) ≠ 0 := by
            intro h0; apply hm_sq_sub_ne; field_simp [hm_K_ne]; simp [h0]
          have hcm_alt : cm = ((m : K) ^ 2 + (m : K) + 1) / ((m : K) * ((m : K) + 1)) := by
            dsimp only [cm]
            field_simp [hm_K_ne, hm_sq_sub_ne, hm1', hm_sub1, hden]; ring
          rw [hcm_alt, hm1_eq]
          field_simp [hm_K_ne, hm1']; ring
        set tℓ := algebraMap K F cm * (YF W / XF W)
        set δℓ := ℓ - tℓ
        set δx' := x' - algebraMap K F ((((m + 1 : ℕ) : K) ^ 2)⁻¹) * XF W
        have hsplit : y' - algebraMap K F ((((m + 1 : ℕ) : K) ^ 3)⁻¹) * YF W =
            -(tℓ * δx' + δℓ * (algebraMap K F ((((m + 1 : ℕ) : K) ^ 2)⁻¹ - 1) * XF W) + δℓ * δx') := by
          rw [hy'_alt, ← hcm_y]
          dsimp only [δℓ, δx', tℓ]
          simp only [map_neg, map_add, map_mul, map_sub, map_one]
          field_simp [hXne]; ring
        rw [hsplit, Valuation.map_neg]
        refine (v.map_add _ _).trans (max_le ?_ ?_)
        · refine (v.map_add _ _).trans (max_le ?_ ?_)
          · rw [map_mul]
            exact (wz_mul_exp_le hv_cmYX_le hv_x').trans (WithZero.exp_le_exp.mpr (by omega))
          · rw [map_mul, map_mul, hvX]
            have h1 : v (algebraMap K F ((((m + 1 : ℕ) : K) ^ 2)⁻¹ - 1)) * WithZero.exp (2 : ℤ) ≤
                WithZero.exp (2 : ℤ) := by
              calc v (algebraMap K F ((((m + 1 : ℕ) : K) ^ 2)⁻¹ - 1)) * WithZero.exp (2 : ℤ)
                  ≤ 1 * WithZero.exp (2 : ℤ) := mul_le_mul_of_nonneg_right (ptVal_zero_K_le W _) zero_le
                _ = WithZero.exp (2 : ℤ) := one_mul _
            exact (wz_mul_exp_le hv_ℓ_diff h1).trans (WithZero.exp_le_exp.mpr (by omega))
        · rw [map_mul]
          exact (wz_mul_exp_le hv_ℓ_diff hv_x').trans (WithZero.exp_le_exp.mpr (by omega))
      exact ⟨x', y', hns', hpt', hv_x', hv_y'⟩

/-- Coordinates of `n • P_gen` for `0 < n`, together with `ord 0 x_n = -2` and `x_n ∉ K`. -/
lemma mul_P_gen_data (n : ℕ) (hn : 0 < n) :
    ∃ (x y : W.toAffine.FunctionField)
      (h : (W.toAffine.baseChange W.toAffine.FunctionField).Nonsingular x y),
      n • P_gen W = Point.some x y h ∧
      y ^ 2 = x ^ 3 + algebraMap K _ W.a₄ * x + algebraMap K _ W.a₆ ∧
      ptVal W 0 (x - algebraMap K _ (((n : K) ^ 2)⁻¹) * XF W) ≤ WithZero.exp (1 : ℤ) ∧
      ord W 0 x = -2 ∧
      (∀ c : K, x ≠ algebraMap K W.toAffine.FunctionField c) := by
  obtain ⟨x, y, h, hpt, hvx, _⟩ := nsmul_P_gen_coords W n hn
  have ha1 : (W.toAffine.baseChange W.toAffine.FunctionField).a₁ = 0 := by
    change algebraMap K _ W.a₁ = 0; rw [short_a₁, map_zero]
  have ha2 : (W.toAffine.baseChange W.toAffine.FunctionField).a₂ = 0 := by
    change algebraMap K _ W.a₂ = 0; rw [short_a₂, map_zero]
  have ha3 : (W.toAffine.baseChange W.toAffine.FunctionField).a₃ = 0 := by
    change algebraMap K _ W.a₃ = 0; rw [short_a₃, map_zero]
  have heq : y ^ 2 = x ^ 3 + algebraMap K _ W.a₄ * x + algebraMap K _ W.a₆ := by
    have h1 := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
    rw [ha1, ha2, ha3] at h1
    simp only [zero_mul, add_zero] at h1
    exact h1
  have hnK : ((n : K) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
  have hv_x : ptVal W 0 x = WithZero.exp (2 : ℤ) := by
    have hsplit : x = algebraMap K _ (((n : K) ^ 2)⁻¹) * XF W +
        (x - algebraMap K _ (((n : K) ^ 2)⁻¹) * XF W) := by ring
    have hlead : ptVal W 0 (algebraMap K _ (((n : K) ^ 2)⁻¹) * XF W) = WithZero.exp (2 : ℤ) := by
      rw [map_mul, ptVal_algebraMap_K W 0 hnK, one_mul, ptVal_zero_XF W]
    have hlt : ptVal W 0 (x - algebraMap K _ (((n : K) ^ 2)⁻¹) * XF W) <
        ptVal W 0 (algebraMap K _ (((n : K) ^ 2)⁻¹) * XF W) := by
      rw [hlead]; exact lt_of_le_of_lt hvx (WithZero.exp_lt_exp.mpr (by omega))
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ hlt, hlead]
  have hord : ord W 0 x = -2 := by simp [ord, hv_x, WithZero.log_exp]
  have hnotK : ∀ c : K, x ≠ algebraMap K W.toAffine.FunctionField c := by
    intro c hc
    by_cases hc0 : c = 0
    · rw [hc0, map_zero] at hc
      rw [hc, map_zero] at hv_x
      exact absurd hv_x.symm WithZero.exp_ne_zero
    · have h0 := ord_algebraMap_K W 0 hc0
      rw [← hc, hord] at h0
      omega
  exact ⟨x, y, h, hpt, heq, hvx, hord, hnotK⟩

/-- Multiplication-by-`n` endomorphism `[n]^* : F →ₐ[K] F` for `0 < n`. -/
noncomputable def mulHom (n : ℕ) (hn : 0 < n) :
    W.toAffine.FunctionField →ₐ[K] W.toAffine.FunctionField :=
  let d := mul_P_gen_data W n hn
  endOfPoint W d.choose d.choose_spec.choose
    d.choose_spec.choose_spec.choose_spec.2.1
    d.choose_spec.choose_spec.choose_spec.2.2.2.2

lemma point_map_mulHom_P_gen (n : ℕ) (hn : 0 < n) :
    Point.map (W' := W.toAffine) (mulHom W n hn) (P_gen W) = n • P_gen W := by
  dsimp only [mulHom]
  set d := mul_P_gen_data W n hn
  set x := d.choose
  set y := d.choose_spec.choose
  set h := d.choose_spec.choose_spec.choose
  have hpt : n • P_gen W = Point.some x y h := d.choose_spec.choose_spec.choose_spec.1
  trans Point.some x y h
  · change Point.some (endOfPoint W x y _ _ (XF W)) (endOfPoint W x y _ _ (YF W)) _ = Point.some x y h
    simp only [endOfPoint_XF, endOfPoint_YF]
  · exact hpt.symm

lemma mulHom_XF_asymptotic (n : ℕ) (hn : 0 < n) :
    ptVal W 0 (mulHom W n hn (XF W) - algebraMap K _ (((n : K) ^ 2)⁻¹) * XF W) ≤
      WithZero.exp (1 : ℤ) := by
  dsimp only [mulHom]
  rw [endOfPoint_XF]
  exact (mul_P_gen_data W n hn).choose_spec.choose_spec.choose_spec.2.2.1

lemma ord_zero_mulHom_XF (n : ℕ) (hn : 0 < n) :
    ord W 0 (mulHom W n hn (XF W)) = -2 := by
  dsimp only [mulHom]
  rw [endOfPoint_XF]
  exact (mul_P_gen_data W n hn).choose_spec.choose_spec.choose_spec.2.2.2.1

lemma transHom_comp_mulHom (n : ℕ) (hn : 0 < n) (S : W.toAffine.Point) :
    (transHom W S).comp (mulHom W n hn) = (mulHom W n hn).comp (transHom W (n • S)) := by
  apply endOfPoint_ext_of_map_P_gen W
  rw [← Point.map_map, ← Point.map_map, point_map_mulHom_P_gen, point_map_transHom_P_gen,
    map_nsmul, map_add, point_map_transHom_P_gen, point_map_mulHom_P_gen,
    point_map_ptToF, nsmul_add, map_nsmul]

/-- `[n]^*` pulls back valuations by `P ↦ n • P` with ramification index `1` everywhere. -/
lemma pullback_mulHom (n : ℕ) (hn : 0 < n) (P : W.toAffine.Point) :
    pullbackPt W (mulHom W n hn) P = n • P ∧ pullbackIdx W (mulHom W n hn) P = 1 := by
  -- First prove at P = 0
  have h0 : pullbackPt W (mulHom W n hn) 0 = 0 ∧ pullbackIdx W (mulHom W n hn) 0 = 1 := by
    have hpb := ord_pullback W (mulHom W n hn) 0 (XF_ne_zero W)
    rw [ord_zero_mulHom_XF W n hn] at hpb
    have hpos : 0 < pullbackIdx W (mulHom W n hn) 0 := pullbackIdx_pos W _ 0
    have hpt0 : pullbackPt W (mulHom W n hn) 0 = 0 := by
      cases hQ : pullbackPt W (mulHom W n hn) 0 with
      | zero => rfl
      | some xQ yQ hQ_ns =>
        rw [hQ] at hpb
        have hle1 : ptVal W (.some xQ yQ hQ_ns) (XF W) ≤ 1 := by
          change (heightOneOfXY W hQ_ns).valuation W.toAffine.FunctionField (algebraMap _ _ (XA W)) ≤ 1
          rw [HeightOneSpectrum.valuation_of_algebraMap]
          exact HeightOneSpectrum.intValuation_le_one _ _
        have hge0 : 0 ≤ ord W (.some xQ yQ hQ_ns) (XF W) := by
          rw [ord_ne_zero_iff W _ (XF_ne_zero W), ← WithZero.exp_zero] at hle1
          have := WithZero.exp_le_exp.mp hle1; omega
        nlinarith
    rw [hpt0] at hpb
    have hordX0 : ord W 0 (XF W) = -2 := by simp [ord, ptVal_zero_XF W, WithZero.log_exp]
    rw [hordX0] at hpb
    exact ⟨hpt0, by omega⟩
  -- Use translation equivariance at 0 for arbitrary P
  have hlhs := pullback_comp W (transHom W P) (mulHom W n hn) 0
  have hrhs := pullback_comp W (mulHom W n hn) (transHom W (n • P)) 0
  rw [transHom_comp_mulHom W n hn P] at hlhs
  rw [pullbackPt_transHom, pullbackIdx_transHom, zero_add, one_mul] at hlhs
  rw [h0.1, h0.2, pullbackPt_transHom, pullbackIdx_transHom, zero_add, mul_one] at hrhs
  exact ⟨hlhs.1.symm.trans hrhs.1, hlhs.2.symm.trans hrhs.2⟩

/-- For every `0 < n`, the multiplication-by-`n` map on `W(K)` is surjective. -/
lemma nsmul_surjective (n : ℕ) (hn : 0 < n) (Q : W.toAffine.Point) :
    ∃ P : W.toAffine.Point, n • P = Q := by
  obtain ⟨S, hS_mem, hS_sum⟩ := sum_pullbackIdx_eq_finrank W (mulHom W n hn) Q
  have := finiteDimensional_fieldRange W (mulHom W n hn)
  have hpos : 0 < ∑ P ∈ S, pullbackIdx W (mulHom W n hn) P := by
    rw [hS_sum]; exact Module.finrank_pos
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hpos
    omega
  obtain ⟨P, hP⟩ := hne
  exact ⟨P, by rw [← (pullback_mulHom W n hn P).1, ← hS_mem P]; exact hP⟩

/-- The finite set of `n`-torsion points `E[n] = {P | n • P = 0}` for `0 < n`. -/
noncomputable def torsionFinset (n : ℕ) (hn : 0 < n) : Finset W.toAffine.Point :=
  (sum_pullbackIdx_eq_finrank W (mulHom W n hn) 0).choose

lemma mem_torsionFinset (n : ℕ) (hn : 0 < n) (P : W.toAffine.Point) :
    P ∈ torsionFinset W n hn ↔ n • P = 0 := by
  have hspec := (sum_pullbackIdx_eq_finrank W (mulHom W n hn) 0).choose_spec.1 P
  rw [← (pullback_mulHom W n hn P).1]
  exact hspec

lemma card_torsionFinset_eq_finrank (n : ℕ) (hn : 0 < n) :
    (torsionFinset W n hn).card =
      Module.finrank (mulHom W n hn).toRingHom.fieldRange W.toAffine.FunctionField := by
  have hsum := (sum_pullbackIdx_eq_finrank W (mulHom W n hn) 0).choose_spec.2
  rw [← hsum]
  calc (torsionFinset W n hn).card = ∑ _P ∈ torsionFinset W n hn, 1 := by simp
    _ = ∑ P ∈ torsionFinset W n hn, pullbackIdx W (mulHom W n hn) P :=
      Finset.sum_congr rfl fun P _ => ((pullback_mulHom W n hn P).2).symm

/-- `mulHom W n hn (XF W)` is invariant under `negInvF W`, hence is a rational function `P_n(X)/Q_n(X)`
with coprime polynomials `P_n, Q_n ∈ K[X]` whose degrees equal `d_n` and `d_n - 1`. -/
lemma exists_mulX_coprime_polys (n : ℕ) (hn : 0 < n) :
    ∃ P Q : K[X], Q ≠ 0 ∧ IsCoprime P Q ∧
      mulHom W n hn (XF W) =
        algebraMap K[X] W.toAffine.FunctionField P / algebraMap K[X] W.toAffine.FunctionField Q ∧
      P.natDegree = (torsionFinset W n hn).card ∧
      Q.natDegree + 1 = (torsionFinset W n hn).card ∧
      P.leadingCoeff = ((n : K) ^ 2)⁻¹ * Q.leadingCoeff := by
  set F := W.toAffine.FunctionField
  set x_n := mulHom W n hn (XF W)
  -- Step 1: negInvF W x_n = x_n
  have hneg_inv : negInvF W x_n = x_n := by
    let σK : F →ₐ[K] F := (negInvF W).toAlgHom.restrictScalars K
    have hσ_Pgen : Point.map (W' := W.toAffine) σK (P_gen W) = -P_gen W := by
      have hX : σK (XF W) = XF W := (negInvF W).commutes X
      have hY : σK (YF W) = -YF W := by
        change negInvF W (algebraMap _ _ (CoordinateRing.mk W.toAffine Y)) = _
        rw [negInvF_algebraMap, negInvA_Y, map_neg]; rfl
      have hneg : -P_gen W = Point.some (XF W) (-YF W) (by
          have h1 := (nonsingular_neg (XF W) (YF W)).mpr (nonsingular_P_gen W)
          have hny : (W.toAffine.baseChange F).negY (XF W) (YF W) = -YF W := by
            rw [WeierstrassCurve.Affine.negY]
            have ha1 : (W.toAffine.baseChange F).a₁ = 0 := by change algebraMap K F W.a₁ = 0; rw [short_a₁, map_zero]
            have ha3 : (W.toAffine.baseChange F).a₃ = 0 := by change algebraMap K F W.a₃ = 0; rw [short_a₃, map_zero]
            rw [ha1, ha3]; ring
          rwa [hny] at h1) := by
        change Point.some (XF W) ((W.toAffine.baseChange F).negY (XF W) (YF W)) _ = _
        have ha1 : (W.toAffine.baseChange F).a₁ = 0 := by change algebraMap K F W.a₁ = 0; rw [short_a₁, map_zero]
        have ha3 : (W.toAffine.baseChange F).a₃ = 0 := by change algebraMap K F W.a₃ = 0; rw [short_a₃, map_zero]
        simp [WeierstrassCurve.Affine.negY]
      rw [hneg]
      change Point.some (σK (XF W)) (σK (YF W)) _ = Point.some (XF W) (-YF W) _
      simp only [hX, hY]
    have h1 := congrArg (Point.map (W' := W.toAffine) σK) (point_map_mulHom_P_gen W n hn)
    rw [map_nsmul, hσ_Pgen, smul_neg, ← point_map_mulHom_P_gen W n hn, Point.map_map] at h1
    simp only [P_gen, Point.map_some, Point.neg_some, Point.some.injEq] at h1
    exact h1.1
  -- Step 2: x_n = P(X) / Q(X) with coprime P, Q ∈ K[X], Q ≠ 0
  obtain ⟨p, q, d, hd0, hx_eq⟩ := exists_basis_div_poly W x_n
  have hinjKX : Function.Injective (algebraMap K[X] F) := by
    rw [IsScalarTower.algebraMap_eq K[X] W.toAffine.CoordinateRing F]
    exact (IsFractionRing.injective W.toAffine.CoordinateRing F).comp
      (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing)
  have hdF : algebraMap K[X] F d ≠ 0 := by simpa using hinjKX.ne hd0
  have hq0 : q = 0 := by
    have hneg_Y : negInvF W (YF W) = -YF W := by
      change negInvF W (algebraMap _ _ (CoordinateRing.mk W.toAffine Y)) = _
      rw [negInvF_algebraMap, negInvA_Y, map_neg]; rfl
    have hneg_eq : negInvF W x_n =
        (algebraMap K[X] F p - algebraMap K[X] F q * YF W) / algebraMap K[X] F d := by
      rw [hx_eq, map_div₀, map_add, map_mul, (negInvF W).commutes p, (negInvF W).commutes q,
        (negInvF W).commutes d, hneg_Y]; ring
    rw [hneg_inv, hx_eq] at hneg_eq
    have hnum_eq : algebraMap K[X] F p + algebraMap K[X] F q * YF W =
        algebraMap K[X] F p - algebraMap K[X] F q * YF W :=
      (div_left_inj' hdF).mp hneg_eq
    have h2qY : (2 : F) * algebraMap K[X] F q * YF W = 0 := by linear_combination hnum_eq
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have h2ne : (2 : F) ≠ 0 := two_ne_zero
    have hqF : algebraMap K[X] F q = 0 := by
      rcases mul_eq_zero.mp h2qY with h1 | hY
      · exact (mul_eq_zero.mp h1).resolve_left h2ne
      · exact absurd hY (YF_ne_zero W)
    exact hinjKX (by simpa using hqF)
  rw [hq0, map_zero, zero_mul, add_zero] at hx_eq
  -- Divide out gcd(p, d)
  set g := EuclideanDomain.gcd p d
  have hg0 : g ≠ 0 := fun h0 => hd0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  obtain ⟨P, hP⟩ := EuclideanDomain.gcd_dvd_left p d
  obtain ⟨Q, hQ⟩ := EuclideanDomain.gcd_dvd_right p d
  have hQ0 : Q ≠ 0 := fun h0 => hd0 (by rw [hQ, h0, mul_zero])
  have hPQ_cop : IsCoprime P Q := by
    have hbez : g = p * EuclideanDomain.gcdA p d + d * EuclideanDomain.gcdB p d :=
      EuclideanDomain.gcd_eq_gcd_ab p d
    refine ⟨EuclideanDomain.gcdA p d, EuclideanDomain.gcdB p d, ?_⟩
    apply mul_left_cancel₀ hg0
    rw [mul_one]
    have hP' : g * P = p := hP.symm
    have hQ' : g * Q = d := hQ.symm
    linear_combination EuclideanDomain.gcdA p d * hP' + EuclideanDomain.gcdB p d * hQ' - hbez
  have hx_PQ : x_n = algebraMap K[X] F P / algebraMap K[X] F Q := by
    have hgF : algebraMap K[X] F g ≠ 0 := by simpa using hinjKX.ne hg0
    have h1 : algebraMap K[X] F p = algebraMap K[X] F g * algebraMap K[X] F P := by
      rw [← map_mul]; exact congrArg (algebraMap K[X] F) hP
    have h2 : algebraMap K[X] F d = algebraMap K[X] F g * algebraMap K[X] F Q := by
      rw [← map_mul]; exact congrArg (algebraMap K[X] F) hQ
    rw [hx_eq]
    dsimp only [F] at h1 h2 hgF ⊢
    rw [h1, h2, mul_div_mul_left _ _ hgF]
  have hP0 : P ≠ 0 := by
    intro h0
    have hx0 : x_n = 0 := by rw [hx_PQ, h0, map_zero, zero_div]
    have hord := ord_zero_mulHom_XF W n hn
    change ord W 0 x_n = -2 at hord
    rw [hx0, ord, map_zero, WithZero.log_zero] at hord
    omega
  have hPF : algebraMap K[X] F P ≠ 0 := by simpa using hinjKX.ne hP0
  have hQF : algebraMap K[X] F Q ≠ 0 := by simpa using hinjKX.ne hQ0
  -- Step 3: P.natDegree = Q.natDegree + 1 from ord 0 x_n = -2
  have hdeg_rel : P.natDegree = Q.natDegree + 1 := by
    have hord0 := ord_zero_mulHom_XF W n hn
    change ord W 0 x_n = -2 at hord0
    rw [hx_PQ, ord_div W 0 hPF hQF, ord_zero_poly W P hP0, ord_zero_poly W Q hQ0] at hord0
    omega
  -- Step 4: Count total pole order of x_n two ways → d_n = Q.natDegree + 1
  have hord_way1 : ∀ Pt : W.toAffine.Point,
      (if ord W Pt x_n < 0 then -ord W Pt x_n else 0) =
        if Pt ∈ torsionFinset W n hn then (2 : ℤ) else 0 := by
    intro Pt
    have hpb := ord_pullback W (mulHom W n hn) Pt (XF_ne_zero W)
    rw [(pullback_mulHom W n hn Pt).1, (pullback_mulHom W n hn Pt).2, Nat.cast_one, one_mul] at hpb
    change ord W Pt x_n = ord W (n • Pt) (XF W) at hpb
    rw [hpb]
    simp only [mem_torsionFinset]
    cases hR : n • Pt with
    | zero =>
      have hordX0 : ord W 0 (XF W) = -2 := by simp [ord, ptVal_zero_XF W, WithZero.log_exp]
      change (if ord W 0 (XF W) < 0 then -ord W 0 (XF W) else 0) = if (0 : W.toAffine.Point) = 0 then 2 else 0
      rw [hordX0]; norm_num
    | some xR yR hR_ns =>
      have hle1 : ptVal W (.some xR yR hR_ns) (XF W) ≤ 1 := by
        change (heightOneOfXY W hR_ns).valuation F (algebraMap _ _ (XA W)) ≤ 1
        rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact HeightOneSpectrum.intValuation_le_one _ _
      have hge0 : 0 ≤ ord W (.some xR yR hR_ns) (XF W) := by
        rw [ord_ne_zero_iff W _ (XF_ne_zero W), ← WithZero.exp_zero] at hle1
        have := WithZero.exp_le_exp.mp hle1; omega
      have hne0 : Point.some xR yR hR_ns ≠ 0 := Point.some_ne_zero hR_ns
      rw [if_neg (not_lt.mpr hge0), if_neg hne0]
  have hord_way2 : ∀ Pt : W.toAffine.Point,
      (if ord W Pt x_n < 0 then -ord W Pt x_n else 0) =
        (if Pt = 0 then (2 : ℤ) else 0) +
        (if Pt = 0 then (0 : ℤ) else ord W Pt (algebraMap K[X] F Q)) := by
    intro Pt
    cases Pt with
    | zero =>
      have hord0 := ord_zero_mulHom_XF W n hn
      change ord W 0 x_n = -2 at hord0
      rw [← Point.zero_def, hord0]
      norm_num
    | some x y h =>
      have hne0 : Point.some x y h ≠ 0 := Point.some_ne_zero h
      rw [if_neg hne0, if_neg hne0, zero_add]
      have hgeP : 0 ≤ ord W (.some x y h) (algebraMap K[X] F P) := by
        have hle1 : ptVal W (.some x y h) (algebraMap K[X] F P) ≤ 1 := by
          rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing F]
          change (heightOneOfXY W h).valuation F (algebraMap _ _ _) ≤ 1
          rw [HeightOneSpectrum.valuation_of_algebraMap]
          exact HeightOneSpectrum.intValuation_le_one _ _
        rw [ord_ne_zero_iff W _ hPF, ← WithZero.exp_zero] at hle1
        have := WithZero.exp_le_exp.mp hle1; omega
      have hgeQ : 0 ≤ ord W (.some x y h) (algebraMap K[X] F Q) := by
        have hle1 : ptVal W (.some x y h) (algebraMap K[X] F Q) ≤ 1 := by
          rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing F]
          change (heightOneOfXY W h).valuation F (algebraMap _ _ _) ≤ 1
          rw [HeightOneSpectrum.valuation_of_algebraMap]
          exact HeightOneSpectrum.intValuation_le_one _ _
        rw [ord_ne_zero_iff W _ hQF, ← WithZero.exp_zero] at hle1
        have := WithZero.exp_le_exp.mp hle1; omega
      -- Coprimality: P and Q cannot both vanish at (x, y)
      have hnot_both : ¬(0 < ord W (.some x y h) (algebraMap K[X] F P) ∧
          0 < ord W (.some x y h) (algebraMap K[X] F Q)) := by
        rintro ⟨hPpos, hQpos⟩
        obtain ⟨u, v, huv⟩ := hPQ_cop
        have hmemP : algebraMap K[X] W.toAffine.CoordinateRing P ∈ (heightOneOfXY W h).asIdeal := by
          have hlt1 : ptVal W (.some x y h) (algebraMap K[X] F P) < 1 := by
            rw [ord_ne_zero_iff W _ hPF, ← WithZero.exp_zero]
            exact WithZero.exp_lt_exp.mpr (by omega)
          rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing F] at hlt1
          exact ((heightOneOfXY W h).valuation_lt_one_iff_mem _).mp hlt1
        have hmemQ : algebraMap K[X] W.toAffine.CoordinateRing Q ∈ (heightOneOfXY W h).asIdeal := by
          have hlt1 : ptVal W (.some x y h) (algebraMap K[X] F Q) < 1 := by
            rw [ord_ne_zero_iff W _ hQF, ← WithZero.exp_zero]
            exact WithZero.exp_lt_exp.mpr (by omega)
          rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing F] at hlt1
          exact ((heightOneOfXY W h).valuation_lt_one_iff_mem _).mp hlt1
        have h1mem : (1 : W.toAffine.CoordinateRing) ∈ (heightOneOfXY W h).asIdeal := by
          have h1eq : (1 : W.toAffine.CoordinateRing) =
              algebraMap K[X] _ u * algebraMap K[X] _ P +
              algebraMap K[X] _ v * algebraMap K[X] _ Q := by
            rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
          rw [h1eq]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmemP) (Ideal.mul_mem_left _ _ hmemQ)
        exact (heightOneOfXY W h).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
      rw [hx_PQ, ord_div W (.some x y h) hPF hQF]
      by_cases hQpos : 0 < ord W (.some x y h) (algebraMap K[X] F Q)
      · have hP0' : ord W (.some x y h) (algebraMap K[X] F P) = 0 := by omega
        rw [hP0', zero_sub, if_pos (by omega), neg_neg]
      · have hQ0' : ord W (.some x y h) (algebraMap K[X] F Q) = 0 := by omega
        rw [hQ0', sub_zero, if_neg (not_lt.mpr hgeP)]
  -- Equate finsums of hord_way1 and hord_way2
  have hsum_eq : (∑ᶠ Pt : W.toAffine.Point, if Pt ∈ torsionFinset W n hn then (2 : ℤ) else 0) =
      (∑ᶠ Pt : W.toAffine.Point, ((if Pt = 0 then (2 : ℤ) else 0) +
        (if Pt = 0 then (0 : ℤ) else ord W Pt (algebraMap K[X] F Q)))) :=
    finsum_congr fun Pt => (hord_way1 Pt).symm.trans (hord_way2 Pt)
  have hsum1 : (∑ᶠ Pt : W.toAffine.Point, if Pt ∈ torsionFinset W n hn then (2 : ℤ) else 0) =
      2 * ((torsionFinset W n hn).card : ℤ) := by
    rw [finsum_eq_sum_of_support_subset _ (s := torsionFinset W n hn) (by
      intro Pt hPt; simp only [Function.mem_support] at hPt
      by_contra hnot; exact hPt (if_neg hnot))]
    simp [mul_comm]
  have hfin1 : (Function.support (fun Pt : W.toAffine.Point => if Pt = 0 then (2 : ℤ) else 0)).Finite :=
    Set.Finite.subset (Set.finite_singleton 0) (fun Pt hPt => by
      simp only [Function.mem_support] at hPt; by_contra hne; exact hPt (if_neg hne))
  have hfin2 : (Function.support (fun Pt : W.toAffine.Point =>
      if Pt = 0 then (0 : ℤ) else ord W Pt (algebraMap K[X] F Q))).Finite :=
    Set.Finite.subset (finite_support_ord W hQF) (fun Pt hPt => by
      simp only [Function.mem_support] at hPt ⊢
      split_ifs at hPt with h
      · exact absurd rfl hPt
      · exact hPt)
  rw [hsum1, finsum_add_distrib hfin1 hfin2,
    finsum_eq_single _ 0 (fun Pt hPt => if_neg hPt), if_pos rfl,
    finsum_ord_affine_poly W Q hQ0] at hsum_eq
  have hQ_card : Q.natDegree + 1 = (torsionFinset W n hn).card := by omega
  have hP_card : P.natDegree = (torsionFinset W n hn).card := by omega
  -- Step 5: Leading coefficient relation from mulHom_XF_asymptotic
  have hlc : P.leadingCoeff = ((n : K) ^ 2)⁻¹ * Q.leadingCoeff := by
    set R : K[X] := P - C (((n : K) ^ 2)⁻¹) * X * Q
    have hdiff_eq : x_n - algebraMap K F (((n : K) ^ 2)⁻¹) * XF W =
        algebraMap K[X] F R / algebraMap K[X] F Q := by
      rw [hx_PQ, div_sub' hQF]
      congr 1
      dsimp only [R]
      rw [map_sub, map_mul, map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K K[X] F]
      have hX_eq : algebraMap K[X] F X = XF W := by
        rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing F]; rfl
      rw [hX_eq]; ring
    have hR_coeff0 : R.coeff P.natDegree = 0 := by
      by_cases hR0 : R = 0
      · rw [hR0, Polynomial.coeff_zero]
      · have hRF : algebraMap K[X] F R ≠ 0 := by simpa using hinjKX.ne hR0
        have hasymp := mulHom_XF_asymptotic W n hn
        change ptVal W 0 (x_n - algebraMap K F (((n : K) ^ 2)⁻¹) * XF W) ≤ WithZero.exp (1 : ℤ) at hasymp
        rw [hdiff_eq, ord_ne_zero_iff W 0 (div_ne_zero hRF hQF),
          ord_div W 0 hRF hQF, ord_zero_poly W R hR0, ord_zero_poly W Q hQ0] at hasymp
        have hle := WithZero.exp_le_exp.mp hasymp
        have hR_lt : R.natDegree < P.natDegree := by omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hR_lt
    have hcoeff_R : R.coeff P.natDegree =
        P.leadingCoeff - ((n : K) ^ 2)⁻¹ * Q.leadingCoeff := by
      dsimp only [R]
      rw [Polynomial.coeff_sub, Polynomial.coeff_natDegree, mul_assoc, Polynomial.coeff_C_mul,
        hdeg_rel, Polynomial.coeff_X_mul, Polynomial.coeff_natDegree]
    exact sub_eq_zero.mp (hcoeff_R.symm.trans hR_coeff0)
  exact ⟨P, Q, hQ0, hPQ_cop, hx_PQ, hP_card, hQ_card, hlc⟩

lemma card_torsionFinset_one : (torsionFinset W 1 one_pos).card = 1 := by
  have heq : torsionFinset W 1 one_pos = {0} := by
    ext P; simp [mem_torsionFinset]
  rw [heq, Finset.card_singleton]

lemma card_torsionFinset_two : (torsionFinset W 2 (by omega)).card = 4 := by
  -- 2 • P = 0 ↔ P = 0 ∨ (P = some r 0 with (cubicPoly W).IsRoot r)
  have hdeg3 : (cubicPoly W).natDegree = 3 := by
    rw [cubicPoly]
    have h1 : (C W.a₄ * X + C W.a₆).natDegree < (X ^ 3 : K[X]).natDegree := by
      rw [Polynomial.natDegree_X_pow]
      calc (C W.a₄ * X + C W.a₆).natDegree
          ≤ max (C W.a₄ * X).natDegree (C W.a₆).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (by
            calc (C W.a₄ * X).natDegree ≤ (C W.a₄).natDegree + X.natDegree := Polynomial.natDegree_mul_le
              _ = 1 := by simp) (by simp)
        _ < 3 := by decide
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hroots_card : (cubicPoly W).roots.card = 3 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg3]
  have hnodup : (cubicPoly W).roots.Nodup :=
    Polynomial.nodup_roots (cubicPoly_isCoprime_derivative W)
  have htoFinset_card : (cubicPoly W).roots.toFinset.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hroots_card]
  have hcub_ne : cubicPoly W ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg3; omega
  have hmk : ∀ r ∈ (cubicPoly W).roots.toFinset, W.toAffine.Nonsingular r 0 := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hcub_ne] at hr
    have heq : W.toAffine.Equation r 0 := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [short_a₁, short_a₂, short_a₃, zero_pow two_ne_zero, zero_mul, mul_zero, add_zero]
      have h0 : r ^ 3 + W.a₄ * r + W.a₆ = 0 := by simpa [Polynomial.IsRoot, cubicPoly] using hr
      exact h0.symm
    exact equation_iff_nonsingular.mp heq
  let emb : {r : K // r ∈ (cubicPoly W).roots.toFinset} ↪ W.toAffine.Point :=
    ⟨fun r => Point.some r.1 0 (hmk r.1 r.2), fun a b h => Subtype.ext (Point.some.inj h).1⟩
  have hset_eq : torsionFinset W 2 (by omega) =
      insert 0 (Finset.univ.map emb) := by
    ext P
    rw [mem_torsionFinset, Finset.mem_insert, Finset.mem_map]
    cases P with
    | zero => rw [← Point.zero_def]; simp
    | some x y h =>
      have hne0 : Point.some x y h ≠ 0 := Point.some_ne_zero h
      simp only [hne0, false_or, Finset.mem_univ, true_and]
      have h2_iff : 2 • Point.some x y h = 0 ↔ y = 0 := by
        rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
        simp only [true_and, WeierstrassCurve.Affine.negY, short_a₁, short_a₃, zero_mul, sub_zero]
        constructor
        · intro hy
          have h2y : (2 : K) * y = 0 := by linear_combination hy
          exact (mul_eq_zero.mp h2y).resolve_left two_ne_zero
        · intro hy; rw [hy, neg_zero]
      rw [h2_iff]
      constructor
      · intro hy0
        subst hy0
        have hroot : (cubicPoly W).IsRoot x := by
          have heq := (WeierstrassCurve.Affine.equation_iff x 0).mp h.1
          simp only [short_a₁, short_a₂, short_a₃, zero_pow two_ne_zero, zero_mul, mul_zero, add_zero] at heq
          simp [Polynomial.IsRoot, cubicPoly, ← heq]
        refine ⟨⟨x, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hcub_ne).mpr hroot)⟩, rfl⟩
      · rintro ⟨⟨r, hr⟩, hEq⟩
        exact (Point.some.inj hEq).2.symm
  have h0_notMem : (0 : W.toAffine.Point) ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro r
    exact Point.some_ne_zero (hmk r.1 r.2)
  rw [hset_eq, Finset.card_insert_of_notMem h0_notMem, Finset.card_map, Finset.card_univ,
    Fintype.card_coe, htoFinset_card]

/-- Parallelogram-law recurrence for `d_n = |E[n]|`: `d_{n+1} + d_{n-1} = 2 d_n + 2` for `n ≥ 2`. -/
lemma card_torsionFinset_recurrence (n : ℕ) (hn : 2 ≤ n) :
    (torsionFinset W (n + 1) (by omega)).card + (torsionFinset W (n - 1) (by omega)).card =
      2 * (torsionFinset W n (by omega)).card + 2 := by
  set F := W.toAffine.FunctionField
  set dn := (torsionFinset W n (by omega)).card
  set dn1 := (torsionFinset W (n + 1) (by omega)).card
  set dnm1 := (torsionFinset W (n - 1) (by omega)).card
  obtain ⟨Pn, Qn, hQn0, hPQn, hx_n_eq, hPn_deg, hQn_deg, hlc_n⟩ :=
    exists_mulX_coprime_polys W n (by omega)
  obtain ⟨P1, Q1, hQ10, hPQ1, hx_1_eq, hP1_deg, hQ1_deg, _⟩ :=
    exists_mulX_coprime_polys W (n + 1) (by omega)
  obtain ⟨Pm1, Qm1, hQm10, hPQm1, hx_m1_eq, hPm1_deg, hQm1_deg, _⟩ :=
    exists_mulX_coprime_polys W (n - 1) (by omega)
  -- Express x_{n+1} + x_{n-1} and x_{n+1} * x_{n-1} from addition/subtraction of n • P_gen and P_gen
  obtain ⟨xn, yn, hn_ns, hn_pt, hn_eq, hn_asymp, _, _⟩ := mul_P_gen_data W n (by omega)
  have hxn_eq : xn = mulHom W n (by omega) (XF W) := by
    have h1 := point_map_mulHom_P_gen W n (by omega)
    rw [hn_pt] at h1
    simp only [P_gen, Point.map_some, Point.some.injEq] at h1
    exact h1.1.symm
  have hxn_ne_X : xn ≠ XF W := by
    have hn_sq_sub : ((n : K) ^ 2)⁻¹ - 1 ≠ 0 := nat_sq_inv_sub_one_ne_zero (K := K) hn
    intro heq
    rw [heq] at hn_asymp
    have h1 : XF W - algebraMap K F (((n : K) ^ 2)⁻¹) * XF W =
        algebraMap K F (1 - ((n : K) ^ 2)⁻¹) * XF W := by rw [map_sub, map_one]; ring
    rw [h1, map_mul, ptVal_algebraMap_K W 0 (by intro h0; apply hn_sq_sub; linear_combination -h0),
      one_mul, ptVal_zero_XF W] at hn_asymp
    have := WithZero.exp_le_exp.mp hn_asymp
    omega
  -- Compute x_{n+1} and x_{n-1} via secant formula
  have ha1 : (W.toAffine.baseChange F).a₁ = 0 := by change algebraMap K F W.a₁ = 0; rw [short_a₁, map_zero]
  have ha2 : (W.toAffine.baseChange F).a₂ = 0 := by change algebraMap K F W.a₂ = 0; rw [short_a₂, map_zero]
  have ha3 : (W.toAffine.baseChange F).a₃ = 0 := by change algebraMap K F W.a₃ = 0; rw [short_a₃, map_zero]
  set x_plus := mulHom W (n + 1) (by omega) (XF W)
  set x_minus := mulHom W (n - 1) (by omega) (XF W)
  have hx_plus_formula : x_plus = ((yn - YF W) / (xn - XF W)) ^ 2 - xn - XF W := by
    have h1 : (n + 1) • P_gen W = n • P_gen W + P_gen W := by rw [add_nsmul, one_nsmul]
    rw [← point_map_mulHom_P_gen W (n + 1) (by omega), hn_pt] at h1
    have hadd := Point.add_of_X_ne (h₁ := hn_ns) (h₂ := nonsingular_P_gen W) hxn_ne_X
    change Point.some _ _ _ = Point.some xn yn hn_ns + Point.some (XF W) (YF W) (nonsingular_P_gen W) at h1
    rw [hadd] at h1
    have hx_eq := (Point.some.inj h1).1
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxn_ne_X, WeierstrassCurve.Affine.addX,
      ha1, ha2] at hx_eq
    simpa only [zero_mul, add_zero, sub_zero, x_plus] using hx_eq
  have hx_minus_formula : x_minus = ((yn + YF W) / (xn - XF W)) ^ 2 - xn - XF W := by
    have h1 : (n - 1) • P_gen W = n • P_gen W + (-P_gen W) := by
      have hn_eq_nat : n = (n - 1) + 1 := by omega
      nth_rw 2 [hn_eq_nat]
      rw [add_nsmul, one_nsmul, add_neg_cancel_right]
    rw [← point_map_mulHom_P_gen W (n - 1) (by omega), hn_pt] at h1
    have hneg_P : -P_gen W = Point.some (XF W) (-YF W) (by
        have hns := (nonsingular_neg (XF W) (YF W)).mpr (nonsingular_P_gen W)
        have hny : (W.toAffine.baseChange F).negY (XF W) (YF W) = -YF W := by
          rw [WeierstrassCurve.Affine.negY, ha1, ha3]; ring
        rwa [hny] at hns) := by
      change Point.some (XF W) ((W.toAffine.baseChange F).negY (XF W) (YF W)) _ = _
      simp [WeierstrassCurve.Affine.negY]
    rw [hneg_P] at h1
    have hadd := Point.add_of_X_ne (h₁ := hn_ns) (h₂ := (by
        have hns := (nonsingular_neg (XF W) (YF W)).mpr (nonsingular_P_gen W)
        have hny : (W.toAffine.baseChange F).negY (XF W) (YF W) = -YF W := by
          rw [WeierstrassCurve.Affine.negY, ha1, ha3]; ring
        rwa [hny] at hns)) hxn_ne_X
    change Point.some _ _ _ = Point.some xn yn hn_ns + Point.some (XF W) (-YF W) _ at h1
    rw [hadd] at h1
    have hx_eq := (Point.some.inj h1).1
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxn_ne_X, WeierstrassCurve.Affine.addX,
      ha1, ha2, sub_neg_eq_add] at hx_eq
    simpa only [zero_mul, add_zero, sub_zero, x_minus] using hx_eq
  -- Polynomials V, U, D ∈ K[X] corresponding to W.addSubMap on ![X * Pn, Pn + X * Qn, Qn]
  set V : K[X] := (X * Pn) ^ 2 - C (2 * W.a₄) * (X * Pn) * Qn -
      C (4 * W.a₆) * (Pn + X * Qn) * Qn + C (W.a₄ ^ 2) * Qn ^ 2
  set U : K[X] := 2 * (Pn + X * Qn) * (X * Pn) +
      C (2 * W.a₄) * (Pn + X * Qn) * Qn + C (4 * W.a₆) * Qn ^ 2
  set D : K[X] := (Pn - X * Qn) ^ 2
  set Apol : K[X] := P1 * Pm1
  set Bpol : K[X] := P1 * Qm1 + Pm1 * Q1
  set Cpol : K[X] := Q1 * Qm1
  have hinjKX : Function.Injective (algebraMap K[X] F) := by
    rw [IsScalarTower.algebraMap_eq K[X] W.toAffine.CoordinateRing F]
    exact (IsFractionRing.injective W.toAffine.CoordinateRing F).comp
      (FaithfulSMul.algebraMap_injective K[X] W.toAffine.CoordinateRing)
  have hX_map : algebraMap K[X] F X = XF W := by
    rw [IsScalarTower.algebraMap_apply K[X] W.toAffine.CoordinateRing F]; rfl
  have hC_map : ∀ c : K, algebraMap K[X] F (C c) = algebraMap K F c := fun c => by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X] F]
  have hQnF : algebraMap K[X] F Qn ≠ 0 := by simpa using hinjKX.ne hQn0
  have hQ1F : algebraMap K[X] F Q1 ≠ 0 := by simpa using hinjKX.ne hQ10
  have hQm1F : algebraMap K[X] F Qm1 ≠ 0 := by simpa using hinjKX.ne hQm10
  have hxn_PQ : xn = algebraMap K[X] F Pn / algebraMap K[X] F Qn := hxn_eq.trans hx_n_eq
  have hsub_ne : xn - XF W ≠ 0 := sub_ne_zero.mpr hxn_ne_X
  have hDF : algebraMap K[X] F D ≠ 0 := by
    dsimp only [D]
    rw [map_pow, map_sub, map_mul, hX_map]
    apply pow_ne_zero 2
    intro h0
    apply hxn_ne_X
    rw [hxn_PQ, div_eq_iff hQnF]
    linear_combination h0
  have hD0 : D ≠ 0 := fun h0 => hDF (by rw [h0, map_zero])
  have hC0 : Cpol ≠ 0 := mul_ne_zero hQ10 hQm10
  -- First prove the rational identities in F in terms of xn, XF
  have hM : yn ^ 2 + YF W ^ 2 - (xn + XF W) * (xn - XF W) ^ 2 =
      xn * XF W * (xn + XF W) + algebraMap K F W.a₄ * (xn + XF W) + 2 * algebraMap K F W.a₆ := by
    linear_combination hn_eq + YF_sq W
  have hsum_F_xn : (x_plus + x_minus) * (xn - XF W) ^ 2 =
      2 * (xn + XF W) * (XF W * xn) + 2 * algebraMap K F W.a₄ * (xn + XF W) +
        4 * algebraMap K F W.a₆ := by
    rw [hx_plus_formula, hx_minus_formula]
    have h1 : (((yn - YF W) / (xn - XF W)) ^ 2 - xn - XF W +
        (((yn + YF W) / (xn - XF W)) ^ 2 - xn - XF W)) * (xn - XF W) ^ 2 =
        2 * (yn ^ 2 + YF W ^ 2 - (xn + XF W) * (xn - XF W) ^ 2) := by
      field_simp [hsub_ne]; ring
    rw [h1, hM]; ring
  have hprod_F_xn : (x_plus * x_minus) * (xn - XF W) ^ 2 =
      (XF W * xn) ^ 2 - 2 * algebraMap K F W.a₄ * (XF W * xn) -
        4 * algebraMap K F W.a₆ * (xn + XF W) + algebraMap K F W.a₄ ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hsub_ne)
    rw [hx_plus_formula, hx_minus_formula]
    have h1 : (((yn - YF W) / (xn - XF W)) ^ 2 - xn - XF W) *
        (((yn + YF W) / (xn - XF W)) ^ 2 - xn - XF W) * (xn - XF W) ^ 2 * (xn - XF W) ^ 2 =
        (yn ^ 2 + YF W ^ 2 - (xn + XF W) * (xn - XF W) ^ 2) ^ 2 - 4 * yn ^ 2 * YF W ^ 2 := by
      field_simp [hsub_ne]; ring
    rw [h1, hM, hn_eq, YF_sq W]; ring
  -- Clear denominators using xn = Pn / Qn to get V * Cpol = Apol * D and U * Cpol = Bpol * D
  have hVC : V * Cpol = Apol * D := by
    have h1 : x_plus * x_minus = algebraMap K[X] F Apol / algebraMap K[X] F Cpol := by
      dsimp only [Apol, Cpol]
      rw [hx_1_eq, hx_m1_eq, map_mul, map_mul, div_mul_div_comm]
    have h2 : x_plus * x_minus = algebraMap K[X] F V / algebraMap K[X] F D := by
      rw [eq_div_iff hDF]
      have hscaled := congrArg (· * algebraMap K[X] F Qn ^ 2) hprod_F_xn
      dsimp only [V, D]
      simp only [map_add, map_sub, map_mul, map_pow, hX_map, hC_map, map_ofNat]
      rw [hxn_PQ] at hscaled
      have hL : (x_plus * x_minus) * (algebraMap K[X] F Pn / algebraMap K[X] F Qn - XF W) ^ 2 *
          algebraMap K[X] F Qn ^ 2 =
          x_plus * x_minus * (algebraMap K[X] F Pn - XF W * algebraMap K[X] F Qn) ^ 2 := by
        field_simp [hQnF]
      have hR : ((XF W * (algebraMap K[X] F Pn / algebraMap K[X] F Qn)) ^ 2 -
          2 * algebraMap K F W.a₄ * (XF W * (algebraMap K[X] F Pn / algebraMap K[X] F Qn)) -
          4 * algebraMap K F W.a₆ * (algebraMap K[X] F Pn / algebraMap K[X] F Qn + XF W) +
          algebraMap K F W.a₄ ^ 2) * algebraMap K[X] F Qn ^ 2 =
          (XF W * algebraMap K[X] F Pn) ^ 2 -
          2 * algebraMap K F W.a₄ * (XF W * algebraMap K[X] F Pn) * algebraMap K[X] F Qn -
          4 * algebraMap K F W.a₆ * (algebraMap K[X] F Pn + XF W * algebraMap K[X] F Qn) *
            algebraMap K[X] F Qn +
          algebraMap K F W.a₄ ^ 2 * algebraMap K[X] F Qn ^ 2 := by
        field_simp [hQnF]
      rw [← hL, ← hR]; exact hscaled
    have hCF : algebraMap K[X] F Cpol ≠ 0 := by simpa using hinjKX.ne hC0
    rw [h1] at h2
    have h3 := (div_eq_div_iff hCF hDF).mp h2
    rw [← map_mul, ← map_mul] at h3
    exact hinjKX h3.symm
  have hUC : U * Cpol = Bpol * D := by
    have h1 : x_plus + x_minus = algebraMap K[X] F Bpol / algebraMap K[X] F Cpol := by
      dsimp only [Bpol, Cpol]
      rw [hx_1_eq, hx_m1_eq, map_add, map_mul, map_mul, map_mul]
      dsimp only [F] at hQ1F hQm1F ⊢
      rw [div_add_div _ _ hQ1F hQm1F]
      ring
    have h2 : x_plus + x_minus = algebraMap K[X] F U / algebraMap K[X] F D := by
      rw [eq_div_iff hDF]
      have hscaled := congrArg (· * algebraMap K[X] F Qn ^ 2) hsum_F_xn
      dsimp only [U, D]
      simp only [map_add, map_sub, map_mul, map_pow, hX_map, hC_map, map_ofNat]
      rw [hxn_PQ] at hscaled
      have hL : (x_plus + x_minus) * (algebraMap K[X] F Pn / algebraMap K[X] F Qn - XF W) ^ 2 *
          algebraMap K[X] F Qn ^ 2 =
          (x_plus + x_minus) * (algebraMap K[X] F Pn - XF W * algebraMap K[X] F Qn) ^ 2 := by
        field_simp [hQnF]
      have hR : (2 * (algebraMap K[X] F Pn / algebraMap K[X] F Qn + XF W) *
          (XF W * (algebraMap K[X] F Pn / algebraMap K[X] F Qn)) +
          2 * algebraMap K F W.a₄ * (algebraMap K[X] F Pn / algebraMap K[X] F Qn + XF W) +
          4 * algebraMap K F W.a₆) * algebraMap K[X] F Qn ^ 2 =
          2 * (algebraMap K[X] F Pn + XF W * algebraMap K[X] F Qn) *
            (XF W * algebraMap K[X] F Pn) +
          2 * algebraMap K F W.a₄ * (algebraMap K[X] F Pn + XF W * algebraMap K[X] F Qn) *
            algebraMap K[X] F Qn +
          4 * algebraMap K F W.a₆ * algebraMap K[X] F Qn ^ 2 := by
        have hstep : (2 * (algebraMap K[X] F Pn / algebraMap K[X] F Qn + XF W) *
            (XF W * (algebraMap K[X] F Pn / algebraMap K[X] F Qn)) +
            2 * algebraMap K F W.a₄ * (algebraMap K[X] F Pn / algebraMap K[X] F Qn + XF W) +
            4 * algebraMap K F W.a₆) * algebraMap K[X] F Qn ^ 2 =
            2 * (algebraMap K[X] F Pn / algebraMap K[X] F Qn * algebraMap K[X] F Qn +
              XF W * algebraMap K[X] F Qn) *
              (XF W * (algebraMap K[X] F Pn / algebraMap K[X] F Qn * algebraMap K[X] F Qn)) +
            2 * algebraMap K F W.a₄ *
              (algebraMap K[X] F Pn / algebraMap K[X] F Qn * algebraMap K[X] F Qn +
                XF W * algebraMap K[X] F Qn) * algebraMap K[X] F Qn +
            4 * algebraMap K F W.a₆ * algebraMap K[X] F Qn ^ 2 := by ring
        rw [hstep, div_mul_cancel₀ _ hQnF]
      rw [← hL, ← hR]; exact hscaled
    have hCF : algebraMap K[X] F Cpol ≠ 0 := by simpa using hinjKX.ne hC0
    rw [h1] at h2
    have h3 := (div_eq_div_iff hCF hDF).mp h2
    rw [← map_mul, ← map_mul] at h3
    exact hinjKX h3.symm
  -- Fact A: V, U, D have no common root in K (via W.addSubMapCoeff_condition!)
  have hno_root_VUD : ∀ r : K, ¬(V.eval r = 0 ∧ U.eval r = 0 ∧ D.eval r = 0) := by
    rintro r ⟨hVr, hUr, hDr⟩
    set vec : Fin 3 → K := ![r * Pn.eval r, Pn.eval r + r * Qn.eval r, Qn.eval r]
    have hb2 : W.b₂ = 0 := by simp [WeierstrassCurve.b₂]
    have hb4 : W.b₄ = 2 * W.a₄ := by simp [WeierstrassCurve.b₄]
    have hb6 : W.b₆ = 4 * W.a₆ := by simp [WeierstrassCurve.b₆]
    have hb8 : W.b₈ = -(W.a₄ ^ 2) := by simp [WeierstrassCurve.b₈]
    have hev : ∀ j : Fin 3, (W.addSubMap j).eval vec = 0 := by
      intro j
      fin_cases j
      · change MvPolynomial.eval vec (W.addSubMap 0) = 0
        simp [WeierstrassCurve.addSubMap, vec]
        have hV' : V.eval r = (r * Pn.eval r) ^ 2 - 2 * W.a₄ * (r * Pn.eval r) * Qn.eval r -
            4 * W.a₆ * (Pn.eval r + r * Qn.eval r) * Qn.eval r + W.a₄ ^ 2 * Qn.eval r ^ 2 := by
          dsimp only [V]; simp [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        linear_combination hVr - hV'
      · change MvPolynomial.eval vec (W.addSubMap 1) = 0
        simp [WeierstrassCurve.addSubMap, vec]
        have hU' : U.eval r = 2 * (Pn.eval r + r * Qn.eval r) * (r * Pn.eval r) +
            2 * W.a₄ * (Pn.eval r + r * Qn.eval r) * Qn.eval r + 4 * W.a₆ * Qn.eval r ^ 2 := by
          dsimp only [U]; simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
        linear_combination hUr - hU'
      · change MvPolynomial.eval vec (W.addSubMap 2) = 0
        simp [WeierstrassCurve.addSubMap, vec]
        have hD' : D.eval r = (Pn.eval r - r * Qn.eval r) ^ 2 := by
          dsimp only [D]; simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X]
        linear_combination hDr - hD'
    have hvec2 : vec 2 = 0 := by
      have h := W.addSubMapCoeff_condition vec 2
      simp only [hev, mul_zero, Finset.sum_const_zero] at h
      exact (pow_eq_zero_iff (by norm_num)).mp h.symm
    have hvec1 : vec 1 = 0 := by
      have h := W.addSubMapCoeff_condition vec 1
      simp only [hev, mul_zero, Finset.sum_const_zero] at h
      exact (pow_eq_zero_iff (by norm_num)).mp h.symm
    have hQr0 : Qn.eval r = 0 := hvec2
    have hPr0 : Pn.eval r = 0 := by
      have h1 : Pn.eval r + r * Qn.eval r = 0 := hvec1
      rw [hQr0, mul_zero, add_zero] at h1; exact h1
    obtain ⟨u, v, huv⟩ := hPQn
    have h1 := congrArg (Polynomial.eval r) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hPr0, hQr0,
      mul_zero, add_zero] at h1
    exact zero_ne_one h1
  -- Fact B: Apol, Bpol, Cpol have no common root in K
  have hno_root_ABC : ∀ r : K, ¬(Apol.eval r = 0 ∧ Bpol.eval r = 0 ∧ Cpol.eval r = 0) := by
    rintro r ⟨hAr, hBr, hCr⟩
    have hC' : Q1.eval r * Qm1.eval r = 0 := by simpa [Cpol] using hCr
    rcases mul_eq_zero.mp hC' with hQ1r | hQm1r
    · have hP1r : P1.eval r ≠ 0 := by
        intro h0
        obtain ⟨u, v, huv⟩ := hPQ1
        have h1 := congrArg (Polynomial.eval r) huv
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, h0, hQ1r,
          mul_zero, add_zero] at h1
        exact zero_ne_one h1
      have hPm1r : Pm1.eval r = 0 := by
        have hA' : P1.eval r * Pm1.eval r = 0 := by simpa [Apol] using hAr
        exact (mul_eq_zero.mp hA').resolve_left hP1r
      have hQm1r : Qm1.eval r = 0 := by
        have hB' : P1.eval r * Qm1.eval r + Pm1.eval r * Q1.eval r = 0 := by simpa [Bpol] using hBr
        rw [hQ1r, mul_zero, add_zero] at hB'
        exact (mul_eq_zero.mp hB').resolve_left hP1r
      obtain ⟨u, v, huv⟩ := hPQm1
      have h1 := congrArg (Polynomial.eval r) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hPm1r, hQm1r,
        mul_zero, add_zero] at h1
      exact zero_ne_one h1
    · have hPm1r : Pm1.eval r ≠ 0 := by
        intro h0
        obtain ⟨u, v, huv⟩ := hPQm1
        have h1 := congrArg (Polynomial.eval r) huv
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, h0, hQm1r,
          mul_zero, add_zero] at h1
        exact zero_ne_one h1
      have hP1r : P1.eval r = 0 := by
        have hA' : P1.eval r * Pm1.eval r = 0 := by simpa [Apol] using hAr
        exact (mul_eq_zero.mp hA').resolve_right hPm1r
      have hQ1r : Q1.eval r = 0 := by
        have hB' : P1.eval r * Qm1.eval r + Pm1.eval r * Q1.eval r = 0 := by simpa [Bpol] using hBr
        rw [hQm1r, mul_zero, zero_add] at hB'
        exact (mul_eq_zero.mp hB').resolve_left hPm1r
      obtain ⟨u, v, huv⟩ := hPQ1
      have h1 := congrArg (Polynomial.eval r) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hP1r, hQ1r,
        mul_zero, add_zero] at h1
      exact zero_ne_one h1
  -- Conclude Cpol.natDegree = D.natDegree
  set g := EuclideanDomain.gcd Cpol D
  have hg0 : g ≠ 0 := fun h0 => hD0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  obtain ⟨C', hC'⟩ := EuclideanDomain.gcd_dvd_left Cpol D
  obtain ⟨D', hD'⟩ := EuclideanDomain.gcd_dvd_right Cpol D
  have hC'0 : C' ≠ 0 := fun h0 => hC0 (by rw [hC', h0, mul_zero])
  have hD'0 : D' ≠ 0 := fun h0 => hD0 (by rw [hD', h0, mul_zero])
  have hCD_cop : IsCoprime C' D' := by
    have hbez : g = Cpol * EuclideanDomain.gcdA Cpol D + D * EuclideanDomain.gcdB Cpol D :=
      EuclideanDomain.gcd_eq_gcd_ab Cpol D
    refine ⟨EuclideanDomain.gcdA Cpol D, EuclideanDomain.gcdB Cpol D, ?_⟩
    apply mul_left_cancel₀ hg0
    rw [mul_one]
    have hC'' : g * C' = Cpol := hC'.symm
    have hD'' : g * D' = D := hD'.symm
    linear_combination EuclideanDomain.gcdA Cpol D * hC'' + EuclideanDomain.gcdB Cpol D * hD'' - hbez
  have hVC' : V * C' = Apol * D' := by
    apply mul_left_cancel₀ hg0
    calc g * (V * C') = V * (g * C') := by ring
      _ = V * Cpol := by rw [← hC']
      _ = Apol * D := hVC
      _ = Apol * (g * D') := by rw [hD']
      _ = g * (Apol * D') := by ring
  have hUC' : U * C' = Bpol * D' := by
    apply mul_left_cancel₀ hg0
    calc g * (U * C') = U * (g * C') := by ring
      _ = U * Cpol := by rw [← hC']
      _ = Bpol * D := hUC
      _ = Bpol * (g * D') := by rw [hD']
      _ = g * (Bpol * D') := by ring
  have hD'_deg0 : D'.natDegree = 0 := by
    by_contra hne
    have hdeg : D'.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hD'0]; exact fun h => hne (WithBot.coe_inj.mp h)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root D' hdeg
    have hDr : D.eval r = 0 := by rw [hD', Polynomial.eval_mul, hr.eq_zero, mul_zero]
    have hC'r : C'.eval r ≠ 0 := by
      intro h0
      obtain ⟨u, v, huv⟩ := hCD_cop
      have h1 := congrArg (Polynomial.eval r) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, h0, hr.eq_zero,
        mul_zero, add_zero] at h1
      exact zero_ne_one h1
    have hVr : V.eval r = 0 := by
      have h1 := congrArg (Polynomial.eval r) hVC'
      simp only [Polynomial.eval_mul, hr.eq_zero, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hC'r
    have hUr : U.eval r = 0 := by
      have h1 := congrArg (Polynomial.eval r) hUC'
      simp only [Polynomial.eval_mul, hr.eq_zero, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hC'r
    exact hno_root_VUD r ⟨hVr, hUr, hDr⟩
  have hC'_deg0 : C'.natDegree = 0 := by
    by_contra hne
    have hdeg : C'.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hC'0]; exact fun h => hne (WithBot.coe_inj.mp h)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root C' hdeg
    have hCr : Cpol.eval r = 0 := by rw [hC', Polynomial.eval_mul, hr.eq_zero, mul_zero]
    have hD'r : D'.eval r ≠ 0 := by
      intro h0
      obtain ⟨u, v, huv⟩ := hCD_cop
      have h1 := congrArg (Polynomial.eval r) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hr.eq_zero, h0,
        mul_zero, add_zero] at h1
      exact zero_ne_one h1
    have hAr : Apol.eval r = 0 := by
      have h1 := congrArg (Polynomial.eval r) hVC'
      simp only [Polynomial.eval_mul, hr.eq_zero, mul_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right hD'r
    have hBr : Bpol.eval r = 0 := by
      have h1 := congrArg (Polynomial.eval r) hUC'
      simp only [Polynomial.eval_mul, hr.eq_zero, mul_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_right hD'r
    exact hno_root_ABC r ⟨hAr, hBr, hCr⟩
  have hCD_deg : Cpol.natDegree = D.natDegree := by
    have h1 := congrArg Polynomial.natDegree hC'
    have h2 := congrArg Polynomial.natDegree hD'
    change Cpol.natDegree = (g * C').natDegree at h1
    change D.natDegree = (g * D').natDegree at h2
    rw [Polynomial.natDegree_mul hg0 hC'0, hC'_deg0] at h1
    rw [Polynomial.natDegree_mul hg0 hD'0, hD'_deg0] at h2
    omega
  -- Compute D.natDegree = 2 * dn using hlc_n
  have hD_deg : D.natDegree = 2 * dn := by
    have hsub_le : (Pn - X * Qn).natDegree ≤ dn := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le hPn_deg.le ?_)
      rw [Polynomial.natDegree_X_mul hQn0]; omega
    have hcoeff_ne : (Pn - X * Qn).coeff dn ≠ 0 := by
      have hPn_deg' : Pn.natDegree = dn := hPn_deg
      have hQn_deg' : Qn.natDegree + 1 = dn := hQn_deg
      rw [Polynomial.coeff_sub, ← hPn_deg', Polynomial.coeff_natDegree, hPn_deg', ← hQn_deg',
        Polynomial.coeff_X_mul, Polynomial.coeff_natDegree, hlc_n]
      have hfac : ((n : K) ^ 2)⁻¹ * Qn.leadingCoeff - Qn.leadingCoeff =
          (((n : K) ^ 2)⁻¹ - 1) * Qn.leadingCoeff := by ring
      rw [hfac]
      refine mul_ne_zero (nat_sq_inv_sub_one_ne_zero (K := K) hn)
        (Polynomial.leadingCoeff_ne_zero.mpr hQn0)
    have hsub_deg : (Pn - X * Qn).natDegree = dn :=
      le_antisymm hsub_le (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
    dsimp only [D]
    rw [Polynomial.natDegree_pow, hsub_deg]
  have hC_deg : Cpol.natDegree = Q1.natDegree + Qm1.natDegree :=
    Polynomial.natDegree_mul hQ10 hQm10
  omega

/-- For every `0 < n`, the `n`-torsion subgroup `E[n]` has cardinality `n ^ 2`. -/
lemma card_torsionFinset_eq_sq (n : ℕ) (hn : 0 < n) :
    (torsionFinset W n hn).card = n ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1; simpa using card_torsionFinset_one W
    by_cases hk2 : k = 2
    · subst hk2; simpa using card_torsionFinset_two W
    have hk3 : 3 ≤ k := by omega
    set m := k - 1
    have hm2 : 2 ≤ m := by omega
    have hrec := card_torsionFinset_recurrence W m hm2
    have hm1_eq : m + 1 = k := by omega
    have hIHm := ih m (by omega) (by omega)
    have hIHm1 := ih (m - 1) (by omega) (by omega)
    have hcard_eq : (torsionFinset W (m + 1) (by omega)).card = (torsionFinset W k hn).card := by
      congr 1
      ext P
      simp only [mem_torsionFinset, hm1_eq]
    rw [hcard_eq, hIHm, hIHm1] at hrec
    have hm_sub : (m - 1) ^ 2 + 2 * m = m ^ 2 + 1 := by
      set r := m - 1
      have hmr : m = r + 1 := by omega
      rw [hmr]; ring
    have hk_sq : k ^ 2 = (m + 1) ^ 2 := by rw [hm1_eq]
    nlinarith

end MultiplicationAndTorsionCard

-- Module 5: Existence of a point of exact order `n`

section ExactOrderPoint

open scoped Classical

variable {K : Type*} [Field K] (W : WeierstrassCurve K)
variable [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF]

/-- For every positive integer `n`, there exists a point `T ∈ W(K)` of exact additive order `n`. -/
lemma exists_addOrderOf_eq (n : ℕ) (hn : 0 < n) :
    ∃ T : W.toAffine.Point, addOrderOf T = n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1; exact ⟨0, addOrderOf_zero⟩
    set p := k.minFac
    have hp : p.Prime := Nat.minFac_prime hk1
    have hp_dvd : p ∣ k := Nat.minFac_dvd k
    set e := k.factorization p
    have he_pos : 1 ≤ e := by
      have hne : e ≠ 0 := by
        dsimp only [e]
        rw [Finsupp.mem_support_iff.symm, Nat.support_factorization, Nat.mem_primeFactors]
        exact ⟨hp, hp_dvd, by omega⟩
      omega
    have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
    set m := k / p ^ e
    have hkm : p ^ e * m = k := Nat.mul_div_cancel' hpe_dvd
    have hm_pos : 0 < m := by
      by_contra h0; have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, mul_zero] at hkm; omega
    have hm_lt : m < k := by
      have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
      nlinarith
    have hcop : Nat.Coprime (p ^ e) m := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have hpe1 : p ^ (e + 1) ∣ k := by
        rw [pow_succ, ← hkm]
        exact mul_dvd_mul_left (p ^ e) hpm
      have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
      omega
    -- Construct T₁ of exact order p^e from |E[p^e]| = p^(2e) > p^(2(e-1)) = |E[p^(e-1)]|
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have hpe1_pos : 0 < p ^ (e - 1) := pow_pos hp.pos (e - 1)
    have hsub : torsionFinset W (p ^ (e - 1)) hpe1_pos ⊆ torsionFinset W (p ^ e) hpe_pos := by
      intro P hP
      rw [mem_torsionFinset] at hP ⊢
      have he_eq : e = (e - 1) + 1 := by omega
      rw [he_eq, pow_succ, mul_nsmul, hP, smul_zero]
    have hlt_card : (torsionFinset W (p ^ (e - 1)) hpe1_pos).card <
        (torsionFinset W (p ^ e) hpe_pos).card := by
      rw [card_torsionFinset_eq_sq W (p ^ (e - 1)) hpe1_pos,
        card_torsionFinset_eq_sq W (p ^ e) hpe_pos]
      have hlt_pe : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
      nlinarith
    have hssub : torsionFinset W (p ^ (e - 1)) hpe1_pos ⊂ torsionFinset W (p ^ e) hpe_pos :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq] at hlt_card; omega⟩
    obtain ⟨T₁, hT₁_in, hT₁_not⟩ := Finset.exists_of_ssubset hssub
    rw [mem_torsionFinset] at hT₁_in hT₁_not
    have hord1 : addOrderOf T₁ = p ^ e := by
      have hdvd : addOrderOf T₁ ∣ p ^ e := addOrderOf_dvd_of_nsmul_eq_zero hT₁_in
      obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      by_cases hje : j = e
      · rw [hj_eq, hje]
      · exfalso
        apply hT₁_not
        have hj_le1 : j ≤ e - 1 := by omega
        have hdvd1 : addOrderOf T₁ ∣ p ^ (e - 1) := by
          rw [hj_eq]; exact Nat.pow_dvd_pow p hj_le1
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd1
    -- Obtain T₂ of exact order m by induction, then T₁ + T₂ has exact order p^e * m = k
    obtain ⟨T₂, hord2⟩ := ih m hm_lt hm_pos
    refine ⟨T₁ + T₂, ?_⟩
    have hzero : k • (T₁ + T₂) = 0 := by
      rw [← hkm, smul_add]
      have h1 : (p ^ e * m) • T₁ = 0 := by
        rw [mul_nsmul, ← hord1, addOrderOf_nsmul_eq_zero, smul_zero]
      have h2 : (p ^ e * m) • T₂ = 0 := by
        rw [mul_comm, mul_nsmul, ← hord2, addOrderOf_nsmul_eq_zero, smul_zero]
      rw [h1, h2, add_zero]
    have hdvd_k : addOrderOf (T₁ + T₂) ∣ k := addOrderOf_dvd_of_nsmul_eq_zero hzero
    set d := addOrderOf (T₁ + T₂)
    have hd_zero : d • (T₁ + T₂) = 0 := addOrderOf_nsmul_eq_zero (T₁ + T₂)
    have hpe_dvd_d : p ^ e ∣ d := by
      have hm_d : (m * d) • T₁ = 0 := by
        have h1 : m • (d • (T₁ + T₂)) = 0 := by rw [hd_zero, smul_zero]
        rw [smul_add, smul_add, ← mul_nsmul', ← mul_nsmul'] at h1
        have h2 : (m * d) • T₂ = 0 := by
          rw [mul_nsmul, ← hord2, addOrderOf_nsmul_eq_zero, smul_zero]
        rw [h2, add_zero] at h1
        exact h1
      have hdvd1 : p ^ e ∣ m * d := by
        rw [← hord1]; exact addOrderOf_dvd_of_nsmul_eq_zero hm_d
      exact hcop.dvd_of_dvd_mul_left hdvd1
    have hm_dvd_d : m ∣ d := by
      have hpe_d : (p ^ e * d) • T₂ = 0 := by
        have h1 : p ^ e • (d • (T₁ + T₂)) = 0 := by rw [hd_zero, smul_zero]
        rw [smul_add, smul_add, ← mul_nsmul', ← mul_nsmul'] at h1
        have h2 : (p ^ e * d) • T₁ = 0 := by
          rw [mul_nsmul, ← hord1, addOrderOf_nsmul_eq_zero, smul_zero]
        rw [h2, zero_add] at h1
        exact h1
      have hdvd2 : m ∣ p ^ e * d := by
        rw [← hord2]; exact addOrderOf_dvd_of_nsmul_eq_zero hpe_d
      exact hcop.symm.dvd_of_dvd_mul_left hdvd2
    have hk_dvd_d : k ∣ d := by
      rw [← hkm]; exact hcop.mul_dvd_of_dvd_of_dvd hpe_dvd_d hm_dvd_d
    exact Nat.dvd_antisymm hdvd_k hk_dvd_d

end ExactOrderPoint

-- Modules 6 & 7: Weil pairing eigenfunctions and surjectivity onto `μ_n`

section WeilPairing

open scoped Classical nonZeroDivisors
open IsDedekindDomain

variable {K : Type*} [Field K] (W : WeierstrassCurve K)
variable [CharZero K] [IsAlgClosed K] [W.IsElliptic] [W.IsShortNF]

private lemma ord_algebraMap_A_eq_count {x y : K} (h : W.toAffine.Nonsingular x y)
    {r : W.toAffine.CoordinateRing} (hr : r ≠ 0) :
    ord W (.some x y h) (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField r) =
      (Multiset.count (heightOneOfXY W h).asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {r})) : ℤ) := by
  change -WithZero.log ((heightOneOfXY W h).valuation W.toAffine.FunctionField
    (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField r)) = _
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg _ hr,
    WithZero.log_exp, neg_neg]
  have hsr : (Ideal.span {r} : Ideal W.toAffine.CoordinateRing) ≠ 0 :=
    Ideal.span_singleton_eq_bot.not.mpr hr
  rw [← Ideal.count_associates_factors_eq hsr (heightOneOfXY W h).isPrime (heightOneOfXY W h).ne_bot]

/-- The integral ideal attached to a point on `W`: `⊤` at infinity, `⟨X - x, Y - y⟩` at `(x, y)`. -/
private noncomputable def ptIdealA (P : W.toAffine.Point) : Ideal W.toAffine.CoordinateRing :=
  match P with
  | .zero => ⊤
  | .some x y _ => CoordinateRing.XYIdeal W.toAffine x (C y)

private lemma ptIdealA_ne_zero (P : W.toAffine.Point) : ptIdealA W P ≠ 0 := by
  cases P with
  | zero => exact top_ne_bot
  | some x y h => exact (heightOneOfXY W h).ne_bot

/-- The invertible fractional ideal attached to a point on `W`. -/
private noncomputable def ptIdealU (P : W.toAffine.Point) :
    (FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)ˣ :=
  match P with
  | .zero => 1
  | .some _ _ h => CoordinateRing.XYIdeal' (W := W.toAffine) h

private lemma ptIdealU_coe (P : W.toAffine.Point) :
    (ptIdealU W P : FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) =
      (ptIdealA W P : FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) := by
  cases P with
  | zero => simp [ptIdealU, ptIdealA]
  | some _ _ _ => rfl

private lemma classGroup_mk_ptIdealU (P : W.toAffine.Point) :
    ClassGroup.mk W.toAffine.FunctionField (ptIdealU W P) =
      Additive.toMul (Point.toClass P) := by
  cases P with
  | zero => exact map_one _
  | some _ _ _ => rfl

private lemma prod_ptIdealU_coe {α : Type*} (s : Finset α) (f : α → W.toAffine.Point) :
    ((∏ a ∈ s, ptIdealU W (f a) :
        (FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)ˣ) :
      FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) =
      ((∏ a ∈ s, ptIdealA W (f a) : Ideal W.toAffine.CoordinateRing) :
        FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ptIdealU_coe, ih,
      ← FractionalIdeal.coeIdeal_mul]

private lemma prod_ptIdealA_ne_zero {α : Type*} (s : Finset α) (f : α → W.toAffine.Point) :
    (∏ a ∈ s, ptIdealA W (f a)) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_ne_zero (ptIdealA_ne_zero W (f a)) ih

private lemma count_normalizedFactors_ptIdealA {x y : K} (h : W.toAffine.Nonsingular x y)
    (Q : W.toAffine.Point) :
    Multiset.count (heightOneOfXY W h).asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (ptIdealA W Q)) =
      if Q = Point.some x y h then 1 else 0 := by
  cases Q with
  | zero =>
    have htop : ptIdealA W .zero = 1 := Ideal.one_eq_top.symm
    rw [htop, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero]
    simp
  | some xQ yQ hQ =>
    have hid : ptIdealA W (.some xQ yQ hQ) = (heightOneOfXY W hQ).asIdeal := rfl
    rw [hid, UniqueFactorizationMonoid.normalizedFactors_irreducible (heightOneOfXY W hQ).irreducible,
      normalize_eq, Multiset.count_singleton]
    by_cases heq : Point.some xQ yQ hQ = Point.some x y h
    · rw [if_pos heq]
      have hxy := Point.some.inj heq
      rcases hxy with ⟨rfl, rfl⟩
      rw [if_pos rfl]
    · rw [if_neg heq, if_neg]
      intro hI
      apply heq
      have hxy := heightOneOfXY_injective W (HeightOneSpectrum.ext hI)
      rcases hxy with ⟨rfl, rfl⟩
      rfl

private lemma count_normalizedFactors_prod_ptIdealA {α : Type*} (s : Finset α)
    (f : α → W.toAffine.Point) {x y : K} (h : W.toAffine.Nonsingular x y) :
    Multiset.count (heightOneOfXY W h).asIdeal
      (UniqueFactorizationMonoid.normalizedFactors (∏ a ∈ s, ptIdealA W (f a))) =
      ∑ a ∈ s, (if f a = Point.some x y h then 1 else 0) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero,
      Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      UniqueFactorizationMonoid.normalizedFactors_mul (ptIdealA_ne_zero W (f a))
        (prod_ptIdealA_ne_zero W s f),
      Multiset.count_add, count_normalizedFactors_ptIdealA W h (f a), ih]

/-- For `1 < n` and nonzero `T ∈ E[n]`, there exists `g ≠ 0` in `K(W)` with divisor
`∑_{nP = T} (P) - ∑_{nP = 0} (P)`. -/
private lemma exists_weil_fn (n : ℕ) (hn : 0 < n) (T : W.toAffine.Point)
    (hTn : n • T = 0) (hT0 : T ≠ 0) :
    ∃ g : W.toAffine.FunctionField, g ≠ 0 ∧
      ∀ P : W.toAffine.Point,
        ord W P g = (if n • P = T then 1 else 0) - (if n • P = 0 then 1 else 0) := by
  let A := W.toAffine.CoordinateRing
  let F := W.toAffine.FunctionField
  obtain ⟨T', hT'⟩ := nsmul_surjective W n hn T
  let En := torsionFinset W n hn
  let J₁ := ∏ R ∈ En, ptIdealU W (T' + R)
  let J₂ := ∏ R ∈ En, ptIdealU W R
  let J₁' := ∏ R ∈ En, ptIdealA W (T' + R)
  let J₂' := ∏ R ∈ En, ptIdealA W R
  have hcl : ClassGroup.mk W.toAffine.FunctionField J₁ =
      ClassGroup.mk W.toAffine.FunctionField J₂ := by
    have hmk1 : ClassGroup.mk W.toAffine.FunctionField J₁ =
        Additive.toMul (Point.toClass (∑ R ∈ En, (T' + R))) := by
      dsimp only [J₁]
      rw [map_prod, map_sum, toMul_sum]
      exact Finset.prod_congr rfl fun R _ => classGroup_mk_ptIdealU W (T' + R)
    have hmk2 : ClassGroup.mk W.toAffine.FunctionField J₂ =
        Additive.toMul (Point.toClass (∑ R ∈ En, R)) := by
      dsimp only [J₂]
      rw [map_prod, map_sum, toMul_sum]
      exact Finset.prod_congr rfl fun R _ => classGroup_mk_ptIdealU W R
    rw [hmk1, hmk2]
    congr 2
    rw [Finset.sum_add_distrib, Finset.sum_const]
    have hcard : En.card • T' = 0 := by
      have hc : En.card = n ^ 2 := card_torsionFinset_eq_sq W n hn
      rw [hc, sq, mul_nsmul, hT', hTn]
    rw [hcard, zero_add]
  obtain ⟨x, y, hx, hy, hxy_ideal⟩ :=
    (ClassGroup.mk_eq_mk_of_coe_ideal (prod_ptIdealU_coe W En (fun R => T' + R))
      (prod_ptIdealU_coe W En (fun R => R))).mp hcl
  have hxF : algebraMap A F x ≠ 0 := by
    simpa using (IsFractionRing.injective A F).ne hx
  have hyF : algebraMap A F y ≠ 0 := by
    simpa using (IsFractionRing.injective A F).ne hy
  let g : F := algebraMap A F y / algebraMap A F x
  have hg : g ≠ 0 := div_ne_zero hyF hxF
  have hord_aff : ∀ (xP yP : K) (hP : W.toAffine.Nonsingular xP yP),
      ord W (.some xP yP hP) g =
        (if n • Point.some xP yP hP = T then 1 else 0) -
        (if n • Point.some xP yP hP = 0 then 1 else 0) := by
    intro xP yP hP
    set P := Point.some xP yP hP
    have hsx : (Ideal.span {x} : Ideal A) ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hx
    have hsy : (Ideal.span {y} : Ideal A) ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hy
    have hJ1'0 : J₁' ≠ 0 := prod_ptIdealA_ne_zero W En (fun R => T' + R)
    have hJ2'0 : J₂' ≠ 0 := prod_ptIdealA_ne_zero W En (fun R => R)
    have hcnt := congrArg (fun I => Multiset.count (heightOneOfXY W hP).asIdeal
      (UniqueFactorizationMonoid.normalizedFactors I)) hxy_ideal
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hsx hJ1'0,
      UniqueFactorizationMonoid.normalizedFactors_mul hsy hJ2'0,
      Multiset.count_add, Multiset.count_add,
      count_normalizedFactors_prod_ptIdealA W En (fun R => T' + R) hP,
      count_normalizedFactors_prod_ptIdealA W En (fun R => R) hP] at hcnt
    have hsum1 : (∑ R ∈ En, if T' + R = P then 1 else 0) = if n • P = T then 1 else 0 := by
      have hfilt : (∑ R ∈ En, if T' + R = P then 1 else 0) =
          (En.filter (fun R => T' + R = P)).card :=
        (Finset.card_filter _ _).symm
      rw [hfilt]
      by_cases hnP : n • P = T
      · rw [if_pos hnP]
        have hmem : P - T' ∈ En := by
          rw [mem_torsionFinset, smul_sub, hnP, hT', sub_self]
        have heq_s : En.filter (fun R => T' + R = P) = {P - T'} := by
          ext R
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hR⟩; exact eq_sub_of_add_eq' hR
          · rintro rfl; exact ⟨hmem, add_sub_cancel T' P⟩
        rw [heq_s, Finset.card_singleton]
      · rw [if_neg hnP]
        have hemp : En.filter (fun R => T' + R = P) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro R hR hTR
          apply hnP
          rw [← hTR, smul_add, hT', (mem_torsionFinset W n hn R).mp hR, add_zero]
        rw [hemp, Finset.card_empty]
    have hsum2 : (∑ R ∈ En, if R = P then 1 else 0) = if n • P = 0 then 1 else 0 := by
      have hfilt : (∑ R ∈ En, if R = P then 1 else 0) = (En.filter (fun R => R = P)).card :=
        (Finset.card_filter _ _).symm
      rw [hfilt]
      by_cases hnP : n • P = 0
      · rw [if_pos hnP]
        have hmem : P ∈ En := (mem_torsionFinset W n hn P).mpr hnP
        have heq_s : En.filter (fun R => R = P) = {P} := by
          ext R; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
        rw [heq_s, Finset.card_singleton]
      · rw [if_neg hnP]
        have hemp : En.filter (fun R => R = P) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro R hR hRP
          exact hnP (hRP ▸ (mem_torsionFinset W n hn R).mp hR)
        rw [hemp, Finset.card_empty]
    rw [hsum1, hsum2] at hcnt
    have hord_x := ord_algebraMap_A_eq_count W hP hx
    have hord_y := ord_algebraMap_A_eq_count W hP hy
    have hord_g : ord W P g = ord W P (algebraMap A F y) - ord W P (algebraMap A F x) :=
      ord_div W P hyF hxF
    rw [hord_g, hord_y, hord_x]
    have hcntZ : (Multiset.count (heightOneOfXY W hP).asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x})) : ℤ) +
        (if n • P = T then (1 : ℤ) else 0) =
        (Multiset.count (heightOneOfXY W hP).asIdeal
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y})) : ℤ) +
        (if n • P = 0 then (1 : ℤ) else 0) := by
      have hZ := congrArg (Nat.cast (R := ℤ)) hcnt
      push_cast at hZ
      split_ifs at hZ ⊢ <;> omega
    omega
  -- Compute ord W 0 g = -1 using finsum_ord_eq_zero
  have hord_zero : ord W 0 g = -1 := by
    set En' : Finset W.toAffine.Point := En.map ⟨fun R => T' + R, add_right_injective T'⟩
    have hdisj : Disjoint En' En := by
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      rw [Finset.mem_map] at hP1
      obtain ⟨R, hR, rfl⟩ := hP1
      have h1 : n • (T' + R) = T := by
        rw [smul_add, hT', (mem_torsionFinset W n hn R).mp hR, add_zero]
      have h2 : n • (T' + R) = 0 := (mem_torsionFinset W n hn _).mp hP2
      exact hT0 (h1.symm.trans h2)
    have h0_mem : (0 : W.toAffine.Point) ∈ En := by
      rw [mem_torsionFinset, smul_zero]
    have hsupp : Function.support (fun P : W.toAffine.Point => ord W P g) ⊆
        ((En' ∪ En : Finset W.toAffine.Point) : Set W.toAffine.Point) := by
      intro P hP
      simp only [Function.mem_support] at hP
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      cases P with
      | zero => exact Or.inr h0_mem
      | some xP yP hP_ns =>
        rw [hord_aff xP yP hP_ns] at hP
        by_cases h1 : n • Point.some xP yP hP_ns = T
        · left
          rw [Finset.mem_map]
          refine ⟨Point.some xP yP hP_ns - T', ?_, add_sub_cancel T' _⟩
          rw [mem_torsionFinset, smul_sub, h1, hT', sub_self]
        · by_cases h2 : n • Point.some xP yP hP_ns = 0
          · right; exact (mem_torsionFinset W n hn _).mpr h2
          · rw [if_neg h1, if_neg h2, sub_self] at hP
            exact absurd rfl hP
    have htot := finsum_ord_eq_zero W hg
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_union hdisj] at htot
    have hsum_En' : ∑ P ∈ En', ord W P g = (En.card : ℤ) := by
      have hcongr : ∑ P ∈ En', ord W P g = ∑ _P ∈ En', (1 : ℤ) := by
        refine Finset.sum_congr rfl fun P hP => ?_
        rw [Finset.mem_map] at hP
        obtain ⟨R, hR, rfl⟩ := hP
        have hnP : n • (T' + R) = T := by
          rw [smul_add, hT', (mem_torsionFinset W n hn R).mp hR, add_zero]
        cases hPR : T' + R with
        | zero =>
          rw [hPR, ← Point.zero_def, smul_zero] at hnP
          exact absurd hnP.symm hT0
        | some xP yP hP_ns =>
          rw [hPR] at hnP
          change ord W (T' + R) g = 1
          rw [hPR, hord_aff xP yP hP_ns, if_pos hnP, if_neg (by rw [hnP]; exact hT0), sub_zero]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_map]
    have hsum_En : ∑ P ∈ En, ord W P g = ord W 0 g - ((En.card : ℤ) - 1) := by
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have hcongr : ∑ P ∈ En.erase 0, ord W P g = ∑ _P ∈ En.erase 0, (-1 : ℤ) := by
        refine Finset.sum_congr rfl fun P hP => ?_
        obtain ⟨hPne, hPin⟩ := Finset.mem_erase.mp hP
        have hnP : n • P = 0 := (mem_torsionFinset W n hn P).mp hPin
        cases P with
        | zero => exact absurd rfl hPne
        | some xP yP hP_ns =>
          rw [hord_aff xP yP hP_ns, if_neg (by rw [hnP]; exact hT0.symm), if_pos hnP, zero_sub]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg_one, Finset.card_erase_of_mem h0_mem]
      have hpos : 1 ≤ En.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
      omega
    rw [hsum_En', hsum_En] at htot
    omega
  refine ⟨g, hg, fun P => ?_⟩
  cases P with
  | zero =>
    rw [← Point.zero_def, hord_zero, smul_zero, if_neg hT0.symm, if_pos rfl, zero_sub]
  | some xP yP hP =>
    exact hord_aff xP yP hP

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
/-- Surjectivity of the Weil pairing character: for every `1 < n` and every `ζ ∈ K` with
`ζ ^ n = 1`, there exist nonzero `T ∈ E[n]`, `S ∈ E[n]`, and `g ∈ K(W)ˣ` whose divisor is
`∑_{nP = T} (P) - ∑_{nP = 0} (P)` and satisfying `τ_S^*(g) = ζ · g`. -/
lemma exists_weil_eigenfunction (n : ℕ) (hn : 1 < n) (ζ : K) (hζ : ζ ^ n = 1) :
    ∃ (T S : W.toAffine.Point) (g : W.toAffine.FunctionField),
      n • T = 0 ∧ T ≠ 0 ∧ n • S = 0 ∧ g ≠ 0 ∧
      (∀ P : W.toAffine.Point,
        ord W P g = (if n • P = T then 1 else 0) - (if n • P = 0 then 1 else 0)) ∧
      transHom W S g = algebraMap K W.toAffine.FunctionField ζ * g := by
  have hn0 : 0 < n := by omega
  obtain ⟨T, hordT⟩ := exists_addOrderOf_eq W n hn0
  have hTn : n • T = 0 := by rw [← hordT]; exact addOrderOf_nsmul_eq_zero T
  have hT0 : T ≠ 0 := by
    intro h0; rw [h0, addOrderOf_zero] at hordT; omega
  obtain ⟨g, hg, hord_g⟩ := exists_weil_fn W n hn0 T hTn hT0
  let F := W.toAffine.FunctionField
  let A := W.toAffine.CoordinateRing
  let En := torsionFinset W n hn0
  -- For each S ∈ E[n], transHom W S g is a scalar multiple of g
  have hex_eig : ∀ S : W.toAffine.Point, n • S = 0 →
      ∃ c : K, transHom W S g = algebraMap K F c * g := by
    intro S hS
    have htg_ne : transHom W S g ≠ 0 :=
      fun h0 => hg ((transHom W S).injective (h0.trans (map_zero _).symm))
    have hrat_ne : transHom W S g / g ≠ 0 := div_ne_zero htg_ne hg
    have hval1 : ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
        ptVal W (.some x y h) (transHom W S g / g) = 1 := by
      intro x y h
      have hord_tg := ord_pullback W (transHom W S) (.some x y h) hg
      rw [pullbackIdx_transHom, pullbackPt_transHom, Nat.cast_one, one_mul] at hord_tg
      have hord_eq : ord W (.some x y h) (transHom W S g) = ord W (.some x y h) g := by
        rw [hord_tg, hord_g, hord_g, smul_add, hS, add_zero]
      have hord0 : ord W (.some x y h) (transHom W S g / g) = 0 := by
        rw [ord_div W _ htg_ne hg, hord_eq, sub_self]
      rw [ord_ne_zero_iff W _ hrat_ne, hord0, neg_zero, WithZero.exp_zero]
    obtain ⟨c, hc⟩ := eq_algebraMap_of_ptVal_affine_eq_one W hrat_ne hval1
    exact ⟨c, ((eq_div_iff hg).mp hc).symm⟩
  -- Define total function φ : W.toAffine.Point → K
  let φ : W.toAffine.Point → K := fun S =>
    if h : n • S = 0 then (hex_eig S h).choose else 1
  have hφ_spec : ∀ S : W.toAffine.Point, n • S = 0 →
      transHom W S g = algebraMap K F (φ S) * g := fun S hS => by
    dsimp only [φ]; rw [dif_pos hS]; exact (hex_eig S hS).choose_spec
  have hinjK : Function.Injective (algebraMap K F) := FaithfulSMul.algebraMap_injective K F
  have hφ_zero : φ 0 = 1 := by
    have h1 := hφ_spec 0 (smul_zero n)
    rw [transHom_zero, AlgHom.id_apply] at h1
    have h2 : algebraMap K F (φ 0) = algebraMap K F 1 := by
      apply mul_right_cancel₀ hg
      rw [← h1, map_one, one_mul]
    exact hinjK h2
  have hφ_add : ∀ S₁ S₂ : W.toAffine.Point, n • S₁ = 0 → n • S₂ = 0 →
      φ (S₁ + S₂) = φ S₁ * φ S₂ := by
    intro S₁ S₂ h1 h2
    have h12 : n • (S₁ + S₂) = 0 := by rw [smul_add, h1, h2, add_zero]
    have hL := hφ_spec (S₁ + S₂) h12
    have hR : transHom W (S₁ + S₂) g = algebraMap K F (φ S₁ * φ S₂) * g := by
      rw [← transHom_comp, AlgHom.comp_apply, hφ_spec S₂ h2, map_mul, AlgHom.commutes,
        hφ_spec S₁ h1, map_mul]
      ring
    have h3 : algebraMap K F (φ (S₁ + S₂)) = algebraMap K F (φ S₁ * φ S₂) :=
      mul_right_cancel₀ hg (hL.symm.trans hR)
    exact hinjK h3
  have hφ_nsmul : ∀ (k : ℕ) (S : W.toAffine.Point), n • S = 0 → φ (k • S) = (φ S) ^ k := by
    intro k S hS
    induction k with
    | zero => rw [zero_smul, pow_zero, hφ_zero]
    | succ k ih =>
      have hkS : n • (k • S) = 0 := by rw [smul_comm, hS, smul_zero]
      rw [succ_nsmul, hφ_add (k • S) S hkS hS, ih, pow_succ]
  have hφ_pow_n : ∀ S : W.toAffine.Point, n • S = 0 → (φ S) ^ n = 1 := by
    intro S hS
    rw [← hφ_nsmul n S hS, hS, hφ_zero]
  have hφ_ne_zero : ∀ S : W.toAffine.Point, n • S = 0 → φ S ≠ 0 := by
    intro S hS h0
    have hp := hφ_pow_n S hS
    rw [h0, zero_pow (by omega)] at hp
    exact zero_ne_one hp
  -- Image im := En.image φ is a finite subgroup of Kˣ of cardinality d
  set im : Finset K := En.image φ
  set d : ℕ := im.card
  have h0_En : (0 : W.toAffine.Point) ∈ En := by rw [mem_torsionFinset, smul_zero]
  have hd_pos : 0 < d := Finset.card_pos.mpr ⟨φ 0, Finset.mem_image.mpr ⟨0, h0_En, rfl⟩⟩
  -- Build H : Subgroup Kˣ with elements whose val is in im
  let H : Subgroup Kˣ :=
    { carrier := {u : Kˣ | (u : K) ∈ im}
      one_mem' := by
        change (1 : K) ∈ im
        rw [← hφ_zero]
        exact Finset.mem_image.mpr ⟨0, h0_En, rfl⟩
      mul_mem' := by
        intro u v hu hv
        change (u : K) * (v : K) ∈ im
        obtain ⟨S₁, hS₁, hu_eq⟩ := Finset.mem_image.mp hu
        obtain ⟨S₂, hS₂, hv_eq⟩ := Finset.mem_image.mp hv
        have h1 := (mem_torsionFinset W n hn0 S₁).mp hS₁
        have h2 := (mem_torsionFinset W n hn0 S₂).mp hS₂
        refine Finset.mem_image.mpr ⟨S₁ + S₂, ?_, ?_⟩
        · rw [mem_torsionFinset, smul_add, h1, h2, add_zero]
        · rw [hφ_add S₁ S₂ h1 h2, hu_eq, hv_eq]
      inv_mem' := by
        intro u hu
        change ((u⁻¹ : Kˣ) : K) ∈ im
        obtain ⟨S, hS, hu_eq⟩ := Finset.mem_image.mp hu
        have h1 := (mem_torsionFinset W n hn0 S).mp hS
        have hneg : n • (-S) = 0 := by rw [smul_neg, h1, neg_zero]
        refine Finset.mem_image.mpr ⟨-S, (mem_torsionFinset W n hn0 (-S)).mpr hneg, ?_⟩
        have hmul : φ (-S) * (u : K) = 1 := by
          rw [← hu_eq, ← hφ_add (-S) S hneg h1, neg_add_cancel, hφ_zero]
        exact mul_right_cancel₀ u.ne_zero (by rw [hmul, Units.inv_mul]) }
  have him_ne : ∀ x ∈ im, x ≠ 0 := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
    exact hφ_ne_zero S ((mem_torsionFinset W n hn0 S).mp hS)
  let equivH : im ≃ H :=
    { toFun := fun x => ⟨Units.mk0 x.1 (him_ne x.1 x.2), by change x.1 ∈ im; exact x.2⟩
      invFun := fun u => ⟨(u.1 : K), u.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun u => Subtype.ext (Units.ext rfl) }
  let _ : Fintype H := Fintype.ofEquiv im equivH
  have hcardH : Fintype.card H = d := by
    rw [Fintype.card_congr equivH.symm, Fintype.card_coe]
  have hφ_pow_d : ∀ S : W.toAffine.Point, n • S = 0 → (φ S) ^ d = 1 := by
    intro S hS
    have hmem : φ S ∈ im := Finset.mem_image.mpr ⟨S, (mem_torsionFinset W n hn0 S).mpr hS, rfl⟩
    let u : H := equivH ⟨φ S, hmem⟩
    have hu_pow : u ^ Fintype.card H = 1 := pow_card_eq_one
    rw [hcardH] at hu_pow
    have hval := congrArg (fun x : H => ((x : Kˣ) : K)) hu_pow
    simpa [u, equivH] using hval
  -- Apply Artin's theorem to L_n := (mulHom W n hn0).fieldRange and translation group G
  let Ln : Subfield F := (mulHom W n hn0).toRingHom.fieldRange
  have : FiniteDimensional Ln F := finiteDimensional_fieldRange W (mulHom W n hn0)
  let transAutLn : ∀ (S : W.toAffine.Point), n • S = 0 → (F ≃ₐ[Ln] F) := fun S hS =>
    { (transAut W S).toRingEquiv with
      commutes' := fun ⟨x, hx⟩ => by
        obtain ⟨y, rfl⟩ := hx
        change transHom W S (mulHom W n hn0 y) = mulHom W n hn0 y
        have hcomp := AlgHom.congr_fun (transHom_comp_mulHom W n hn0 S) y
        rw [AlgHom.comp_apply, AlgHom.comp_apply, hS, transHom_zero, AlgHom.id_apply] at hcomp
        exact hcomp }
  let G : Subgroup (F ≃ₐ[Ln] F) :=
    { carrier := {σ | ∃ (S : W.toAffine.Point) (hS : n • S = 0), σ = transAutLn S hS}
      one_mem' := ⟨0, smul_zero n, AlgEquiv.ext fun x => by
        change x = transHom W 0 x; rw [transHom_zero, AlgHom.id_apply]⟩
      mul_mem' := by
        rintro σ₁ σ₂ ⟨S₁, h1, rfl⟩ ⟨S₂, h2, rfl⟩
        refine ⟨S₁ + S₂, by rw [smul_add, h1, h2, add_zero], AlgEquiv.ext fun x => ?_⟩
        change transHom W S₁ (transHom W S₂ x) = transHom W (S₁ + S₂) x
        rw [← transHom_comp, AlgHom.comp_apply]
      inv_mem' := by
        rintro σ ⟨S, hS, rfl⟩
        refine ⟨-S, by rw [smul_neg, hS, neg_zero], AlgEquiv.ext fun x => ?_⟩
        change (transAut W S).symm x = transHom W (-S) x
        rfl }
  have hcardG : Nat.card G = En.card := by
    let eG : En → G := fun S =>
      ⟨transAutLn S.1 ((mem_torsionFinset W n hn0 S.1).mp S.2),
        ⟨S.1, (mem_torsionFinset W n hn0 S.1).mp S.2, rfl⟩⟩
    have heG_bij : Function.Bijective eG := by
      constructor
      · rintro ⟨S₁, h1⟩ ⟨S₂, h2⟩ heq
        apply Subtype.ext
        have hhom : transHom W S₁ = transHom W S₂ := AlgHom.ext fun x => by
          have := congrArg (fun τ : G => τ.1 x) heq
          exact this
        have hpb := congrArg (fun α => pullbackPt W α 0) hhom
        rw [pullbackPt_transHom, pullbackPt_transHom, zero_add, zero_add] at hpb
        exact hpb
      · rintro ⟨σ, S, hS, rfl⟩
        exact ⟨⟨S, (mem_torsionFinset W n hn0 S).mpr hS⟩, Subtype.ext rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective eG heG_bij), Nat.card_eq_fintype_card, Fintype.card_coe]
  let M : IntermediateField Ln F := IntermediateField.fixedField G
  have hfin_MF : Module.finrank M F = Module.finrank Ln F := by
    rw [IntermediateField.finrank_fixedField_eq_card G, hcardG, card_torsionFinset_eq_finrank W n hn0]
  have hfin_LnM : Module.finrank Ln M = 1 := by
    have : Module.Free Ln M := Module.Free.of_divisionRing Ln M
    have hmul := Module.finrank_mul_finrank Ln M F
    rw [hfin_MF] at hmul
    have hpos : 0 < Module.finrank Ln F := Module.finrank_pos
    nlinarith
  have hgd_mem_M : g ^ d ∈ M := by
    rw [IntermediateField.mem_fixedField_iff]
    rintro σ ⟨S, hS, rfl⟩
    change transHom W S (g ^ d) = g ^ d
    rw [map_pow, hφ_spec S hS, mul_pow, ← map_pow, hφ_pow_d S hS, map_one, one_mul]
  have hgd_mem_Ln : g ^ d ∈ Ln := by
    have hspan_top : Submodule.span Ln {(1 : M)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton one_ne_zero, hfin_LnM])
    have hmem_span : (⟨g ^ d, hgd_mem_M⟩ : M) ∈ Submodule.span Ln {(1 : M)} := by
      rw [hspan_top]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hval := congrArg Subtype.val hc
    change (c : F) * 1 = g ^ d at hval
    rw [mul_one] at hval
    rw [← hval]
    exact c.2
  obtain ⟨h, hh_eq⟩ := hgd_mem_Ln
  change mulHom W n hn0 h = g ^ d at hh_eq
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hh_eq
    exact pow_ne_zero d hg hh_eq.symm
  -- Compute ord_Q(h) for every Q ∈ W(K)
  have hord_h : ∀ Q : W.toAffine.Point,
      ord W Q h = (d : ℤ) * ((if Q = T then 1 else 0) - (if Q = 0 then 1 else 0)) := by
    intro Q
    obtain ⟨P, hPQ⟩ := nsmul_surjective W n hn0 Q
    have hpb := ord_pullback W (mulHom W n hn0) P hh_ne
    rw [(pullback_mulHom W n hn0 P).1, (pullback_mulHom W n hn0 P).2, hPQ, Nat.cast_one,
      one_mul, hh_eq, ord_pow W P hg d, hord_g P, hPQ] at hpb
    exact hpb.symm
  -- Show h = algebraMap A F c for some c ∈ A with Ideal.span {c} = (ptIdealA W T) ^ d
  have hh_int : ∀ v : HeightOneSpectrum A, v.valuation F h ≤ 1 := by
    intro v
    obtain ⟨⟨⟨xQ, yQ⟩, hQ⟩, hv_eq, _⟩ := existsUnique_xy_of_heightOne W v
    have hveq : v = heightOneOfXY W hQ := HeightOneSpectrum.ext hv_eq
    rw [hveq]
    change ptVal W (.some xQ yQ hQ) h ≤ 1
    rw [ord_ne_zero_iff W _ hh_ne, ← WithZero.exp_zero, WithZero.exp_le_exp]
    have hQ0 : Point.some xQ yQ hQ ≠ 0 := Point.some_ne_zero hQ
    have hQord := hord_h (.some xQ yQ hQ)
    rw [if_neg hQ0, sub_zero] at hQord
    split_ifs at hQord <;> omega
  obtain ⟨c, hc_eq⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F h hh_int
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc_eq; exact hh_ne hc_eq.symm
  cases hT_cases : T with
  | zero => exact absurd hT_cases hT0
  | some xT yT hT_ns =>
    have hspan_c : (Ideal.span {c} : Ideal A) = (heightOneOfXY W hT_ns).asIdeal ^ d := by
      have hsc_ne : (Ideal.span {c} : Ideal A) ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hc_ne
      have hTd_ne : (heightOneOfXY W hT_ns).asIdeal ^ d ≠ 0 :=
        pow_ne_zero d (heightOneOfXY W hT_ns).ne_bot
      rw [← associated_iff_eq,
        UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hsc_ne hTd_ne]
      rw [UniqueFactorizationMonoid.normalizedFactors_of_irreducible_pow
        (heightOneOfXY W hT_ns).irreducible d, normalize_eq]
      ext I
      by_cases hI_mem : I ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {c}) ∨
          I = (heightOneOfXY W hT_ns).asIdeal
      · have hI_prime : Prime I := by
          rcases hI_mem with h1 | rfl
          · exact UniqueFactorizationMonoid.prime_of_normalized_factor I h1
          · exact (heightOneOfXY W hT_ns).prime
        let vI : HeightOneSpectrum A := ⟨I, Ideal.isPrime_of_prime hI_prime, hI_prime.ne_zero⟩
        obtain ⟨⟨⟨xQ, yQ⟩, hQ⟩, hvI_eq, _⟩ := existsUnique_xy_of_heightOne W vI
        have hI_eq : I = (heightOneOfXY W hQ).asIdeal := hvI_eq
        rw [hI_eq]
        have hord_c := ord_algebraMap_A_eq_count W hQ hc_ne
        rw [hc_eq, hord_h (.some xQ yQ hQ), if_neg (Point.some_ne_zero hQ), sub_zero] at hord_c
        rw [Multiset.count_replicate]
        by_cases hQT : Point.some xQ yQ hQ = Point.some xT yT hT_ns
        · have hxy := Point.some.inj hQT
          rcases hxy with ⟨rfl, rfl⟩
          rw [if_pos rfl]
          rw [hT_cases, if_pos rfl, mul_one] at hord_c
          exact Int.ofNat.inj hord_c.symm
        · have hI_ne : (heightOneOfXY W hT_ns).asIdeal ≠ (heightOneOfXY W hQ).asIdeal := by
            intro hEq
            apply hQT
            have hxy := heightOneOfXY_injective W (HeightOneSpectrum.ext hEq)
            rcases hxy with ⟨rfl, rfl⟩
            rfl
          rw [if_neg hI_ne]
          rw [hT_cases, if_neg hQT, mul_zero] at hord_c
          exact Int.ofNat.inj hord_c.symm
      · push Not at hI_mem
        rw [Multiset.count_eq_zero.mpr hI_mem.1, Multiset.count_replicate, if_neg (Ne.symm hI_mem.2)]
    -- Deduce d • T = 0 from ClassGroup.mk_eq_one_of_coe_ideal and Point.toClass_eq_zero
    have hcl_pow : ClassGroup.mk F (ptIdealU W T ^ d) = 1 := by
      have hcoe : ((ptIdealU W T ^ d : (FractionalIdeal A⁰ F)ˣ) : FractionalIdeal A⁰ F) =
          (((heightOneOfXY W hT_ns).asIdeal ^ d : Ideal A) : FractionalIdeal A⁰ F) := by
        rw [Units.val_pow_eq_pow_val, ptIdealU_coe, ← FractionalIdeal.coeIdeal_pow]
        simp [ptIdealA, hT_cases, heightOneOfXY]
      exact (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨c, hc_ne, hspan_c.symm⟩
    have hdT_zero : d • T = 0 := by
      rw [← Point.toClass_eq_zero]
      apply Additive.toMul.injective
      rw [toMul_zero, map_nsmul, toMul_nsmul, ← classGroup_mk_ptIdealU W T, ← map_pow]
      exact hcl_pow
    have hn_dvd_d : n ∣ d := by
      rw [← hordT]; exact addOrderOf_dvd_of_nsmul_eq_zero hdT_zero
    -- Compare im with nthRootsFinset n 1
    have him_sub : im ⊆ Polynomial.nthRootsFinset n (1 : K) := by
      intro x hx
      rw [Polynomial.mem_nthRootsFinset hn0]
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
      exact hφ_pow_n S ((mem_torsionFinset W n hn0 S).mp hS)
    have hcard_roots : (Polynomial.nthRootsFinset n (1 : K)).card ≤ n :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n (1 : K))
    have hd_le_n : d ≤ n := (Finset.card_le_card him_sub).trans hcard_roots
    have hn_le_d : n ≤ d := Nat.le_of_dvd hd_pos hn_dvd_d
    have hd_eq_n : d = n := le_antisymm hd_le_n hn_le_d
    have him_eq : im = Polynomial.nthRootsFinset n (1 : K) :=
      Finset.eq_of_subset_of_card_le him_sub (hcard_roots.trans hd_eq_n.symm.le)
    have hζ_mem : ζ ∈ im := by
      rw [him_eq, Polynomial.mem_nthRootsFinset hn0]; exact hζ
    obtain ⟨S, hS_En, hφS⟩ := Finset.mem_image.mp hζ_mem
    have hSn : n • S = 0 := (mem_torsionFinset W n hn0 S).mp hS_En
    refine ⟨T, S, g, hTn, hT0, hSn, hg, hord_g, ?_⟩
    rw [← hφS]
    exact hφ_spec S hSn

end WeilPairing

-- Module 8: Galois invariance over `ℚ` and main theorem

section GaloisInvariance

open scoped Classical
open IsDedekindDomain

/-- Base change of an elliptic curve over `ℚ` to `AlgebraicClosure ℚ` is elliptic. -/
private lemma isElliptic_baseChange_algClosure (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (E.baseChange (AlgebraicClosure ℚ)).IsElliptic :=
  ⟨by
    change IsUnit (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map (algebraMap ℚ (AlgebraicClosure ℚ))⟩

/-- Base change of a short Weierstrass curve over `ℚ` to `AlgebraicClosure ℚ` is short. -/
private lemma isShortNF_baseChange_algClosure (E : WeierstrassCurve ℚ) [E.IsShortNF] :
    (E.baseChange (AlgebraicClosure ℚ)).IsShortNF where
  a₁ := by change algebraMap ℚ (AlgebraicClosure ℚ) E.a₁ = 0; rw [short_a₁, map_zero]
  a₂ := by change algebraMap ℚ (AlgebraicClosure ℚ) E.a₂ = 0; rw [short_a₂, map_zero]
  a₃ := by change algebraMap ℚ (AlgebraicClosure ℚ) E.a₃ = 0; rw [short_a₃, map_zero]

/-- An automorphism `σ ∈ Gal(ℚ̄/ℚ)` fixes the Weierstrass polynomial of `E⁄ℚ̄`. -/
private lemma map_polynomial_eq_self (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Polynomial.map (Polynomial.mapRingHom σ.toRingHom)
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.polynomial =
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.polynomial := by
  have ha : ∀ c : ℚ, σ.toRingHom (algebraMap ℚ (AlgebraicClosure ℚ) c) =
      algebraMap ℚ (AlgebraicClosure ℚ) c := fun c => σ.commutes c
  simp only [WeierstrassCurve.Affine.polynomial, baseChange_a₁, baseChange_a₂, baseChange_a₃,
    baseChange_a₄, baseChange_a₆, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.coe_mapRingHom, ha]

/-- Lift `σ ∈ Gal(ℚ̄/ℚ)` to a ring endomorphism of `ℚ̄[E]`. -/
private noncomputable def galHomA (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing →+*
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing :=
  let W := E.baseChange (AlgebraicClosure ℚ)
  let σX : (AlgebraicClosure ℚ)[X] →+* (AlgebraicClosure ℚ)[X] :=
    Polynomial.mapRingHom σ.toRingHom
  AdjoinRoot.lift ((algebraMap (AlgebraicClosure ℚ)[X] W.toAffine.CoordinateRing).comp σX)
    (YA W) (by
      rw [← Polynomial.eval₂_map, map_polynomial_eq_self E σ]
      exact AdjoinRoot.eval₂_root W.toAffine.polynomial)

private lemma galHomA_algebraMap_KX (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (p : (AlgebraicClosure ℚ)[X]) :
    galHomA E σ (algebraMap (AlgebraicClosure ℚ)[X]
        (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing p) =
      algebraMap (AlgebraicClosure ℚ)[X]
        (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing
        (Polynomial.map σ.toRingHom p) := by
  dsimp only [galHomA]
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ p) = _
  rw [AdjoinRoot.lift_of]
  rfl

private lemma galHomA_algebraMap_K (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (c : AlgebraicClosure ℚ) :
    galHomA E σ (algebraMap (AlgebraicClosure ℚ)
        (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing c) =
      algebraMap (AlgebraicClosure ℚ)
        (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing (σ c) := by
  rw [IsScalarTower.algebraMap_apply (AlgebraicClosure ℚ) (AlgebraicClosure ℚ)[X],
    Polynomial.algebraMap_eq, galHomA_algebraMap_KX, Polynomial.map_C]
  rfl

private lemma galHomA_XA (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    galHomA E σ (XA (E.baseChange (AlgebraicClosure ℚ))) =
      XA (E.baseChange (AlgebraicClosure ℚ)) := by
  change galHomA E σ (algebraMap (AlgebraicClosure ℚ)[X] _ X) = _
  rw [galHomA_algebraMap_KX, Polynomial.map_X]
  rfl

private lemma galHomA_YA (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    galHomA E σ (YA (E.baseChange (AlgebraicClosure ℚ))) =
      YA (E.baseChange (AlgebraicClosure ℚ)) := by
  dsimp only [galHomA]
  exact AdjoinRoot.lift_root _

private lemma galHomA_comp (E : WeierstrassCurve ℚ)
    (σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (galHomA E σ).comp (galHomA E τ) = galHomA E (τ.trans σ) := by
  apply RingHom.ext
  intro a
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  simp only [RingHom.comp_apply, Algebra.smul_def, map_add, map_mul, mul_one]
  change galHomA E σ (galHomA E τ (algebraMap _ _ p)) +
      galHomA E σ (galHomA E τ (algebraMap _ _ q)) * galHomA E σ (galHomA E τ (YA _)) =
    galHomA E (τ.trans σ) (algebraMap _ _ p) +
      galHomA E (τ.trans σ) (algebraMap _ _ q) * galHomA E (τ.trans σ) (YA _)
  simp only [galHomA_algebraMap_KX, galHomA_YA, Polynomial.map_map]
  rfl

private lemma galHomA_refl (E : WeierstrassCurve ℚ) :
    galHomA E AlgEquiv.refl = RingHom.id _ := by
  apply RingHom.ext
  intro a
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  simp only [RingHom.id_apply, Algebra.smul_def, map_add, map_mul, mul_one]
  change galHomA E AlgEquiv.refl (algebraMap _ _ p) +
      galHomA E AlgEquiv.refl (algebraMap _ _ q) * galHomA E AlgEquiv.refl (YA _) = _
  simp only [galHomA_algebraMap_KX, galHomA_YA]
  change algebraMap _ _ (Polynomial.map (RingHom.id _) p) +
      algebraMap _ _ (Polynomial.map (RingHom.id _) q) * YA _ = _
  rw [Polynomial.map_id, Polynomial.map_id]
  rfl

/-- Lift `σ ∈ Gal(ℚ̄/ℚ)` to a ring automorphism of `ℚ̄[E]`. -/
private noncomputable def galEquivA (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing ≃+*
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing where
  toFun := galHomA E σ
  invFun := galHomA E σ.symm
  left_inv a := by
    have h := RingHom.congr_fun (galHomA_comp E σ.symm σ) a
    rw [AlgEquiv.self_trans_symm, galHomA_refl] at h
    exact h
  right_inv a := by
    have h := RingHom.congr_fun (galHomA_comp E σ σ.symm) a
    rw [AlgEquiv.symm_trans_self, galHomA_refl] at h
    exact h
  map_mul' := (galHomA E σ).map_mul
  map_add' := (galHomA E σ).map_add

/-- Lift `σ ∈ Gal(ℚ̄/ℚ)` to a ring automorphism of `ℚ̄(E)`. -/
private noncomputable def galEquivF (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField ≃+*
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField :=
  IsFractionRing.ringEquivOfRingEquiv (galEquivA E σ)

private lemma galEquivF_algebraMap_A (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (a : (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing) :
    galEquivF E σ (algebraMap (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing
        (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField a) =
      algebraMap (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing
        (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField (galEquivA E σ a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (galEquivA E σ) a

private lemma galEquivF_algebraMap_K (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (c : AlgebraicClosure ℚ) :
    galEquivF E σ (algebraMap (AlgebraicClosure ℚ)
        (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField c) =
      algebraMap (AlgebraicClosure ℚ)
        (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField (σ c) := by
  rw [IsScalarTower.algebraMap_apply (AlgebraicClosure ℚ)
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField,
    galEquivF_algebraMap_A]
  change algebraMap (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField
      (galHomA E σ (algebraMap _ _ c)) = _
  rw [galHomA_algebraMap_K, ← IsScalarTower.algebraMap_apply]

private lemma galEquivF_XF (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    galEquivF E σ (XF (E.baseChange (AlgebraicClosure ℚ))) =
      XF (E.baseChange (AlgebraicClosure ℚ)) := by
  change galEquivF E σ (algebraMap (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField (XA _)) = _
  rw [galEquivF_algebraMap_A]
  change algebraMap (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField (galHomA E σ (XA _)) = _
  rw [galHomA_XA]; rfl

private lemma galEquivF_YF (E : WeierstrassCurve ℚ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    galEquivF E σ (YF (E.baseChange (AlgebraicClosure ℚ))) =
      YF (E.baseChange (AlgebraicClosure ℚ)) := by
  change galEquivF E σ (algebraMap (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField (YA _)) = _
  rw [galEquivF_algebraMap_A]
  change algebraMap (E.baseChange (AlgebraicClosure ℚ)).toAffine.CoordinateRing
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField (galHomA E σ (YA _)) = _
  rw [galHomA_YA]; rfl

/-- Two ring endomorphisms of `K(W)` agreeing on `K`, `XF W`, and `YF W` are equal. -/
private lemma functionField_ringHom_ext {K : Type*} [Field K] (W : WeierstrassCurve K)
    {φ₁ φ₂ : W.toAffine.FunctionField →+* W.toAffine.FunctionField}
    (hK : ∀ c : K, φ₁ (algebraMap K _ c) = φ₂ (algebraMap K _ c))
    (hX : φ₁ (XF W) = φ₂ (XF W))
    (hY : φ₁ (YF W) = φ₂ (YF W)) : φ₁ = φ₂ := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors W.toAffine.CoordinateRing)
  apply RingHom.ext
  intro a
  obtain ⟨p, q, rfl⟩ := CoordinateRing.exists_smul_basis_eq a
  have hpoly : ∀ r : K[X],
      φ₁ (algebraMap W.toAffine.CoordinateRing _ (algebraMap K[X] _ r)) =
      φ₂ (algebraMap W.toAffine.CoordinateRing _ (algebraMap K[X] _ r)) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow]
      have h1 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (algebraMap K[X] W.toAffine.CoordinateRing (C c)) = algebraMap K _ c := by
        rw [← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply K K[X] W.toAffine.CoordinateRing,
          ← IsScalarTower.algebraMap_apply K W.toAffine.CoordinateRing W.toAffine.FunctionField]
      have h2 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (algebraMap K[X] W.toAffine.CoordinateRing X) = XF W := rfl
      rw [h1, h2, hK c, hX]
  simp only [RingHom.comp_apply, Algebra.smul_def, map_add, map_mul, mul_one]
  change φ₁ (algebraMap _ _ (algebraMap K[X] _ p)) +
      φ₁ (algebraMap _ _ (algebraMap K[X] _ q)) * φ₁ (YF W) =
    φ₂ (algebraMap _ _ (algebraMap K[X] _ p)) +
      φ₂ (algebraMap _ _ (algebraMap K[X] _ q)) * φ₂ (YF W)
  rw [hpoly p, hpoly q, hY]

/-- `galEquivF E σ` shifts affine valuations according to `Point.map σ`. -/
private lemma ptVal_galEquivF (E : WeierstrassCurve ℚ) [E.IsElliptic] [E.IsShortNF]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    {x y : AlgebraicClosure ℚ}
    (h : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular x y)
    (f : (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField) :
    letI := isElliptic_baseChange_algClosure E
    letI := isShortNF_baseChange_algClosure E
    ptVal (E.baseChange (AlgebraicClosure ℚ))
      (Point.map (W' := E.toAffine) σ.toAlgHom (.some x y h)) (galEquivF E σ f) =
      ptVal (E.baseChange (AlgebraicClosure ℚ)) (.some x y h) f := by
  have := isElliptic_baseChange_algClosure E
  have := isShortNF_baseChange_algClosure E
  let W := E.baseChange (AlgebraicClosure ℚ)
  let A := W.toAffine.CoordinateRing
  let F := W.toAffine.FunctionField
  let hσ : W.toAffine.Nonsingular (σ x) (σ y) :=
    (E.toAffine.baseChange_nonsingular σ.toAlgHom.injective x y).mpr h
  -- First show Ideal.map (galEquivA E σ) (XYIdeal x y) = XYIdeal (σ x) (σ y)
  have hmap_ideal : Ideal.map (galEquivA E σ).toRingHom (heightOneOfXY W h).asIdeal =
      (heightOneOfXY W hσ).asIdeal := by
    have hXmap : galEquivA E σ (CoordinateRing.XClass W.toAffine x) =
        CoordinateRing.XClass W.toAffine (σ x) := by
      rw [← XA_sub_C, ← XA_sub_C, map_sub]
      change galHomA E σ (XA W) - galHomA E σ (algebraMap _ _ x) = _
      rw [galHomA_XA, galHomA_algebraMap_K]
    have hYmap : galEquivA E σ (CoordinateRing.YClass W.toAffine (C y)) =
        CoordinateRing.YClass W.toAffine (C (σ y)) := by
      rw [← YA_sub_C, ← YA_sub_C, map_sub]
      change galHomA E σ (YA W) - galHomA E σ (algebraMap _ _ y) = _
      rw [galHomA_YA, galHomA_algebraMap_K]
    change Ideal.map (galEquivA E σ).toRingHom
        (Ideal.span {CoordinateRing.XClass W.toAffine x, CoordinateRing.YClass W.toAffine (C y)}) =
      Ideal.span {CoordinateRing.XClass W.toAffine (σ x), CoordinateRing.YClass W.toAffine (C (σ y))}
    rw [Ideal.map_span, Set.image_pair]
    change Ideal.span {galEquivA E σ (CoordinateRing.XClass W.toAffine x),
        galEquivA E σ (CoordinateRing.YClass W.toAffine (C y))} = _
    rw [hXmap, hYmap]
  -- Deduce intValuation compatibility for all a ∈ A
  have hint : ∀ a : A,
      (heightOneOfXY W hσ).intValuation (galEquivA E σ a) =
        (heightOneOfXY W h).intValuation a := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    have haσ : galEquivA E σ a ≠ 0 := by simpa using (galEquivA E σ).injective.ne ha
    have hle_iff : ∀ k : ℕ,
        (heightOneOfXY W hσ).intValuation (galEquivA E σ a) ≤ WithZero.exp (-(k : ℤ)) ↔
        (heightOneOfXY W h).intValuation a ≤ WithZero.exp (-(k : ℤ)) := by
      intro k
      rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, ← hmap_ideal, ← Ideal.map_pow]
      constructor
      · intro hmem
        have hback := Ideal.mem_map_of_mem (galEquivA E σ).symm.toRingHom hmem
        rw [Ideal.map_map] at hback
        have hid : (galEquivA E σ).symm.toRingHom.comp (galEquivA E σ).toRingHom = RingHom.id A :=
          RingHom.ext fun z => by
            change (galEquivA E σ).symm (galEquivA E σ z) = z
            exact (galEquivA E σ).symm_apply_apply z
        rw [hid, Ideal.map_id] at hback
        simpa using hback
      · intro hmem
        exact Ideal.mem_map_of_mem (galEquivA E σ).toRingHom hmem
    have h1 := (heightOneOfXY W hσ).intValuation_ne_zero _ haσ
    have h2 := (heightOneOfXY W h).intValuation_ne_zero _ ha
    have h1_le := (heightOneOfXY W hσ).intValuation_le_one (galEquivA E σ a)
    have h2_le := (heightOneOfXY W h).intValuation_le_one a
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1_le
    rw [← WithZero.exp_log h2, ← WithZero.exp_zero, WithZero.exp_le_exp] at h2_le
    set n₁ : ℕ := (-WithZero.log ((heightOneOfXY W hσ).intValuation (galEquivA E σ a))).toNat
    set n₂ : ℕ := (-WithZero.log ((heightOneOfXY W h).intValuation a)).toNat
    have hn₁ : -(n₁ : ℤ) = WithZero.log ((heightOneOfXY W hσ).intValuation (galEquivA E σ a)) := by
      omega
    have hn₂ : -(n₂ : ℤ) = WithZero.log ((heightOneOfXY W h).intValuation a) := by
      omega
    have hle12 : n₁ ≤ n₂ := by
      have h' : (heightOneOfXY W hσ).intValuation (galEquivA E σ a) ≤ WithZero.exp (-(n₁ : ℤ)) := by
        rw [hn₁, WithZero.exp_log h1]
      have h'' := (hle_iff n₁).mp h'
      rw [← WithZero.exp_log h2, ← hn₂, WithZero.exp_le_exp] at h''
      omega
    have hle21 : n₂ ≤ n₁ := by
      have h' : (heightOneOfXY W h).intValuation a ≤ WithZero.exp (-(n₂ : ℤ)) := by
        rw [hn₂, WithZero.exp_log h2]
      have h'' := (hle_iff n₂).mpr h'
      rw [← WithZero.exp_log h1, ← hn₁, WithZero.exp_le_exp] at h''
      omega
    rw [← WithZero.exp_log h1, ← WithZero.exp_log h2, ← hn₁, ← hn₂, le_antisymm hle12 hle21]
  -- Extend from A to F = FractionRing A
  obtain ⟨a, ⟨b, hb⟩, hf_eq⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : algebraMap A F b ≠ 0 := by simpa using (IsFractionRing.injective A F).ne hb0
  have hf_div : f = algebraMap A F a / algebraMap A F b := by
    rw [← hf_eq, IsFractionRing.mk'_eq_div]
  rw [hf_div, map_div₀, galEquivF_algebraMap_A, galEquivF_algebraMap_A]
  change (heightOneOfXY W hσ).valuation F (algebraMap A F (galEquivA E σ a) /
      algebraMap A F (galEquivA E σ b)) =
    (heightOneOfXY W h).valuation F (algebraMap A F a / algebraMap A F b)
  rw [map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hint a, hint b]

/-- `galEquivF E σ` intertwines translations `transHom` with `Point.map σ`. -/
private lemma galEquivF_transHom (E : WeierstrassCurve ℚ) [E.IsElliptic] [E.IsShortNF]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (S : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point)
    (f : (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField) :
    letI := isElliptic_baseChange_algClosure E
    letI := isShortNF_baseChange_algClosure E
    galEquivF E σ (transHom (E.baseChange (AlgebraicClosure ℚ)) S f) =
      transHom (E.baseChange (AlgebraicClosure ℚ))
        (Point.map (W' := E.toAffine) σ.toAlgHom S) (galEquivF E σ f) := by
  have := isElliptic_baseChange_algClosure E
  have := isShortNF_baseChange_algClosure E
  let W := E.baseChange (AlgebraicClosure ℚ)
  let Sσ := Point.map (W' := E.toAffine) σ.toAlgHom S
  suffices h : (galEquivF E σ).toRingHom.comp (transHom W S).toRingHom =
      (transHom W Sσ).toRingHom.comp (galEquivF E σ).toRingHom by
    exact RingHom.congr_fun h f
  apply functionField_ringHom_ext W
  · intro c
    change galEquivF E σ (transHom W S (algebraMap _ _ c)) =
      transHom W Sσ (galEquivF E σ (algebraMap _ _ c))
    rw [AlgHom.commutes, galEquivF_algebraMap_K, AlgHom.commutes]
  · change galEquivF E σ (transHom W S (XF W)) = transHom W Sσ (galEquivF E σ (XF W))
    cases S with
    | zero =>
      simp only [Sσ, Point.map_zero, ← Point.zero_def, transHom_zero, AlgHom.id_apply]
    | some a b hS =>
      dsimp only [Sσ, W]
      rw [Point.map_some, galEquivF_XF]
      simp only [transHom, endOfPoint_XF, map_sub, map_pow, map_div₀,
        galEquivF_XF, galEquivF_YF, galEquivF_algebraMap_K]
      rfl
  · change galEquivF E σ (transHom W S (YF W)) = transHom W Sσ (galEquivF E σ (YF W))
    cases S with
    | zero =>
      simp only [Sσ, Point.map_zero, ← Point.zero_def, transHom_zero, AlgHom.id_apply]
    | some a b hS =>
      dsimp only [Sσ, W]
      rw [Point.map_some, galEquivF_YF]
      simp only [transHom, endOfPoint_YF, map_neg, map_add, map_mul, map_sub, map_pow, map_div₀,
        galEquivF_XF, galEquivF_YF, galEquivF_algebraMap_K]
      rfl

/-- Short Weierstrass case of the main theorem via Weil pairing eigenfunctions and infinite
Galois theory. -/
private lemma adjoin_primitiveRoot_le_torsionField_short (E : WeierstrassCurve ℚ)
    [E.IsElliptic] [E.IsShortNF] (n : ℕ) (hn : 0 < n) (ζ : AlgebraicClosure ℚ)
    (hζ : IsPrimitiveRoot ζ n) :
    IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ
        {z : AlgebraicClosure ℚ |
          ∃ (x y : AlgebraicClosure ℚ)
            (h : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular x y),
            n • (WeierstrassCurve.Affine.Point.some x y h) = 0 ∧ (z = x ∨ z = y)} := by
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ
      {z : AlgebraicClosure ℚ |
        ∃ (x y : AlgebraicClosure ℚ)
          (h : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular x y),
          n • (WeierstrassCurve.Affine.Point.some x y h) = 0 ∧ (z = x ∨ z = y)}
  rw [IntermediateField.adjoin_le_iff]
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  subst z
  by_cases hn1 : n = 1
  · subst hn1
    have hζ1 : ζ = 1 := by simpa using hζ.pow_eq_one
    rw [hζ1]; exact L.one_mem
  have hn_gt : 1 < n := by omega
  have := isElliptic_baseChange_algClosure E
  have := isShortNF_baseChange_algClosure E
  let K := AlgebraicClosure ℚ
  let W := E.baseChange K
  let F := W.toAffine.FunctionField
  obtain ⟨T, S, g, hTn, _hT0, hSn, hg, hord_g, heig⟩ :=
    exists_weil_eigenfunction W n hn_gt ζ hζ.pow_eq_one
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hp0, hpx⟩ := @Algebra.IsAlgebraic.isAlgebraic ℚ (AlgebraicClosure ℚ) _ _
      (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.isAlgebraic (k := ℚ)) x
    refine ⟨p, hp0, ?_⟩
    have halg : (algebraMap ℚ (AlgebraicClosure ℚ)) =
        @algebraMap ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) :=
      Subsingleton.elim _ _
    rw [Polynomial.aeval_def, halg]
    exact hpx
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, inferInstance⟩
  have : Normal ℚ (AlgebraicClosure ℚ) := IsAlgClosure.normal ℚ (AlgebraicClosure ℚ)
  have : Algebra.IsSeparable ℚ (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois ℚ (AlgebraicClosure ℚ) := ⟨⟩
  change ζ ∈ L
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hfix_pt : ∀ P : W.toAffine.Point, n • P = 0 →
      Point.map (W' := E.toAffine) σ.toAlgHom P = P := by
    intro P hP
    cases P with
    | zero => exact Point.map_zero _
    | some x y h =>
      rw [Point.map_some]
      have hx_mem : x ∈ L :=
        IntermediateField.subset_adjoin ℚ _ ⟨x, y, h, hP, Or.inl rfl⟩
      have hy_mem : y ∈ L :=
        IntermediateField.subset_adjoin ℚ _ ⟨x, y, h, hP, Or.inr rfl⟩
      have hx_fix : σ x = x := (IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ x hx_mem
      have hy_fix : σ y = y := (IntermediateField.mem_fixingSubgroup_iff L σ).mp hσ y hy_mem
      simp only [AlgEquiv.coe_toAlgHom, Point.some.injEq]
      exact ⟨hx_fix, hy_fix⟩
  have hσg_ne : galEquivF E σ g ≠ 0 := by
    simpa using (galEquivF E σ).injective.ne hg
  have hrat_ne : galEquivF E σ g / g ≠ 0 := div_ne_zero hσg_ne hg
  have hval1 : ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      ptVal W (.some x y h) (galEquivF E σ g / g) = 1 := by
    intro x y h
    set Q : W.toAffine.Point := Point.map (W' := E.toAffine) σ.symm.toAlgHom (.some x y h)
    have hσQ : Point.map (W' := E.toAffine) σ.toAlgHom Q = Point.some x y h := by
      simp only [Q, Point.map_some, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
    have hval_eq : ptVal W (.some x y h) (galEquivF E σ g) = ptVal W Q g := by
      rw [← hσQ]
      have hQ_some : Q = Point.some (σ.symm x) (σ.symm y)
          ((E.toAffine.baseChange_nonsingular σ.symm.toAlgHom.injective x y).mpr h) := rfl
      rw [hQ_some]
      exact ptVal_galEquivF E σ _ g
    have hord_eq : ord W (.some x y h) (galEquivF E σ g) = ord W Q g := by
      simp only [ord, hval_eq]
    have hQT : n • Q = T ↔ n • Point.some x y h = T := by
      constructor
      · intro h1
        have := congrArg (Point.map (W' := E.toAffine) σ.toAlgHom) h1
        rw [map_nsmul, hσQ, hfix_pt T hTn] at this
        exact this
      · intro h1
        apply Point.map_injective (W' := E.toAffine) σ.toAlgHom
        rw [map_nsmul, hσQ, hfix_pt T hTn, h1]
    have hQ0 : n • Q = 0 ↔ n • Point.some x y h = 0 := by
      constructor
      · intro h1
        have := congrArg (Point.map (W' := E.toAffine) σ.toAlgHom) h1
        rw [map_nsmul, hσQ, map_zero] at this
        exact this
      · intro h1
        apply Point.map_injective (W' := E.toAffine) σ.toAlgHom
        rw [map_nsmul, hσQ, map_zero, h1]
    have hord_same : ord W (.some x y h) (galEquivF E σ g) = ord W (.some x y h) g := by
      simp only [hord_eq, hord_g Q, hord_g (.some x y h), hQT, hQ0]
    have hord0 : ord W (.some x y h) (galEquivF E σ g / g) = 0 := by
      rw [ord_div W _ hσg_ne hg, hord_same, sub_self]
    rw [ord_ne_zero_iff W _ hrat_ne, hord0, neg_zero, WithZero.exp_zero]
  obtain ⟨c, hc⟩ := eq_algebraMap_of_ptVal_affine_eq_one W hrat_ne hval1
  have hσg_eq : galEquivF E σ g = algebraMap K F c * g := ((eq_div_iff hg).mp hc).symm
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at hσg_eq; exact hσg_ne hσg_eq
  have hL := congrArg (galEquivF E σ) heig
  rw [galEquivF_transHom E σ S g, hfix_pt S hSn, hσg_eq, map_mul, AlgHom.commutes, heig,
    map_mul, galEquivF_algebraMap_K, hσg_eq] at hL
  have hmul_eq : algebraMap K F (c * ζ) * g = algebraMap K F (c * σ ζ) * g := by
    simp only [map_mul]; linear_combination hL
  have hcz : c * ζ = c * σ ζ :=
    FaithfulSMul.algebraMap_injective K F (mul_right_cancel₀ hg hmul_eq)
  exact (mul_left_cancel₀ hc_ne hcz).symm

/-- Shear variable change preserves the `n`-torsion field over `ℚ`. -/
private lemma shear_torsionField_le (E : WeierstrassCurve ℚ) [E.IsElliptic] (r s t : ℚ) (n : ℕ) :
    IntermediateField.adjoin ℚ
        {z : AlgebraicClosure ℚ |
          ∃ (x y : AlgebraicClosure ℚ)
            (h : ((shearChange r s t • E).baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular x y),
            n • (WeierstrassCurve.Affine.Point.some x y h) = 0 ∧ (z = x ∨ z = y)} ≤
      IntermediateField.adjoin ℚ
        {z : AlgebraicClosure ℚ |
          ∃ (x y : AlgebraicClosure ℚ)
            (h : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular x y),
            n • (WeierstrassCurve.Affine.Point.some x y h) = 0 ∧ (z = x ∨ z = y)} := by
  let K := AlgebraicClosure ℚ
  let L : IntermediateField ℚ K :=
    IntermediateField.adjoin ℚ
      {z : K |
        ∃ (x y : K)
          (h : (E.baseChange K).toAffine.Nonsingular x y),
          n • (WeierstrassCurve.Affine.Point.some x y h) = 0 ∧ (z = x ∨ z = y)}
  let rK : K := algebraMap ℚ K r
  let sK : K := algebraMap ℚ K s
  let tK : K := algebraMap ℚ K t
  have hbc : (shearChange r s t • E).baseChange K = shearChange rK sK tK • (E.baseChange K) := by
    ext <;> simp [shearChange, variableChange_def, baseChange_a₁, baseChange_a₂, baseChange_a₃,
      baseChange_a₄, baseChange_a₆, rK, sK, tK]
  have : (E.baseChange K).IsElliptic := isElliptic_baseChange_algClosure E
  rw [IntermediateField.adjoin_le_iff]
  rintro z ⟨x', y', h', hn', hzy⟩
  have h'' : (shearChange rK sK tK • (E.baseChange K)).toAffine.Nonsingular x' y' := by
    rw [← hbc]; exact h'
  have hn'' : n • (Point.some x' y' h'') = 0 := by
    revert h' hn' h''
    rw [hbc]
    intro _ hn' _
    exact hn'
  set e := shearPointEquiv (E.baseChange K) rK sK tK
  have hns_orig : (E.baseChange K).toAffine.Nonsingular (x' + rK) (y' + sK * x' + tK) :=
    equation_iff_nonsingular.mp
      ((shear_equation (E.baseChange K) rK sK tK (x' + rK) (y' + sK * x' + tK)).mp (by
        have hx_eq : x' + rK - rK = x' := by ring
        have hy_eq : y' + sK * x' + tK - sK * x' - tK = y' := by ring
        rw [hx_eq, hy_eq]; exact h''.1))
  have he_symm : e.symm (Point.some x' y' h'') = Point.some (x' + rK) (y' + sK * x' + tK) hns_orig :=
    rfl
  have hn_orig : n • Point.some (x' + rK) (y' + sK * x' + tK) hns_orig = 0 := by
    rw [← he_symm, ← map_nsmul, hn'', map_zero]
  have hx_mem : x' + rK ∈ L :=
    IntermediateField.subset_adjoin ℚ _ ⟨x' + rK, y' + sK * x' + tK, hns_orig, hn_orig, Or.inl rfl⟩
  have hy_mem : y' + sK * x' + tK ∈ L :=
    IntermediateField.subset_adjoin ℚ _ ⟨x' + rK, y' + sK * x' + tK, hns_orig, hn_orig, Or.inr rfl⟩
  have hr_mem : rK ∈ L := L.algebraMap_mem r
  have hs_mem : sK ∈ L := L.algebraMap_mem s
  have ht_mem : tK ∈ L := L.algebraMap_mem t
  have hx'_mem : x' ∈ L := by
    have : x' = (x' + rK) - rK := by ring
    rw [this]; exact L.sub_mem hx_mem hr_mem
  have hy'_mem : y' ∈ L := by
    have : y' = (y' + sK * x' + tK) - sK * x' - tK := by ring
    rw [this]; exact L.sub_mem (L.sub_mem hy_mem (L.mul_mem hs_mem hx'_mem)) ht_mem
  rcases hzy with rfl | rfl
  · exact hx'_mem
  · exact hy'_mem

/-- Main theorem (MathOverflow 131700): for every elliptic curve `E` over `ℚ`, every `n > 0`, and
every primitive `n`-th root of unity `ζ ∈ ℚ̄`, `ℚ(ζ) ⊆ ℚ(E[n])`. -/
theorem main_result :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ), 0 < n →
      ∀ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ n →
        IntermediateField.adjoin ℚ {ζ} ≤
          IntermediateField.adjoin ℚ
            {z : AlgebraicClosure ℚ |
              ∃ (x y : AlgebraicClosure ℚ)
                (h : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Nonsingular x y),
                n • (WeierstrassCurve.Affine.Point.some x y h) = 0 ∧ (z = x ∨ z = y)} := by
  intro E _ n hn ζ hζ
  obtain ⟨r, s, t, hshort⟩ := exists_shear_isShortNF E
  have hE'_ell : (shearChange r s t • E).IsElliptic :=
    ⟨by
      rw [WeierstrassCurve.variableChange_Δ]
      simp only [shearChange, inv_one, Units.val_one, one_pow, one_mul]
      exact E.isUnit_Δ⟩
  exact (adjoin_primitiveRoot_le_torsionField_short (shearChange r s t • E) n hn ζ hζ).trans
    (shear_torsionField_le E r s t n)

end GaloisInvariance

end OMA.S_mo_131700.Proof

theorem OMA.solution : type_of% @OMA.S_mo_131700.main :=
  OMA.S_mo_131700.Proof.main_result
