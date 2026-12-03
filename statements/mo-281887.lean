import Mathlib

/-!
# Transverse intersection of two divisors

Source: https://mathoverflow.net/questions/281887 (Kumar, 24 September 2017)
Credit: @sobrien032

Question (MathOverflow 281887, Kumar, 2017).

> Let $X$ be a smooth variety and $D_1$ and $D_2$ are two smooth divisors which intersect transversely. Assume also that $D_1\cap D_2$ is irreducible. Is it true that $\mathcal{O}(-D_1)|_{D_2}\cong \mathcal{O}_{D_2}(-D_1\cap D_2)$?
>
> or is it $\mathcal{O}(-D_1)|_{D_2}\cong \mathcal{O}_{D_2}(-n\cdot D_1\cap D_2)$ for some integer n?

`main` states the first displayed isomorphism, so the coefficient in the second display can be one.

Conventions:
* A variety is an integral separated scheme of finite type over a field `k`.
  `Smooth p` is algebraic smoothness over `Spec k` and supplies local finite type.
  `QuasiCompact p` supplies the rest of the finite-type condition.
* A divisor is an effective Cartier divisor, represented by a closed immersion with
  invertible ideal sheaf. `Cartier` expresses local freeness of rank one of that ideal.
  `idealModule i` is the kernel of the structure-sheaf map to the pushforward from
  the closed subscheme. This is the sheaf denoted by the negative of the divisor.
  `localEquation` is the image of one under an ideal trivialization followed by
  the ideal inclusion.
* `Transverse` uses the local smooth-coordinate criterion for two smooth divisors.
  On an affine neighborhood in the ambient scheme, the equation for the first divisor
  restricts to a function on the second. At a point of the intersection, the differential
  of that function on the tangent space of the second divisor is nonzero, equivalently
  the function gives a smooth morphism to the affine line after shrinking the neighborhood.
  Away from the intersection the restricted equation can be made a unit. `baseSections`
  is the field map into the section ring of the chart, and `Polynomial.eval₂RingHom`
  is the ring map from the affine line with the coordinate sent to this function.
* The intersection is the scheme-theoretic fiber product. This is the interpretation
  indicated by Sasha in the question's comment. Its underlying space is irreducible,
  which includes nonemptiness. Its ideal on the second divisor is taken along the first
  projection of `pullback i₂ i₁`.
* The restriction on the left is pullback of sheaves of modules along `i₂`, and the
  isomorphism is over the structure sheaf of `D₂`. Both displays concern the same
  multiplicity question. The coefficient-one formula gives the requested integer.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace OMA.S_mo_281887

noncomputable section

universe u

variable {X Y Z : Scheme.{u}}

/-- The structure sheaf, viewed as a module over itself. -/
abbrev structureModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The map on structure sheaves associated to a scheme morphism. -/
abbrev structureMap (f : Y ⟶ X) :
    structureModule X ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

/-- The ideal sheaf of a closed subscheme. -/
def idealModule (i : Y ⟶ X) : X.Modules := kernel (structureMap i)

abbrev idealIncl (i : Y ⟶ X) : idealModule i ⟶ structureModule X :=
  kernel.ι (structureMap i)

open Scheme.Modules in
def localEquation (i : Y ⟶ X) (U : X.Opens)
    (e : structureModule U.toScheme ≅ (idealModule i).restrict U.ι) :
    Γ(U.toScheme, ⊤) :=
  (e.hom ≫ (restrictFunctor U.ι).map (idealIncl i) ≫ (restrictUnitIso U.ι).hom).app ⊤
    (1 : Γ(U.toScheme, ⊤))

open Scheme.Modules in
def Cartier (i : Y ⟶ X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (structureModule U.toScheme ≅ (idealModule i).restrict U.ι)

def baseSections (k : Type u) [Field k] (p : X ⟶ Spec (CommRingCat.of k)) :
    k →+* Γ(X, ⊤) := p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

open Scheme.Modules in
def Transverse (k : Type u) [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (i : Y ⟶ X) (f : Z ⟶ X) : Prop :=
  ∀ (y : Z) (W : X.Opens), f y ∈ W →
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : U ≤ W) (_ : f y ∈ U)
      (e : structureModule U.toScheme ≅ (idealModule i).restrict U.ι),
      let a := (f ∣_ U).appTop (localEquation i U e)
      IsUnit a ∨ (Polynomial.eval₂RingHom (baseSections k ((f ⁻¹ᵁ U).ι ≫ f ≫ p)) a).Smooth

/-- Restricting the negative divisor sheaf gives the ideal of the intersection. -/
theorem main :
    ∀ (k : Type u) [Field k] (X D₁ D₂ : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k)) (i₁ : D₁ ⟶ X) (i₂ : D₂ ⟶ X),
      IsIntegral X → IsSeparated p → QuasiCompact p → Smooth p →
      IsClosedImmersion i₁ → IsClosedImmersion i₂ →
      Cartier i₁ → Cartier i₂ → Smooth (i₁ ≫ p) → Smooth (i₂ ≫ p) →
      Transverse k p i₁ i₂ → IrreducibleSpace ((Limits.pullback i₂ i₁ : Scheme.{u}) : Type u) →
      Nonempty ((Scheme.Modules.pullback i₂).obj (idealModule i₁) ≅
        idealModule (pullback.fst i₂ i₁)) := by
  sorry

end

end OMA.S_mo_281887
