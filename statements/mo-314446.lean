import Mathlib

/-!
# Induced Homomorphism on Cohomology of Symmetric Group 3

Source: https://mathoverflow.net/questions/314446 (mrde05, 3 November 2018)
Credit: @sobrien032

Question (MathOverflow 314446). For the symmetric group $S_3$, there is an inclusion
$i:\mathbb{Z}/3\mathbb{Z}\hookrightarrow S_3$. How can I assert that the induced homomorphism
$$i^{\ast}:H^{n}(S_3,\mathbb{Z})\rightarrow H^{n}(\mathbb{Z}/3\mathbb{Z},\mathbb{Z})$$
is non-trivial? I am interested in the cases $n=4k$, $k>0$, where
$i^{\ast}:\mathbb{Z}/6\mathbb{Z}\rightarrow\mathbb{Z}/3\mathbb{Z}$.

`main` states that the restriction homomorphism is nonzero in every degree `4 * k` with `k > 0`.

Conventions:
* `C3` is the additive group of `ZMod 3` written multiplicatively for Mathlib's group cohomology.
  `S3` is the full permutation group of the three residues. The inclusion sends a residue to
  its translation of this set, so the residue `1` maps to the cycle `(0 1 2)`.
  The inverse generator differs by an automorphism of `C3`.
* The coefficient object is `ℤ` with trivial group action. The map is Mathlib's contravariant
  cohomology map on the inclusion, with the identity on the restricted coefficient object.
* Nontriviality means inequality with the zero homomorphism in `ModuleCat ℤ`. The displayed
  cyclic identifications give coordinates for the same map. The spectral-sequence paragraph
  proposes an argument for nontriviality, so the statement expresses the claimed property
  directly on cohomology without choosing a spectral sequence or cyclic coordinates.
-/

open CategoryTheory

namespace OMA.S_mo_314446

abbrev C3 := Multiplicative (ZMod 3)
abbrev S3 := Equiv.Perm (ZMod 3)

/-- The cyclic subgroup acts on the three residues by translation. -/
def inclusion : C3 →* S3 where
  toFun a := Equiv.addLeft a.toAdd
  map_one' := Equiv.Perm.ext (by intro x; change 0 + x = x; simp)
  map_mul' a b := Equiv.Perm.ext (by
    intro x
    change (a.toAdd + b.toAdd) + x = a.toAdd + (b.toAdd + x)
    exact add_assoc _ _ _)

noncomputable abbrev coefficients (G : Type) [Group G] : Rep ℤ G :=
  Rep.trivial ℤ G ℤ

/-- The pullback on integral group cohomology with trivial coefficients. -/
noncomputable abbrev restriction {G H : Type} [Group G] [Group H] (f : G →* H) (n : ℕ) :
    groupCohomology (coefficients H) n ⟶ groupCohomology (coefficients G) n :=
  groupCohomology.map f (𝟙 _) n

/-- Restriction along the three-cycle subgroup is nonzero in every positive multiple of four. -/
theorem main : ∀ k : ℕ, 0 < k → restriction inclusion (4 * k) ≠ 0 := by
  sorry

end OMA.S_mo_314446
