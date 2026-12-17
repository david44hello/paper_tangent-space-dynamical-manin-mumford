-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TangentDMM.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Further definitions: the period lattice (§2) and the quotient by a finite linear group (Lemma 5.1)

`periodLattice` is the lattice `ℤ + ℤζ = ℤ[ζ]` of `E = ℂ / ℤ[ζ]`; `rotationClass z` is the full preimage
in `ℂ` of the point `p(z)` of `E / μ₆ ≃ ℙ¹`, so points of `ℙ¹` are identified with these sets.

The polynomial coordinate algebra `K[V]`, its invariant subalgebra `K[V]^G`, the ideal of the image
of a subspace `L` in the quotient (invariants whose restriction to `L` is zero), the maximal ideal of
the image of the origin, and the embedded jet of order `r` of the image of `L` there.
-/

@[expose] public section

namespace TangentDMM

/-- The lattice `ℤ + ℤζ` in the complex uniformization of the elliptic curve `E` (§2). -/
noncomputable def periodLattice : Submodule ℤ ℂ :=
  Submodule.span ℤ ({1, zeta} : Set ℂ)

/-- The full preimage in `ℂ` of the class of `z` in `(ℂ / ℤ[ζ]) / μ₆ ≃ ℙ¹` (§2). -/
def rotationClass (z : ℂ) : Set ℂ :=
  {w | ∃ j : Fin 6, w - zeta ^ (j : ℕ) * z ∈ periodLattice}

open Module

noncomputable section

/-- The polynomial coordinate algebra K[V] of a finite-dimensional space. -/
abbrev Coord (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  SymmetricAlgebra K (Dual K V)

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Pull a polynomial back along a linear map by precomposing each linear form. -/
def coordPull {W : Type*} [AddCommGroup W] [Module K W] (f : W →ₗ[K] V) :
    Coord K V →ₐ[K] Coord K W :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι K (Dual K W)).comp f.dualMap)

variable [Group G] (ρ : G →* (V ≃ₗ[K] V))

/-- Polynomial functions fixed by every group element, the coordinate ring K[V]^G. -/
def invariantPolys : Subalgebra K (Coord K V) :=
  ⨅ g : G, (coordPull (ρ g).toLinearMap).equalizer (AlgHom.id K (Coord K V))

/-- The ideal of the scheme-theoretic image of L in the quotient. -/
def imageIdeal (L : Submodule K V) : Ideal (invariantPolys ρ) :=
  RingHom.ker ((coordPull L.subtype).comp (invariantPolys ρ).val).toRingHom

/-- The maximal ideal of the image of the origin, given by the augmentation. -/
def quotientOrigin : Ideal (invariantPolys ρ) :=
  RingHom.ker (SymmetricAlgebra.algebraMapInv.comp (invariantPolys ρ).val).toRingHom

/-- The embedded jet at the image of zero, in the invariant coordinate ring. -/
def quotientJet (L : Submodule K V) (r : ℕ) : Ideal (invariantPolys ρ) :=
  imageIdeal ρ L ⊔ quotientOrigin ρ ^ (r + 1)

end

end TangentDMM
