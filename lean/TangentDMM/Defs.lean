-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Definitions for the tangent-space dynamical Manin–Mumford paper

* `zeta`, `aE`, `bE`: the numbers `ζ = exp(π i / 3)`, `a = 2 + √-3`, `b = 2 - √-3` of §2.
* `jet r I`: the embedded jet of order `r` at the origin of the closed subscheme with ideal `I`,
  namely the ideal `I + 𝔪^(r+1)` (§1), where `𝔪` is the ideal of all variables. We work in the
  polynomial model `K[x_σ]`: ideals containing `𝔪^(r+1)` correspond exactly to ideals of the local
  ring (analytic, algebraic or completed) containing the `(r+1)`-st power of its maximal ideal, since
  all these rings have the same quotient by that power.
* `graphIdeal α e`: the ideal of the graph `x₀ = α · x₁^e` in `K[x₀, x₁]`.
* `graphIdealOpt φ`: the ideal of the graph `u = φ(u_σ)` in `K[u, u_σ]`, the target coordinate
  `u` being the variable `none`.
-/

@[expose] public section

namespace TangentDMM

open MvPolynomial

/-- `ζ = exp(π i / 3)` (§2). -/
noncomputable def zeta : ℂ := Complex.exp (↑Real.pi * Complex.I / 3)

/-- `a = 2 + √-3` (§2), with `√-3 = √3 · i`. -/
noncomputable def aE : ℂ := 2 + (Real.sqrt 3 : ℂ) * Complex.I

/-- `b = 2 - √-3` (§2), with `√-3 = √3 · i`. -/
noncomputable def bE : ℂ := 2 - (Real.sqrt 3 : ℂ) * Complex.I

/-- The embedded jet of order `r` at the origin of the subscheme with ideal `I`:
the ideal `I + 𝔪^(r+1)` (§1). -/
noncomputable def jet {σ K : Type*} [CommSemiring K] (r : ℕ) (I : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial σ K) :=
  I ⊔ idealOfVars σ K ^ (r + 1)

/-- The ideal of the graph `x₀ = α · x₁^e` in `K[x₀, x₁]`. -/
noncomputable def graphIdeal {K : Type*} [CommRing K] (α : K) (e : ℕ) :
    Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {X 0 - C α * X 1 ^ e}

/-- The ideal of the graph `u = φ(u_σ)` in `K[u, u_σ]`, where `u = X none`. -/
noncomputable def graphIdealOpt {σ K : Type*} [CommRing K] (φ : MvPolynomial σ K) :
    Ideal (MvPolynomial (Option σ) K) :=
  Ideal.span {X none - rename some φ}

end TangentDMM
