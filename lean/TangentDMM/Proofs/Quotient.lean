-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TangentDMM.DefsExtra
public import TangentDMM.Proofs.Separation
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # The stabilizer criterion for embedded jets in the affine quotient

An orbit product belongs to the invariant ring. Restricting to a line in
the second subspace carries its origin ideal into the parameter ideal.
This uses no unramifiedness assumption on the quotient map.
-/

@[expose] public section
noncomputable section

namespace TangentDMM

open Module SymmetricAlgebra Polynomial

section Restrictions

variable {K V W G : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private theorem pull_ι (f : W →ₗ[K] V) (ℓ : Dual K V) :
    coordPull f (ι K _ ℓ) = ι K _ (ℓ.comp f) := by
  rw [coordPull, lift_ι_apply]
  rfl

/-- Restriction to the parametrized line t ↦ t • x. -/
private def onLine (x : V) : Coord K V →ₐ[K] K[X] :=
  lift ((Dual.eval K V x).smulRight (X : K[X]))

private theorem onLine_ι (x : V) (ℓ : Dual K V) :
    onLine x (ι K _ ℓ) = C (ℓ x) * X := by
  rw [onLine, lift_ι_apply, LinearMap.smulRight_apply, Dual.eval_apply, smul_eq_C_mul]

private theorem onLine_pull (f : W →ₗ[K] V) (x : W) :
    (onLine x).comp (coordPull f) = onLine (f x) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun ℓ => ?_
  change onLine x (coordPull f (ι K _ ℓ)) = onLine _ (ι K _ ℓ)
  rw [pull_ι, onLine_ι, onLine_ι, LinearMap.comp_apply]

private theorem onLine_zero (x : V) :
    (aeval (0 : K)).comp (onLine x) = (algebraMapInv : Coord K V →ₐ[K] K) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun ℓ => ?_
  change aeval (0 : K) (onLine x (ι K _ ℓ)) = algebraMapInv (ι K _ ℓ)
  rw [onLine_ι, map_mul, aeval_X, mul_zero, algebraMapInv_ι]

variable [Group G] (ρ : G →* (V ≃ₗ[K] V))

/-- Passing from the quotient jet ideal to any line in the plane. -/
private theorem quotientJet_onLine {L : Submodule K V} {r : ℕ}
    (p : invariantPolys ρ) (hp : p ∈ quotientJet ρ L r) (x : L) :
    X ^ (r + 1) ∣ onLine x.val (p.val) := by
  let F := ((onLine x.val).comp (invariantPolys ρ).val).toRingHom
  let J : Ideal K[X] := Ideal.span {X}
  have hm : quotientOrigin ρ ≤ J.comap F := by
    intro q hq
    change algebraMapInv q.val = 0 at hq
    change onLine x.val q.val ∈ Ideal.span {(X : K[X])}
    rw [Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]
    have he := DFunLike.congr_fun (onLine_zero (K := K) x.val) q.val
    simpa only [AlgHom.comp_apply, coe_aeval_eq_eval, hq] using he
  have hi : imageIdeal ρ L ≤ (J ^ (r + 1)).comap F := by
    intro q hq
    change coordPull L.subtype q.val = 0 at hq
    change onLine (L.subtype x) q.val ∈ J ^ (r + 1)
    rw [← onLine_pull L.subtype, AlgHom.comp_apply, hq, map_zero]
    exact Ideal.zero_mem _
  have hj : quotientJet ρ L r ≤ (J ^ (r + 1)).comap F :=
    sup_le hi ((Ideal.pow_right_mono hm _).trans (Ideal.le_comap_pow F _))
  have mem : onLine x.val p.val ∈ (Ideal.span {(X : K[X])}) ^ (r + 1) := hj hp
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at mem

variable [Fintype G]

private def orbitElement (ℓ : Dual K V) : invariantPolys ρ := by
  refine ⟨∏ g : G, ι K _ (ℓ.comp (ρ g).toLinearMap), ?_⟩
  apply Algebra.mem_iInf.mpr
  intro s
  rw [AlgHom.mem_equalizer, AlgHom.id_apply, map_prod]
  refine Eq.trans ?_ (Equiv.prod_comp (Equiv.mulRight s)
    (fun g : G => ι K _ (ℓ.comp (ρ g).toLinearMap)))
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [pull_ι, Equiv.coe_mulRight, map_mul]
  rfl

private theorem orbitElement_mem (ℓ : Dual K V) (L : Submodule K V)
    (hℓ : ∀ x ∈ L, ℓ x = 0) : orbitElement ρ ℓ ∈ imageIdeal ρ L := by
  change coordPull L.subtype (∏ g : G, ι K _ (ℓ.comp (ρ g).toLinearMap)) = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (1 : G))
  rw [pull_ι, map_one]
  have hz : (ℓ.comp (1 : V ≃ₗ[K] V).toLinearMap).comp L.subtype = 0 :=
    LinearMap.ext fun x => hℓ x.val x.property
  rw [hz, map_zero]

end Restrictions

theorem lemma_5_1_quotient_proof {K V G : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (ρ : G →* (V ≃ₗ[K] V))
    (L₁ L₂ : Submodule K V) (r : ℕ) (hr : Fintype.card G ≤ r)
    (hdim : Module.finrank K L₁ = Module.finrank K L₂)
    (hjet : quotientJet ρ L₁ r = quotientJet ρ L₂ r) :
    ∃ g : G, L₂.map (ρ g).toLinearMap = L₁ := by
  refine lemma_5_1_proof ρ L₁ L₂ r hr hdim fun ℓ hℓ y hy => ?_
  have hmem : orbitElement ρ ℓ ∈ quotientJet ρ L₂ r := by
    rw [← hjet]
    exact Submodule.mem_sup_left (orbitElement_mem ρ ℓ L₁ hℓ)
  have hv := quotientJet_onLine ρ _ hmem ⟨y, hy⟩
  change X ^ (r + 1) ∣ onLine y (∏ g : G, ι K _ (ℓ.comp (ρ g).toLinearMap)) at hv
  simp only [map_prod, onLine_ι, LinearMap.comp_apply, LinearEquiv.coe_coe] at hv
  exact hv

end TangentDMM
