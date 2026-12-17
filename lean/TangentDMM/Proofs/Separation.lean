-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TangentDMM.Defs
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Invariant separation of linear germs by products of linear forms -/

@[expose] public section

namespace TangentDMM

open Module

section Orbit

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G] [Fintype G]
  (ρ : G →* (V ≃ₗ[K] V))

/-- The orbit product is invariant under every group element. -/
theorem orbitProduct_invariant (ℓ : V →ₗ[K] K) (s : G) (x : V) :
    (∏ g : G, ℓ (ρ g (ρ s x))) = ∏ g : G, ℓ (ρ g x) := by
  simpa only [Equiv.coe_mulRight, map_mul, LinearEquiv.mul_apply] using
    Equiv.prod_comp (Equiv.mulRight s) (fun g : G => ℓ (ρ g x))

/-- Restriction to a line detects the entire product in degree equal to the group order. -/
theorem orbitProduct_homogeneous (ℓ : V →ₗ[K] K) (t : K) (x : V) :
    (∏ g : G, ℓ (ρ g (t • x))) = t ^ Fintype.card G * ∏ g : G, ℓ (ρ g x) := by
  simp only [map_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]

variable [Infinite K]

/-- If no translate of the second subspace lies in the first, one form in the
annihilator of the first works simultaneously on all the translates. -/
theorem exists_orbitSeparator (L₁ L₂ : Submodule K V)
    (h : ∀ g : G, ¬ L₂.map (ρ g).toLinearMap ≤ L₁) :
    ∃ ℓ : V →ₗ[K] K, (∀ x ∈ L₁, ℓ x = 0) ∧ ∃ y ∈ L₂, (∏ g : G, ℓ (ρ g y)) ≠ 0 := by
  let bad (g : G) : Submodule K L₁.dualAnnihilator := (L₂.map (ρ g).toLinearMap).dualAnnihilator.comap
    L₁.dualAnnihilator.subtype
  have proper (g : G) : bad g ≠ ⊤ := by
    intro he
    apply h g
    apply Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp
    intro ℓ hℓ
    have mem : (⟨ℓ, hℓ⟩ : L₁.dualAnnihilator) ∈ bad g := by rw [he]; trivial
    exact mem
  obtain ⟨ℓ, hℓ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (K := K) (M := ↥L₁.dualAnnihilator) bad proper
  refine ⟨ℓ.val, (Submodule.mem_dualAnnihilator _).mp ℓ.property, ?_⟩
  have nonzero (g : G) : ∃ y ∈ L₂, (ℓ.val.comp (ρ g).toLinearMap) y ≠ 0 := by
    by_contra! hall
    apply hℓ g
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨y, hy, rfl⟩
    exact hall y hy
  obtain ⟨y, hy, hprod⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists L₂
    (fun g : G => ℓ.val.comp (ρ g).toLinearMap) nonzero
  exact ⟨y, hy, Finset.prod_ne_zero_iff.mpr (fun g _ => hprod g)⟩

end Orbit

theorem lemma_5_1_separation_proof {K V G : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (ρ : G →* (V ≃ₗ[K] V))
    (L₁ L₂ : Submodule K V) (hdim : Module.finrank K L₁ = Module.finrank K L₂)
    (hD : ∀ ℓ : V →ₗ[K] K, (∀ x ∈ L₁, ℓ x = 0) → ∀ y ∈ L₂, ∏ g : G, ℓ (ρ g y) = 0) :
    ∃ g : G, L₂.map (ρ g).toLinearMap = L₁ := by
  by_contra! hn
  have hnle (g : G) : ¬ L₂.map (ρ g).toLinearMap ≤ L₁ := fun hle =>
    hn g (Submodule.eq_of_le_of_finrank_eq hle (((ρ g).finrank_map_eq L₂).trans hdim.symm))
  obtain ⟨ℓ, hℓ, y, hy, hne⟩ := exists_orbitSeparator ρ L₁ L₂ hnle
  exact hne (hD ℓ hℓ y hy)

theorem lemma_5_1_invariant_proof {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    [Fintype G] (ρ : G →* (V ≃ₗ[K] V)) (ℓ : V →ₗ[K] K) (s : G) (t : K) (x : V) :
    (∏ g : G, ℓ (ρ g (ρ s x))) = ∏ g : G, ℓ (ρ g x) ∧
      (∏ g : G, ℓ (ρ g (t • x))) = t ^ Fintype.card G * ∏ g : G, ℓ (ρ g x) ∧
      (ℓ x = 0 → ∏ g : G, ℓ (ρ g x) = 0) := by
  refine ⟨orbitProduct_invariant ρ ℓ s x, orbitProduct_homogeneous ρ ℓ t x, fun hx => ?_⟩
  exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simpa using hx)

theorem lemma_5_1_proof {K V G : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (ρ : G →* (V ≃ₗ[K] V))
    (L₁ L₂ : Submodule K V) (r : ℕ) (hr : Fintype.card G ≤ r)
    (hdim : Module.finrank K L₁ = Module.finrank K L₂)
    (hjet : ∀ ℓ : V →ₗ[K] K, (∀ x ∈ L₁, ℓ x = 0) → ∀ y ∈ L₂,
      (Polynomial.X : Polynomial K) ^ (r + 1) ∣
        ∏ g : G, Polynomial.C (ℓ (ρ g y)) * Polynomial.X) :
    ∃ g : G, L₂.map (ρ g).toLinearMap = L₁ := by
  refine lemma_5_1_separation_proof ρ L₁ L₂ hdim fun ℓ hℓ y hy => ?_
  have test := hjet ℓ hℓ y hy
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_prod] at test
  have coef := Polynomial.X_pow_dvd_iff.mp test (Fintype.card G) (Nat.lt_succ_of_le hr)
  simpa only [Polynomial.coeff_C_mul_X_pow, ite_true] using coef

end TangentDMM
