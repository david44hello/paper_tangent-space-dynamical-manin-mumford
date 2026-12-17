-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TangentDMM.DefsExtra
public import TangentDMM.Proofs.H1Complex
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Counting the kernel on the complex torus

On the integral basis (1, ζ) multiplication by a has matrix with columns
(1, 2) and (-2, 3). Division of periods by a^k identifies the cokernel
of the k-th matrix power with the kernel on the torus.
-/

@[expose] public section
noncomputable section

namespace TangentDMM

private abbrev Grid := Fin 2 → ℤ

private def period : Grid →ₗ[ℤ] ℂ :=
  (LinearMap.proj 0).smulRight 1 + (LinearMap.proj 1).smulRight zeta

private theorem period_apply (v : Grid) : period v = (v 0 : ℂ) + (v 1 : ℂ) * zeta := by
  simp [period, zsmul_eq_mul]

private theorem period_injective : Function.Injective period := by
  have hi : zeta.im ≠ 0 := by
    rw [H1_zeta_eq]
    norm_num
  intro v w he
  rw [period_apply, period_apply] at he
  have him := congrArg Complex.im he
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    zero_mul, add_zero, zero_add] at him
  have h₁ : v 1 = w 1 := by exact_mod_cast mul_right_cancel₀ hi him
  rw [h₁] at he
  have h₀ : v 0 = w 0 := by exact_mod_cast add_right_cancel he
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem period_range : LinearMap.range period = periodLattice := by
  ext z
  rw [periodLattice, Submodule.mem_span_pair]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, v 1, rfl⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨![u, v], rfl⟩

private def periodAction : Module.End ℤ Grid :=
  Matrix.toLin' !![(1 : ℤ), -2; 2, 3]

private theorem period_action (v : Grid) : period (periodAction v) = aE * period v := by
  rw [period_apply, period_apply, sec2_zeta_pins_proof.2.1]
  simp [periodAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (-2 * (v 1 : ℂ)) * sec2_zeta_pins_proof.1

private theorem period_iterate (k : ℕ) (v : Grid) :
    period ((periodAction ^ k) v) = aE ^ k * period v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, period_action, ih, pow_succ' aE, mul_assoc]

private theorem aE_ne_zero : aE ≠ 0 := by
  intro h
  have hn := sec2_norm_seven_proof.1
  rw [h, map_zero] at hn
  norm_num at hn

/-- Determinant index over the integer lattice, including the identity iterate. -/
private theorem period_index (k : ℕ) :
    Nat.card (Grid ⧸ LinearMap.range (periodAction ^ k)) = 7 ^ k := by
  have hinj : Function.Injective (periodAction ^ k) := by
    intro v w h
    have he := congrArg period h
    rw [period_iterate, period_iterate] at he
    exact period_injective (mul_left_cancel₀ (pow_ne_zero _ aE_ne_zero) he)
  have hdet : LinearMap.det periodAction = 7 := by
    rw [periodAction, LinearMap.det_toLin', Matrix.det_fin_two]
    norm_num
  have hi : (LinearMap.det (periodAction ^ k)).natAbs =
      Nat.card (Grid ⧸ LinearMap.range (periodAction ^ k)) :=
    Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ hinj)
  rw [← hi, map_pow, hdet, Int.natAbs_pow]
  rfl

private def divisionPoint (k : ℕ) : Grid →ₗ[ℤ] ℂ ⧸ periodLattice :=
  periodLattice.mkQ.comp ((aE ^ k)⁻¹ • period)

private theorem divisionPoint_apply (k : ℕ) (v : Grid) :
    divisionPoint k v = periodLattice.mkQ (period v / aE ^ k) := by
  rw [div_eq_inv_mul]
  rfl

private theorem divisionPoint_ker (k : ℕ) :
    LinearMap.ker (divisionPoint k) = LinearMap.range (periodAction ^ k) := by
  ext v
  rw [LinearMap.mem_ker, divisionPoint_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [← period_range]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, period_injective ?_⟩
    rw [period_iterate, hw, mul_div_cancel₀ _ (pow_ne_zero k aE_ne_zero)]
  · rintro ⟨w, rfl⟩
    exact ⟨w, by rw [period_iterate, mul_div_cancel_left₀ _ (pow_ne_zero k aE_ne_zero)]⟩

private theorem divisionPoint_range (k : ℕ) :
    (LinearMap.range (divisionPoint k) : Set (ℂ ⧸ periodLattice)) =
      {P | ∃ z : ℂ, periodLattice.mkQ z = P ∧ aE ^ k * z ∈ periodLattice} := by
  ext P
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨period v / aE ^ k, (divisionPoint_apply _ _).symm, ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero k aE_ne_zero), ← period_range]
    exact ⟨v, rfl⟩
  · rintro ⟨z, rfl, hz⟩
    rw [← period_range] at hz
    obtain ⟨v, hv⟩ := hz
    exact ⟨v, by rw [divisionPoint_apply, hv, mul_div_cancel_left₀ _ (pow_ne_zero k aE_ne_zero)]⟩

theorem sec2_kernel_card_proof (k : ℕ) :
    Nat.card {P : ℂ ⧸ periodLattice | ∃ z : ℂ, periodLattice.mkQ z = P ∧
      aE ^ k * z ∈ periodLattice} = 7 ^ k := by
  rw [← divisionPoint_range k]
  change Nat.card (LinearMap.range (divisionPoint k)) = 7 ^ k
  rw [← Nat.card_congr (divisionPoint k).quotKerEquivRange.toEquiv, divisionPoint_ker]
  exact period_index k

end TangentDMM
