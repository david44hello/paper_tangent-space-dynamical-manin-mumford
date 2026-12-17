-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TangentDMM.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# H1: complex-number facts of §2 and §6

Proofs of the rows `sec2_zeta_pins`, `sec2_norm_seven`, `sec2_fixed_order`, `sec2_eq3_graph`,
`sec6_invertible`, each as `<row>_proof`.
-/

public section

namespace TangentDMM

open MvPolynomial

/-- `ζ = 1/2 + (√3/2) i`. -/
theorem H1_zeta_eq : zeta = 1 / 2 + ((Real.sqrt 3 : ℝ) : ℂ) / 2 * Complex.I := by
  have h : (↑Real.pi * Complex.I / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [zeta, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- `(√3)^2 = 3` in `ℂ`. -/
theorem H1_sqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem sec2_zeta_pins_proof : zeta ^ 2 - zeta + 1 = 0 ∧ aE = 1 + 2 * zeta ∧ bE = 3 - 2 * zeta := by
  refine ⟨?_, ?_, ?_⟩
  · rw [H1_zeta_eq]
    linear_combination (Complex.I ^ 2 / 4) * H1_sqrt3_sq + (3 / 4 : ℂ) * Complex.I_sq
  · rw [H1_zeta_eq, aE]; ring
  · rw [H1_zeta_eq, bE]; ring

theorem H1_normSq_aE : Complex.normSq aE = 7 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp [aE, Complex.normSq_apply]
  linarith

theorem H1_normSq_bE : Complex.normSq bE = 7 := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp [bE, Complex.normSq_apply]
  linarith

theorem sec2_norm_seven_proof : Complex.normSq aE = 7 ∧ Complex.normSq bE = 7 :=
  ⟨H1_normSq_aE, H1_normSq_bE⟩

/-- `normSq (1 - η) = 3` when `η² + η + 1 = 0`. -/
theorem H1_normSq_of_cube_root (η : ℂ) (h : η ^ 2 + η + 1 = 0) : Complex.normSq (1 - η) = 3 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
    Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at hre him
  have hy : η.im ≠ 0 := by
    intro hy0
    rw [hy0] at hre
    nlinarith [sq_nonneg (η.re + 1 / 2)]
  have hx : η.re = -1 / 2 := by
    have hprod : η.im * (2 * η.re + 1) = 0 := by linear_combination him
    rcases mul_eq_zero.1 hprod with h' | h'
    · exact absurd h' hy
    · linarith
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linear_combination (-1 : ℝ) * hre + 2 * (η.re - 1) * hx

/-- `normSq (1 - η) = 1` when `η² - η + 1 = 0`. -/
theorem H1_normSq_of_sixth_root (η : ℂ) (h : η ^ 2 - η + 1 = 0) : Complex.normSq (1 - η) = 1 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
    Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im,
    Complex.zero_im] at hre him
  have hy : η.im ≠ 0 := by
    intro hy0
    rw [hy0] at hre
    nlinarith [sq_nonneg (η.re - 1 / 2)]
  have hx : η.re = 1 / 2 := by
    have hprod : η.im * (2 * η.re - 1) = 0 := by linear_combination him
    rcases mul_eq_zero.1 hprod with h' | h'
    · exact absurd h' hy
    · linarith
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linear_combination (-1 : ℝ) * hre + 2 * (η.re - 1) * hx

theorem sec2_fixed_order_proof (η : ℂ) (h6 : η ^ 6 = 1) (h1 : η ≠ 1) :
    Complex.normSq (1 - η) = 1 ∨ Complex.normSq (1 - η) = 3 ∨ Complex.normSq (1 - η) = 4 := by
  have hfac : (η - 1) * ((η + 1) * ((η ^ 2 + η + 1) * (η ^ 2 - η + 1))) = 0 := by
    linear_combination h6
  rcases mul_eq_zero.1 hfac with h | h
  · exact absurd (sub_eq_zero.1 h) h1
  rcases mul_eq_zero.1 h with h | h
  · right; right
    rw [show η = -1 by linear_combination h]
    norm_num [Complex.normSq_apply]
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inr (Or.inl (H1_normSq_of_cube_root η h))
  · exact Or.inl (H1_normSq_of_sixth_root η h)

theorem H1_bE_ne_zero : bE ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp [bE] at h'

theorem sec2_eq3_graph_proof (n : ℕ) (t : ℂ) :
    (aE ^ n * t) ^ 6 = (aE / bE) ^ (6 * n) * (bE ^ n * t) ^ 6 := by
  have hb := H1_bE_ne_zero
  rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 6]
  field_simp

theorem H1_norm_aE6 : ‖aE ^ 6‖ = 343 := by
  have h2 : ‖aE‖ ^ 2 = 7 := by rw [Complex.sq_norm, H1_normSq_aE]
  rw [norm_pow]
  calc ‖aE‖ ^ 6 = (‖aE‖ ^ 2) ^ 3 := by ring
    _ = 343 := by rw [h2]; norm_num

theorem H1_aE6_pow (i : ℕ) (hi : 1 ≤ i) :
    ‖(aE ^ 6) ^ i‖ = (343 : ℝ) ^ i ∧ (aE ^ 6) ^ i ≠ 7 := by
  have hn : ‖(aE ^ 6) ^ i‖ = (343 : ℝ) ^ i := by rw [norm_pow, H1_norm_aE6]
  refine ⟨hn, fun h => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk : (1 : ℝ) ≤ 343 ^ k := one_le_pow₀ (by norm_num)
  have h7 : ‖(7 : ℂ)‖ = 7 := by norm_num
  rw [h, h7, pow_succ] at hn
  nlinarith

theorem H1_bijective (S : Finset ℕ) (hS : ∀ i ∈ S, 1 ≤ i) :
    Function.Bijective (fun c : S → ℂ => fun i : S => ((aE ^ 6) ^ (i : ℕ) - 7) * c i) := by
  have hne : ∀ i : S, (aE ^ 6) ^ (i : ℕ) - 7 ≠ 0 := fun i =>
    sub_ne_zero.2 (H1_aE6_pow i (hS i i.2)).2
  constructor
  · intro c d h
    funext i
    exact mul_left_cancel₀ (hne i) (congrFun h i)
  · intro d
    refine ⟨fun i => d i / ((aE ^ 6) ^ (i : ℕ) - 7), ?_⟩
    funext i
    have hi := hne i
    field_simp

theorem sec6_invertible_proof :
    (∀ i : ℕ, 1 ≤ i → ‖(aE ^ 6) ^ i‖ = (343 : ℝ) ^ i ∧ (aE ^ 6) ^ i ≠ 7) ∧
      ∀ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i) →
        Function.Bijective (fun c : S → ℂ => fun i : S => ((aE ^ 6) ^ (i : ℕ) - 7) * c i) :=
  ⟨H1_aE6_pow, H1_bijective⟩

end TangentDMM
