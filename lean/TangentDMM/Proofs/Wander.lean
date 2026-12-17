-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TangentDMM.DefsExtra
public import TangentDMM.Proofs.Graph
public import TangentDMM.Proofs.H1Complex
import Mathlib.Analysis.Real.Cardinality

/-! # Nonrepetition of the diagonal images on the rotation quotient

Fix distinct times n and m. If an image point at time n is also in the
image at time m, elimination of the second parameter determines the
first parameter from two rotations and two periods. The coefficient is
nonzero by the disjointness of the slopes. There are only countably many
choices, which cannot account even for the real parameters.
-/

@[expose] public section

namespace TangentDMM

private theorem sixth_power_rotation (i : Fin 6) : (zeta ^ (i : ℕ)) ^ 6 = 1 := by
  have h3 : zeta ^ 3 = -1 := by
    linear_combination (zeta + 1) * sec2_zeta_pins_proof.1
  have h6 : zeta ^ 6 = 1 := by
    rw [show 6 = 3 * 2 from rfl, pow_mul, h3]
    norm_num
  rw [← pow_mul, Nat.mul_comm, pow_mul, h6, one_pow]

private theorem crossing_nonzero {n m : ℕ} (hne : n ≠ m) (i j : Fin 6) :
    zeta ^ (j : ℕ) * bE ^ m * aE ^ n - zeta ^ (i : ℕ) * bE ^ n * aE ^ m ≠ 0 := by
  have ha : aE ≠ 0 := by
    intro h
    have hn := sec2_norm_seven_proof.1
    rw [h, map_zero] at hn
    norm_num at hn
  intro h
  apply hne
  apply sec2_slopes_distinct_proof n m _ _ (sixth_power_rotation i) (sixth_power_rotation j)
  rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc,
    div_eq_div_iff (pow_ne_zero n ha) (pow_ne_zero m ha)]
  exact (sub_eq_zero.mp h).symm

private noncomputable def latticeValue (v : ℤ × ℤ) : ℂ := v.1 • (1 : ℂ) + v.2 • zeta

private theorem rotation_witness {z w : ℂ} (heq : rotationClass w = rotationClass z) :
    ∃ i : Fin 6, ∃ v : ℤ × ℤ, latticeValue v = z - zeta ^ (i : ℕ) * w := by
  have hz : z ∈ rotationClass z := ⟨0, by simp⟩
  rw [← heq] at hz
  obtain ⟨i, hi⟩ := hz
  obtain ⟨u, v, h⟩ := Submodule.mem_span_pair.mp hi
  exact ⟨i, (u, v), h⟩

theorem sec2_diagonal_wanders_proof :
    Function.Injective (fun n : ℕ => Set.range (fun z : ℂ =>
      (rotationClass (aE ^ n * z), rotationClass (bE ^ n * z)))) := by
  intro n m heq
  by_contra hne
  let parameter : (Fin 6 × Fin 6 × (ℤ × ℤ) × (ℤ × ℤ)) → ℂ := fun (i, j, u, v) =>
    (zeta ^ (j : ℕ) * bE ^ m * latticeValue u - zeta ^ (i : ℕ) * aE ^ m * latticeValue v) /
    (zeta ^ (j : ℕ) * bE ^ m * aE ^ n - zeta ^ (i : ℕ) * bE ^ n * aE ^ m)
  apply Set.not_countable_univ (α := ℝ)
  refine (Set.countable_range (Complex.re ∘ parameter)).mono ?_
  intro x _
  have hx : (rotationClass (aE ^ n * (x : ℂ)), rotationClass (bE ^ n * (x : ℂ))) ∈
      Set.range (fun z : ℂ => (rotationClass (aE ^ m * z), rotationClass (bE ^ m * z))) :=
    (Set.ext_iff.mp heq _).mp ⟨(x : ℂ), rfl⟩
  obtain ⟨w, hw⟩ := hx
  obtain ⟨i, u, hu⟩ := rotation_witness (Prod.mk.inj hw).1
  obtain ⟨j, v, hv⟩ := rotation_witness (Prod.mk.inj hw).2
  refine ⟨(i, j, u, v), ?_⟩
  have hp : parameter (i, j, u, v) = (x : ℂ) := by
    dsimp only [parameter]
    rw [div_eq_iff (crossing_nonzero hne i j), hu, hv]
    ring
  rw [Function.comp_apply, hp, Complex.ofReal_re]

end TangentDMM
