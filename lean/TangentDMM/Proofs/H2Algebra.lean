-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TangentDMM.Defs
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Zify

/-!
# H2: elementary algebraic rows (§2, §3.1, §4.2, §5.3, §6)

Proofs of the rows `sec2_coprime`, `sec2_torsion_unramified`, `sec2_b_permutes`,
`sec3_1_one_coordinate`, `sec5_3_dim_eq`, `sec6_conductor`, `sec6_eq8_preserves`,
`sec4_2_stabilizer_le_six`, each restated verbatim as `<row>_proof`.
-/

public section

namespace TangentDMM

open MvPolynomial

/-! ### §2: the elements `a = 1 + 2ζ` and `b = 3 - 2ζ` -/

theorem sec2_coprime_proof {R : Type*} [CommRing R] (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    (1 + 2 * ζ) * (3 - 2 * ζ) = 7 ∧ (1 + 2 * ζ) + (3 - 2 * ζ) = 4 ∧
      IsCoprime (1 + 2 * ζ) (3 - 2 * ζ) := by
  refine ⟨by linear_combination (-4 : R) * hζ, by ring, ⟨2 * ζ - 1, 2, ?_⟩⟩
  linear_combination (4 : R) * hζ

/-- For `0 < j < 6`, the element `ζ ^ j - 1` is coprime to `a = 1 + 2ζ`. -/
theorem H2_pow_sub_one_coprime {R : Type*} [CommRing R] (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0)
    (j : ℕ) (hj0 : 0 < j) (hj6 : j < 6) : IsCoprime (ζ ^ j - 1) (1 + 2 * ζ) := by
  have h3 : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * hζ
  interval_cases j
  · exact ⟨-ζ, 0, by linear_combination (-1 : R) * hζ⟩
  · exact ⟨2 + 2 * ζ, 3 - 2 * ζ, by linear_combination (2 * ζ) * hζ⟩
  · exact ⟨ζ, 1, by linear_combination ζ * h3⟩
  · exact ⟨4 - 2 * ζ, 3 - 2 * ζ, by linear_combination (4 - 2 * ζ) * ζ * h3 + (-2 : R) * hζ⟩
  · exact ⟨ζ - 1, 0, by linear_combination (ζ - 1) * ζ ^ 2 * h3 + (-ζ) * hζ⟩

theorem sec2_torsion_unramified_proof {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0) (k j : ℕ) (hj0 : 0 < j) (hj6 : j < 6) (P : M)
    (hP : (1 + 2 * ζ) ^ k • P = 0) (hfix : ζ ^ j • P = P) : P = 0 := by
  obtain ⟨u, v, huv⟩ := (H2_pow_sub_one_coprime ζ hζ j hj0 hj6).pow_right (n := k)
  calc P = (u * (ζ ^ j - 1) + v * (1 + 2 * ζ) ^ k) • P := by rw [huv, one_smul]
    _ = u • (ζ ^ j • P - P) + v • ((1 + 2 * ζ) ^ k • P) := by
        rw [add_smul, mul_smul, mul_smul, sub_smul, one_smul]
    _ = 0 := by rw [hfix, sub_self, hP, smul_zero, smul_zero, add_zero]

theorem sec2_b_permutes_proof {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0) (k : ℕ) :
    Set.BijOn (fun P : M => (3 - 2 * ζ) • P) {P | (1 + 2 * ζ) ^ k • P = 0}
      {P | (1 + 2 * ζ) ^ k • P = 0} := by
  obtain ⟨u, v, huv⟩ := (sec2_coprime_proof ζ hζ).2.2.pow_left (m := k)
  -- `huv : u * (1 + 2ζ) ^ k + v * (3 - 2ζ) = 1`
  have hcomm : ∀ (c : R) (P : M), (1 + 2 * ζ) ^ k • c • P = c • (1 + 2 * ζ) ^ k • P := by
    intro c P
    rw [← mul_smul, ← mul_smul, mul_comm ((1 + 2 * ζ) ^ k) c]
  have hinv : ∀ P : M, (1 + 2 * ζ) ^ k • P = 0 → v • (3 - 2 * ζ) • P = P := by
    intro P hP
    calc v • (3 - 2 * ζ) • P = (u * (1 + 2 * ζ) ^ k + v * (3 - 2 * ζ)) • P - u • (1 + 2 * ζ) ^ k • P := by
          rw [add_smul, mul_smul, mul_smul, add_sub_cancel_left]
      _ = P := by rw [huv, one_smul, hP, smul_zero, sub_zero]
  refine ⟨fun P hP => ?_, fun P hP Q hQ hPQ => ?_, fun Q hQ => ?_⟩
  · change (1 + 2 * ζ) ^ k • (3 - 2 * ζ) • P = 0
    rw [hcomm, show (1 + 2 * ζ) ^ k • P = 0 from hP, smul_zero]
  · change (3 - 2 * ζ) • P = (3 - 2 * ζ) • Q at hPQ
    rw [← hinv P hP, ← hinv Q hQ, hPQ]
  · refine ⟨v • Q, ?_, ?_⟩
    · change (1 + 2 * ζ) ^ k • v • Q = 0
      rw [hcomm, show (1 + 2 * ζ) ^ k • Q = 0 from hQ, smul_zero]
    · change (3 - 2 * ζ) • v • Q = Q
      rw [smul_comm]
      exact hinv Q hQ

/-! ### §3.1: a square-zero sum of square-zero elements has one coordinate -/

/-- The square of `∑ bᵢ • Hᵢ` as a double sum over pairs. -/
theorem H2_sq_sum_eq {R : Type*} [CommRing R] {n : ℕ} (H : Fin n → R) (b : Fin n → ℤ) :
    (∑ i, b i • H i) ^ 2 = ∑ p : Fin n × Fin n, (b p.1 * b p.2) • (H p.1 * H p.2) := by
  rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  exact smul_mul_smul_comm (b i) (H i) (b k) (H k)

/-- With square-zero `Hᵢ`, the double sum over pairs is twice the sum over pairs `i < k`. -/
theorem H2_sum_pairs_eq {R : Type*} [CommRing R] {n : ℕ} (H : Fin n → R)
    (hsq : ∀ i, H i * H i = 0) (b : Fin n → ℤ) :
    ∑ p : Fin n × Fin n, (b p.1 * b p.2) • (H p.1 * H p.2) =
      ∑ p : {p : Fin n × Fin n // p.1 < p.2}, (2 * (b p.1.1 * b p.1.2)) • (H p.1.1 * H p.1.2) := by
  set F : Fin n × Fin n → R := fun p => (b p.1 * b p.2) • (H p.1 * H p.2) with hF
  have hswap : ∀ p : Fin n × Fin n, F p.swap = F p := by
    intro p
    simp only [hF, Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm (b p.2), mul_comm (H p.2)]
  have hdiag : ∀ p : Fin n × Fin n, p.1 = p.2 → F p = 0 := by
    intro p hp
    simp only [hF, hp, hsq, smul_zero]
  have hA : ∀ p : Fin n × Fin n,
      F p = (if p.1 < p.2 then F p else 0) + (if p.2 < p.1 then F p else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.not_gt]
    · simp [hdiag p h, h]
    · simp [h, h.not_gt]
  have hB : ∑ p : Fin n × Fin n, (if p.2 < p.1 then F p else 0) =
      ∑ p : Fin n × Fin n, (if p.1 < p.2 then F p else 0) :=
    Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun p => by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hswap]
  have hC : ∑ p : Fin n × Fin n, (if p.1 < p.2 then F p else 0) =
      ∑ q : {p : Fin n × Fin n // p.1 < p.2}, F q.1 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) F
  calc ∑ p : Fin n × Fin n, F p
      = ∑ p : Fin n × Fin n,
          ((if p.1 < p.2 then F p else 0) + (if p.2 < p.1 then F p else 0)) :=
        Finset.sum_congr rfl fun p _ => hA p
    _ = ∑ p : Fin n × Fin n, (if p.1 < p.2 then F p else 0) +
          ∑ p : Fin n × Fin n, (if p.2 < p.1 then F p else 0) := Finset.sum_add_distrib
    _ = ∑ q : {p : Fin n × Fin n // p.1 < p.2}, (2 : ℤ) • F q.1 := by
        rw [hB, hC, ← Finset.smul_sum, two_smul]
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [hF, mul_smul]

theorem sec3_1_one_coordinate_proof {R : Type*} [CommRing R] {n : ℕ} (H : Fin n → R)
    (hsq : ∀ i, H i * H i = 0)
    (hind : LinearIndependent ℤ (fun p : {p : Fin n × Fin n // p.1 < p.2} => H p.1.1 * H p.1.2))
    (b : Fin n → ℤ) (hb : (∑ i, b i • H i) ^ 2 = 0) (i k : Fin n) (hik : i ≠ k) :
    b i * b k = 0 := by
  have hkey : ∑ p : {p : Fin n × Fin n // p.1 < p.2},
      (2 * (b p.1.1 * b p.1.2)) • (H p.1.1 * H p.1.2) = 0 := by
    rw [← H2_sum_pairs_eq H hsq b, ← H2_sq_sum_eq H b, hb]
  have hcoef := Fintype.linearIndependent_iff.mp hind _ hkey
  rcases lt_or_gt_of_ne hik with hlt | hlt
  · have h2 := hcoef ⟨(i, k), hlt⟩
    simpa using h2
  · have h2 := hcoef ⟨(k, i), hlt⟩
    rw [mul_comm]
    simpa using h2

/-! ### §5.3: dimension comparison from growth of point counts -/

theorem sec5_3_dim_eq_proof (q m b c N : ℕ) (hq : 1 < q) (hm : 0 < m) (hcb : c ≤ b)
    (h : ∀ l : ℕ, 0 < l → q ^ (m * l * b) ≤ N * q ^ (m * l * c)) : c = b := by
  by_contra hne
  have hlt : c < b := lt_of_le_of_ne hcb hne
  have hl := h (N + 1) (Nat.succ_pos N)
  have hsplit : m * (N + 1) * b = m * (N + 1) * (b - c) + m * (N + 1) * c := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hcb]
  rw [hsplit, pow_add] at hl
  have hpos : 0 < q ^ (m * (N + 1) * c) := pow_pos (by omega) _
  have hle : q ^ (m * (N + 1) * (b - c)) ≤ N := Nat.le_of_mul_le_mul_right hl hpos
  have hexp : N + 1 ≤ m * (N + 1) * (b - c) := by
    have h1 : 1 ≤ m * (b - c) := Nat.mul_pos hm (Nat.sub_pos_of_lt hlt)
    calc N + 1 = 1 * (N + 1) := (one_mul _).symm
      _ ≤ m * (b - c) * (N + 1) := Nat.mul_le_mul_right _ h1
      _ = m * (N + 1) * (b - c) := by ring
  have hbig : N + 1 < q ^ (m * (N + 1) * (b - c)) :=
    lt_of_lt_of_le (Nat.lt_pow_self hq) (Nat.pow_le_pow_right (by omega) hexp)
  exact (lt_irrefl _ (hle.trans_lt (Nat.lt_of_succ_lt hbig))).elim

/-! ### §6: the semigroup `⟨m, m + 1⟩` -/

theorem sec6_conductor_proof (m : ℕ) (hm : 0 < m) (N : ℕ) (hN : m * (m - 1) ≤ N) :
    ∃ x y : ℕ, N = x * m + y * (m + 1) := by
  have hdm := Nat.div_add_mod N m
  have hr : N % m < m := Nat.mod_lt N hm
  have hq : m - 1 ≤ N / m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hN)
  generalize N / m = q at hdm hq
  generalize N % m = r at hdm hr
  refine ⟨q - r, r, ?_⟩
  have hrq : r ≤ q := by omega
  zify [hrq] at hdm ⊢
  linear_combination (-1 : ℤ) * hdm

theorem sec6_eq8_preserves_proof {K : Type*} [CommRing K] (lam : K) (m : ℕ) (f : Polynomial K)
    (hf : f ∈ Algebra.adjoin K ({Polynomial.X ^ m, Polynomial.X ^ (m + 1)} : Set (Polynomial K))) :
    f.comp (Polynomial.C lam * Polynomial.X) ∈
      Algebra.adjoin K ({Polynomial.X ^ m, Polynomial.X ^ (m + 1)} : Set (Polynomial K)) := by
  set A := Algebra.adjoin K ({Polynomial.X ^ m, Polynomial.X ^ (m + 1)} : Set (Polynomial K))
  have hgen : ∀ e : ℕ, Polynomial.X ^ e ∈ A →
      (Polynomial.C lam * Polynomial.X) ^ e ∈ A := by
    intro e he
    rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.smul_eq_C_mul]
    exact A.smul_mem he _
  have hle : A ≤ A.comap (Polynomial.aeval (Polynomial.C lam * Polynomial.X)) := by
    refine Algebra.adjoin_le ?_
    intro g hg
    rw [SetLike.mem_coe, Subalgebra.mem_comap]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · rw [map_pow, Polynomial.aeval_X]
      exact hgen m (Algebra.subset_adjoin (Set.mem_insert _ _))
    · rw [map_pow, Polynomial.aeval_X]
      exact hgen (m + 1) (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [Polynomial.comp_eq_aeval]
  exact (Subalgebra.mem_comap _ _ _).mp (hle hf)

/-! ### §4.2: divisors of a rotation order -/

theorem sec4_2_stabilizer_le_six_proof (e h : ℕ) (hh : h ∈ ({2, 3, 4, 6} : Finset ℕ))
    (he : e ∣ h) : 1 ≤ e ∧ e ≤ 6 := by
  have hh' : 0 < h ∧ h ≤ 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  exact ⟨Nat.pos_of_dvd_of_pos he hh'.1, (Nat.le_of_dvd hh'.1 he).trans hh'.2⟩

end TangentDMM
