-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TangentDMM.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Recovery of homogeneous graphs from their embedded jets -/

@[expose] public section

namespace TangentDMM

open MvPolynomial

/-- A substitution fixing the origin and killing the equation of the first
graph sends the equation of any graph with equal jet into the same power of
the ideal of variables. -/
private theorem jet_substitution {σ τ K : Type*} [Field K] (f : σ → MvPolynomial τ K)
    (hf : ∀ i, f i ∈ idealOfVars τ K) {p q : MvPolynomial σ K} {r : ℕ}
    (h : jet r (Ideal.span {p}) = jet r (Ideal.span {q}))
    (hp : bind₁ f p = 0) : bind₁ f q ∈ idealOfVars τ K ^ (r + 1) := by
  let F := (bind₁ f).toRingHom
  let J := idealOfVars τ K
  have hm : idealOfVars σ K ≤ J.comap F := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change bind₁ f (X i) ∈ J
    rw [bind₁_X_right]
    exact hf i
  have hle : jet r (Ideal.span {p}) ≤ (J ^ (r + 1)).comap F := by
    refine sup_le ?_ ((Ideal.pow_right_mono hm _).trans (Ideal.le_comap_pow F _))
    rw [Ideal.span_singleton_le_iff_mem]
    change bind₁ f p ∈ J ^ (r + 1)
    rw [hp]
    exact Ideal.zero_mem _
  rw [h] at hle
  exact hle (Submodule.mem_sup_left (Ideal.mem_span_singleton_self q))

private theorem homogeneous_mem {σ K : Type*} [Field K] {p : MvPolynomial σ K} {e : ℕ}
    (hp : p.IsHomogeneous e) (he : 0 < e) : p ∈ idealOfVars σ K := by
  rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff]
  intro i hi
  by_contra! h
  exact mem_support_iff.mp hi (hp.coeff_eq_zero (by omega))

theorem sec4_2_homogeneous_eq_proof {σ K : Type*} [Field K] (p q : MvPolynomial σ K) (e r : ℕ)
    (hp : p.IsHomogeneous e) (hq : q.IsHomogeneous e) (her : e ≤ r)
    (h : p - q ∈ idealOfVars σ K ^ (r + 1)) : p = q := by
  apply sub_eq_zero.mp
  by_contra hne
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero hne
  have he := (mem_pow_idealOfVars_iff _ _).mp h d (mem_support_iff.mpr hd)
  exact hd ((hp.sub hq).coeff_eq_zero (by omega))

theorem sec4_2_root_of_unity_proof {σ : Type*} (ℓ₁ ℓ₂ : MvPolynomial σ ℂ) (e : ℕ) (he : 0 < e)
    (h : ℓ₁ ^ e = ℓ₂ ^ e) : ∃ ω : ℂ, ω ^ e = 1 ∧ ℓ₁ = C ω * ℓ₂ := by
  by_cases hz : ℓ₂ = 0
  · rw [hz, zero_pow he.ne'] at h
    exact ⟨1, one_pow _, by rw [hz, mul_zero, eq_zero_of_pow_eq_zero h]⟩
  have hd : ℓ₂ ∣ ℓ₁ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd he.ne').mp
    (dvd_of_eq h.symm)
  obtain ⟨u, rfl⟩ := hd
  rw [mul_pow] at h
  have hu : u ^ e = 1 := mul_left_cancel₀ (pow_ne_zero e hz) (h.trans (mul_one _).symm)
  have hunit : IsUnit u := isUnit_of_dvd_one ⟨u ^ (e - 1), by
    rw [← pow_succ', Nat.sub_add_cancel he, hu]⟩
  obtain ⟨ω, _, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hunit
  exact ⟨ω, C_injective σ ℂ (by rw [map_pow, hu, map_one]), mul_comm _ _⟩

theorem eq7_rigidity_proof {σ : Type*} (ℓ₁ ℓ₂ : MvPolynomial σ ℂ) (e r : ℕ)
    (h₁ : ℓ₁.IsHomogeneous 1) (h₂ : ℓ₂.IsHomogeneous 1) (he : 0 < e) (her : e ≤ r)
    (hjet : jet r (graphIdealOpt (ℓ₁ ^ e)) = jet r (graphIdealOpt (ℓ₂ ^ e))) :
    ℓ₁ ^ e = ℓ₂ ^ e ∧ ∃ ω : ℂ, ω ^ e = 1 ∧ ℓ₁ = C ω * ℓ₂ := by
  have hp : (ℓ₁ ^ e).IsHomogeneous e := by simpa only [one_mul] using h₁.pow e
  have hq : (ℓ₂ ^ e).IsHomogeneous e := by simpa only [one_mul] using h₂.pow e
  let f : Option σ → MvPolynomial σ ℂ := fun i => i.elim (ℓ₁ ^ e) X
  have hf : ∀ i, f i ∈ idealOfVars σ ℂ := by
    rintro (_ | i)
    · exact homogeneous_mem hp he
    · exact Ideal.subset_span ⟨i, rfl⟩
  have subst_eq (p : MvPolynomial σ ℂ) :
      bind₁ f (X none - rename some p) = ℓ₁ ^ e - p := by
    rw [map_sub, bind₁_X_right, bind₁_rename, show f ∘ some = X from rfl, bind₁_X_left]
    rfl
  have hdiff := jet_substitution f hf hjet ((subst_eq _).trans (sub_self _))
  rw [subst_eq] at hdiff
  have heq := sec4_2_homogeneous_eq_proof _ _ e r hp hq her hdiff
  exact ⟨heq, sec4_2_root_of_unity_proof ℓ₁ ℓ₂ e he heq⟩

theorem thmB_order_six_rigidity_proof {σ : Type*} (ℓ₁ ℓ₂ : MvPolynomial σ ℂ) (e h : ℕ)
    (h₁ : ℓ₁.IsHomogeneous 1) (h₂ : ℓ₂.IsHomogeneous 1)
    (hh : h ∈ ({2, 3, 4, 6} : Finset ℕ)) (he : e ∣ h)
    (hjet : jet 6 (graphIdealOpt (ℓ₁ ^ e)) = jet 6 (graphIdealOpt (ℓ₂ ^ e))) :
    ∃ ω : ℂ, ω ^ e = 1 ∧ ℓ₁ = C ω * ℓ₂ := by
  have hpos : 0 < h ∧ h ≤ 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    omega
  exact (eq7_rigidity_proof ℓ₁ ℓ₂ e 6 h₁ h₂ (Nat.pos_of_dvd_of_pos he hpos.1)
    ((Nat.le_of_dvd hpos.1 he).trans hpos.2) hjet).2

theorem sec1_local_model_low_proof {K : Type*} [Field K] (e : ℕ) (he : 0 < e) (α : K) :
    jet (e - 1) (graphIdeal α e) = jet (e - 1) (graphIdeal (0 : K) e) := by
  have hmem : C α * (X (1 : Fin 2)) ^ e ∈ idealOfVars (Fin 2) K ^ (e - 1 + 1) := by
    rw [Nat.sub_add_cancel he]
    have hx : X 1 ∈ idealOfVars (Fin 2) K := Ideal.subset_span ⟨1, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hx _)
  unfold jet graphIdeal
  rw [map_zero, zero_mul, sub_zero]
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    exact sub_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
      (Submodule.mem_sup_right hmem)
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have hh : X 0 - C α * X 1 ^ e + C α * X 1 ^ e ∈
        Ideal.span {X 0 - C α * X 1 ^ e} ⊔ idealOfVars (Fin 2) K ^ (e - 1 + 1) :=
      add_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
        (Submodule.mem_sup_right hmem)
    rwa [sub_add_cancel] at hh

theorem sec1_local_model_order_e_proof {K : Type*} [Field K] (e : ℕ) (he : 0 < e) (α β : K) :
    jet e (graphIdeal α e) = jet e (graphIdeal β e) ↔ α = β := by
  constructor
  · intro h
    let f : Fin 2 → MvPolynomial (Fin 2) K := fun i => if i = 0 then C α * X 1 ^ e else X i
    have hf : ∀ i, f i ∈ idealOfVars (Fin 2) K := by
      intro i
      simp only [f]
      split
      · exact homogeneous_mem (isHomogeneous_C_mul_X_pow α 1 e) he
      · exact Ideal.subset_span ⟨i, rfl⟩
    have subst_eq (b : K) : bind₁ f (X 0 - C b * X 1 ^ e) = C α * X 1 ^ e - C b * X 1 ^ e := by
      simp [f]
    have hdiff := jet_substitution f hf h ((subst_eq _).trans (sub_self _))
    rw [subst_eq] at hdiff
    have heq := sec4_2_homogeneous_eq_proof _ _ e e (isHomogeneous_C_mul_X_pow _ _ _)
      (isHomogeneous_C_mul_X_pow _ _ _) le_rfl hdiff
    exact C_injective (Fin 2) K (mul_right_cancel₀ (pow_ne_zero e (X_ne_zero _)) heq)
  · rintro rfl
    rfl

theorem sec1_local_model_rotation_proof (e : ℕ) (he : 0 < e) (c c' : ℂ) :
    jet e (graphIdeal (c ^ e) e) = jet e (graphIdeal (c' ^ e) e) ↔
      ∃ ω : ℂ, ω ^ e = 1 ∧ c = ω * c' := by
  rw [sec1_local_model_order_e_proof _ he]
  constructor
  · intro h
    by_cases hz : c' = 0
    · rw [hz, zero_pow he.ne'] at h
      exact ⟨1, one_pow _, by rw [hz, mul_zero, eq_zero_of_pow_eq_zero h]⟩
    · exact ⟨c / c', by rw [div_pow, h, div_self (pow_ne_zero e hz)], (div_mul_cancel₀ _ hz).symm⟩
  · rintro ⟨ω, hω, rfl⟩
    rw [mul_pow, hω, one_mul]

/-! ## The exact degree-seven pair

For the two roots of T² - 4T + 7, the coefficient of T in the reduction of
Tⁿ is nonzero modulo 7 for every positive n. -/

section Quadratic

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem power_reduction (n : ℕ) :
    ∃ u v : ℤ, ¬ (7 : ℤ) ∣ v ∧
      ∀ x : K, x ^ 2 = 4 * x - 7 → x ^ (n + 1) = 7 * (u : K) + (v : K) * x := by
  induction n with
  | zero => exact ⟨0, 1, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨u, v, hv, h⟩ := ih
    refine ⟨-v, 7 * u + 4 * v, ?_, ?_⟩
    · intro hd
      apply hv
      obtain ⟨q, hq⟩ := hd
      exact ⟨2 * q - 2 * u - v, by omega⟩
    intro x hx
    rw [pow_succ, h x hx]
    push_cast
    linear_combination (v : K) * hx

/-- No positive powers of these two conjugates coincide. -/
theorem conjugate_powers_ne {a b : K} (hsum : a + b = 4) (hprod : a * b = 7)
    {n : ℕ} (hn : 0 < n) : a ^ n ≠ b ^ n := by
  have ha : a ^ 2 = 4 * a - 7 := by linear_combination a * hsum - hprod
  have hb : b ^ 2 = 4 * b - 7 := by linear_combination b * hsum - hprod
  have hab : a ≠ b := by
    rintro rfl
    have : a = 2 := by linear_combination hsum / 2
    rw [this] at hprod
    norm_num at hprod
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨u, v, hv, h⟩ := power_reduction (K := K) k
  have hv' : (v : K) ≠ 0 := Int.cast_ne_zero.mpr (fun he => hv (he ▸ dvd_zero _))
  rw [h a ha, h b hb]
  exact fun he => hab (mul_left_cancel₀ hv' (add_left_cancel he))

/-- The slope ratio has infinite multiplicative order. -/
theorem ratio_pow_ne_one {a b : K} (hsum : a + b = 4) (hprod : a * b = 7)
    {n : ℕ} (hn : 0 < n) : (a / b) ^ n ≠ 1 := by
  have hb : b ≠ 0 := by rintro rfl; norm_num at hprod
  rw [div_pow]
  exact fun he => conjugate_powers_ne hsum hprod hn ((div_eq_one_iff_eq (pow_ne_zero _ hb)).mp he)

/-- All sampled coefficients remain distinct, even after quotienting by rotations. -/
theorem slope_injective {a b : K} (hsum : a + b = 4) (hprod : a * b = 7)
    {e : ℕ} (he : 0 < e) : Function.Injective (fun n : ℕ => (a / b) ^ (e * n)) := by
  have ha : a ≠ 0 := by rintro rfl; norm_num at hprod
  have hb : b ≠ 0 := by rintro rfl; norm_num at hprod
  have hlt (m n : ℕ) (hlt : m < n) : (a / b) ^ (e * m) ≠ (a / b) ^ (e * n) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    have hd : 0 < d := by omega
    rw [Nat.mul_add, pow_add]
    intro h
    exact ratio_pow_ne_one hsum hprod (Nat.mul_pos he hd)
      (mul_left_cancel₀ (pow_ne_zero (e * m) (div_ne_zero ha hb)) (h.symm.trans (mul_one _).symm))
  intro m n h
  exact le_antisymm (le_of_not_gt fun hg => hlt n m hg h.symm)
    (le_of_not_gt fun hg => hlt m n hg h)

end Quadratic

private theorem trace_pair : aE + bE = 4 := by
  unfold aE bE
  ring

private theorem norm_pair : aE * bE = 7 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  unfold aE bE
  rw [← sq_sub_sq, mul_pow, hs, Complex.I_sq]
  norm_num

theorem sec2_not_root_of_unity_proof (n : ℕ) (hn : 0 < n) : (aE / bE) ^ n ≠ 1 := by
  exact ratio_pow_ne_one trace_pair norm_pair hn

theorem sec2_slopes_distinct_proof (n₁ n₂ : ℕ) (η₁ η₂ : ℂ) (h₁ : η₁ ^ 6 = 1) (h₂ : η₂ ^ 6 = 1)
    (h : η₁ * (bE / aE) ^ n₁ = η₂ * (bE / aE) ^ n₂) : n₁ = n₂ := by
  have heq := congrArg (fun z : ℂ => z ^ 6) h
  rw [mul_pow, mul_pow, h₁, h₂, one_mul, one_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm n₁, Nat.mul_comm n₂] at heq
  exact slope_injective ((add_comm bE aE).trans trace_pair)
    ((mul_comm bE aE).trans norm_pair) (show 0 < 6 by decide) heq

theorem thmA_jets_proof :
    (∀ n : ℕ, jet 5 (graphIdeal ((aE / bE) ^ (6 * n)) 6) = jet 5 (graphIdeal (0 : ℂ) 6)) ∧
      Function.Injective (fun n : ℕ => jet 6 (graphIdeal ((aE / bE) ^ (6 * n)) 6)) := by
  refine ⟨fun n => sec1_local_model_low_proof 6 (by decide) _, ?_⟩
  intro m n h
  exact slope_injective trace_pair norm_pair (show 0 < 6 by decide)
    ((sec1_local_model_order_e_proof 6 (by decide) _ _).mp h)

/-- The two cusp coordinates vanish in the parameter algebra modulo order r+1. -/
theorem sec6_cusp_orders_proof {K : Type*} [CommRing K] (α : K) (r m : ℕ) (hr : r < 6 * m) :
    Polynomial.X ^ (r + 1) ∣ (Polynomial.C α * Polynomial.X ^ 6) ^ m ∧
      Polynomial.X ^ (r + 1) ∣ (Polynomial.C α * Polynomial.X ^ 6) ^ (m + 1) := by
  have aux (i : ℕ) (hi : m ≤ i) :
      Polynomial.X ^ (r + 1) ∣ (Polynomial.C α * Polynomial.X ^ 6) ^ i := by
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (show r + 1 ≤ 6 * i by omega)) _
  exact ⟨aux _ le_rfl, aux _ (Nat.le_succ m)⟩

end TangentDMM
