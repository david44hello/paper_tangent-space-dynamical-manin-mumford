-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TangentDMM.Defs
public import TangentDMM.Proofs.Wander
public import TangentDMM.Proofs.Quotient
public import TangentDMM.Proofs.Kernel
public import TangentDMM.Proofs.H2Algebra
public import TangentDMM.DefsExtra
public import TangentDMM.Proofs.Separation
public import TangentDMM.Proofs.Persistent
public import TangentDMM.Proofs.H1Complex
public import TangentDMM.Proofs.Graph
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Irreducible

/-!
# Paper statements for "The tangent-space dynamical Manin–Mumford conjecture is false and
sixth-order jets suffice on products of lines"

One declaration per formalized claim, named by the section of the paper. The geometric statements
of Theorems A–D (polarized endomorphisms of `(ℙ¹)ⁿ` and of varieties covered by abelian varieties,
embedded jets of subvarieties) are not stated here; the rows below are the arithmetic, local-jet,
linear-algebra and invariant-theory steps on which those proofs rest.
-/

@[expose] public section

namespace TangentDMM

open MvPolynomial

/-! ## §2. A wandering diagonal -/

/-- §2: `ζ = exp(π i / 3)` satisfies `ζ² - ζ + 1 = 0`, and `a = 1 + 2ζ`, `b = 3 - 2ζ` lie in `ℤ[ζ]`. -/
theorem sec2_zeta_pins : zeta ^ 2 - zeta + 1 = 0 ∧ aE = 1 + 2 * zeta ∧ bE = 3 - 2 * zeta :=
  sec2_zeta_pins_proof

/-- §2: `|a|² = |b|² = 7` (the norms behind "degree seven"). -/
theorem sec2_norm_seven : Complex.normSq aE = 7 ∧ Complex.normSq bE = 7 :=
  sec2_norm_seven_proof

/-- §2: in `ℤ[ζ]` (any commutative ring with `ζ² - ζ + 1 = 0`), `a b = 7`, `a + b = 4`,
and the ideals `(a)` and `(b)` are coprime. -/
theorem sec2_coprime {R : Type*} [CommRing R] (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0) :
    (1 + 2 * ζ) * (3 - 2 * ζ) = 7 ∧ (1 + 2 * ζ) + (3 - 2 * ζ) = 4 ∧
      IsCoprime (1 + 2 * ζ) (3 - 2 * ζ) :=
  sec2_coprime_proof ζ hζ

/-- §2: `a / b` is not a root of unity. -/
theorem sec2_not_root_of_unity (n : ℕ) (hn : 0 < n) : (aE / bE) ^ n ≠ 1 :=
  sec2_not_root_of_unity_proof n hn

/-- §2, after (2): the slope sets `μ₆ · (b/a)ⁿ` of the components above `Fⁿ(Δ)` are pairwise
disjoint, so no image of the diagonal repeats. -/
theorem sec2_slopes_distinct (n₁ n₂ : ℕ) (η₁ η₂ : ℂ) (h₁ : η₁ ^ 6 = 1) (h₂ : η₂ ^ 6 = 1)
    (h : η₁ * (bE / aE) ^ n₁ = η₂ * (bE / aE) ^ n₂) : n₁ = n₂ :=
  sec2_slopes_distinct_proof n₁ n₂ η₁ η₂ h₁ h₂ h

/-- Theorem A, §2, (2): the diagonal is wandering. Identifying each point `p(z)` of `ℙ¹ = E / μ₆` with
its full preimage `rotationClass z` in `ℂ`, the forward images `Fⁿ(Δ) = {(p(aⁿ z), p(bⁿ z))}` of the
diagonal are pairwise distinct. -/
theorem sec2_diagonal_wanders :
    Function.Injective (fun n : ℕ => Set.range (fun z : ℂ =>
      (rotationClass (aE ^ n * z), rotationClass (bE ^ n * z)))) :=
  sec2_diagonal_wanders_proof

/-- §2: for a sixth root of unity `η ≠ 1`, `|1 - η|² ∈ {1, 3, 4}`. -/
theorem sec2_fixed_order (η : ℂ) (h6 : η ^ 6 = 1) (h1 : η ≠ 1) :
    Complex.normSq (1 - η) = 1 ∨ Complex.normSq (1 - η) = 3 ∨ Complex.normSq (1 - η) = 4 :=
  sec2_fixed_order_proof η h6 h1

/-- §2: no nonzero element of the kernel of `[a^k]` is fixed by a nonidentity rotation `ζ^j`
(any `ℤ[ζ]`-module, in particular `E = ℂ / ℤ[ζ]`). -/
theorem sec2_torsion_unramified {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0) (k j : ℕ) (hj0 : 0 < j) (hj6 : j < 6) (P : M)
    (hP : (1 + 2 * ζ) ^ k • P = 0) (hfix : ζ ^ j • P = P) : P = 0 :=
  sec2_torsion_unramified_proof ζ hζ k j hj0 hj6 P hP hfix

/-- §2: `[b]` permutes the kernel of `[a^k]`. -/
theorem sec2_b_permutes {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ζ : R) (hζ : ζ ^ 2 - ζ + 1 = 0) (k : ℕ) :
    Set.BijOn (fun P : M => (3 - 2 * ζ) • P) {P | (1 + 2 * ζ) ^ k • P = 0}
      {P | (1 + 2 * ζ) ^ k • P = 0} :=
  sec2_b_permutes_proof ζ hζ k

/-- §2: the kernel of `[a^k]` on `E = ℂ / ℤ[ζ]` has order `7^k`. -/
theorem sec2_kernel_card (k : ℕ) :
    Nat.card {P : ℂ ⧸ periodLattice | ∃ z : ℂ, periodLattice.mkQ z = P ∧
      aE ^ k * z ∈ periodLattice} = 7 ^ k :=
  sec2_kernel_card_proof k

/-- §2, (3): in the coordinates `z = (aⁿ t)^6`, `v = bⁿ t`, the `n`th image graph is
`z = (a/b)^(6n) v^6`. -/
theorem sec2_eq3_graph (n : ℕ) (t : ℂ) :
    (aE ^ n * t) ^ 6 = (aE / bE) ^ (6 * n) * (bE ^ n * t) ^ 6 :=
  sec2_eq3_graph_proof n t

/-! ## §1. The local model `(u, w) ↦ (u, w^e)` -/

/-- §1: every graph `x₀ = α x₁^e` has the same jet of order `e - 1`, that of `x₀ = 0`. -/
theorem sec1_local_model_low {K : Type*} [Field K] (e : ℕ) (he : 0 < e) (α : K) :
    jet (e - 1) (graphIdeal α e) = jet (e - 1) (graphIdeal (0 : K) e) :=
  sec1_local_model_low_proof e he α

/-- §1: the jet of order `e` of the graph `x₀ = α x₁^e` determines `α`. -/
theorem sec1_local_model_order_e {K : Type*} [Field K] (e : ℕ) (he : 0 < e) (α β : K) :
    jet e (graphIdeal α e) = jet e (graphIdeal β e) ↔ α = β :=
  sec1_local_model_order_e_proof e he α β

/-- §1: the images `v = c^e u^e` of two lines `w = c u`, `w = c' u` have the same jet of order `e`
exactly when the lines differ by a rotation. -/
theorem sec1_local_model_rotation (e : ℕ) (he : 0 < e) (c c' : ℂ) :
    jet e (graphIdeal (c ^ e) e) = jet e (graphIdeal (c' ^ e) e) ↔
      ∃ ω : ℂ, ω ^ e = 1 ∧ c = ω * c' :=
  sec1_local_model_rotation_proof e he c c'

/-- Theorem A, §2: along the orbit of the diagonal germ, the graphs `z = (a/b)^(6n) v^6` all have the
fifth-order jet of the vertical fiber `z = 0`, while their sixth-order jets are pairwise distinct. -/
theorem thmA_jets :
    (∀ n : ℕ, jet 5 (graphIdeal ((aE / bE) ^ (6 * n)) 6) = jet 5 (graphIdeal (0 : ℂ) 6)) ∧
      Function.Injective (fun n : ℕ => jet 6 (graphIdeal ((aE / bE) ^ (6 * n)) 6)) :=
  thmA_jets_proof

/-! ## §3.1. Products and their periodic subvarieties -/

/-- §3.1: if `H_i² = 0` and the products `H_i H_k` (`i < k`) are independent, then
`(∑ b_i H_i)² = 0` forces `b_i b_k = 0` for `i ≠ k`. -/
theorem sec3_1_one_coordinate {R : Type*} [CommRing R] {n : ℕ} (H : Fin n → R)
    (hsq : ∀ i, H i * H i = 0)
    (hind : LinearIndependent ℤ (fun p : {p : Fin n × Fin n // p.1 < p.2} => H p.1.1 * H p.1.2))
    (b : Fin n → ℤ) (hb : (∑ i, b i • H i) ^ 2 = 0) (i k : Fin n) (hik : i ≠ k) :
    b i * b k = 0 :=
  sec3_1_one_coordinate_proof H hsq hind b hb i k hik

/-! ## §4. Projections with a persistent coordinate basis -/

/-- §4, (5): if every product of diagonal matrices times an `n × s` matrix has a nonzero maximal
minor, then one fixed set of `s` rows gives a nonzero minor at every step, and the accumulated
scalars on those rows never vanish. -/
theorem sec4_persistent_minor {K : Type*} [Field K] {n s : ℕ} (M : Matrix (Fin n) (Fin s) K)
    (d : ℕ → Fin n → K)
    (hrank : ∀ k : ℕ, ∃ B : Fin s ↪ Fin n,
      ((Matrix.diagonal (fun i => ∏ j ∈ Finset.range k, d j i) * M).submatrix B id).det ≠ 0) :
    ∃ B : Fin s ↪ Fin n, ∀ k : ℕ,
      ((Matrix.diagonal (fun i => ∏ j ∈ Finset.range k, d j i) * M).submatrix B id).det ≠ 0 ∧
        ∀ i : Fin s, ∏ j ∈ Finset.range k, d j (B i) ≠ 0 :=
  sec4_persistent_minor_proof M d hrank

/-- §4, (5): on an irreducible `Y` in the closure of the witnesses `W`, where each step multiplies
the rows of the full-rank tangent matrix `A x n` by scalars `d x n i`, one fixed set `b` of rows
keeps a nonzero maximal minor and nonzero multipliers at every step for a set of witnesses whose
closure still contains `Y`. -/
theorem sec4_dense_persistent_minor {K ι : Type*} [Field K] [Finite ι] {s : ℕ} {X : Type*}
    [TopologicalSpace X] {Y W : Set X} (hY : IsIrreducible Y) (hW : Y ⊆ closure W)
    (A : X → ℕ → Matrix ι (Fin s) K) (d : X → ℕ → ι → K)
    (hstep : ∀ x ∈ W, ∀ n i j, A x (n + 1) i j = d x n i * A x n i j)
    (hrank : ∀ x ∈ W, ∀ n, (A x n).rank = s) :
    ∃ b : Fin s ↪ ι, Y ⊆ closure {x ∈ W | ∀ n,
      ((A x n).submatrix b id).det ≠ 0 ∧ ∀ i, d x n (b i) ≠ 0} :=
  sec4_dense_persistent_minor_proof hY hW A d hstep hrank

/-! ## §4.2. Recovering the graph -/

/-- §4.2: two homogeneous polynomials of degree `e ≤ r` that agree modulo `𝔪^(r+1)` are equal. -/
theorem sec4_2_homogeneous_eq {σ K : Type*} [Field K] (p q : MvPolynomial σ K) (e r : ℕ)
    (hp : p.IsHomogeneous e) (hq : q.IsHomogeneous e) (her : e ≤ r)
    (h : p - q ∈ idealOfVars σ K ^ (r + 1)) : p = q :=
  sec4_2_homogeneous_eq_proof p q e r hp hq her h

/-- §4.2: if `ℓ₁^e = ℓ₂^e` over `ℂ`, then `ℓ₁ = ω ℓ₂` for an `e`th root of unity `ω`. -/
theorem sec4_2_root_of_unity {σ : Type*} (ℓ₁ ℓ₂ : MvPolynomial σ ℂ) (e : ℕ) (he : 0 < e)
    (h : ℓ₁ ^ e = ℓ₂ ^ e) : ∃ ω : ℂ, ω ^ e = 1 ∧ ℓ₁ = C ω * ℓ₂ :=
  sec4_2_root_of_unity_proof ℓ₁ ℓ₂ e he h

/-- §4.2, (7): if the graphs `u = ℓ₁^e` and `u = ℓ₂^e` of `e`th powers of linear forms have the same
jet of order `r ≥ e`, the polynomials agree and the linear forms agree up to an `e`th root of unity. -/
theorem eq7_rigidity {σ : Type*} (ℓ₁ ℓ₂ : MvPolynomial σ ℂ) (e r : ℕ)
    (h₁ : ℓ₁.IsHomogeneous 1) (h₂ : ℓ₂.IsHomogeneous 1) (he : 0 < e) (her : e ≤ r)
    (hjet : jet r (graphIdealOpt (ℓ₁ ^ e)) = jet r (graphIdealOpt (ℓ₂ ^ e))) :
    ℓ₁ ^ e = ℓ₂ ^ e ∧ ∃ ω : ℂ, ω ^ e = 1 ∧ ℓ₁ = C ω * ℓ₂ :=
  eq7_rigidity_proof ℓ₁ ℓ₂ e r h₁ h₂ he her hjet

/-- §4.2: a stabilizer order `e` dividing `h ∈ {2, 3, 4, 6}` satisfies `1 ≤ e ≤ 6`. -/
theorem sec4_2_stabilizer_le_six (e h : ℕ) (hh : h ∈ ({2, 3, 4, 6} : Finset ℕ)) (he : e ∣ h) :
    1 ≤ e ∧ e ≤ 6 :=
  sec4_2_stabilizer_le_six_proof e h hh he

/-- Theorem B, §4.2: for a stabilizer order `e ∣ h ∈ {2, 3, 4, 6}`, equal sixth-order jets of the
graphs `u = ℓ₁^e`, `u = ℓ₂^e` force `ℓ₁ = ω ℓ₂` with `ω^e = 1`. -/
theorem thmB_order_six_rigidity {σ : Type*} (ℓ₁ ℓ₂ : MvPolynomial σ ℂ) (e h : ℕ)
    (h₁ : ℓ₁.IsHomogeneous 1) (h₂ : ℓ₂.IsHomogeneous 1)
    (hh : h ∈ ({2, 3, 4, 6} : Finset ℕ)) (he : e ∣ h)
    (hjet : jet 6 (graphIdealOpt (ℓ₁ ^ e)) = jet 6 (graphIdealOpt (ℓ₂ ^ e))) :
    ∃ ω : ℂ, ω ^ e = 1 ∧ ℓ₁ = C ω * ℓ₂ :=
  thmB_order_six_rigidity_proof ℓ₁ ℓ₂ e h h₁ h₂ hh he hjet

/-! ## §5. Finite equivariant covers by abelian varieties -/

/-- Lemma 5.1, separation step: for a finite group acting linearly on a finite-dimensional space over
an infinite field, if every orbit product `∏_σ ℓ ∘ σ` of a linear form `ℓ` vanishing on `L₁` also
vanishes on `L₂` (with `dim L₁ = dim L₂`), then `L₂` is carried onto `L₁` by the group. -/
theorem lemma_5_1_separation {K V G : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (ρ : G →* (V ≃ₗ[K] V))
    (L₁ L₂ : Submodule K V) (hdim : Module.finrank K L₁ = Module.finrank K L₂)
    (hD : ∀ ℓ : V →ₗ[K] K, (∀ x ∈ L₁, ℓ x = 0) → ∀ y ∈ L₂, ∏ g : G, ℓ (ρ g y) = 0) :
    ∃ g : G, L₂.map (ρ g).toLinearMap = L₁ :=
  lemma_5_1_separation_proof ρ L₁ L₂ hdim hD

/-- Lemma 5.1: the orbit product `D = ∏_σ ℓ ∘ σ` is invariant, homogeneous of degree `|G|`, and
vanishes wherever `ℓ` does. -/
theorem lemma_5_1_invariant {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
    [Fintype G] (ρ : G →* (V ≃ₗ[K] V)) (ℓ : V →ₗ[K] K) (s : G) (t : K) (x : V) :
    (∏ g : G, ℓ (ρ g (ρ s x))) = ∏ g : G, ℓ (ρ g x) ∧
      (∏ g : G, ℓ (ρ g (t • x))) = t ^ Fintype.card G * ∏ g : G, ℓ (ρ g x) ∧
      (ℓ x = 0 → ∏ g : G, ℓ (ρ g x) = 0) :=
  lemma_5_1_invariant_proof ρ ℓ s t x

/-- Lemma 5.1, jet form: if, for every linear form `ℓ` vanishing on `L₁`, the restriction of
`D = ∏_σ ℓ ∘ σ` to each line of `L₂` vanishes to order `r + 1 > |G|`, then `L₂` is carried onto
`L₁` by the group. (Descent of `D` to the quotient is not formalized; this is its algebraic part.) -/
theorem lemma_5_1 {K V G : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (ρ : G →* (V ≃ₗ[K] V))
    (L₁ L₂ : Submodule K V) (r : ℕ) (hr : Fintype.card G ≤ r)
    (hdim : Module.finrank K L₁ = Module.finrank K L₂)
    (hjet : ∀ ℓ : V →ₗ[K] K, (∀ x ∈ L₁, ℓ x = 0) → ∀ y ∈ L₂,
      (Polynomial.X : Polynomial K) ^ (r + 1) ∣
        ∏ g : G, Polynomial.C (ℓ (ρ g y)) * Polynomial.X) :
    ∃ g : G, L₂.map (ρ g).toLinearMap = L₁ :=
  lemma_5_1_proof ρ L₁ L₂ r hr hdim hjet

/-- Lemma 5.1, in the quotient `V → V/G` by a finite group acting linearly: if the images of two
subspaces of equal dimension have the same embedded jet of order `r ≥ |G|` at the image of the
origin (computed in the invariant algebra `K[V]^G`), then the group carries one onto the other. -/
theorem lemma_5_1_quotient {K V G : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] [Fintype G] (ρ : G →* (V ≃ₗ[K] V))
    (L₁ L₂ : Submodule K V) (r : ℕ) (hr : Fintype.card G ≤ r)
    (hdim : Module.finrank K L₁ = Module.finrank K L₂)
    (hjet : quotientJet ρ L₁ r = quotientJet ρ L₂ r) :
    ∃ g : G, L₂.map (ρ g).toLinearMap = L₁ :=
  lemma_5_1_quotient_proof ρ L₁ L₂ r hr hdim hjet

/-- §5.3: if `q^(m l b) ≤ N q^(m l c)` for every `l ≥ 1`, with `q > 1` and `c ≤ b`, then `c = b`. -/
theorem sec5_3_dim_eq (q m b c N : ℕ) (hq : 1 < q) (hm : 0 < m) (hcb : c ≤ b)
    (h : ∀ l : ℕ, 0 < l → q ^ (m * l * b) ≤ N * q ^ (m * l * c)) : c = b :=
  sec5_3_dim_eq_proof q m b c N hq hm hcb h

/-! ## §6. Arbitrary contact in a fixed projective space -/

/-- §6: every integer at least `m(m-1)` lies in the semigroup generated by `m` and `m + 1`. -/
theorem sec6_conductor (m : ℕ) (hm : 0 < m) (N : ℕ) (hN : m * (m - 1) ≤ N) :
    ∃ x y : ℕ, N = x * m + y * (m + 1) :=
  sec6_conductor_proof m hm N hN

/-- §6, (8)–(9): the substitution `z ↦ λ z` preserves the algebra generated by `z^m, z^(m+1)`. -/
theorem sec6_eq8_preserves {K : Type*} [CommRing K] (lam : K) (m : ℕ) (f : Polynomial K)
    (hf : f ∈ Algebra.adjoin K ({Polynomial.X ^ m, Polynomial.X ^ (m + 1)} : Set (Polynomial K))) :
    f.comp (Polynomial.C lam * Polynomial.X) ∈
      Algebra.adjoin K ({Polynomial.X ^ m, Polynomial.X ^ (m + 1)} : Set (Polynomial K)) :=
  sec6_eq8_preserves_proof lam m f hf

/-- §6.1, (10): with `λ = a^6`, `|λ^i| = 343^i` and `λ^i ≠ 7` for `i ≥ 1`, so the diagonal operator
`(λ^i - 7)` on the gap coordinates is bijective. -/
theorem sec6_invertible :
    (∀ i : ℕ, 1 ≤ i → ‖(aE ^ 6) ^ i‖ = (343 : ℝ) ^ i ∧ (aE ^ 6) ^ i ≠ 7) ∧
      ∀ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i) →
        Function.Bijective (fun c : S → ℂ => fun i : S => ((aE ^ 6) ^ (i : ℕ) - 7) * c i) :=
  sec6_invertible_proof

/-- §6.2: if `r < 6m`, the pullbacks `(α t^6)^m`, `(α t^6)^(m+1)` of the cusp generators vanish to
order `r + 1` in the source parameter `t`. -/
theorem sec6_cusp_orders {K : Type*} [CommRing K] (α : K) (r m : ℕ) (hr : r < 6 * m) :
    Polynomial.X ^ (r + 1) ∣ (Polynomial.C α * Polynomial.X ^ 6) ^ m ∧
      Polynomial.X ^ (r + 1) ∣ (Polynomial.C α * Polynomial.X ^ 6) ^ (m + 1) :=
  sec6_cusp_orders_proof α r m hr

end TangentDMM
