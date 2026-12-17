# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the arithmetic, local-jet, linear-algebra and invariant-theory steps of the paper *The tangent-space dynamical Manin–Mumford conjecture is false and sixth-order jets suffice on products of lines*.

Theorems A–D themselves are not formalized. Their statements need polarized endomorphisms of products of projective lines and of smooth projective varieties, abelian varieties with finite equivariant covers, and embedded jets of subvarieties. Their proofs also use the theorems of Ghioca, Nguyen and Ye [GNY], Milnor's presentation of Lattès maps [M], the Manin–Mumford theorem [R, GH] and the extension argument of Bhatnagar and Szpiro [BS]. Mathlib provides schemes, Weierstrass elliptic curves and projective spaces of vector spaces, but not abelian varieties, polarized endomorphisms or jets of subvarieties.

The rows below state the paper's computations either in the paper's own local coordinates or in a more general algebraic setting that contains them. An embedded jet of order r of a germ with ideal I is the ideal I + 𝔪^(r+1) (Section 1). Lean states it in a polynomial ring, where 𝔪 is the ideal of all variables. Ideals that contain 𝔪^(r+1) correspond exactly to ideals of the local ring (analytic, algebraic or completed) that contain the (r+1)-st power of its maximal ideal, so nothing is lost.

No cited result is assumed, as an axiom or as a hypothesis. The Lean files contain no axioms of their own, and no computer check is taken as given.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv), each with its Lean theorem or the reason it is outside the formalization. The statements are in [TangentDMM/Paper/Statements.lean](TangentDMM/Paper/Statements.lean), the definitions in [TangentDMM/Defs.lean](TangentDMM/Defs.lean) and [TangentDMM/DefsExtra.lean](TangentDMM/DefsExtra.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Proved

The local model (Section 1), over any field, with e ≥ 1:

- `sec1_local_model_low`: every graph x₀ = α x₁^e has the jet of order e − 1 of x₀ = 0.
- `sec1_local_model_order_e`: the jet of order e of the graph x₀ = α x₁^e determines α.
- `sec1_local_model_rotation` (over ℂ): the images v = c^e u^e of the lines w = cu and w = c′u have the same jet of order e exactly when c = ω c′ with ω^e = 1.

Theorem A's arithmetic and jet computation (Section 2), with ζ = exp(πi/3), a = 2 + √−3, b = 2 − √−3:

- `sec2_zeta_pins`: ζ² − ζ + 1 = 0, a = 1 + 2ζ and b = 3 − 2ζ.
- `sec2_norm_seven`: |a|² = |b|² = 7.
- `sec2_coprime`: in every commutative ring with ζ² − ζ + 1 = 0, in particular ℤ[ζ], ab = 7, a + b = 4, and a and b are coprime.
- `sec2_not_root_of_unity`: a/b is not a root of unity.
- `sec2_diagonal_wanders` ((2), the wandering half of Theorem A): identifying each point p(z) of ℙ¹ = E/μ₆ with its full preimage in ℂ, the forward images Fⁿ(Δ) = {(p(aⁿz), p(bⁿz))} of the diagonal are pairwise distinct. That E/μ₆ is ℙ¹ and that the descents f, g are rational functions of degree seven are not formalized.
- `sec2_slopes_distinct`: the slope sets μ₆ · (b/a)ⁿ are pairwise disjoint.
- `sec2_fixed_order`: |1 − η|² ∈ {1, 3, 4} for every sixth root of unity η ≠ 1.
- `sec2_torsion_unramified`: in every module over such a ring, in particular E = ℂ/ℤ[ζ], no nonzero element killed by a^k is fixed by a nonidentity rotation ζ^j.
- `sec2_b_permutes`: multiplication by b permutes the elements killed by a^k.
- `sec2_kernel_card`: on E = ℂ/ℤ[ζ], with ℤ[ζ] = ℤ + ℤζ, the kernel of multiplication by a^k has 7^k elements.
- `sec2_eq3_graph`: the identity (aⁿt)⁶ = (a/b)^(6n) (bⁿt)⁶ behind the image graphs z = (a/b)^(6n) v⁶ of (3).
- `thmA_jets`: for the graphs z = (a/b)^(6n) v⁶ in ℂ[z, v], every jet of order 5 equals that of the vertical fiber z = 0, and distinct n give distinct jets of order 6. In the paper this applies to the tail n ≥ k, in common coordinates at repeated lifts.

Theorem B's algebraic steps (Sections 3.1, 4 and 4.2):

- `sec3_1_one_coordinate`: if H_i² = 0 and the products H_i H_k (i < k) are independent, then (Σ b_i H_i)² = 0 forces b_i b_k = 0 for i ≠ k.
- `sec4_persistent_minor`, `sec4_dense_persistent_minor` ((5)): when each step multiplies the rows of a full-rank n × s matrix by scalars, one fixed set of s rows keeps a nonzero minor and nonzero multipliers at every step; on an irreducible set in the closure of the witnesses, one such set of rows serves a set of witnesses whose closure still contains it.
- `sec4_2_homogeneous_eq`: two homogeneous polynomials of degree e ≤ r that agree modulo 𝔪^(r+1) are equal.
- `sec4_2_root_of_unity`: for a positive integer e, if ℓ₁^e = ℓ₂^e for polynomials over ℂ, then ℓ₁ = ω ℓ₂ with ω^e = 1.
- `eq7_rigidity` ((7)): for a positive integer e, if the graphs u = ℓ₁^e and u = ℓ₂^e of e-th powers of linear forms have the same jet of order r ≥ e, then ℓ₁^e = ℓ₂^e and ℓ₁ = ω ℓ₂ with ω^e = 1.
- `sec4_2_stabilizer_le_six`, `thmB_order_six_rigidity`: a stabilizer order e dividing 2, 3, 4 or 6 is at most 6, so equal sixth-order jets of such graphs force ℓ₁ = ω ℓ₂.

Theorem C's algebraic steps (Section 5):

- `lemma_5_1_separation`: for a finite group acting linearly on a finite-dimensional space over an infinite field, and subspaces L₁, L₂ of equal dimension, if every product D = ∏_σ ℓ ∘ σ of a linear form ℓ vanishing on L₁ also vanishes on L₂, then some group element carries L₂ onto L₁.
- `lemma_5_1_invariant`: D is invariant, homogeneous of degree |G|, and vanishes wherever ℓ does.
- `lemma_5_1_quotient` (Lemma 5.1, for the quotient V → V/G by a finite group acting linearly): if the images of two subspaces of equal dimension have the same embedded jet of order r ≥ |G| at the image of the origin, then some group element carries one onto the other. The jets are those of the scheme-theoretic images, computed in the invariant algebra K[V]^G. That the cover π is, near P, the quotient by the stabilizer G_P (Section 5.1) is not formalized.
- `lemma_5_1` (the last step of the proof of Lemma 5.1): if, for every linear form ℓ vanishing on L₁, D vanishes to order at least |G| + 1 on each line of L₂, then some group element carries L₂ onto L₁.
- `sec5_3_dim_eq`: if q^(mlb) ≤ N q^(mlc) for every l ≥ 1, with q > 1, m ≥ 1 and c ≤ b, then c = b.

Theorem D's arithmetic steps (Section 6):

- `sec6_conductor`: every integer at least m(m − 1) lies in the semigroup generated by m and m + 1.
- `sec6_eq8_preserves` ((8)–(9)): z ↦ λz preserves the algebra generated by z^m and z^(m+1).
- `sec6_invertible`: with λ = a⁶, |λ^i| = 343^i and λ^i ≠ 7 for i ≥ 1, so the diagonal operator (λ^i − 7) on the gap coordinates is bijective.
- `sec6_cusp_orders`: if r < 6m, the pullbacks (α t⁶)^m and (α t⁶)^(m+1) of the cusp generators vanish to order at least r + 1.

## Not formalized

- Theorems A–D as stated, and the geometric arguments of Sections 2–6 around the rows above: the quotient E/μ₆ and the descents of [a] and [b], the returns of Section 3, the hypersurface reduction and the cited theorems of Section 4.1, the torsion cosets of Section 4.2, the structure of the cover in Sections 5 and 5.1, including the identification of π near P with the quotient by G_P, and the curve C_m, its Picard group, the projection to ℙ⁵ and the extension of Section 6.

## Where the Lean proofs take another route

- Section 2, (2): the proof that the images of the diagonal never repeat uses a countability argument instead of comparing the slopes of components. If two images were equal, every parameter would be determined by a choice of two rotations and two lattice points (distinct slopes make the determinant nonzero); there are only countably many such choices, which cannot cover the uncountably many parameters.
- Section 2: the kernel of [a^k] is counted through the determinant 7^k of the integral 2 × 2 matrix of multiplication by a^k on ℤ + ℤζ.
- Section 2: the proof that a/b is not a root of unity reduces the quadratic T² − 4T + 7, whose roots are a and b, modulo 7, instead of using the coprimality of (a) and (b) in ℤ[ζ].
- Section 4.2: the step from ℓ₁^e = ℓ₂^e to ℓ₁ = ω ℓ₂ uses unique factorization in the polynomial ring and the fact that its units are the nonzero constants.

## How this release was checked

We built the library from a clean checkout with Lean 4.35.0 and checked the axioms of all 32 theorems. Lean replayed the declarations of all 11 modules that introduce them. The root module only imports other modules. The export included all 202 project declarations. All seven runs on this export passed, using Lean's default checker, Lean's paranoid checker, lean4lean, con-leche, con-ron, the bundled NanoDa and standalone NanoDa 0.4.32. The two NanoDa runs used different versions of the same checker.

Lake Comparator matched all 32 proofs to the challenge statements in both standard and paranoid modes. Each mode passed with the bundled NanoDa and with NanoDa 0.4.32 explicitly selected. The comparisons used the same challenge and solution exports throughout.

## Comparing the statements

The folder [comparator](../comparator) includes these two inputs:

- `Challenge.lean`, which states the 32 theorems of `TangentDMM/Paper/Statements.lean` with their proofs left open;
- `comparator.json`, which lists those theorems and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

`lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement, using only those axioms. It does not check that these statements match the paper; [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and this guide describe that correspondence. [comparator/README.md](../comparator/README.md) gives the commands.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
