# Lean proofs: the tangent-space dynamical Manin–Mumford conjecture

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_tangent-space-dynamical-manin-mumford).

This folder proves in Lean 4, with Lean's mathematical library, the arithmetic, local-jet, linear-algebra and invariant-theory steps on which the paper's four theorems rest. For Theorem A: that the forward images of the diagonal on E/μ₆ are pairwise distinct, the arithmetic of a = 2 + √−3 and b = 2 − √−3 in ℤ[ζ], that a/b is not a root of unity, that the kernel of [a^k] on ℂ/ℤ[ζ] has 7^k elements, and the jet computation in the paper's local coordinates showing that, along the tail n ≥ k of the orbit of the diagonal germ at a torsion point and at common repeated lifts, the jets of order five are those of the vertical fiber while the jets of order six are pairwise distinct. For Theorem B: the persistent coordinate minor (5) and the rigidity of the graphs (7), so that sixth-order jets determine a graph of an e-th power of a linear form when e divides 2, 3, 4 or 6. For Theorem C: Lemma 5.1 for the quotient by a finite group acting linearly, and the dimension count of Section 5.3. For Theorem D: the semigroup and invertibility steps of Section 6. Theorems A–D themselves are not formalized: they rest on polarized endomorphisms of products of projective lines and of varieties covered by abelian varieties, on embedded jets of subvarieties, and on cited results that Lean's library does not contain. No cited result is assumed as an axiom or as a hypothesis.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 32 distinct declarations across 32 mapped rows (19 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
