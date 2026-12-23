# The Tangent-Space Dynamical Manin–Mumford Conjecture (2011) Fails, and Sixth-Order Jets Repair It on Products of Lines

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/HZRHT.XHBFQ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25569189  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25323419  
**Hexagon:** https://hexagonmath.org/2612.04527  

## Summary

We disprove the dynamical Manin–Mumford conjecture of Ghioca, Tucker and Zhang in its tangent-space formulation. For a polarized endomorphism of ℙ¹ × ℙ¹ of degree seven in each coordinate, the diagonal is wandering but contains a Zariski dense set of preperiodic points whose tangent lines are preperiodic. The induced Grassmannian map is defined at every step. Ramification in just one coordinate can erase the moving slope. We give a sharp replacement. For every polarized endomorphism of (ℙ¹_ℂ)ⁿ, an irreducible subvariety is preperiodic if and only if its unparametrized embedded jets of order six have well-defined finite forward orbits at a Zariski dense set of smooth points. The diagonal example defeats every order below six. For polarized endomorphisms of smooth complex projective varieties admitting a finite equivariant cover by an abelian variety, the degree of the cover suffices. For every r ≥ 1 we construct an endomorphism of ℙ⁵ of degree greater than one and a smooth wandering rational curve with preperiodic embedded r-jets at a Zariski dense set of points. Thus no order depending only on the ambient dimension can characterize preperiodicity, even for curves in projective space.

## Repository Contents

- `paper/tangent_space_dynamical_manin_mumford_v2.pdf` — Frozen `v2` manuscript PDF (11 pages).
- `paper/tangent_space_dynamical_manin_mumford_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_tangent-space-dynamical-manin-mumford/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_tangent-space-dynamical-manin-mumford/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_tangent-space-dynamical-manin-mumford/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 31 of 32 checked statements are proved unconditionally (local jet-order and rotation steps in Section 1, cyclotomic arithmetic, norm, coprimality, wandering diagonal, slope-disjointness, torsion-kernel, and order-5 versus order-6 jet calculations for Theorem A in Section 2, coordinate-product elimination in Section 3.1, persistent-minor steps in Section 4, stabilizer, homogeneous-jet, and order-six graph rigidity for Theorem B in Section 4.2, quotient-jet, separation, invariant, and dimension steps in Section 5, and semigroup-conductor, algebra-invariance, gap-invertibility, and cusp-pullback steps for Theorem D in Section 6), and 1 (the jet-rigidity implication of Lemma 5.1) is proved from the unformalized order-h+1 vanishing estimate established in the proof of Lemma 5.1 in Section 5.2 (using descent of invariant germs from Section 5.1) of this paper, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Full Theorems A–D, elliptic-curve quotients, polarized endomorphisms, embedded jets on algebraic varieties, Lattès maps, abelian varieties, Raynaud's Manin–Mumford theorem, and the singular-curve extension in Section 6 are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:04:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
