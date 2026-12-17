# The Tangent-Space Dynamical Manin–Mumford Conjecture (2011) Fails, and Sixth-Order Jets Repair It on Products of Lines

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *The Tangent-Space Dynamical Manin–Mumford Conjecture (2011) Fails, and Sixth-Order Jets Repair It on Products of Lines*.

## Summary

We disprove the dynamical Manin–Mumford conjecture of Ghioca, Tucker, and Zhang in its tangent-space formulation. For a polarized endomorphism of `ℙ¹ × ℙ¹` of degree seven in each coordinate, the diagonal is wandering but contains a Zariski dense set of preperiodic points whose tangent lines are preperiodic. The induced Grassmannian map is defined at every step; ramification in just one coordinate can erase the moving slope.

We give a sharp replacement. For every polarized endomorphism of `(ℙ¹_ℂ)^n`, an irreducible subvariety is preperiodic if and only if its unparametrized embedded jets of order six have well-defined finite forward orbits at a Zariski dense set of smooth points. The diagonal example defeats every order below six. For polarized endomorphisms of smooth complex projective varieties admitting a finite equivariant cover by an abelian variety, the degree of the cover suffices.

For every `r ≥ 1` we construct an endomorphism of `ℙ⁵` of degree greater than one and a smooth wandering rational curve with preperiodic embedded `r`-jets at a Zariski dense set of points. Thus no order depending only on the ambient dimension can characterize preperiodicity, even for curves in projective space.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/tangent_space_dynamical_manin_mumford_v1.pdf` | Frozen `v1` manuscript PDF (11 pages) |
| `paper/tangent_space_dynamical_manin_mumford.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`TangentDMM`, `31` unconditional `PROVED` + `1` conditional `PROVED GIVEN` = `32` mapped declarations across `13` `.lean` files, `0` custom axioms, `0` cited assumptions) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`31` unconditional `PROVED` + `1` conditional `PROVED GIVEN` = `32` mapped declarations, `0` custom axioms, `0` cited assumptions; Theorems A–D as stated kept in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, the wandering of the diagonal in Theorem A on `E/μ₆`, the arithmetic of `a` and `b`, the agreement through order five and separation at order six of the local graphs in (3) at repeated lifts once `n ≥ k`, the persistent coordinate minor (5) and rigidity of the graphs (7) behind Theorem B, Lemma 5.1 for the quotient by a finite linear group, and the arithmetic steps of Section 6. The identification of `E/μ₆` with `ℙ¹`, the cited results used in Section 4, and Theorems A–D as stated remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
