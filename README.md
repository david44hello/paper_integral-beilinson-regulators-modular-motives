# Integrality Costs Nothing in Beilinson's Conjecture for Level-One Modular Forms

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Integrality Costs Nothing in Beilinson's Conjecture for Level-One Modular Forms*.

## Summary

For every tensor product of level-one cuspidal modular motives, in every weight strictly to the right of the central boundary, we prove that the image of the Beilinson regulator is unchanged when motivic cohomology is restricted to classes integral at every finite prime. Here integrality is in the sense of Scholl, with rational coefficients. The statement includes arbitrary tensor length and all realization summands cut out by algebraic correspondences. We do not assume Chow projectors onto individual eigenforms, the standard conjectures, or the Tate or Parshin conjectures.

As an application, let `f` and `g` be normalized cuspidal eigenforms of level one and weights `k + 2` and `l + 2`. For every integer `0 ≤ j ≤ min(k, l)` with `2j < k + l`, we construct an integral motivic class whose projected regulator generates the Beilinson line for the leading term of the Rankin–Selberg `L`-function at `j + 1`. This proves the integral existence part of Beilinson's conjecture throughout this range, including self-products. The key is a polynomial in Hecke correspondences which annihilates the localization boundary at a prescribed prime and acts invertibly on the entire parabolic realization. A change of auxiliary level makes the construction work at every prime.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/integral_beilinson_regulators_modular_motives_v1.pdf` | Frozen `v1` manuscript PDF (14 pages) |
| `paper/integral_beilinson_regulators_modular_motives.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`ModBeilinsonReg`, `22` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `27` mapped declarations across `16` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`22` unconditional `PROVED` + `5` conditional `PROVED GIVEN` = `27` mapped declarations, `0` custom axioms; geometric Theorems A and B kept in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and check with `lake comparator` using `nanoda 0.4.32` the algebraic core of the proofs of Theorems A and B: a power of the Hecke polynomial that kills the localization boundary at a prime and acts invertibly on the Betti realization, the Cayley–Hamilton correction that keeps every regulator value, and its repetition over the finitely many exceptional primes, together with the centrality step of Section 6, the cubical homotopy of Section 4, the kernel identity (19), the local Hecke identity, the `Γ` residue, and degree/twist bookkeeping. The geometric inputs on motivic cohomology and Chow correspondences, regulator compatibility, and specializations of cited results of Soulé, Deligne, and Scholl enter as explicit hypotheses; geometric Theorems A and B themselves remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
