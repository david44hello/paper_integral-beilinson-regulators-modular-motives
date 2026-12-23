# Integrality Costs Nothing in Beilinson's Conjecture for Level-One Modular Forms

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/LSZRX.TJEOG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25569092  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25323085  
**Hexagon:** https://hexagonmath.org/2612.04121  

## Summary

For every tensor product of level-one cuspidal modular motives, in every weight strictly to the right of the central boundary, we prove that the image of the Beilinson regulator is unchanged when motivic cohomology is restricted to classes integral at every finite prime. Here integrality is in the sense of Scholl, with rational coefficients. The statement includes arbitrary tensor length and all realization summands cut out by algebraic correspondences. We do not assume Chow projectors onto individual eigenforms, the standard conjectures or the Tate or Parshin conjectures. As an application, let f and g be normalized cuspidal eigenforms of level one and weights k+2 and l+2. For every integer 0 ≤ j ≤ min(k,l) with 2j < k+l, we construct an integral motivic class whose projected regulator generates the Beilinson line for the leading term of the Rankin–Selberg L-function at j+1. This proves the integral existence part of Beilinson's conjecture throughout this range, including self-products. The key is a polynomial in Hecke correspondences which annihilates the localization boundary at a prescribed prime and acts invertibly on the entire parabolic realization. A change of auxiliary level makes the construction work at every prime.

## Repository Contents

- `paper/integral_beilinson_regulators_modular_motives_v2.pdf` — Frozen `v2` manuscript PDF (14 pages).
- `paper/integral_beilinson_regulators_modular_motives_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_integral-beilinson-regulators-modular-motives/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_integral-beilinson-regulators-modular-motives/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_integral-beilinson-regulators-modular-motives/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 20 of 27 checked statements are proved unconditionally (the integer root-product polynomial 13, scalar Betti nonvanishing and Cayley–Hamilton correction 15 in Section 7, parity and degree bounds in Sections 3, 4, 6, and 9, face factorization in Section 4, range, self-product, Gamma-factor, Hodge-count, Euler-factor, and ten-value Ramanujan checks in Section 8, and divisor-degree, finite-Fourier, kernel 19, local-Hecke, exponent, weight-zero, and Gamma-residue steps in Sections 9 and 10), and 7 (cubical homotopy in Section 4, centrality and display 12 in Section 6, boundary annihilation 14, Betti invertibility, and single-prime correction in Section 7, the all-primes regulator deduction of Theorem A, and the deduction of Theorem B from Theorem A in Section 8) are proved from cited Frobenius, purity, regulator, and integrality results from Soule, 1985, Deligne, 1974, Scholl, 1990 and 2000, Gillet, 1981, Deninger and Scholl, 1991, and Brunault and Chida, 2016 together with unformalized geometric inputs of this paper including finiteness of each class's exceptional primes in Section 3, the cubical face identities in Section 4, and the correspondence identities of Lemmas 2.1, 3.1, 5.1, and 6.1 and displays 9 and 11, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Full Theorems A and B, Lemmas 2.1, 3.1, 5.1, and 6.1, Kuga–Sato varieties, motivic cohomology, Deligne cohomology, Beilinson regulators, and Rankin–Selberg L-functions are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:04:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981319** (`2026-12-23 15:19:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
