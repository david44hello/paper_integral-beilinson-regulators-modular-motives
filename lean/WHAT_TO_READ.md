# What to read

This folder proves in Lean 4 selected algebraic and analytic steps of the paper *Integral Beilinson regulators
for tensor products of modular motives of level one*, under the hypotheses stated with each result. Each result is listed with its place in the paper in
[CLAIM_MAP.tsv](CLAIM_MAP.tsv). The statements are in `ModBeilinsonReg/Paper/Statements.lean`; the definitions
they use (the root-product property of the polynomial `R` in (13), the divisor `β`, the geometric sums of
Hecke roots, the Eisenstein summands and the cubical differential) are in `ModBeilinsonReg/Defs.lean`.

## What is proved

Every declaration in `Paper/Statements.lean` is proved. Only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) are used. Statements with explicit premises prove implications and do not
establish those premises.

- **The Hecke polynomial (13).** For all `s`, `w` and `q_1, …, q_s` there is a polynomial `R` in `t_1, …, t_s`
  with integer coefficients whose value at `t_i = a_i + b_i`, `a_i b_i = q_i`, is the product over the `2^s`
  root choices of `w − (product of the chosen roots)`, in every commutative ring.
- **The boundary (14).** Take `R` as in (13) with `w = p^{n−1}` and `q_i = p^{d_i}`. If commuting operators
  `T_i` satisfy `∂(T_i x) = (F_i + p^{d_i} F_i^{-1} + C_i) ∂x`, where the special-fibre operators `F_i`, `C_i`
  lie in a commutative ring acting on the target of `∂`, `F_i` is invertible, `C_i² = 0` and `∏ F_i` acts as
  `p^{n−1}` on that target, then `∂(R(T)^{s+1} x) = 0`.
- **The Betti action (Section 7).** With `R` as above, `p > 1` and `2(n−1) > D = Σ d_i`:
  `R(α_i + p^{d_i}/α_i) ≠ 0` whenever `α_i ≠ 0` and `|α_i|² = p^{d_i}`; and `R(T)` acts invertibly on a
  finite-dimensional rational Betti space when the `T_i` commute and every complex eigenvalue of each `T_i` is
  `α + β` with `αβ = p^{d_i}` and `|α|² = |β|² = p^{d_i}`.
- **The correction (15) and one prime.** For `B` invertible on the Betti space with characteristic polynomial
  `h`, `A_p = 1 − h(B)/h(0)` acts as the identity there and is `B` times a polynomial in `B`. Together, under the
  hypotheses of (14) and of the Betti action, and assuming the regulator property (5) (an operator acting as the
  identity on the Betti space keeps every regulator value): a rational polynomial in the `T_i` acts as the
  identity on Betti cohomology, kills the boundary at `p`, and keeps every regulator value.
- **All primes (Theorem A's deduction) and Theorem B's deduction.** If every class is integral away from
  finitely many primes and, at every prime, some regulator-preserving operator that keeps integrality kills the
  local obstruction, then integral classes and all classes have the same regulator image, also after any
  additive map such as a projection. Every class then has an integral class with the same projected regulator.
- **Centrality (Section 6).** From (11), the Frobenius graph and its transpose commute with every degree-zero
  correspondence over `F_p`; with (9), `F = PΓ^tP` is invertible on the summand and
  `sp(T) = F + p^d F^{-1} + C` with `FC = CF`, which is (12) apart from `C² = 0`.
- **The cubical homotopy (Section 4).** The face formulas imply `dH_r + H_{r−1}d = Φ_r^* − 1` with
  `H_r = (−1)^r h_r`; in characteristic `p`, the face factorization of `(1−u)t + ut^p − ε` for `ε = 0, 1`.
- **The Rankin product and the level-one integral (Sections 8–10).** The ranges and degrees (3), (16) and
  (18); the self-product bounds; the Hodge-index count (exactly one of `0, k+1, l+1, D` is at least `n`); the
  nonvanishing of the explicit integer product `∏_{p|N}(1 − p^m)` (its identification with the Euler correction is
  [BC, Remark 10.3(1)]); the ten admissible derivative indices `j + 1 = 1, …, 10` for the square of Ramanujan's form; the degree of `β` and its finite Fourier transform in every
  marking; (19) with absolute convergence of both sums; the local identity
  `Σ_e A_{p^e} B_{p^e} T^e = (1 − p^D T²) / ∏ (1 − α_i β_h T)`; the residue `(−1)^a/a!` of `Γ` at `−a` and
  `Γ(j+1) = j!`; and the exponent bookkeeping of (20)–(22).

## What each implication takes as given

These are direct hypotheses of the Lean statements. Lean proves that they imply the conclusion; it does not
prove them. In [CLAIM_MAP.tsv](CLAIM_MAP.tsv), `PROVED` can be an implication whose hypotheses include results
proved in this paper; `PROVED GIVEN` additionally names the cited inputs among its hypotheses.

- **Inputs from cited results.** These hypotheses are specializations, made in the paper, of cited theorems:
  the Frobenius identity (8) on the target of the boundary, from [So, §8.1, Proposition 8] (in
  `eq14_boundary_annihilation`, `sec7_single_prime_correction`); the eigenvalue condition on the Hecke
  operators, from Frobenius purity [D, Theorem 1.6] through the paper's identification of the Hecke eigenvalues
  (or [M, §4], [D, Theorem 8.2]) (in `sec7_betti_invertible`, `sec7_single_prime_correction`); the regulator
  property (5), from the compatibilities [G2, §§4, 8], [DS, §§1.3, 2.6, 3.3] (in `sec7_single_prime_correction`);
  and Scholl's functoriality and characterization of integral classes [S, Theorem 1.1.6(i), Proposition 1.3.6]
  (in `thmA_all_primes`, `thmB_from_thmA`).
- **The paper's own geometric results.** Lemma 3.1, the congruence (12) with Lemma 6.1, the identities (11),
  Lemma 5.1, the face formulas of Section 4, the finiteness of exceptional primes (Section 3) and Lemma 2.1 for
  primes dividing the level are proved in the paper for Chow correspondences, motivic cohomology and
  Kuga–Sato varieties. Where a Lean statement uses one of them, it is a hypothesis, named in its docstring.

## Where the Lean statements are explicit or general

- The Section 7 statements hold for arbitrary commutative operator algebras, modules and additive maps; the
  paper's objects are one instance. The Frobenius hypothesis of (14) is required only on the target of the
  boundary map, as in (8).
- The Betti invertibility is proved without triangularization: a non-invertible element of the
  finite-dimensional image algebra is sent to zero by a complex character, and character values of each `T_i`
  are roots of its characteristic polynomial by Cayley–Hamilton.
- The local identity of Section 10 is an identity of formal power series over any commutative ring, with the
  geometric sums of the Hecke roots in place of the normalized coefficients; repeated roots are allowed.
- (19) is proved for every `N ≥ 1` and every `a, b` with `a + b > 0`.

## What is not formalized

Theorems A and B are not formalized. They concern Scholl's integral subspace of motivic cohomology (higher
algebraic K-theory with Adams weights), Chow correspondences on Kuga–Sato varieties, real Deligne cohomology and
the Beilinson regulator; Lean's library has no algebraic K-theory of schemes, no Chow groups modulo rational
equivalence and no motivic or Deligne cohomology, so these objects and the geometric lemmas about them (Lemmas
2.1, 3.1, 5.1, 6.1 and the identities (8), (11)) are not formalized here. The Rankin–Selberg unfolding (21) and
the functional equation of the real-analytic Eisenstein series in Section 10 are not formalized either; their
local identity, the residue of `Γ` and the exponent bookkeeping are.

## How the release was checked

The checks below ran on a tree whose Lean sources, Lake files and comparator inputs are identical, by hash, to
this release's; only this guide, the claim map and the folder README changed afterwards.

- We built the library from an empty project build directory with Lean and Mathlib 4.35.0, with the command in
  [README.md](README.md). All 27 statements matched the comparison targets. The axiom reports listed only the
  three standard Lean axioms or a subset of them: 23 results use `propext`, `Classical.choice` and `Quot.sound`,
  three use only `propext` and `Quot.sound`, and `sec9_degrees` uses only `propext`.
- Lean's kernel replayed the 14 modules containing declarations; the remaining module only imports other modules.
- The full library export contained all 149 requested declarations and 53,121 declaration records including
  dependencies. All seven checker runs on this export passed: Lean's default and paranoid kernels, Lean4Lean, the
  NanoDa bundled with `lake comparator`, NanoDa 0.4.32, con-leche and con-ron. The two NanoDa runs use versions
  of the same checker.
- Both standard and paranoid `lake comparator` checks passed on all 27 targets with standalone NanoDa 0.4.32
  selected as described in `../comparator/README.md`; the paranoid check also ran the bundled NanoDa. The
  comparison checks agreement with the stated Lean types; the hypotheses of each implication remain inputs.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
