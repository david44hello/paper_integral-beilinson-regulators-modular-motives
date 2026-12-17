# Integral Beilinson regulators for tensor products of modular motives of level one — Lean 4

This folder proves in Lean 4 selected algebraic and analytic steps of the paper's proofs, under the hypotheses
stated with each result. The central one is the deduction of Section 7. Commuting Hecke operators give one
polynomial that kills the localization boundary at a prime and acts invertibly on the Betti realization. Cayley–Hamilton turns it into a correction that keeps every
regulator value, and the correction is repeated over the finitely many exceptional primes. Also proved are the
centrality step of Section 6, the cubical homotopy of Section 4, the finite Fourier transform of the divisor `β`,
the kernel identity (19) with absolute convergence, the local Hecke identity behind the Rankin–Selberg unfolding,
the residue of `Γ`, and the degree, twist and exponent bookkeeping of Sections 3–10.
Only Lean's three standard axioms are used. Statements with explicit premises prove implications and do not
establish those premises. Theorems A and B themselves concern motivic cohomology, Chow correspondences and the
Beilinson regulator. Lean's library has none of these, so Theorems A and B are not formalized here; where an
implication uses a geometric input, it appears as a direct hypothesis.

What each result says, and what it takes as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean with `elan`, then run in this folder:

```bash
lake build && lake env lean PrintAxioms.lean
```

Each line printed by the last command reads `... depends on axioms: [propext, Classical.choice, Quot.sound]`
or lists a subset of these three axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
