-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Defs
public import ModBeilinsonReg.Proofs.Analysis
public import ModBeilinsonReg.Proofs.Homotopy
public import ModBeilinsonReg.Proofs.Lattice
public import ModBeilinsonReg.Proofs.Global
public import ModBeilinsonReg.Proofs.Correction
public import ModBeilinsonReg.Proofs.Centrality
public import ModBeilinsonReg.Proofs.Bookkeeping
public import ModBeilinsonReg.Proofs.Separator
public import ModBeilinsonReg.Proofs.Eliminant
public import ModBeilinsonReg.Proofs.Boundary
public import ModBeilinsonReg.Proofs.Betti
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Paper statements for "Integral Beilinson regulators for tensor products of modular motives
of level one"

One declaration per formalized claim, named by the section, equation or theorem of the paper and
citing its place in the paper.

Theorems A and B concern Scholl's integral subspace of motivic cohomology (higher algebraic
K-theory with Adams weights), Chow correspondences on Kuga-Sato varieties, real Deligne cohomology
and the Beilinson regulator. These objects are not in Lean's library (checked: Mathlib v4.35.0 has
no algebraic K-theory of schemes, no Chow groups modulo rational equivalence, no motivic or
Deligne cohomology), so Theorems A and B are not formalized as statements about those objects.

The declarations below are the algebraic, arithmetic and analytic steps of their proofs. The
central one is the paper's deduction in Section 7: a polynomial in commuting Hecke operators that
kills the localization boundary at a prime and acts invertibly on the Betti realization, and the
passage from one prime to all primes. These are stated for arbitrary modules, algebras and maps;
the geometric inputs that the paper proves or cites (Lemma 3.1, the Frobenius identity (8), the
congruence (12) with Lemma 6.1, Deligne purity, the regulator property (5), and Scholl's
functoriality and characterization of integral classes) are explicit hypotheses, named in each
docstring. Lean proves that these hypotheses imply the conclusion and does not prove the
hypotheses.
-/

public section

namespace ModBeilinsonReg

open Polynomial

/-! ## I. The Hecke polynomial and the correction at one prime (Section 7) -/

/-- **(13)**: for every `s`, every `w` and every `q_1, ..., q_s`, there is a polynomial `R` in
`t_1, ..., t_s` with integer coefficients ("separate symmetry gives integer coefficients in the
`t_i`") whose value at `t_i = a_i + b_i` with `a_i b_i = q_i` is the product over the `2^s` root
choices of `w - (product of the chosen roots)`, in every commutative ring. -/
theorem eq13_root_product (s : ℕ) (w : ℤ) (q : Fin s → ℤ) :
    ∃ R : MvPolynomial (Fin s) ℤ, IsRootProductPoly s w q R :=
  eq13_root_product_proof s w q

/-- **(14), boundary action**: let `T_1, ..., T_s` be commuting operators (elements of a
commutative ring `𝒜` acting on `H`, the classes with `P_N x = x`), let `∂ : H → M` be the
boundary map (6) at `p`, and let a commutative ring `C` of special-fibre operators act on `M`.
Hypotheses: Lemma 3.1 with (12) gives `∂(T_i x) = (F_i + p^(d_i) F_i^(-1) + C_i) ∂x` with `F_i`
invertible; Lemma 6.1 gives `C_i^2 = 0`; (8) gives that the product of the `F_i` (absolute
Frobenius of the product) acts on `M` as `p^(n-1)`. Conclusion: `∂(R^(s+1) x) = 0` for the
polynomial `R` of (13) with `w = p^(n-1)`, `q_i = p^(d_i)`. -/
theorem eq14_boundary_annihilation {𝒜 H C M : Type} [CommRing 𝒜] [AddCommGroup H]
    [Module 𝒜 H] [CommRing C] [AddCommGroup M] [Module C M] {s : ℕ} (p n : ℕ) (d : Fin s → ℕ)
    (R : MvPolynomial (Fin s) ℤ)
    (hR : IsRootProductPoly s ((p : ℤ) ^ (n - 1)) (fun i => (p : ℤ) ^ d i) R)
    (T : Fin s → 𝒜) (bd : H →+ M) (F : Fin s → Cˣ) (Cerr : Fin s → C)
    (h31 : ∀ i x, bd (T i • x) = ((F i : C) + (p : C) ^ d i * ((F i)⁻¹ : Cˣ) + Cerr i) • bd x)
    (h61 : ∀ i, Cerr i * Cerr i = 0)
    (h8 : ∀ y : M, (∏ i, (F i : C)) • y = ((p : C) ^ (n - 1)) • y) :
    ∀ x : H, bd ((MvPolynomial.eval₂ (Int.castRingHom 𝒜) T R) ^ (s + 1) • x) = 0 :=
  eq14_boundary_annihilation_proof p n d R hR T bd F Cerr h31 h61 h8

/-- **Section 7, Betti action (scalar form)**: if `2(n-1) > D = Σ d_i` and `p > 1`, and each
`α_i` is a nonzero complex number with `|α_i|^2 = p^(d_i)` (so both roots `α_i`, `p^(d_i)/α_i`
have absolute value `p^(d_i/2)`), then `R(α_i + p^(d_i)/α_i) ≠ 0`: every root product on the
diagonal of `R` has absolute value `p^(D/2) ≠ p^(n-1)`. -/
theorem sec7_betti_value_ne_zero {s : ℕ} (p n : ℕ) (d : Fin s → ℕ) (hp : 1 < p)
    (hgap : ∑ i, d i < 2 * (n - 1)) (R : MvPolynomial (Fin s) ℤ)
    (hR : IsRootProductPoly s ((p : ℤ) ^ (n - 1)) (fun i => (p : ℤ) ^ d i) R)
    (α : Fin s → ℂ) (hα0 : ∀ i, α i ≠ 0) (hαabs : ∀ i, ‖α i‖ ^ 2 = (p : ℝ) ^ d i) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => α i + (p : ℂ) ^ d i / α i) R ≠ 0 :=
  sec7_betti_value_ne_zero_proof p n d hp hgap R hR α hα0 hαabs

/-- **Section 7, Betti action**: let commuting operators `T_i` (elements of a commutative
`ℚ`-algebra `𝒜`) act on the finite-dimensional Betti space `V` through `ρ`. Hypothesis (purity
[D, Theorem 1.6] with Lemma 6.1, or [M, §4], [D, Theorem 8.2]): every complex eigenvalue of
`ρ(T_i)` is `α + β` with `αβ = p^(d_i)` and `|α|^2 = |β|^2 = p^(d_i)`. If `2(n-1) > D` then `R`
(of (13)) acts invertibly on `V`. -/
theorem sec7_betti_invertible {𝒜 V : Type} [CommRing 𝒜] [Algebra ℚ 𝒜] [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] {s : ℕ} (p n : ℕ) (d : Fin s → ℕ) (hp : 1 < p)
    (hgap : ∑ i, d i < 2 * (n - 1)) (R : MvPolynomial (Fin s) ℤ)
    (hR : IsRootProductPoly s ((p : ℤ) ^ (n - 1)) (fun i => (p : ℤ) ^ d i) R)
    (ρ : 𝒜 →ₐ[ℚ] Module.End ℚ V) (T : Fin s → 𝒜)
    (hpure : ∀ i (z : ℂ), aeval z (ρ (T i)).charpoly = 0 →
      ∃ α β : ℂ, z = α + β ∧ α * β = (p : ℂ) ^ d i ∧
        ‖α‖ ^ 2 = (p : ℝ) ^ d i ∧ ‖β‖ ^ 2 = (p : ℝ) ^ d i) :
    IsUnit (ρ (MvPolynomial.eval₂ (Int.castRingHom 𝒜) T R)) :=
  sec7_betti_invertible_proof p n d hp hgap R hR ρ T hpure

/-- **(15), Cayley-Hamilton**: let `B` act invertibly on the finite-dimensional Betti space `V`
through `ρ`, and let `h` be the characteristic polynomial of `ρ(B)`. Then `h(0) ≠ 0`, the element
`A_p = 1 - h(B)/h(0)` (the unit `1` being `P_N`) acts as the identity on `V`, and `A_p` is a
polynomial in `B` without constant term, `A_p = B · Q(B)`. (If `V = 0` then `h = 1`.) -/
theorem eq15_cayley_hamilton {𝒜 V : Type} [CommRing 𝒜] [Algebra ℚ 𝒜] [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] (ρ : 𝒜 →ₐ[ℚ] Module.End ℚ V) (B : 𝒜)
    (hB : IsUnit (ρ B)) :
    (ρ B).charpoly.coeff 0 ≠ 0 ∧
      ρ (1 - algebraMap ℚ 𝒜 ((ρ B).charpoly.coeff 0)⁻¹ * aeval B (ρ B).charpoly) = 1 ∧
      ∃ Q : ℚ[X],
        1 - algebraMap ℚ 𝒜 ((ρ B).charpoly.coeff 0)⁻¹ * aeval B (ρ B).charpoly =
          B * aeval B Q :=
  eq15_cayley_hamilton_proof ρ B hB

/-- **Section 7, the correction at one prime** ((13), (14), the Betti action and (15)
together): under the hypotheses of (14) and of the Betti action, with `2(n-1) > D` and the
regulator property (5) ("a rational correspondence acting identically on the Betti summand acts
identically on its entire Deligne group"), there is a polynomial `A_p` in the `T_i` with rational
coefficients that acts as the identity on `V`, kills the boundary at `p` and keeps every
regulator value. -/
theorem sec7_single_prime_correction {𝒜 H V C M Del : Type} [CommRing 𝒜] [Algebra ℚ 𝒜]
    [AddCommGroup H] [Module 𝒜 H] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [CommRing C] [AddCommGroup M] [Module C M] [AddCommGroup Del] {s : ℕ} (p n : ℕ)
    (d : Fin s → ℕ) (hp : 1 < p) (hgap : ∑ i, d i < 2 * (n - 1)) (T : Fin s → 𝒜)
    (ρ : 𝒜 →ₐ[ℚ] Module.End ℚ V) (bd : H →+ M) (F : Fin s → Cˣ) (Cerr : Fin s → C)
    (h31 : ∀ i x, bd (T i • x) = ((F i : C) + (p : C) ^ d i * ((F i)⁻¹ : Cˣ) + Cerr i) • bd x)
    (h61 : ∀ i, Cerr i * Cerr i = 0)
    (h8 : ∀ y : M, (∏ i, (F i : C)) • y = ((p : C) ^ (n - 1)) • y)
    (hpure : ∀ i (z : ℂ), aeval z (ρ (T i)).charpoly = 0 →
      ∃ α β : ℂ, z = α + β ∧ α * β = (p : ℂ) ^ d i ∧
        ‖α‖ ^ 2 = (p : ℝ) ^ d i ∧ ‖β‖ ^ 2 = (p : ℝ) ^ d i)
    (reg : H →+ Del) (h5 : ∀ γ : 𝒜, ρ γ = 1 → ∀ x : H, reg (γ • x) = reg x) :
    ∃ Q : MvPolynomial (Fin s) ℚ,
      ρ (MvPolynomial.aeval T Q) = 1 ∧ (∀ x : H, bd (MvPolynomial.aeval T Q • x) = 0) ∧
        ∀ x : H, reg (MvPolynomial.aeval T Q • x) = reg x :=
  sec7_single_prime_correction_proof p n d hp hgap T ρ bd F Cerr h31 h61 h8 hpure reg h5

/-! ## II. From one prime to all primes: Theorem A and Theorem B (Sections 7 and 8) -/

/-- **Theorem A, (2), the deduction of Section 7 ("All primes")**: `H` is motivic cohomology
of `M_N`, `∂_p` a local obstruction at the prime `p` whose kernel is the local integral
subspace (the boundary (6) where there is a smooth model, e.g. the quotient by the local integral
subspace at the other primes; the zero map at non-primes), and `reg` the real regulator.
Hypotheses:
the integral classes are those with every `∂_p x = 0` ([S, Proposition 1.3.6]); each class is
integral away from finitely many primes (Section 3); the admissible operators (rational
correspondences acting as the identity on Betti cohomology) keep integrality at every prime where
it holds ([S, Theorem 1.1.6(i)]) and keep the regulator ((5)); at every prime some admissible
operator kills the boundary ((15) for `p ∤ N`, with Lemma 2.1 for `p | N`). Conclusion: the
regulator images of integral classes and of all classes coincide, also after composition with
any additive map `π` (e.g. projection to a summand); for extension of coefficients, apply the
same statement to the extended groups. -/
theorem thmA_all_primes {H Del Del' : Type} [AddCommGroup H] [AddCommGroup Del]
    [AddCommGroup Del'] (M : ℕ → Type) [∀ p, AddCommGroup (M p)] (bd : ∀ p, H →+ M p)
    (reg : H →+ Del) (Ops : Set (H →+ H))
    (hfin : ∀ x : H, {p : ℕ | p.Prime ∧ bd p x ≠ 0}.Finite)
    (hfunct : ∀ γ ∈ Ops, ∀ p (x : H), bd p x = 0 → bd p (γ x) = 0)
    (hreg : ∀ γ ∈ Ops, ∀ x : H, reg (γ x) = reg x)
    (hkill : ∀ p, p.Prime → ∃ γ ∈ Ops, ∀ x : H, bd p (γ x) = 0) (π : Del →+ Del') :
    reg '' {x : H | ∀ p, p.Prime → bd p x = 0} = Set.range reg ∧
      (π.comp reg) '' {x : H | ∀ p, p.Prime → bd p x = 0} = Set.range (π.comp reg) :=
  thmA_all_primes_proof M bd reg Ops hfin hfunct hreg hkill π

/-- **Theorem B, the deduction from Theorem A (Section 8)**: under the hypotheses of
`thmA_all_primes`, every rational class `ξ` (from [BC, Theorem 10.1], or from Sections 9-10)
has an integral class with the same projected regulator `π(reg ξ)`. -/
theorem thmB_from_thmA {H Del Del' : Type} [AddCommGroup H] [AddCommGroup Del]
    [AddCommGroup Del'] (M : ℕ → Type) [∀ p, AddCommGroup (M p)] (bd : ∀ p, H →+ M p)
    (reg : H →+ Del) (Ops : Set (H →+ H))
    (hfin : ∀ x : H, {p : ℕ | p.Prime ∧ bd p x ≠ 0}.Finite)
    (hfunct : ∀ γ ∈ Ops, ∀ p (x : H), bd p x = 0 → bd p (γ x) = 0)
    (hreg : ∀ γ ∈ Ops, ∀ x : H, reg (γ x) = reg x)
    (hkill : ∀ p, p.Prime → ∃ γ ∈ Ops, ∀ x : H, bd p (γ x) = 0) (π : Del →+ Del') (ξ : H) :
    ∃ x : H, (∀ p, p.Prime → bd p x = 0) ∧ π (reg x) = π (reg ξ) :=
  thmB_from_thmA_proof M bd reg Ops hfin hfunct hreg hkill π ξ

/-! ## III. Centrality and the Chow congruence (Section 6) -/

/-- **Section 6, Centrality, and (12)**: in the `ℚ`-algebra of correspondences on `W_0`, let
`Γ, Γ^t` be the Frobenius graph and its transpose and `c = p^d ≠ 0`. Hypotheses (11):
`Γ^t Γ = c = Γ Γ^t` and `Γ γ Γ^t = c γ` for every degree-zero correspondence `γ` over `F_p`
(the set `S`); (9) of Lemma 5.1: `sp(T) = P(Γ + Γ^t)P + C` with `C = PCP`, `P` an idempotent in
`S`, `C ∈ S`. Conclusions: `Γ` and `Γ^t` commute with every element of `S` (centrality); with
`F = PΓ^tP` and `G = c^(-1) PΓP`, `G` is the inverse of `F` on the summand (unit `P`), and
`sp(T) = F + c G + C` with `FC = CF`, which is (12) apart from `C^2 = 0` (Lemma 6.1). -/
theorem sec6_centrality_eq12 {𝒞 : Type} [Ring 𝒞] [Algebra ℚ 𝒞] (c : ℚ) (hc : c ≠ 0)
    (Γ Γt P spT Cerr : 𝒞) (S : Set 𝒞) (h11a : Γt * Γ = algebraMap ℚ 𝒞 c)
    (h11b : Γ * Γt = algebraMap ℚ 𝒞 c) (h11c : ∀ γ ∈ S, Γ * γ * Γt = c • γ) (hPS : P ∈ S)
    (hCS : Cerr ∈ S) (hPP : P * P = P) (h9 : spT = P * (Γ + Γt) * P + Cerr)
    (hCP : Cerr = P * Cerr * P) :
    (∀ γ ∈ S, Γ * γ = γ * Γ ∧ Γt * γ = γ * Γt) ∧
      (P * Γt * P) * (c⁻¹ • (P * Γ * P)) = P ∧ (c⁻¹ • (P * Γ * P)) * (P * Γt * P) = P ∧
      spT = P * Γt * P + c • (c⁻¹ • (P * Γ * P)) + Cerr ∧
      (P * Γt * P) * Cerr = Cerr * (P * Γt * P) :=
  sec6_centrality_eq12_proof c hc Γ Γt P spT Cerr S h11a h11b h11c hPS hCS hPP h9 hCP

/-- **Sections 6 and 9, parity**: for `k` even, `d = k + 1` is odd, so no cycle class (in even
degree `2c`) lies in degree `d` (Lemma 6.1); and `(-1)^k = 1` (the inversion count in Section 9,
for `h = k, l`). -/
theorem parity_facts (k : ℕ) (hk : Even k) :
    Odd (k + 1) ∧ (∀ c : ℕ, 2 * c ≠ k + 1) ∧ (-1 : ℤ) ^ k = 1 :=
  parity_facts_proof k hk

/-! ## IV. Frobenius on the obstruction (Sections 3 and 4) -/

/-- **Sections 3 and 4, degrees**: if `2(n-1) > D` then `q = 2n - D - 1 ≥ 2` (Section 3), and
with `r = 2n - D - 2`, `b = n - 1` one has `2b - r = D` (Section 4). -/
theorem sec3_sec4_degrees (D n : ℤ) (h : D < 2 * (n - 1)) :
    2 ≤ 2 * n - D - 1 ∧ 2 * (n - 1) - (2 * n - D - 2) = D :=
  sec3_sec4_degrees_proof D n h

/-- **Section 4, faces of the homotopy**: in characteristic `p`, the coordinate
`(1 - u) t + u t^p` of `h_r` satisfies `(1-u)t + ut^p - ε = (t - ε)((1 - u) + u (t - ε)^(p-1))`
for `ε = 0, 1`, and `ε^p = ε`. -/
theorem sec4_face_factorization {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (t u : R) :
    (1 - u) * t + u * t ^ p = t * ((1 - u) + u * t ^ (p - 1)) ∧
      (1 - u) * t + u * t ^ p - 1 = (t - 1) * ((1 - u) + u * (t - 1) ^ (p - 1)) ∧
      (0 : R) ^ p = 0 ∧ (1 : R) ^ p = 1 :=
  sec4_face_factorization_proof p t u

/-- **Section 4, the homotopy identity** `d H_r + H_(r-1) d = Φ_r^* - 1` with `H_r = (-1)^r h_r`,
from the face formulas `∂_i^ε h_r = h_(r-1) ∂_i^ε` (`i ≤ r`), `∂_(r+1)^0 h_r = 1`,
`∂_(r+1)^1 h_r = Φ_r^*`. Here `Z r` are the groups of admissible cycles on `A × □^r` before the
quotient by degenerate cycles (individual faces do not descend to that quotient; the alternating
differential and the homotopy do, as in Section 4), `face r i ε` the face maps and
`d = cubeD face`. -/
theorem sec4_cube_homotopy {Z : ℕ → Type} [∀ r, AddCommGroup (Z r)]
    (face : ∀ r, Fin (r + 1) → Bool → Z (r + 1) →+ Z r) (h : ∀ r, Z r →+ Z (r + 1))
    (Φ : ∀ r, Z r →+ Z r)
    (hface : ∀ r (i : Fin (r + 1)) (ε : Bool) (z : Z (r + 1)),
      face (r + 1) i.castSucc ε (h (r + 1) z) = h r (face r i ε z))
    (hlast0 : ∀ r (z : Z r), face r (Fin.last r) false (h r z) = z)
    (hlast1 : ∀ r (z : Z r), face r (Fin.last r) true (h r z) = Φ r z) :
    (∀ z : Z 0, cubeD face 0 (h 0 z) = Φ 0 z - z) ∧
      ∀ r (z : Z (r + 1)),
        cubeD face (r + 1) (((-1 : ℤ) ^ (r + 1)) • h (r + 1) z) +
          ((-1 : ℤ) ^ r) • h r (cubeD face r z) = Φ (r + 1) z - z :=
  sec4_cube_homotopy_proof face h Φ hface hlast0 hlast1

/-! ## V. The Rankin product (Section 8) -/

/-- **(16) and (3)**: with `D = k + l + 2`, `n = D - j`, `m = k + l - 2j`: the condition
`m > 0` of (3) is `2j < k + l` (abstract), and then `2(n-1) - D = m`,
`n - (D/2 + 1) = m/2 > 0`, so `2(n-1) > D` (the hypothesis of Theorem A). -/
theorem eq16_range (k l j : ℕ) :
    (0 < (k : ℤ) + l - 2 * j ↔ 2 * j < k + l) ∧
      (2 * j < k + l →
        2 * (((k : ℤ) + l + 2 - j) - 1) - ((k : ℤ) + l + 2) = (k : ℤ) + l - 2 * j ∧
          ((k : ℚ) + l + 2 - j) - (((k : ℚ) + l + 2) / 2 + 1) = ((k : ℚ) + l - 2 * j) / 2 ∧
          0 < ((k : ℚ) + l - 2 * j) / 2 ∧
          (k : ℤ) + l + 2 < 2 * (((k : ℤ) + l + 2 - j) - 1)) :=
  eq16_range_proof k l j

/-- **Section 8, self-products**: for `f = g` (so `k = l`) and `m = 2k - 2j > 0` with `j ≤ k`,
one has `j < k` and `n = 2k + 2 - j ≥ k + 3 > k + 2`. -/
theorem sec8_self_product (k j : ℕ) (hj : j ≤ k) (hm : 0 < (k : ℤ) + k - 2 * j) :
    j < k ∧ k + 3 ≤ k + k + 2 - j ∧ k + 2 < k + k + 2 - j :=
  sec8_self_product_proof k j hj hm

/-- **Section 8, the archimedean factor at `z = j + 1`**: with `0 ≤ j ≤ min(k, l)`, the first
factor `Γ(z)` is finite there (`Γ(j + 1) = j!`), the second factor `Γ(z - k - 1)` is evaluated at
the nonpositive integer `j - k` (a pole), and the reflection `z ↦ D + 1 - z` sends `j + 1` to
`n = D - j`. -/
theorem sec8_gamma_factor_at_j1 (k l j : ℕ) (hj : j ≤ min k l) :
    Complex.Gamma ((j : ℂ) + 1) = (j.factorial : ℂ) ∧ ((j : ℤ) + 1) - k - 1 ≤ 0 ∧
      ((k : ℤ) + l + 2) + 1 - (j + 1) = ((k : ℤ) + l + 2) - j :=
  sec8_gamma_factor_at_j1_proof k l j hj

/-- **Section 8, Hodge types**: for `k ≤ l` and `0 ≤ j ≤ k`, `n = D - j ≥ l + 2`, and exactly
one of the four first Hodge indices `0, k + 1, l + 1, D` (with multiplicity) is `≥ n`, so the
filtration `Fil^n` in (5) has dimension one. -/
theorem sec8_hodge_count (k l j : ℕ) (hkl : k ≤ l) (hj : j ≤ k) :
    l + 2 ≤ k + l + 2 - j ∧
      (({0, k + 1, l + 1, k + l + 2} : Multiset ℕ).filter (fun x => k + l + 2 - j ≤ x)).card =
        1 :=
  sec8_hodge_count_proof k l j hkl hj

/-- **Section 8, the Euler correction of [BC, Remark 10.3(1)]**: for `m > 0`,
`R_{f,g,N}(j+1) = Π_{p | N} (1 - p^m) ≠ 0` (no exception at `m = 2`). -/
theorem sec8_euler_factor_ne_zero (N m : ℕ) (hm : 0 < m) :
    ∏ p ∈ N.primeFactors, (1 - (p : ℤ) ^ m) ≠ 0 :=
  sec8_euler_factor_ne_zero_proof N m hm

/-- **Theorem B, the example**: for the square of Ramanujan's weight-twelve form
(`k = l = 10`), the admissible `j` (`0 ≤ j ≤ 10`, `m = 20 - 2j > 0`) give the derivatives at
`j + 1 = 1, ..., 10`: ten values. -/
theorem thmB_ramanujan_ten :
    ((Finset.range 11).filter (fun j : ℕ => j ≤ min 10 10 ∧ (0 : ℤ) < 10 + 10 - 2 * (j : ℤ))).image
      (· + 1) = Finset.Icc 1 10 :=
  thmB_ramanujan_ten_proof

/-! ## VI. The simultaneous class and the level-one integral (Sections 9 and 10) -/

/-- **Section 9, degrees and twists**: with `D = k+l+2`, `n = D-j`, `m = k+l-2j`, `a = k-j`,
`b = l-j`, `r = k+l-j`: `(m+1) + 2(j+1) = D+1`, `(m+1) + (j+1) = n`,
`(D + 2 - 4, n - 2) = (k + l, k + l - j)` in (18), `a + b = m`, `r = l + a`, `D - r - 2 = j`. -/
theorem sec9_degrees (k l j : ℕ) :
    ((k : ℤ) + l - 2 * j + 1) + 2 * ((j : ℤ) + 1) = ((k : ℤ) + l + 2) + 1 ∧
      ((k : ℤ) + l - 2 * j + 1) + ((j : ℤ) + 1) = (k : ℤ) + l + 2 - j ∧
      ((k : ℤ) + l + 2) + 2 - 4 = (k : ℤ) + l ∧ ((k : ℤ) + l + 2 - j) - 2 = (k : ℤ) + l - j ∧
      ((k : ℤ) - j) + ((l : ℤ) - j) = (k : ℤ) + l - 2 * j ∧
      (k : ℤ) + l - j = (l : ℤ) + ((k : ℤ) - j) ∧
      ((k : ℤ) + l + 2) - ((k : ℤ) + l - j) - 2 = j :=
  sec9_degrees_proof k l j

/-- **Section 9**: the divisor `β = N^2 [0] - Σ_v [v]` has degree zero. -/
theorem sec9_beta_degree_zero (N : ℕ) [NeZero N] :
    ∑ v : Fin 2 → ZMod N, betaDiv N v = 0 :=
  sec9_beta_degree_zero_proof N

/-- **Section 10, the finite Fourier transform of `β`**: in any marking `h ∈ GL_2(ℤ/N)`,
`Σ_v β(h^(-1) v) exp(2πi (c v_1 + d v_2)/N) = N^2 (1 - 1_{N | c, N | d})`. -/
theorem sec10_beta_fourier (N : ℕ) [NeZero N] (h : GL (Fin 2) (ZMod N)) (c d : ℤ) :
    ∑ v : Fin 2 → ZMod N,
        (betaDiv N (((h⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)).mulVec v) :
            ℂ) * ZMod.stdAddChar ((c : ZMod N) * v 0 + (d : ZMod N) * v 1) =
      (N : ℂ) ^ 2 * (1 - if ((N : ℤ) ∣ c ∧ (N : ℤ) ∣ d) then 1 else 0) :=
  sec10_beta_fourier_proof N h c d

/-- **(19)**: deleting the simultaneous multiples of `N` gives
`E_β^{b+1,a+1}(τ, h) = N^2 (1 - N^(-m-2)) E_w(τ, a+1)` with `m = a + b`, `w = b - a`, for `τ` in
the upper half-plane and `m > 0`. Both sums converge absolutely (exponent `m + 2 > 2`), which
is part of the statement. -/
theorem eq19_kernel (N a b : ℕ) (hN : 1 ≤ N) (hm : 0 < a + b) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun cd : Fin 2 → ℤ => ‖kernelSummand N a b τ cd‖) ∧
    Summable (fun cd : Fin 2 → ℤ => ‖eisSummandW ((b : ℤ) - a) (a + 1) τ cd‖) ∧
    ∑' cd : Fin 2 → ℤ, kernelSummand N a b τ cd =
      (N : ℂ) ^ 2 * (1 - ((N : ℂ) ^ (a + b + 2))⁻¹) * eisensteinW ((b : ℤ) - a) (a + 1) τ :=
  eq19_kernel_proof N a b hN hm τ hτ

/-- **Section 10, the local identity**: with `A_(p^e)`, `B_(p^e)` the geometric sums in the Hecke
roots `α_1 α_2 = p^(k+1)`, `β_1 β_2 = p^(l+1)` (repeated roots allowed),
`Σ_e A_(p^e) B_(p^e) T^e = (1 - p^D T^2) / Π_{i,h} (1 - α_i β_h T)` with `D = k + l + 2`, as an
identity of formal power series (denominators cleared). -/
theorem sec10_local_hecke_identity {A : Type} [CommRing A] (p : A) (k l : ℕ)
    (α₁ α₂ β₁ β₂ : A) (hα : α₁ * α₂ = p ^ (k + 1)) (hβ : β₁ * β₂ = p ^ (l + 1)) :
    PowerSeries.mk (fun e => geomCoeff α₁ α₂ e * geomCoeff β₁ β₂ e) *
        ((1 - (α₁ * β₁) • PowerSeries.X) * (1 - (α₁ * β₂) • PowerSeries.X) *
          (1 - (α₂ * β₁) • PowerSeries.X) * (1 - (α₂ * β₂) • PowerSeries.X)) =
      1 - (p ^ (k + l + 2)) • PowerSeries.X ^ 2 :=
  sec10_local_hecke_identity_proof p k l α₁ α₂ β₁ β₂ hα hβ

/-- **Section 10, exponents**: with `a = k-j`, `b = l-j`, `w = b-a`, `m = k+l-2j`, `n = D-j`:
the reflection `u ↦ 1 - w - u` sends `a + 1` to `-b`; `z = u + l + 1` is `j + 1` at `u = -b` and
`n` at `u = a + 1`; `u + w = -a` at `u = -b`; `w + 2(a+1) = m + 2` in (19); the exponent in (22)
is `j + a + 1 + b - j - 1 = m`, which is even for `k, l` even; and `i^D = ±1`. -/
theorem sec10_exponents (k l j : ℕ) (hk : Even k) (hl : Even l) :
    1 - (((l : ℤ) - j) - ((k : ℤ) - j)) - (((k : ℤ) - j) + 1) = -((l : ℤ) - j) ∧
      -((l : ℤ) - j) + l + 1 = (j : ℤ) + 1 ∧
      (((k : ℤ) - j) + 1) + l + 1 = (k : ℤ) + l + 2 - j ∧
      -((l : ℤ) - j) + (((l : ℤ) - j) - ((k : ℤ) - j)) = -((k : ℤ) - j) ∧
      (((l : ℤ) - j) - ((k : ℤ) - j)) + 2 * (((k : ℤ) - j) + 1) = ((k : ℤ) + l - 2 * j) + 2 ∧
      (j : ℤ) + ((k : ℤ) - j) + 1 + ((l : ℤ) - j) - j - 1 = (k : ℤ) + l - 2 * j ∧
      Even ((k : ℤ) + l - 2 * j) ∧
      (Complex.I ^ (k + l + 2) = 1 ∨ Complex.I ^ (k + l + 2) = -1) :=
  sec10_exponents_proof k l j hk hl

/-- **Section 10, the case `w = 0`**: the additional terms `1/(u-1) - 1/u` are invariant under
the reflection `u ↦ 1 - u`. -/
theorem sec10_w0_terms (u : ℂ) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    1 / ((1 - u) - 1) - 1 / (1 - u) = 1 / (u - 1) - 1 / u :=
  sec10_w0_terms_proof u hu0 hu1

/-- **Section 10, (22), the residue**: `Γ(s)` has a simple pole at `s = -a` with residue
`(-1)^a / a!`, i.e. `(s + a) Γ(s) → (-1)^a / a!` as `s → -a`; and `Γ(z) → j!` as `z → j + 1`. -/
theorem sec10_gamma_residue (a j : ℕ) :
    Filter.Tendsto (fun s : ℂ => (s + a) * Complex.Gamma s) (nhdsWithin (-(a : ℂ)) {-(a : ℂ)}ᶜ)
        (nhds ((-1 : ℂ) ^ a / (a.factorial : ℂ))) ∧
      Filter.Tendsto Complex.Gamma (nhds ((j : ℂ) + 1)) (nhds (j.factorial : ℂ)) :=
  sec10_gamma_residue_proof a j

end ModBeilinsonReg
