-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Definitions for "Integral Beilinson regulators for tensor products of modular motives of
level one"

The few named objects the statements use. Everything else is written out in the statements
themselves.
-/

@[expose] public section

namespace ModBeilinsonReg

/-- The polynomial `R` of (13): for every commutative ring and every factorization
`t_i = a_i + b_i` with `a_i b_i = q_i` (the two roots of `U_i^2 - t_i U_i + q_i`), the value of
`R` at `(t_i)` is the product, over the `2^s` choices of one root per factor, of
`w - (product of the chosen roots)`. In the paper `w = p^(n-1)` and `q_i = p^(d_i)`. -/
def IsRootProductPoly (s : ℕ) (w : ℤ) (q : Fin s → ℤ) (R : MvPolynomial (Fin s) ℤ) : Prop :=
  ∀ (A : Type) [CommRing A] (a b : Fin s → A), (∀ i, a i * b i = (q i : A)) →
    MvPolynomial.eval₂ (Int.castRingHom A) (fun i => a i + b i) R =
      ∏ e : Fin s → Bool, ((w : A) - ∏ i, if e i then a i else b i)

/-- The degree-zero divisor `β = N^2 [0] - Σ_v [v]` on `(ℤ/N)^2` of Section 9, as the function
giving the multiplicity of each point `v`. -/
def betaDiv (N : ℕ) (v : Fin 2 → ZMod N) : ℤ :=
  (if v = 0 then (N : ℤ) ^ 2 else 0) - 1

/-- The geometric-sum expression `Σ_{i=0}^{e} x^i y^(e-i)` of Section 10: the normalized
Fourier coefficient at `p^e` of a level-one eigenform whose two Hecke roots at `p` are `x, y`. -/
def geomCoeff {A : Type} [CommRing A] (x y : A) (e : ℕ) : A :=
  ∑ i ∈ Finset.range (e + 1), x ^ i * y ^ (e - i)

/-- The summand `(cτ + d)^(-w) |cτ + d|^(-2u)` of `E_w(τ, u)` in Section 10, at the integer pair
`(c, d) = (cd 0, cd 1)`; the pair `(0, 0)` is excluded (value `0`). -/
noncomputable def eisSummandW (w : ℤ) (u : ℕ) (τ : ℂ) (cd : Fin 2 → ℤ) : ℂ :=
  if cd = 0 then 0
  else ((cd 0 : ℂ) * τ + cd 1) ^ (-w) * ((Complex.normSq ((cd 0 : ℂ) * τ + cd 1) : ℂ) ^ u)⁻¹

/-- `E_w(τ, u) = Σ_{(c,d) ≠ (0,0)} (cτ + d)^(-w) |cτ + d|^(-2u)` of Section 10, at integer `u`. -/
noncomputable def eisensteinW (w : ℤ) (u : ℕ) (τ : ℂ) : ℂ :=
  ∑' cd : Fin 2 → ℤ, eisSummandW w u τ cd

/-- The summand of the kernel `E_β^{b+1,a+1}(τ, h)` of Section 10: the finite Fourier transform
`N^2 (1 - 1_{N | c, N | d})` of `β` (first display of Section 10) times
`(cτ + d)^(-(b+1)) (c τ̄ + d)^(-(a+1))`; the pair `(0, 0)` is excluded (value `0`). -/
noncomputable def kernelSummand (N a b : ℕ) (τ : ℂ) (cd : Fin 2 → ℤ) : ℂ :=
  if cd = 0 then 0
  else (N : ℂ) ^ 2 * (1 - if ((N : ℤ) ∣ cd 0 ∧ (N : ℤ) ∣ cd 1) then 1 else 0) *
    (((cd 0 : ℂ) * τ + cd 1) ^ (b + 1))⁻¹ *
    (((cd 0 : ℂ) * (starRingEnd ℂ) τ + cd 1) ^ (a + 1))⁻¹

/-- The cubical differential `d = Σ_i (-1)^(i-1) (∂_i^1 - ∂_i^0)` of Section 4 (faces indexed
from `0`, so the sign is `(-1)^i`); `face r i ε` is the restriction of a cycle on `A × □^(r+1)`
to the face `t_i = ε` (`ε = true` for `1`, `false` for `0`). -/
def cubeD {Z : ℕ → Type} [∀ r, AddCommGroup (Z r)]
    (face : ∀ r, Fin (r + 1) → Bool → Z (r + 1) →+ Z r) (r : ℕ) : Z (r + 1) →+ Z r :=
  ∑ i : Fin (r + 1), ((-1 : ℤ) ^ (i : ℕ)) • (face r i true - face r i false)

end ModBeilinsonReg
