-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Defs

/-! Separation of the boundary scalar from all Betti root products. -/

namespace ModBeilinsonReg

variable {s : ℕ}

private theorem root_product_ne (p m : ℕ) (d : Fin s → ℕ)
    (hp : 1 < p) (hgap : (∑ i, d i) < 2 * m)
    (z : Fin s → ℂ) (hz : ∀ i, ‖z i‖ ^ 2 = (p : ℝ) ^ d i) :
    (p : ℂ) ^ m ≠ ∏ i, z i := by
  intro heq
  have hlt : (p : ℝ) ^ (∑ i, d i) < (p : ℝ) ^ (2 * m) :=
    pow_lt_pow_right₀ (by exact_mod_cast hp) hgap
  apply hlt.ne
  calc
    (p : ℝ) ^ (∑ i, d i) = ∏ i, ‖z i‖ ^ 2 := by
      simp_rw [hz, Finset.prod_pow_eq_pow_sum]
    _ = ‖∏ i, z i‖ ^ 2 := by rw [Finset.prod_pow, Complex.norm_prod]
    _ = (p : ℝ) ^ (2 * m) := by
      rw [← heq, Complex.norm_pow, Complex.norm_natCast, ← pow_mul, Nat.mul_comm]

/-- The absolute-value gap excludes each of the root products in (13). -/
public theorem betti_separation (p n : ℕ) (d : Fin s → ℕ) (hp : 1 < p)
    (hgap : ∑ i, d i < 2 * (n - 1)) (R : MvPolynomial (Fin s) ℤ)
    (hR : IsRootProductPoly s ((p : ℤ) ^ (n - 1)) (fun i => (p : ℤ) ^ d i) R)
    (a b : Fin s → ℂ) (hab : ∀ i, a i * b i = (p : ℂ) ^ d i)
    (ha : ∀ i, ‖a i‖ ^ 2 = (p : ℝ) ^ d i) (hb : ∀ i, ‖b i‖ ^ 2 = (p : ℝ) ^ d i) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => a i + b i) R ≠ 0 := by
  rw [hR ℂ a b (by simpa using hab)]
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  apply sub_ne_zero.mpr
  simp only [Int.cast_pow, Int.cast_natCast]
  apply root_product_ne p (n - 1) d hp hgap
  intro i
  split
  · exact ha i
  · exact hb i

public theorem sec7_betti_value_ne_zero_proof {s : ℕ} (p n : ℕ) (d : Fin s → ℕ) (hp : 1 < p)
    (hgap : ∑ i, d i < 2 * (n - 1)) (R : MvPolynomial (Fin s) ℤ)
    (hR : IsRootProductPoly s ((p : ℤ) ^ (n - 1)) (fun i => (p : ℤ) ^ d i) R)
    (α : Fin s → ℂ) (hα0 : ∀ i, α i ≠ 0) (hαabs : ∀ i, ‖α i‖ ^ 2 = (p : ℝ) ^ d i) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => α i + (p : ℂ) ^ d i / α i) R ≠ 0 := by
  refine betti_separation p n d hp hgap R hR α (fun i => (p : ℂ) ^ d i / α i) ?_ hαabs ?_
  · intro i
    rw [mul_div_cancel₀ _ (hα0 i)]
  · intro i
    rw [norm_div, div_pow, Complex.norm_pow, Complex.norm_natCast, hαabs, sq,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero))]

end ModBeilinsonReg
