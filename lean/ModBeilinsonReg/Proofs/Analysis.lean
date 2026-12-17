-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-! Finite Fourier transform, Eisenstein kernel, local Hecke identity, Gamma residue (Sections 9-10). -/

namespace ModBeilinsonReg
open Polynomial

/-! ### The finite Fourier transform of `β` -/

/-- One-variable character sum: `Σ_x ψ(c x) = N · 1_{N | c}`. -/
theorem sum_stdAddChar_intCast_mul (N : ℕ) [NeZero N] (c : ℤ) :
    ∑ x : ZMod N, ZMod.stdAddChar ((c : ZMod N) * x) =
      if (N : ℤ) ∣ c then (N : ℂ) else 0 := by
  simp_rw [mul_comm (c : ZMod N)]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
  by_cases hc : (N : ℤ) ∣ c <;> simp [hc, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- `h⁻¹ v = 0` iff `v = 0`, for `h ∈ GL_2(ℤ/N)`. -/
theorem GL_inv_mulVec_eq_zero_iff (N : ℕ) (h : GL (Fin 2) (ZMod N))
    (v : Fin 2 → ZMod N) :
    ((h⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)).mulVec v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hh := congrArg (((h : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)).mulVec) hv
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hh
  · rintro rfl
    exact Matrix.mulVec_zero _

/-- The two-variable character sum `Σ_v ψ(c v_1 + d v_2) = N · 1_{N | c} · N · 1_{N | d}`. -/
theorem sum_stdAddChar_pair (N : ℕ) [NeZero N] (c d : ℤ) :
    ∑ v : Fin 2 → ZMod N, ZMod.stdAddChar ((c : ZMod N) * v 0 + (d : ZMod N) * v 1) =
      (if (N : ℤ) ∣ c then (N : ℂ) else 0) * (if (N : ℤ) ∣ d then (N : ℂ) else 0) := by
  have hsplit : ∀ v : Fin 2 → ZMod N,
      ZMod.stdAddChar ((c : ZMod N) * v 0 + (d : ZMod N) * v 1) =
        ∏ i : Fin 2, ZMod.stdAddChar (![(c : ZMod N), (d : ZMod N)] i * v i) := by
    intro v
    rw [Fin.prod_univ_two, AddChar.map_add_eq_mul]
    rfl
  simp_rw [hsplit]
  rw [← Fintype.prod_sum (fun (i : Fin 2) (x : ZMod N) =>
    ZMod.stdAddChar (![(c : ZMod N), (d : ZMod N)] i * x)), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sum_stdAddChar_intCast_mul]

/-- **Section 10, the finite Fourier transform of `β`**: in any marking `h ∈ GL_2(ℤ/N)`,
`Σ_v β(h^(-1) v) exp(2πi (c v_1 + d v_2)/N) = N^2 (1 - 1_{N | c, N | d})`. -/
public theorem sec10_beta_fourier_proof (N : ℕ) [NeZero N] (h : GL (Fin 2) (ZMod N)) (c d : ℤ) :
    ∑ v : Fin 2 → ZMod N,
        (betaDiv N (((h⁻¹ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)).mulVec v) :
            ℂ) * ZMod.stdAddChar ((c : ZMod N) * v 0 + (d : ZMod N) * v 1) =
      (N : ℂ) ^ 2 * (1 - if ((N : ℤ) ∣ c ∧ (N : ℤ) ∣ d) then 1 else 0) := by
  simp only [betaDiv, GL_inv_mulVec_eq_zero_iff]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply, mul_zero, add_zero,
    AddChar.map_zero_eq_one, mul_one]
  rw [sum_stdAddChar_pair]
  by_cases hc : (N : ℤ) ∣ c <;> by_cases hd : (N : ℤ) ∣ d <;> simp [hc, hd]
  ring

/-! ### The local Hecke identity -/

/-- `G(e+1) = x G(e) + y^(e+1)` for `G(e) = Σ_{i ≤ e} x^i y^(e-i)`. -/
theorem geomCoeff_succ {A : Type} [CommRing A] (x y : A) (e : ℕ) :
    geomCoeff x y (e + 1) = x * geomCoeff x y e + y ^ (e + 1) := by
  unfold geomCoeff
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right]
    ring
  · simp

/-- The two-term recurrence `G(e+2) = (x + y) G(e+1) - x y G(e)`. -/
theorem geomCoeff_rec {A : Type} [CommRing A] (x y : A) (e : ℕ) :
    geomCoeff x y (e + 2) = (x + y) * geomCoeff x y (e + 1) - x * y * geomCoeff x y e := by
  show geomCoeff x y (e + 1 + 1) = _
  rw [geomCoeff_succ x y (e + 1), geomCoeff_succ x y e]
  ring

/-- The four-term recurrence satisfied by the product `G_α(e) G_β(e)`, with the coefficients
the elementary symmetric functions of the four products `α_i β_h`. -/
theorem geomCoeff_prod_rec {A : Type} [CommRing A] (a b c d : A) (m : ℕ) :
    geomCoeff a b (m + 4) * geomCoeff c d (m + 4)
      - (a * c + a * d + b * c + b * d) * (geomCoeff a b (m + 3) * geomCoeff c d (m + 3))
      + (a * c * (a * d) + a * c * (b * c) + a * c * (b * d) + a * d * (b * c)
          + a * d * (b * d) + b * c * (b * d)) * (geomCoeff a b (m + 2) * geomCoeff c d (m + 2))
      - (a * c * (a * d) * (b * c) + a * c * (a * d) * (b * d) + a * c * (b * c) * (b * d)
          + a * d * (b * c) * (b * d)) * (geomCoeff a b (m + 1) * geomCoeff c d (m + 1))
      + (a * c * (a * d) * (b * c) * (b * d)) * (geomCoeff a b m * geomCoeff c d m) = 0 := by
  have hx4 : geomCoeff a b (m + 4) =
      (a + b) * geomCoeff a b (m + 3) - a * b * geomCoeff a b (m + 2) := geomCoeff_rec a b (m + 2)
  have hx3 : geomCoeff a b (m + 3) =
      (a + b) * geomCoeff a b (m + 2) - a * b * geomCoeff a b (m + 1) := geomCoeff_rec a b (m + 1)
  have hx2 : geomCoeff a b (m + 2) =
      (a + b) * geomCoeff a b (m + 1) - a * b * geomCoeff a b m := geomCoeff_rec a b m
  have hy4 : geomCoeff c d (m + 4) =
      (c + d) * geomCoeff c d (m + 3) - c * d * geomCoeff c d (m + 2) := geomCoeff_rec c d (m + 2)
  have hy3 : geomCoeff c d (m + 3) =
      (c + d) * geomCoeff c d (m + 2) - c * d * geomCoeff c d (m + 1) := geomCoeff_rec c d (m + 1)
  have hy2 : geomCoeff c d (m + 2) =
      (c + d) * geomCoeff c d (m + 1) - c * d * geomCoeff c d m := geomCoeff_rec c d m
  rw [hx4, hx3, hx2, hy4, hy3, hy2]
  ring

/-- Coefficient of `f · (C u · X^j)`. -/
theorem coeff_mk_mul_C_mul_X_pow {A : Type} [CommRing A] (z : ℕ → A) (u : A) (j n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk z * (PowerSeries.C u * PowerSeries.X ^ j)) =
      if j ≤ n then u * z (n - j) else 0 := by
  rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  split_ifs <;> simp

/-- Coefficient of `f` times a quartic polynomial in `X`. -/
theorem coeff_mk_mul_quartic {A : Type} [CommRing A] (z : ℕ → A) (e1 e2 e3 e4 : A) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk z *
        (1 - PowerSeries.C e1 * PowerSeries.X ^ 1 + PowerSeries.C e2 * PowerSeries.X ^ 2
          - PowerSeries.C e3 * PowerSeries.X ^ 3 + PowerSeries.C e4 * PowerSeries.X ^ 4)) =
      z n - (if 1 ≤ n then e1 * z (n - 1) else 0) + (if 2 ≤ n then e2 * z (n - 2) else 0)
        - (if 3 ≤ n then e3 * z (n - 3) else 0) + (if 4 ≤ n then e4 * z (n - 4) else 0) := by
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mk_mul_C_mul_X_pow,
    PowerSeries.coeff_mk]

/-- **Section 10, the local identity**: with `A_(p^e)`, `B_(p^e)` the geometric sums in the Hecke
roots `α_1 α_2 = p^(k+1)`, `β_1 β_2 = p^(l+1)` (repeated roots allowed),
`Σ_e A_(p^e) B_(p^e) T^e = (1 - p^D T^2) / Π_{i,h} (1 - α_i β_h T)` with `D = k + l + 2`, as an
identity of formal power series (denominators cleared). -/
public theorem sec10_local_hecke_identity_proof {A : Type} [CommRing A] (p : A) (k l : ℕ)
    (α₁ α₂ β₁ β₂ : A) (hα : α₁ * α₂ = p ^ (k + 1)) (hβ : β₁ * β₂ = p ^ (l + 1)) :
    PowerSeries.mk (fun e => geomCoeff α₁ α₂ e * geomCoeff β₁ β₂ e) *
        ((1 - (α₁ * β₁) • PowerSeries.X) * (1 - (α₁ * β₂) • PowerSeries.X) *
          (1 - (α₂ * β₁) • PowerSeries.X) * (1 - (α₂ * β₂) • PowerSeries.X)) =
      1 - (p ^ (k + l + 2)) • PowerSeries.X ^ 2 := by
  have hP : α₁ * α₂ * (β₁ * β₂) = p ^ (k + l + 2) := by
    rw [hα, hβ]
    ring
  have hQ : ((1 - (α₁ * β₁) • PowerSeries.X) * (1 - (α₁ * β₂) • PowerSeries.X) *
        (1 - (α₂ * β₁) • PowerSeries.X) * (1 - (α₂ * β₂) • PowerSeries.X) : PowerSeries A) =
      1 - PowerSeries.C (α₁ * β₁ + α₁ * β₂ + α₂ * β₁ + α₂ * β₂) * PowerSeries.X ^ 1
        + PowerSeries.C (α₁ * β₁ * (α₁ * β₂) + α₁ * β₁ * (α₂ * β₁) + α₁ * β₁ * (α₂ * β₂)
            + α₁ * β₂ * (α₂ * β₁) + α₁ * β₂ * (α₂ * β₂) + α₂ * β₁ * (α₂ * β₂))
          * PowerSeries.X ^ 2
        - PowerSeries.C (α₁ * β₁ * (α₁ * β₂) * (α₂ * β₁) + α₁ * β₁ * (α₁ * β₂) * (α₂ * β₂)
            + α₁ * β₁ * (α₂ * β₁) * (α₂ * β₂) + α₁ * β₂ * (α₂ * β₁) * (α₂ * β₂))
          * PowerSeries.X ^ 3
        + PowerSeries.C (α₁ * β₁ * (α₁ * β₂) * (α₂ * β₁) * (α₂ * β₂)) * PowerSeries.X ^ 4 := by
    simp only [PowerSeries.smul_eq_C_mul, map_add, map_mul]
    ring
  rw [hQ]
  ext n
  rw [coeff_mk_mul_quartic]
  simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
    smul_eq_mul]
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n
    · simp [geomCoeff]
    · simp [geomCoeff, Finset.sum_range_succ]
      ring
    · simp [geomCoeff, Finset.sum_range_succ]
      linear_combination (-1 : A) * hP
    · simp [geomCoeff, Finset.sum_range_succ]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h1 : m + 4 - 1 = m + 3 := by omega
    have h2 : m + 4 - 2 = m + 2 := by omega
    have h3 : m + 4 - 3 = m + 1 := by omega
    have h4 : m + 4 - 4 = m := by omega
    simp only [show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega, show 3 ≤ m + 4 by omega,
      show 4 ≤ m + 4 by omega, show ¬ (m + 4 = 0) by omega, show ¬ (m + 4 = 2) by omega,
      ite_true, ite_false, h1, h2, h3, h4]
    have hrec := geomCoeff_prod_rec α₁ α₂ β₁ β₂ m
    linear_combination hrec

/-! ### The Gamma residue -/

/-- `(s + a) Γ(s) → (-1)^a / a!` as `s → -a`, `s ≠ -a`. -/
theorem gamma_residue_neg_nat (a : ℕ) :
    Filter.Tendsto (fun s : ℂ => (s + a) * Complex.Gamma s) (nhdsWithin (-(a : ℂ)) {-(a : ℂ)}ᶜ)
        (nhds ((-1 : ℂ) ^ a / (a.factorial : ℂ))) := by
  induction a with
  | zero => simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ a ih =>
    have ht0 : (-((a + 1 : ℕ) : ℂ)) ≠ 0 := by
      rw [neg_ne_zero]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    have ht : (-((a + 1 : ℕ) : ℂ)) + 1 = -(a : ℂ) := by
      push_cast
      ring
    have hshift : Filter.Tendsto (fun s : ℂ => s + 1)
        (nhdsWithin (-((a + 1 : ℕ) : ℂ)) {-((a + 1 : ℕ) : ℂ)}ᶜ)
        (nhdsWithin (-(a : ℂ)) {-(a : ℂ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Filter.Tendsto (fun s : ℂ => s + 1)
            (nhdsWithin (-((a + 1 : ℕ) : ℂ)) {-((a + 1 : ℕ) : ℂ)}ᶜ)
            (nhds (-((a + 1 : ℕ) : ℂ) + 1)) :=
          ((continuous_add_const (1 : ℂ)).tendsto (-((a + 1 : ℕ) : ℂ))).mono_left
            nhdsWithin_le_nhds
        rwa [ht] at hc
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs ⊢
        intro hs1
        apply hs
        push_cast
        linear_combination hs1
    have hinv : Filter.Tendsto (fun s : ℂ => s⁻¹)
        (nhdsWithin (-((a + 1 : ℕ) : ℂ)) {-((a + 1 : ℕ) : ℂ)}ᶜ)
        (nhds (-((a + 1 : ℕ) : ℂ))⁻¹) :=
      (tendsto_inv₀ ht0).mono_left nhdsWithin_le_nhds
    have hmain := (ih.comp hshift).mul hinv
    have hval : (-1 : ℂ) ^ a / (a.factorial : ℂ) * (-((a + 1 : ℕ) : ℂ))⁻¹ =
        (-1 : ℂ) ^ (a + 1) / ((a + 1).factorial : ℂ) := by
      have hf : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have ha1 : (a : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero a
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [← hval]
    refine Filter.Tendsto.congr' ?_ hmain
    filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds ht0)] with s hs
    simp only [Function.comp_apply]
    rw [Complex.Gamma_add_one s hs]
    push_cast
    field_simp
    ring

/-- `Γ` is continuous at the positive integer `j + 1`, with value `j!`. -/
theorem gamma_tendsto_nat_succ (j : ℕ) :
    Filter.Tendsto Complex.Gamma (nhds ((j : ℂ) + 1)) (nhds (j.factorial : ℂ)) := by
  have hj : ∀ m : ℕ, ((j : ℂ) + 1) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.neg_re] at hre
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hcont := (Complex.differentiableAt_Gamma _ hj).continuousAt.tendsto
  rwa [Complex.Gamma_nat_eq_factorial] at hcont

/-- **Section 10, (22), the residue**: `Γ(s)` has a simple pole at `s = -a` with residue
`(-1)^a / a!`, i.e. `(s + a) Γ(s) → (-1)^a / a!` as `s → -a`; and `Γ(z) → j!` as `z → j + 1`. -/
public theorem sec10_gamma_residue_proof (a j : ℕ) :
    Filter.Tendsto (fun s : ℂ => (s + a) * Complex.Gamma s) (nhdsWithin (-(a : ℂ)) {-(a : ℂ)}ᶜ)
        (nhds ((-1 : ℂ) ^ a / (a.factorial : ℂ))) ∧
      Filter.Tendsto Complex.Gamma (nhds ((j : ℂ) + 1)) (nhds (j.factorial : ℂ)) :=
  ⟨gamma_residue_neg_nat a, gamma_tendsto_nat_succ j⟩

end ModBeilinsonReg
