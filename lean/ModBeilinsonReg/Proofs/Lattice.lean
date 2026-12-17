-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Defs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty

/-! Absolute convergence at the noncentral point of the Eisenstein kernel. -/

namespace ModBeilinsonReg

/-- The absolute values agree with those of the holomorphic Eisenstein summands of
weight a + b + 2. This includes a = b and the endpoint a + b = 2. -/
private theorem eisSummable (a b : ℕ) (hm : 0 < a + b) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun cd => ‖eisSummandW ((b : ℤ) - a) (a + 1) τ cd‖) := by
  let k : ℤ := a + b + 2
  have hk : 3 ≤ k := by unfold k; omega
  apply (EisensteinSeries.summable_norm_eisSummand hk ⟨τ, hτ⟩).congr
  intro cd
  let z := (cd 0 : ℂ) * τ + cd 1
  change ‖z ^ (-k)‖ = ‖eisSummandW ((b : ℤ) - a) (a + 1) τ cd‖
  unfold eisSummandW
  split
  · next hz =>
      have h0 : z = 0 := by simp [z, hz]
      simp [h0, zero_zpow _ (show -k ≠ 0 by omega)]
  · change ‖z ^ (-k)‖ = ‖z ^ (-((b : ℤ) - a)) * ((Complex.normSq z : ℂ) ^ (a + 1))⁻¹‖
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_of_nonneg (Complex.normSq_nonneg z),
      Complex.normSq_eq_norm_sq, norm_zpow, norm_zpow]
    by_cases hz : ‖z‖ = 0
    · simp [hz, zero_zpow _ (show -k ≠ 0 by omega)]
    rw [← pow_mul, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz]
    congr 1
    unfold k
    omega

private theorem eis_factor (a b : ℕ) (τ : ℂ) (cd : Fin 2 → ℤ) :
    eisSummandW ((b : ℤ) - a) (a + 1) τ cd =
      (((cd 0 : ℂ) * τ + cd 1) ^ (b + 1))⁻¹ *
      (((cd 0 : ℂ) * (starRingEnd ℂ) τ + cd 1) ^ (a + 1))⁻¹ := by
  by_cases h : cd = 0
  · simp [h, eisSummandW]
  let z := (cd 0 : ℂ) * τ + cd 1
  have hc : (cd 0 : ℂ) * (starRingEnd ℂ) τ + cd 1 = (starRingEnd ℂ) z := by simp [z]
  rw [eisSummandW, ite_eq_right h, hc]
  change z ^ (-((b : ℤ) - a)) * ((Complex.normSq z : ℂ) ^ (a + 1))⁻¹ =
    (z ^ (b + 1))⁻¹ * (((starRingEnd ℂ) z) ^ (a + 1))⁻¹
  rw [← Complex.mul_conj, mul_pow, mul_inv, ← mul_assoc]
  by_cases hz : z = 0
  · simp [hz]
  congr 1
  rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz, ← zpow_natCast, ← zpow_neg]
  congr 1
  omega

private theorem eis_scale (N a b : ℕ) (τ : ℂ) (cd : Fin 2 → ℤ) :
    eisSummandW ((b : ℤ) - a) (a + 1) τ (fun i => (N : ℤ) * cd i) =
      ((N : ℂ) ^ (a + b + 2))⁻¹ * eisSummandW ((b : ℤ) - a) (a + 1) τ cd := by
  rw [eis_factor, eis_factor]
  simp only [Int.cast_mul, Int.cast_natCast, mul_assoc, ← mul_add]
  rw [show a + b + 2 = a + 1 + (b + 1) by omega, pow_add (N : ℂ) (a + 1) (b + 1)]
  simp only [mul_pow, mul_inv]
  ring

/-- Removing the simultaneous multiples of N and rescaling the remaining sum. -/
public theorem eq19_kernel_proof (N a b : ℕ) (hN : 1 ≤ N) (hm : 0 < a + b) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun cd : Fin 2 → ℤ => ‖kernelSummand N a b τ cd‖) ∧
    Summable (fun cd : Fin 2 → ℤ => ‖eisSummandW ((b : ℤ) - a) (a + 1) τ cd‖) ∧
    ∑' cd : Fin 2 → ℤ, kernelSummand N a b τ cd =
      (N : ℂ) ^ 2 * (1 - ((N : ℂ) ^ (a + b + 2))⁻¹) * eisensteinW ((b : ℤ) - a) (a + 1) τ := by
  let S := {cd : Fin 2 → ℤ | (N : ℤ) ∣ cd 0 ∧ (N : ℤ) ∣ cd 1}
  let E := eisSummandW ((b : ℤ) - a) (a + 1) τ
  let f (cd : Fin 2 → ℤ) := fun i => (N : ℤ) * cd i
  have inj : Function.Injective f := by
    intro x y he
    exact funext fun i => mul_left_cancel₀ (show (N : ℤ) ≠ 0 by omega) (congrFun he i)
  have hrs : Set.range f = S := by
    ext cd
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
    · intro h
      have hd : ∀ i, (N : ℤ) ∣ cd i := Fin.forall_fin_two.mpr h
      choose x hx using hd
      exact ⟨x, funext fun i => (hx i).symm⟩
  have hsum : ∑' cd, S.indicator E cd = ((N : ℂ) ^ (a + b + 2))⁻¹ * ∑' cd, E cd := by
    rw [← inj.tsum_eq (f := S.indicator E) (by rw [hrs]; exact Set.support_indicator_subset),
      ← tsum_mul_left]
    apply tsum_congr
    intro cd
    rw [Set.indicator_of_mem (show f cd ∈ S by rw [← hrs]; exact Set.mem_range_self cd)]
    exact eis_scale N a b τ cd
  have hnorm : Summable (fun cd => ‖E cd‖) := eisSummable a b hm τ hτ
  have hs : Summable E := hnorm.of_norm
  have hk (cd : Fin 2 → ℤ) :
      kernelSummand N a b τ cd = (N : ℂ) ^ 2 * (E cd - S.indicator E cd) := by
    by_cases h : cd ∈ S
    · rw [Set.indicator_of_mem h]
      simp [kernelSummand, show (N : ℤ) ∣ cd 0 ∧ (N : ℤ) ∣ cd 1 from h]
    · have hn : cd ≠ 0 := by intro hzero; apply h; simp [hzero, S]
      rw [Set.indicator_of_notMem h]
      simp only [E, eis_factor, kernelSummand, ite_eq_right hn, ite_eq_right
        (show ¬((N : ℤ) ∣ cd 0 ∧ (N : ℤ) ∣ cd 1) from h), sub_zero, mul_one, mul_assoc]
  refine ⟨?_, hnorm, ?_⟩
  · apply (hnorm.mul_left ‖(N : ℂ) ^ 2‖).of_nonneg_of_le (fun cd => norm_nonneg _)
    intro cd
    rw [hk, norm_mul]
    by_cases h : cd ∈ S
    · rw [Set.indicator_of_mem h, sub_self, norm_zero, mul_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · rw [Set.indicator_of_notMem h, sub_zero]
  simp_rw [hk]
  rw [tsum_mul_left, hs.tsum_sub (hs.indicator S), hsum]
  change _ = _ * ∑' cd, E cd
  ring

end ModBeilinsonReg
