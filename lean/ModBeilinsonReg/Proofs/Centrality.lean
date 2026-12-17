-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Defs

/-! Frobenius centrality and inversion on the projected summand. -/

namespace ModBeilinsonReg

public theorem sec6_centrality_eq12_proof {𝒞 : Type} [Ring 𝒞] [Algebra ℚ 𝒞] (c : ℚ) (hc : c ≠ 0)
    (Γ Γt P spT Cerr : 𝒞) (S : Set 𝒞) (h11a : Γt * Γ = algebraMap ℚ 𝒞 c)
    (h11b : Γ * Γt = algebraMap ℚ 𝒞 c) (h11c : ∀ γ ∈ S, Γ * γ * Γt = c • γ) (hPS : P ∈ S)
    (hCS : Cerr ∈ S) (hPP : P * P = P) (h9 : spT = P * (Γ + Γt) * P + Cerr)
    (hCP : Cerr = P * Cerr * P) :
    (∀ γ ∈ S, Γ * γ = γ * Γ ∧ Γt * γ = γ * Γt) ∧
      (P * Γt * P) * (c⁻¹ • (P * Γ * P)) = P ∧ (c⁻¹ • (P * Γ * P)) * (P * Γt * P) = P ∧
      spT = P * Γt * P + c • (c⁻¹ • (P * Γ * P)) + Cerr ∧
      (P * Γt * P) * Cerr = Cerr * (P * Γt * P) := by
  have cancel {x y : 𝒞} (h : c • x = c • y) : x = y := by
    simpa only [inv_smul_smul₀ hc] using congrArg (fun z => c⁻¹ • z) h
  have central (γ : 𝒞) (hγ : γ ∈ S) : Γ * γ = γ * Γ ∧ Γt * γ = γ * Γt := by
    constructor
    · apply cancel
      calc
        c • (Γ * γ) = Γ * γ * (Γt * Γ) := by rw [h11a, Algebra.smul_def, Algebra.commutes]
        _ = (Γ * γ * Γt) * Γ := (mul_assoc _ _ _).symm
        _ = c • (γ * Γ) := by rw [h11c γ hγ, smul_mul_assoc]
    · apply cancel
      calc
        c • (Γt * γ) = Γt * (Γ * γ * Γt) := by rw [h11c γ hγ, mul_smul_comm]
        _ = Γt * Γ * (γ * Γt) := by simp only [mul_assoc]
        _ = c • (γ * Γt) := by rw [h11a, Algebra.smul_def]
  have restrict (g : 𝒞) (hg : g * P = P * g) : P * g * P = P * g := by
    rw [mul_assoc, hg, ← mul_assoc, hPP]
  have ht := restrict Γt (central P hPS).2
  have hg := restrict Γ (central P hPS).1
  have hPC : P * Cerr = Cerr := by
    calc
      P * Cerr = P * (P * Cerr * P) := congrArg (P * ·) hCP
      _ = Cerr := by rw [← mul_assoc, ← mul_assoc, hPP, ← hCP]
  have hCP' : Cerr * P = Cerr := by rw [hPC] at hCP; exact hCP.symm
  refine ⟨central, ?_, ?_, ?_, ?_⟩
  · rw [ht, hg, mul_smul_comm, ← mul_assoc, ht, mul_assoc, h11a,
      ← Algebra.commutes, ← Algebra.smul_def, inv_smul_smul₀ hc]
  · rw [ht, hg, smul_mul_assoc, ← mul_assoc, hg, mul_assoc, h11b,
      ← Algebra.commutes, ← Algebra.smul_def, inv_smul_smul₀ hc]
  · rw [h9, mul_add, add_mul, smul_inv_smul₀ hc, add_comm (P * Γ * P)]
  · rw [ht, mul_assoc, (central Cerr hCS).2, ← mul_assoc, hPC, ← mul_assoc, hCP']

end ModBeilinsonReg
