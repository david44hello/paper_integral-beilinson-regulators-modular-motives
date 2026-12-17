-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Defs
public import ModBeilinsonReg.Proofs.Eliminant
public import ModBeilinsonReg.Proofs.Boundary
public import ModBeilinsonReg.Proofs.Betti
import Mathlib.Algebra.Polynomial.Div

/-! From the characteristic polynomial on Betti cohomology to a correction in the
generic Hecke algebra that preserves every regulator value. -/

namespace ModBeilinsonReg

open Polynomial

public theorem eq15_cayley_hamilton_proof {𝒜 V : Type} [CommRing 𝒜] [Algebra ℚ 𝒜] [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] (ρ : 𝒜 →ₐ[ℚ] Module.End ℚ V) (B : 𝒜)
    (hB : IsUnit (ρ B)) :
    (ρ B).charpoly.coeff 0 ≠ 0 ∧
      ρ (1 - algebraMap ℚ 𝒜 ((ρ B).charpoly.coeff 0)⁻¹ * aeval B (ρ B).charpoly) = 1 ∧
      ∃ Q : ℚ[X],
        1 - algebraMap ℚ 𝒜 ((ρ B).charpoly.coeff 0)⁻¹ * aeval B (ρ B).charpoly =
          B * aeval B Q := by
  let h := (ρ B).charpoly
  have h0 : h.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, LinearMap.eval_charpoly, map_zero, zero_sub]
    exact ((LinearMap.isUnit_iff_isUnit_det _).mp hB.neg).ne_zero
  refine ⟨h0, ?_, ?_⟩
  · rw [map_sub, map_one, map_mul, ← aeval_algHom_apply, LinearMap.aeval_self_charpoly,
      mul_zero, sub_zero]
  · have hd : X ∣ 1 - C (h.coeff 0)⁻¹ * h := by
      rw [X_dvd_iff, coeff_sub, coeff_one_zero, coeff_C_mul, inv_mul_cancel₀ h0, sub_self]
    obtain ⟨Q, hQ⟩ := hd
    refine ⟨Q, ?_⟩
    have he := congrArg (aeval B) hQ
    rw [map_sub, map_one, map_mul, aeval_C, map_mul, aeval_X] at he
    exact he

public theorem sec7_single_prime_correction_proof {𝒜 H V C M Del : Type} [CommRing 𝒜] [Algebra ℚ 𝒜]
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
        ∀ x : H, reg (MvPolynomial.aeval T Q • x) = reg x := by
  obtain ⟨R, hR⟩ := eq13_root_product_proof s ((p : ℤ) ^ (n - 1)) (fun i => (p : ℤ) ^ d i)
  let B := MvPolynomial.eval₂ (Int.castRingHom 𝒜) T R ^ (s + 1)
  have hkill : ∀ y : H, bd (B • y) = 0 :=
    eq14_boundary_annihilation_proof p n d R hR T bd F Cerr h31 h61 h8
  have hunit : IsUnit (ρ B) := by
    unfold B
    rw [map_pow]
    exact (sec7_betti_invertible_proof p n d hp hgap R hR ρ T hpure).pow _
  obtain ⟨_, hid, Q, hQ⟩ := eq15_cayley_hamilton_proof ρ B hunit
  rw [hQ] at hid
  -- Lift the integer polynomial to the rational polynomial algebra before composing.
  let P := MvPolynomial.map (Int.castRingHom ℚ) R ^ (s + 1)
  have hP : MvPolynomial.aeval T P = B := by
    unfold P B
    rw [map_pow, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap ℚ 𝒜).comp (Int.castRingHom ℚ)) (Int.castRingHom 𝒜)]
    rfl
  refine ⟨P * aeval P Q, ?_⟩
  rw [map_mul, ← aeval_algHom_apply, hP]
  refine ⟨hid, ?_, h5 _ hid⟩
  intro x
  rw [mul_smul]
  exact hkill _

end ModBeilinsonReg
