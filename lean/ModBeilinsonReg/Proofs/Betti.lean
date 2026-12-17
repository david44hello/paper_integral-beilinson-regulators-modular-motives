-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Proofs.Separator
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Nonunits

/-! Invertibility on the Betti realization via characters of the image algebra. -/

namespace ModBeilinsonReg

open Polynomial

variable {A V : Type*} [CommRing A] [Algebra ℚ A]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- A nonunit is detected by a residue field embedded in the complex numbers. -/
private theorem unit_of_characters [FiniteDimensional ℚ A] (x : A)
    (h : ∀ χ : A →ₐ[ℚ] ℂ, χ x ≠ 0) : IsUnit x := by
  by_contra hx
  obtain ⟨I, hI, hxI⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hx)
  let _ := Ideal.Quotient.field I
  let e : (A ⧸ I) →ₐ[ℚ] ℂ := IsAlgClosed.lift
  apply h (e.comp (Ideal.Quotient.mkₐ ℚ I))
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hxI, map_zero]

/-- No faithfulness, diagonalizability or finite-dimensionality of the original
correspondence algebra is required. Only its image on the realization is used. -/
public theorem betti_unit_of_characters (ρ : A →ₐ[ℚ] Module.End ℚ V) (x : A)
    (h : ∀ χ : A →ₐ[ℚ] ℂ, (∀ y : A, aeval (χ y) (ρ y).charpoly = 0) → χ x ≠ 0) :
    IsUnit (ρ x) := by
  let π := Ideal.Quotient.mkₐ ℚ (RingHom.ker ρ)
  let ι := Ideal.kerLiftAlg ρ
  have inj : Function.Injective ι := Ideal.kerLiftAlg_injective ρ
  have : FiniteDimensional ℚ (A ⧸ RingHom.ker ρ) :=
    Module.Finite.of_injective ι.toLinearMap inj
  suffices hu : IsUnit (π x) from hu.map ι
  apply unit_of_characters
  intro ψ
  apply h (ψ.comp π)
  intro y
  have hy : aeval (π y) (ρ y).charpoly = 0 := by
    apply inj
    rw [← aeval_algHom_apply, map_zero]
    exact LinearMap.aeval_self_charpoly (ρ y)
  rw [AlgHom.comp_apply, aeval_algHom_apply, hy, map_zero]

/-- The tuple of character values is a tuple of roots of the individual
characteristic polynomials. Thus scalar nonvanishing suffices for invertibility. -/
public theorem betti_unit_of_root_choices {s : ℕ} (ρ : A →ₐ[ℚ] Module.End ℚ V)
    (T : Fin s → A) (R : MvPolynomial (Fin s) ℤ)
    (h : ∀ z : Fin s → ℂ, (∀ i, aeval (z i) (ρ (T i)).charpoly = 0) →
      MvPolynomial.eval₂ (Int.castRingHom ℂ) z R ≠ 0) :
    IsUnit (ρ (MvPolynomial.eval₂Hom (Int.castRingHom A) T R)) := by
  apply betti_unit_of_characters
  intro χ hχ
  change χ.toRingHom _ ≠ 0
  rw [MvPolynomial.map_eval₂Hom, RingHom.ext_int (χ.toRingHom.comp (Int.castRingHom A)) (Int.castRingHom ℂ)]
  exact h (fun i => χ (T i)) (fun i => hχ (T i))

public theorem sec7_betti_invertible_proof {𝒜 V : Type} [CommRing 𝒜] [Algebra ℚ 𝒜] [AddCommGroup V]
    [Module ℚ V] [FiniteDimensional ℚ V] {s : ℕ} (p n : ℕ) (d : Fin s → ℕ) (hp : 1 < p)
    (hgap : ∑ i, d i < 2 * (n - 1)) (R : MvPolynomial (Fin s) ℤ)
    (hR : IsRootProductPoly s ((p : ℤ) ^ (n - 1)) (fun i => (p : ℤ) ^ d i) R)
    (ρ : 𝒜 →ₐ[ℚ] Module.End ℚ V) (T : Fin s → 𝒜)
    (hpure : ∀ i (z : ℂ), aeval z (ρ (T i)).charpoly = 0 →
      ∃ α β : ℂ, z = α + β ∧ α * β = (p : ℂ) ^ d i ∧
        ‖α‖ ^ 2 = (p : ℝ) ^ d i ∧ ‖β‖ ^ 2 = (p : ℝ) ^ d i) :
    IsUnit (ρ (MvPolynomial.eval₂ (Int.castRingHom 𝒜) T R)) := by
  apply betti_unit_of_root_choices ρ T R
  intro z hz
  choose α β hαβ using fun i => hpure i (z i) (hz i)
  rw [show z = fun i => α i + β i from funext fun i => (hαβ i).1]
  exact betti_separation p n d hp hgap R hR α β (fun i => (hαβ i).2.1)
    (fun i => (hαβ i).2.2.1) (fun i => (hαβ i).2.2.2)

end ModBeilinsonReg
