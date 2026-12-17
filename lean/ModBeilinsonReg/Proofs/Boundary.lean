-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Defs
public import ModBeilinsonReg.Proofs.Perturbation

/-! The action of the tensor Hecke polynomial on the localization boundary. -/

namespace ModBeilinsonReg

private theorem boundary_eval {𝒜 H C M : Type} [CommRing 𝒜] [AddCommGroup H]
    [Module 𝒜 H] [CommRing C] [AddCommGroup M] [Module C M] {s : ℕ}
    (T : Fin s → 𝒜) (t : Fin s → C) (bd : H →+ M)
    (ht : ∀ i x, bd (T i • x) = t i • bd x) (R : MvPolynomial (Fin s) ℤ) (x : H) :
    bd (MvPolynomial.eval₂Hom (Int.castRingHom 𝒜) T R • x) =
      MvPolynomial.eval₂Hom (Int.castRingHom C) t R • bd x := by
  induction R using MvPolynomial.induction_on generalizing x with
  | C z =>
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, Int.coe_castRingHom, Int.coe_castRingHom,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  | add f g hf hg => rw [map_add, map_add, add_smul, add_smul, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
      mul_smul, mul_smul, hf, ht]

public theorem eq14_boundary_annihilation_proof {𝒜 H C M : Type} [CommRing 𝒜] [AddCommGroup H]
    [Module 𝒜 H] [CommRing C] [AddCommGroup M] [Module C M] {s : ℕ} (p n : ℕ) (d : Fin s → ℕ)
    (R : MvPolynomial (Fin s) ℤ)
    (hR : IsRootProductPoly s ((p : ℤ) ^ (n - 1)) (fun i => (p : ℤ) ^ d i) R)
    (T : Fin s → 𝒜) (bd : H →+ M) (F : Fin s → Cˣ) (Cerr : Fin s → C)
    (h31 : ∀ i x, bd (T i • x) = ((F i : C) + (p : C) ^ d i * ((F i)⁻¹ : Cˣ) + Cerr i) • bd x)
    (h61 : ∀ i, Cerr i * Cerr i = 0)
    (h8 : ∀ y : M, (∏ i, (F i : C)) • y = ((p : C) ^ (n - 1)) • y) :
    ∀ x : H, bd ((MvPolynomial.eval₂ (Int.castRingHom 𝒜) T R) ^ (s + 1) • x) = 0 := by
  let a (i : Fin s) : C := F i
  let b (i : Fin s) : C := (p : C) ^ d i * ((F i)⁻¹ : Cˣ)
  let u (i : Fin s) := a i + b i
  let t (i : Fin s) := u i + Cerr i
  let E (v : Fin s → C) := MvPolynomial.eval₂Hom (Int.castRingHom C) v R
  have hab : ∀ i, a i * b i = (((p : ℤ) ^ d i : ℤ) : C) := by
    intro i
    dsimp [a, b]
    rw [mul_left_comm, Units.mul_inv, mul_one, Int.cast_pow, Int.cast_natCast]
  -- The all-first-roots factor kills every boundary vector, even if it is nonzero in C.
  have hu (y : M) : E u • y = 0 := by
    have hd : ((p : C) ^ (n - 1) - ∏ i, a i) ∣ E u := by
      change _ ∣ MvPolynomial.eval₂ (Int.castRingHom C) (fun i => a i + b i) R
      rw [hR C a b hab]
      simpa using Finset.dvd_prod_of_mem
        (fun e : Fin s → Bool => ((((p : ℤ) ^ (n - 1) : ℤ) : C) - ∏ i, if e i then a i else b i))
        (Finset.mem_univ (fun _ => true))
    obtain ⟨z, hz⟩ := hd
    rw [hz, mul_smul, sub_smul, show (∏ i, a i) • (z • y) = _ from h8 (z • y), sub_self]
  have hn : (E t - E u) ^ (s + 1) = 0 := by
    have hs := tensor_perturbation R Finset.univ t u
      (by intro i; simpa [t, sq] using h61 i) (by simp)
    simpa only [E, MvPolynomial.coe_eval₂Hom, Finset.card_univ, Fintype.card_fin] using hs
  have hpow (k : ℕ) (y : M) : E t ^ k • y = (E t - E u) ^ k • y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_smul, mul_smul, ih, sub_smul, hu, sub_zero]
  intro x
  have he := boundary_eval T t bd h31 (R ^ (s + 1)) x
  rw [map_pow, map_pow] at he
  change bd _ = E t ^ (s + 1) • bd x at he
  rw [hpow, hn, zero_smul] at he
  exact he

end ModBeilinsonReg
