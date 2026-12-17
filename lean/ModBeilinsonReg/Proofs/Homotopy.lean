-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Defs
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-! The cubical homotopy identity, with the last pair of faces separated. -/

namespace ModBeilinsonReg

public theorem sec4_cube_homotopy_proof {Z : ℕ → Type} [∀ r, AddCommGroup (Z r)]
    (face : ∀ r, Fin (r + 1) → Bool → Z (r + 1) →+ Z r) (h : ∀ r, Z r →+ Z (r + 1))
    (Φ : ∀ r, Z r →+ Z r)
    (hface : ∀ r (i : Fin (r + 1)) (ε : Bool) (z : Z (r + 1)),
      face (r + 1) i.castSucc ε (h (r + 1) z) = h r (face r i ε z))
    (hlast0 : ∀ r (z : Z r), face r (Fin.last r) false (h r z) = z)
    (hlast1 : ∀ r (z : Z r), face r (Fin.last r) true (h r z) = Φ r z) :
    (∀ z : Z 0, cubeD face 0 (h 0 z) = Φ 0 z - z) ∧
      ∀ r (z : Z (r + 1)),
        cubeD face (r + 1) (((-1 : ℤ) ^ (r + 1)) • h (r + 1) z) +
          ((-1 : ℤ) ^ r) • h r (cubeD face r z) = Φ (r + 1) z - z := by
  have decomp (r : ℕ) (z : Z (r + 1)) :
      cubeD face (r + 1) (h (r + 1) z) =
        h r (cubeD face r z) + (-1 : ℤ) ^ (r + 1) • (Φ (r + 1) z - z) := by
    unfold cubeD
    rw [Fin.sum_univ_castSucc]
    simp only [AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
      AddMonoidHom.sub_apply, map_sum, map_zsmul, map_sub, Fin.val_castSucc,
      Fin.val_last, hface, hlast1, hlast0]
  constructor
  · intro z
    have hlast : Fin.last 0 = 0 := rfl
    simpa [cubeD, hlast] using congrArg₂ (· - ·) (hlast1 0 z) (hlast0 0 z)
  · intro r z
    have sign : (-1 : ℤ) ^ (r + 1) * (-1 : ℤ) ^ (r + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [map_zsmul, decomp, smul_add, smul_smul, sign, one_smul, pow_succ, mul_neg_one,
      neg_smul]
    abel

end ModBeilinsonReg
