-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Specialization in the presence of square-zero cusp terms. -/

namespace ModBeilinsonReg

variable {ι A : Type*} [CommRing A]

private theorem eval_sub_dvd (R : MvPolynomial ι ℤ) (t u : ι → A) (z : A)
    (h : ∀ i, z ∣ t i - u i) :
    z ∣ MvPolynomial.eval₂Hom (Int.castRingHom A) t R -
      MvPolynomial.eval₂Hom (Int.castRingHom A) u R := by
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    rw [show ∀ a b : A, a * t i - b * u i = (a - b) * t i + b * (t i - u i) from
      fun a b => by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right (h i) _)

private theorem add_sq_zero_pow (x y : A) (hy : y ^ 2 = 0) (n : ℕ) :
    (x + y) ^ (n + 1) = x ^ n * (x + (n + 1 : A) * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n + 1), ih, pow_succ, Nat.cast_succ]
    linear_combination x ^ n * ((n : A) + 1) * hy

/-- A polynomial in s commuting operators changes by a term of nilpotence index
at most s+1 when each input is changed by a square-zero element.
Only the changed coordinates count. -/
public theorem tensor_perturbation (R : MvPolynomial ι ℤ) (I : Finset ι) (t u : ι → A)
    (h : ∀ i, (t i - u i) ^ 2 = 0) (hfix : ∀ i, i ∉ I → t i = u i) :
    (MvPolynomial.eval₂ (Int.castRingHom A) t R -
      MvPolynomial.eval₂ (Int.castRingHom A) u R) ^ (I.card + 1) = 0 := by
  classical
  let E (v : ι → A) := MvPolynomial.eval₂ (Int.castRingHom A) v R
  induction I using Finset.induction_on generalizing t with
  | empty =>
    have ht : t = u := funext fun i => hfix i (by simp)
    simp [ht]
  | @insert i I hi ih =>
    let v := Function.update t i (u i)
    have hv : v i = u i := Function.update_self i (u i) t
    have hvi (j : ι) (hj : j ≠ i) : v j = t j := Function.update_of_ne hj _ _
    have rest : (E v - E u) ^ (I.card + 1) = 0 := by
      apply ih v
      · intro j
        by_cases hj : j = i
        · simp [hj, hv]
        · rw [hvi j hj]; exact h j
      · intro j hj
        by_cases hji : j = i
        · rw [hji, hv]
        · rw [hvi j hji]; exact hfix j (by simp [hji, hj])
    have one : (E t - E v) ^ 2 = 0 := by
      have hd : t i - u i ∣ E t - E v := by
        apply eval_sub_dvd R t v
        intro j
        by_cases hj : j = i
        · simp [hj, hv]
        · simp [hvi j hj]
      exact zero_dvd_iff.mp (h i ▸ pow_dvd_pow_of_dvd hd 2)
    change (E t - E u) ^ ((insert i I : Finset ι).card + 1) = 0
    rw [Finset.card_insert_of_notMem hi, show E t - E u = E v - E u + (E t - E v) by ring,
      add_sq_zero_pow _ _ one, rest, zero_mul]

end ModBeilinsonReg
