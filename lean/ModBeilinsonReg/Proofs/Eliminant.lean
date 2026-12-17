-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-! The tensor Hecke polynomial by successive quadratic norms. -/

namespace ModBeilinsonReg

open Polynomial

universe u

/-- Remainder upon imposing the quadratic relation. No division by a difference of roots. -/
private theorem quadraticRemainder {A : Type} [CommRing A] (t q : A) (f : Polynomial A) :
    ∃ c d : A, ∀ (S : Type u) [CommRing S] (φ : A →+* S) (a b : S),
      a + b = φ t → a * b = φ q → f.eval₂ φ a = φ c + φ d * a := by
  induction f using Polynomial.induction_on with
  | C r => exact ⟨r, 0, by intros; simp⟩
  | add f g hf hg =>
    obtain ⟨c, d, h⟩ := hf
    obtain ⟨e, k, j⟩ := hg
    refine ⟨c + e, d + k, ?_⟩
    intro S _ φ a b ht hq
    rw [eval₂_add, h S φ a b ht hq, j S φ a b ht hq, map_add, map_add]
    ring
  | monomial n r ih =>
    obtain ⟨c, d, h⟩ := ih
    refine ⟨-(d * q), c + d * t, ?_⟩
    intro S _ φ a b ht hq
    rw [pow_succ, ← mul_assoc, eval₂_mul, h S φ a b ht hq, eval₂_X,
      map_neg, map_mul, map_add, map_mul, ← ht, ← hq]
    ring

/-- The product of the two evaluations descends to the base ring. -/
private theorem quadraticNorm {A : Type} [CommRing A] (t q : A) (f : Polynomial A) :
    ∃ z : A, ∀ (S : Type u) [CommRing S] (φ : A →+* S) (a b : S),
      a + b = φ t → a * b = φ q → φ z = f.eval₂ φ a * f.eval₂ φ b := by
  obtain ⟨c, d, h⟩ := quadraticRemainder.{u} t q f
  refine ⟨c ^ 2 + c * d * t + d ^ 2 * q, ?_⟩
  intro S _ φ a b ht hq
  rw [h S φ a b ht hq, h S φ b a ((add_comm b a).trans ht) ((mul_comm b a).trans hq)]
  simp only [map_add, map_mul, map_pow, ← ht, ← hq]
  ring

/-- The extra scalar x allows the induction step to replace it by x times a formal root. -/
private theorem tensorNorm (s : ℕ) (A : Type) [CommRing A] (w x : A) (t q : Fin s → A) :
    ∃ r : A, ∀ (S : Type u) [CommRing S] (φ : A →+* S) (a b : Fin s → S),
      (∀ i, a i + b i = φ (t i)) → (∀ i, a i * b i = φ (q i)) →
      φ r = ∏ e : Fin s → Bool, (φ w - φ x * ∏ i, if e i then a i else b i) := by
  induction s generalizing A with
  | zero =>
    refine ⟨w - x, ?_⟩
    intro S _ φ a b _ _
    simp
  | succ s ih =>
    obtain ⟨f, hf⟩ := ih (Polynomial A) (C w) (C x * X)
      (fun i => C (t i.succ)) (fun i => C (q i.succ))
    obtain ⟨r, hr⟩ := quadraticNorm.{u} (t 0) (q 0) f
    refine ⟨r, ?_⟩
    intro S _ φ a b ht hq
    have step (z : S) : f.eval₂ φ z =
        ∏ e : Fin s → Bool, (φ w - φ x * z * ∏ i, if e i then a i.succ else b i.succ) := by
      simpa only [coe_eval₂RingHom, eval₂_C, eval₂_mul, eval₂_X] using
        hf S (eval₂RingHom φ z) (fun i => a i.succ) (fun i => b i.succ)
          (fun i => by simpa using ht i.succ) (fun i => by simpa using hq i.succ)
    rw [hr S φ (a 0) (b 0) (ht 0) (hq 0), step, step,
      ← (Fin.consEquiv (fun _ : Fin (s + 1) => Bool)).prod_comp,
      Fintype.prod_prod_type, Fintype.prod_bool]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ite_true, Bool.false_eq_true, ite_false, mul_assoc]

/-- A single polynomial over the integers realizes the full product over root choices
in every commutative ring, including rings with nilpotents. -/
public theorem exists_tensor_hecke_polynomial (s : ℕ) (w : ℤ) (q : Fin s → ℤ) :
    ∃ R : MvPolynomial (Fin s) ℤ, ∀ (A : Type u) [CommRing A] (a b : Fin s → A),
      (∀ i, a i * b i = (q i : A)) →
      MvPolynomial.eval₂ (Int.castRingHom A) (fun i => a i + b i) R =
        ∏ e : Fin s → Bool, ((w : A) - ∏ i, if e i then a i else b i) := by
  obtain ⟨R, hR⟩ := tensorNorm.{u} s (MvPolynomial (Fin s) ℤ)
    (MvPolynomial.C w) 1 MvPolynomial.X (fun i => MvPolynomial.C (q i))
  refine ⟨R, ?_⟩
  intro A _ a b h
  simpa only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, Int.coe_castRingHom,
    MvPolynomial.eval₂_one, one_mul] using
    hR A (MvPolynomial.eval₂Hom (Int.castRingHom A) (fun i => a i + b i)) a b
      (fun i => by simp)
      (fun i => by simpa using h i)

public theorem eq13_root_product_proof (s : ℕ) (w : ℤ) (q : Fin s → ℤ) :
    ∃ R : MvPolynomial (Fin s) ℤ, IsRootProductPoly s w q R := by
  exact exists_tensor_hecke_polynomial.{0} s w q

end ModBeilinsonReg
