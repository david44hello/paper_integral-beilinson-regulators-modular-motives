-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Defs
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! Arithmetic and bookkeeping steps of Sections 3, 4, 6, 8, 9, 10. -/

namespace ModBeilinsonReg
open Polynomial

/-- **Sections 3 and 4, degrees**: if `2(n-1) > D` then `q = 2n - D - 1 ≥ 2` (Section 3), and
with `r = 2n - D - 2`, `b = n - 1` one has `2b - r = D` (Section 4). -/
public theorem sec3_sec4_degrees_proof (D n : ℤ) (h : D < 2 * (n - 1)) :
    2 ≤ 2 * n - D - 1 ∧ 2 * (n - 1) - (2 * n - D - 2) = D := by
  constructor <;> omega

/-- **Sections 6 and 9, parity**: for `k` even, `d = k + 1` is odd, so no cycle class (in even
degree `2c`) lies in degree `d` (Lemma 6.1); and `(-1)^k = 1` (the inversion count in Section 9,
for `h = k, l`). -/
public theorem parity_facts_proof (k : ℕ) (hk : Even k) :
    Odd (k + 1) ∧ (∀ c : ℕ, 2 * c ≠ k + 1) ∧ (-1 : ℤ) ^ k = 1 := by
  refine ⟨hk.add_one, ?_, hk.neg_one_pow⟩
  intro c hc
  obtain ⟨r, hr⟩ := hk
  omega

/-- **Section 4, faces of the homotopy**: in characteristic `p`, the coordinate
`(1 - u) t + u t^p` of `h_r` satisfies `(1-u)t + ut^p - ε = (t - ε)((1 - u) + u (t - ε)^(p-1))`
for `ε = 0, 1`, and `ε^p = ε`. -/
public theorem sec4_face_factorization_proof {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (t u : R) :
    (1 - u) * t + u * t ^ p = t * ((1 - u) + u * t ^ (p - 1)) ∧
      (1 - u) * t + u * t ^ p - 1 = (t - 1) * ((1 - u) + u * (t - 1) ^ (p - 1)) ∧
      (0 : R) ^ p = 0 ∧ (1 : R) ^ p = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hsplit : ∀ x : R, x ^ p = x * x ^ (p - 1) := by
    intro x
    rw [← pow_succ']
    congr 1
    omega
  have hsub : (t - 1) ^ p = t ^ p - 1 := by
    rw [sub_pow_char, one_pow]
  refine ⟨?_, ?_, zero_pow hp0, one_pow p⟩
  · rw [hsplit t]
    ring
  · have hexp : (t - 1) * (u * (t - 1) ^ (p - 1)) = u * (t ^ p - 1) := by
      rw [← hsub, hsplit (t - 1)]
      ring
    rw [mul_add, hexp]
    ring

/-- **(16) and (3)**: with `D = k + l + 2`, `n = D - j`, `m = k + l - 2j`: the condition
`m > 0` of (3) is `2j < k + l` (abstract), and then `2(n-1) - D = m`,
`n - (D/2 + 1) = m/2 > 0`, so `2(n-1) > D` (the hypothesis of Theorem A). -/
public theorem eq16_range_proof (k l j : ℕ) :
    (0 < (k : ℤ) + l - 2 * j ↔ 2 * j < k + l) ∧
      (2 * j < k + l →
        2 * (((k : ℤ) + l + 2 - j) - 1) - ((k : ℤ) + l + 2) = (k : ℤ) + l - 2 * j ∧
          ((k : ℚ) + l + 2 - j) - (((k : ℚ) + l + 2) / 2 + 1) = ((k : ℚ) + l - 2 * j) / 2 ∧
          0 < ((k : ℚ) + l - 2 * j) / 2 ∧
          (k : ℤ) + l + 2 < 2 * (((k : ℤ) + l + 2 - j) - 1)) := by
  refine ⟨by omega, fun h => ⟨by ring, by ring, ?_, by omega⟩⟩
  have hq : (2 * j : ℚ) < k + l := by exact_mod_cast h
  linarith

/-- **Section 8, self-products**: for `f = g` (so `k = l`) and `m = 2k - 2j > 0` with `j ≤ k`,
one has `j < k` and `n = 2k + 2 - j ≥ k + 3 > k + 2`. -/
public theorem sec8_self_product_proof (k j : ℕ) (hj : j ≤ k) (hm : 0 < (k : ℤ) + k - 2 * j) :
    j < k ∧ k + 3 ≤ k + k + 2 - j ∧ k + 2 < k + k + 2 - j := by
  refine ⟨by omega, by omega, by omega⟩

/-- **Section 8, the archimedean factor at `z = j + 1`**: with `0 ≤ j ≤ min(k, l)`, the first
factor `Γ(z)` is finite there (`Γ(j + 1) = j!`), the second factor `Γ(z - k - 1)` is evaluated at
the nonpositive integer `j - k` (a pole), and the reflection `z ↦ D + 1 - z` sends `j + 1` to
`n = D - j`. -/
public theorem sec8_gamma_factor_at_j1_proof (k l j : ℕ) (hj : j ≤ min k l) :
    Complex.Gamma ((j : ℂ) + 1) = (j.factorial : ℂ) ∧ ((j : ℤ) + 1) - k - 1 ≤ 0 ∧
      ((k : ℤ) + l + 2) + 1 - (j + 1) = ((k : ℤ) + l + 2) - j := by
  have hjk : j ≤ k := le_trans hj (min_le_left k l)
  exact ⟨Complex.Gamma_nat_eq_factorial j, by omega, by ring⟩

/-- **Section 8, Hodge types**: for `k ≤ l` and `0 ≤ j ≤ k`, `n = D - j ≥ l + 2`, and exactly
one of the four first Hodge indices `0, k + 1, l + 1, D` (with multiplicity) is `≥ n`, so the
filtration `Fil^n` in (5) has dimension one. -/
public theorem sec8_hodge_count_proof (k l j : ℕ) (hkl : k ≤ l) (hj : j ≤ k) :
    l + 2 ≤ k + l + 2 - j ∧
      (({0, k + 1, l + 1, k + l + 2} : Multiset ℕ).filter (fun x => k + l + 2 - j ≤ x)).card =
        1 := by
  refine ⟨by omega, ?_⟩
  have h1 : ¬ (k + l + 2 - j ≤ 0) := by omega
  have h2 : ¬ (k + l + 2 - j ≤ k + 1) := by omega
  have h3 : ¬ (k + l + 2 - j ≤ l + 1) := by omega
  have h4 : k + l + 2 - j ≤ k + l + 2 := by omega
  simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton, h1, h2,
    h3, h4, ite_false, ite_true, zero_add, Multiset.card_singleton]

/-- **Section 8, the Euler correction of [BC, Remark 10.3(1)]**: for `m > 0`,
`R_{f,g,N}(j+1) = Π_{p | N} (1 - p^m) ≠ 0` (no exception at `m = 2`). -/
public theorem sec8_euler_factor_ne_zero_proof (N m : ℕ) (hm : 0 < m) :
    ∏ p ∈ N.primeFactors, (1 - (p : ℤ) ^ m) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hp1 : (1 : ℤ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hpow : (1 : ℤ) < (p : ℤ) ^ m := one_lt_pow₀ hp1 hm.ne'
  intro h
  linarith

/-- **Theorem B, the example**: for the square of Ramanujan's weight-twelve form
(`k = l = 10`), the admissible `j` (`0 ≤ j ≤ 10`, `m = 20 - 2j > 0`) give the derivatives at
`j + 1 = 1, ..., 10`: ten values. -/
public theorem thmB_ramanujan_ten_proof :
    ((Finset.range 11).filter (fun j : ℕ => j ≤ min 10 10 ∧ (0 : ℤ) < 10 + 10 - 2 * (j : ℤ))).image
      (· + 1) = Finset.Icc 1 10 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ⟨ha, hmin, hpos⟩, rfl⟩
    simp only [min_self] at hmin
    omega
  · intro hx
    refine ⟨x - 1, ⟨by omega, by simp only [min_self]; omega, by omega⟩, by omega⟩

/-- **Section 9, degrees and twists**: with `D = k+l+2`, `n = D-j`, `m = k+l-2j`, `a = k-j`,
`b = l-j`, `r = k+l-j`: `(m+1) + 2(j+1) = D+1`, `(m+1) + (j+1) = n`,
`(D + 2 - 4, n - 2) = (k + l, k + l - j)` in (18), `a + b = m`, `r = l + a`, `D - r - 2 = j`. -/
public theorem sec9_degrees_proof (k l j : ℕ) :
    ((k : ℤ) + l - 2 * j + 1) + 2 * ((j : ℤ) + 1) = ((k : ℤ) + l + 2) + 1 ∧
      ((k : ℤ) + l - 2 * j + 1) + ((j : ℤ) + 1) = (k : ℤ) + l + 2 - j ∧
      ((k : ℤ) + l + 2) + 2 - 4 = (k : ℤ) + l ∧ ((k : ℤ) + l + 2 - j) - 2 = (k : ℤ) + l - j ∧
      ((k : ℤ) - j) + ((l : ℤ) - j) = (k : ℤ) + l - 2 * j ∧
      (k : ℤ) + l - j = (l : ℤ) + ((k : ℤ) - j) ∧
      ((k : ℤ) + l + 2) - ((k : ℤ) + l - j) - 2 = j := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- **Section 9**: the divisor `β = N^2 [0] - Σ_v [v]` has degree zero. -/
public theorem sec9_beta_degree_zero_proof (N : ℕ) [NeZero N] :
    ∑ v : Fin 2 → ZMod N, betaDiv N v = 0 := by
  simp [betaDiv, Finset.sum_sub_distrib, ZMod.card]

/-- **Section 10, exponents**: with `a = k-j`, `b = l-j`, `w = b-a`, `m = k+l-2j`, `n = D-j`:
the reflection `u ↦ 1 - w - u` sends `a + 1` to `-b`; `z = u + l + 1` is `j + 1` at `u = -b` and
`n` at `u = a + 1`; `u + w = -a` at `u = -b`; `w + 2(a+1) = m + 2` in (19); the exponent in (22)
is `j + a + 1 + b - j - 1 = m`, which is even for `k, l` even; and `i^D = ±1`. -/
public theorem sec10_exponents_proof (k l j : ℕ) (hk : Even k) (hl : Even l) :
    1 - (((l : ℤ) - j) - ((k : ℤ) - j)) - (((k : ℤ) - j) + 1) = -((l : ℤ) - j) ∧
      -((l : ℤ) - j) + l + 1 = (j : ℤ) + 1 ∧
      (((k : ℤ) - j) + 1) + l + 1 = (k : ℤ) + l + 2 - j ∧
      -((l : ℤ) - j) + (((l : ℤ) - j) - ((k : ℤ) - j)) = -((k : ℤ) - j) ∧
      (((l : ℤ) - j) - ((k : ℤ) - j)) + 2 * (((k : ℤ) - j) + 1) = ((k : ℤ) + l - 2 * j) + 2 ∧
      (j : ℤ) + ((k : ℤ) - j) + 1 + ((l : ℤ) - j) - j - 1 = (k : ℤ) + l - 2 * j ∧
      Even ((k : ℤ) + l - 2 * j) ∧
      (Complex.I ^ (k + l + 2) = 1 ∨ Complex.I ^ (k + l + 2) = -1) := by
  obtain ⟨a, ha⟩ := hk
  obtain ⟨b, hb⟩ := hl
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, ?_, ?_⟩
  · refine ⟨(a : ℤ) + b - j, ?_⟩
    rw [ha, hb]
    push_cast
    ring
  · have hD : k + l + 2 = 2 * (a + b + 1) := by omega
    rw [hD, pow_mul, Complex.I_sq]
    exact neg_one_pow_eq_or ℂ (a + b + 1)

/-- **Section 10, the case `w = 0`**: the additional terms `1/(u-1) - 1/u` are invariant under
the reflection `u ↦ 1 - u`. -/
public theorem sec10_w0_terms_proof (u : ℂ) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    1 / ((1 - u) - 1) - 1 / (1 - u) = 1 / (u - 1) - 1 / u := by
  rw [show (1 - u) - 1 = -u by ring, show 1 - u = -(u - 1) by ring, div_neg, div_neg]
  ring

end ModBeilinsonReg
