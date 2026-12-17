-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ModBeilinsonReg.Defs
public import Mathlib.Data.Nat.Prime.Basic

/-! Finite composition of the local corrections and projection of the resulting image. -/

namespace ModBeilinsonReg

public theorem thmA_all_primes_proof {H Del Del' : Type} [AddCommGroup H] [AddCommGroup Del]
    [AddCommGroup Del'] (M : ℕ → Type) [∀ p, AddCommGroup (M p)] (bd : ∀ p, H →+ M p)
    (reg : H →+ Del) (Ops : Set (H →+ H))
    (hfin : ∀ x : H, {p : ℕ | p.Prime ∧ bd p x ≠ 0}.Finite)
    (hfunct : ∀ γ ∈ Ops, ∀ p (x : H), bd p x = 0 → bd p (γ x) = 0)
    (hreg : ∀ γ ∈ Ops, ∀ x : H, reg (γ x) = reg x)
    (hkill : ∀ p, p.Prime → ∃ γ ∈ Ops, ∀ x : H, bd p (γ x) = 0) (π : Del →+ Del') :
    reg '' {x : H | ∀ p, p.Prime → bd p x = 0} = Set.range reg ∧
      (π.comp reg) '' {x : H | ∀ p, p.Prime → bd p x = 0} = Set.range (π.comp reg) := by
  have replaceClass (x : H) :
      ∃ y : H, (∀ p, p.Prime → bd p y = 0) ∧ reg y = reg x := by
    let S := {p : ℕ | p.Prime ∧ bd p x ≠ 0}
    have step (I : Set ℕ) (hI : I.Finite) (hle : I ⊆ S) :
        ∃ y : H, reg y = reg x ∧ ∀ p : ℕ, (p ∈ I ∨ bd p x = 0) → bd p y = 0 := by
      induction I, hI using Set.Finite.induction_on with
      | empty => exact ⟨x, rfl, by simp⟩
      | @insert p I _ _ ih =>
        obtain ⟨y, hy, hkeep⟩ := ih (Set.Subset.trans (Set.subset_insert p I) hle)
        obtain ⟨γ, hγ, hγp⟩ := hkill p (hle (Set.mem_insert p I)).1
        refine ⟨γ y, (hreg γ hγ y).trans hy, ?_⟩
        intro q hq
        rcases hq with (hq | hq) | hq
        · subst q
          exact hγp y
        · exact hfunct γ hγ q y (hkeep q (.inl hq))
        · exact hfunct γ hγ q y (hkeep q (.inr hq))
    obtain ⟨y, hy, hy'⟩ := step S (hfin x) (Set.Subset.refl S)
    refine ⟨y, ?_, hy⟩
    intro p hp
    apply hy'
    by_cases hz : bd p x = 0
    · exact .inr hz
    · exact .inl ⟨hp, hz⟩
  constructor
  · refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, he⟩ := replaceClass x
    exact ⟨y, hy, he⟩
  · refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, he⟩ := replaceClass x
    exact ⟨y, hy, congrArg π he⟩

public theorem thmB_from_thmA_proof {H Del Del' : Type} [AddCommGroup H] [AddCommGroup Del]
    [AddCommGroup Del'] (M : ℕ → Type) [∀ p, AddCommGroup (M p)] (bd : ∀ p, H →+ M p)
    (reg : H →+ Del) (Ops : Set (H →+ H))
    (hfin : ∀ x : H, {p : ℕ | p.Prime ∧ bd p x ≠ 0}.Finite)
    (hfunct : ∀ γ ∈ Ops, ∀ p (x : H), bd p x = 0 → bd p (γ x) = 0)
    (hreg : ∀ γ ∈ Ops, ∀ x : H, reg (γ x) = reg x)
    (hkill : ∀ p, p.Prime → ∃ γ ∈ Ops, ∀ x : H, bd p (γ x) = 0) (π : Del →+ Del') (ξ : H) :
    ∃ x : H, (∀ p, p.Prime → bd p x = 0) ∧ π (reg x) = π (reg ξ) := by
  have h := (thmA_all_primes_proof M bd reg Ops hfin hfunct hreg hkill π).2
  have hx := Set.mem_range_self (f := π.comp reg) ξ
  rw [← h] at hx
  exact hx

end ModBeilinsonReg
