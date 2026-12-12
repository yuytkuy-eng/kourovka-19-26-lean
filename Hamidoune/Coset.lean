import Hamidoune.Sharp
import Mathlib.Data.Finset.Powerset

/-! Translate the internal ternary closure condition into ordinary left
cosets of subgroups. The maximum explicitly includes 2, also when D is empty. -/
namespace K1926
open Finset
universe u
variable {G : Type u} [Group G] {D C : Finset G}

/-- C is the full left coset gH. -/
def IsLeftCoset (C : Finset G) : Prop :=
  ∃ (g : G) (H : Subgroup G), ∀ x, x ∈ C ↔ g⁻¹*x ∈ H

theorem Block.isCoset (h : Block C) (ne : C.Nonempty) : IsLeftCoset C := by
  obtain ⟨g,hg⟩ := ne
  let H : Subgroup G :=
    { carrier := {a | g*a ∈ C}
      one_mem' := by change g*1 ∈ C; simpa
      mul_mem' := by
        intro a b ha hb
        change g*a ∈ C at ha
        change g*b ∈ C at hb
        change g*(a*b) ∈ C
        simpa [mul_assoc] using h _ ha _ hg _ hb
      inv_mem' := by
        intro a ha
        change g*a ∈ C at ha
        change g*a⁻¹ ∈ C
        simpa [mul_assoc] using h _ hg _ ha _ hg }
  refine ⟨g,H,fun x => ?_⟩
  change x ∈ C ↔ g*(g⁻¹*x) ∈ C
  simp

theorem IsLeftCoset.block (h : IsLeftCoset C) : Block C := by
  obtain ⟨g,H,e⟩ := h
  intro a ha b hb c hc
  apply (e _).mpr
  have m := H.mul_mem (H.mul_mem ((e _).mp ha) (H.inv_mem ((e _).mp hb))) ((e _).mp hc)
  simpa [mul_assoc] using m

noncomputable def sizes (D : Finset G) : Finset ℕ := by
  classical
  exact insert 2 ((D.powerset.filter IsLeftCoset).image Finset.card)

theorem sizes_spec {n : ℕ} : n ∈ sizes D ↔
    n = 2 ∨ ∃ C ⊆ D, IsLeftCoset C ∧ C.card = n := by
  classical
  simp [sizes,and_assoc]

theorem two_mem (D : Finset G) : 2 ∈ sizes D := sizes_spec.mpr (Or.inl rfl)

noncomputable def cap (D : Finset G) : ℕ := (sizes D).max' ⟨2,two_mem D⟩

theorem two_cap (D : Finset G) : (2 : ℤ) ≤ cap D := by
  have h : 2 ≤ cap D := le_max' _ _ (two_mem D)
  omega

theorem cap_bound [DecidableEq G] (D : Finset G) : Bounded D (cap D) := by
  intro C h s
  by_cases e : C.Nonempty
  · have u : C.card ∈ sizes D := sizes_spec.mpr (Or.inr ⟨C,s,h.isCoset e,rfl⟩)
    exact Int.ofNat_le.mpr (le_max' _ _ u)
  · have m := mt sz_pos.mp e
    have := two_cap D
    omega

theorem attained (D : Finset G) :
    cap D = 2 ∨ ∃ C ⊆ D, IsLeftCoset C ∧ C.card = cap D :=
  sizes_spec.mp (max'_mem _ _)

end K1926
