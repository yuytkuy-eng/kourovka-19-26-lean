import Hamidoune.Coset
import Mathlib.Data.Rat.Cast.Order

/-!
# Kourovka Notebook 19.26, Hamidoune's inequality

The quotient table on A and B⁻¹ records precisely the products in AB.
Outside the doubly represented set each entry occurs at most once.
-/
namespace K1926
open Finset
universe u
variable {G : Type u} [Group G] {A B : Finset G} {z : G}

noncomputable def products (A B : Finset G) : Finset G := by
  classical
  exact (A ×ˢ B).image fun t => t.1 * t.2

theorem mem_products : z ∈ products A B ↔ ∃ a ∈ A, ∃ b ∈ B, a*b = z := by
  classical
  simp [products,and_assoc]

/-- Two different ordered pairs give the same product. -/
def Twice (A B : Finset G) (z : G) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ A, ∃ d ∈ B,
    (a,b) ≠ (c,d) ∧ a*b = z ∧ c*d = z

noncomputable def doubles (A B : Finset G) : Finset G := by
  classical
  exact (products A B).filter (Twice A B)

theorem mem_doubles : z ∈ doubles A B ↔ Twice A B z := by
  classical
  rw [doubles,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨a,ha,b,hb,_,_,_,_,_,e,_⟩ := h
  exact mem_products.mpr ⟨a,ha,b,hb,e⟩

theorem doubles_sub (A B : Finset G) : doubles A B ⊆ products A B := by
  classical
  exact filter_subset _ _

section Table
variable [DecidableEq G]

theorem sparse_products (A B : Finset G) : Sparse (doubles A B) A (rev B) := by
  intro a ha b hb c hc d hd hn he
  have eq : (a,b⁻¹) = (c,d⁻¹) := by
    by_contra ne
    exact hn (mem_doubles.mpr ⟨a,ha,b⁻¹,mem_rev.mp hb,c,hc,d⁻¹,mem_rev.mp hd,ne,rfl,he.symm⟩)
  exact ⟨congrArg Prod.fst eq,inv_injective (congrArg Prod.snd eq)⟩

theorem count_misses (A B : Finset G) :
    E (doubles A B) A (rev B) + sz (doubles A B) = sz (products A B) := by
  suffices e : E (doubles A B) A (rev B) = sz (products A B \ doubles A B) by
    rw [e]; exact sz_split (doubles_sub A B)
  unfold E sz
  apply congrArg Int.ofNat
  apply card_bij (fun p _ => p.1 * p.2⁻¹)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,he⟩ := mem_misses.mp h
    exact mem_sdiff.mpr ⟨mem_products.mpr ⟨a,ha,_,mem_rev.mp hb,rfl⟩,he⟩
  · rintro ⟨a,b⟩ h ⟨c,d⟩ g e
    obtain ⟨ha,hb,hm⟩ := mem_misses.mp h
    obtain ⟨hc,hd,_⟩ := mem_misses.mp g
    obtain ⟨rfl,rfl⟩ := sparse_products A B a ha b hb c hc d hd hm e
    rfl
  · intro w hw
    obtain ⟨h,k⟩ := mem_sdiff.mp hw
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_products.mp h
    exact ⟨(a,b⁻¹),mem_misses.mpr ⟨ha,mem_rev.mpr (by simpa),by simpa⟩,by simp⟩

end Table

/-- An integer formulation with no rounding of the half-cardinalities. -/
theorem kourovka_19_26 (A B : Finset G) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    2 * (A.card + B.card) ≤
      (products A B).card + (doubles A B).card + 2 * cap (doubles A B) := by
  classical
  have hp : 2 ≤ sz A := by unfold sz; omega
  have hq : 2 ≤ sz (rev B) := by rw [sz_rev]; unfold sz; omega
  have h := sharp (cap_bound _) (two_cap _) hp hq (sparse_products A B)
  have m := count_misses A B
  rw [F,sz_rev] at h
  unfold sz at h m
  omega

/-- The precise half-weighted inequality over the rationals. The maximum
in cap includes 2 and all sizes of left cosets contained in doubles A B. -/
theorem hamidoune (A B : Finset G) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    (A.card : ℚ) + B.card - (products A B).card / 2 - (doubles A B).card / 2
      ≤ (cap (doubles A B) : ℚ) := by
  have h : (2 : ℚ) * (A.card + (B.card : ℚ)) ≤
      (products A B).card + (doubles A B).card + 2 * (cap (doubles A B) : ℚ) := by
    exact_mod_cast kourovka_19_26 A B ha hb
  linarith

end K1926

#print axioms K1926.kourovka_19_26
#print axioms K1926.hamidoune
