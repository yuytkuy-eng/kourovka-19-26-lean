import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! Rectangles in the quotient table of a group. We count every position
whose entry is outside the prescribed set D, including repeated entries. -/
namespace K1926
open Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
variable {D P Q R S : Finset G}

def sz {α : Type*} (A : Finset α) : ℤ := A.card

section Size
variable {α : Type*} [DecidableEq α] {A B : Finset α}

omit [DecidableEq α] in
theorem sz_nn (A : Finset α) : 0 ≤ sz A := Int.ofNat_nonneg _
omit [DecidableEq α] in
theorem sz_le (h : A ⊆ B) : sz A ≤ sz B := Int.ofNat_le.mpr (card_le_card h)
omit [DecidableEq α] in
theorem sz_pos : 0 < sz A ↔ A.Nonempty := by simp [sz,card_pos]
omit [DecidableEq α] in
theorem sz_one (a : α) : sz {a} = 1 := by simp [sz]

theorem sz_split (h : A ⊆ B) : sz (B \ A) + sz A = sz B := by
  unfold sz; exact_mod_cast card_sdiff_add_card_eq_card h

theorem sz_ui (A B : Finset α) : sz (A ∪ B) + sz (A ∩ B) = sz A + sz B := by
  unfold sz; exact_mod_cast card_union_add_card_inter A B

theorem sz_erase {a : α} (h : a ∈ A) : sz (A.erase a) = sz A - 1 := by
  have hh := card_pos.mpr (show A.Nonempty from ⟨a,h⟩)
  unfold sz; rw [card_erase_of_mem h]; omega

omit [DecidableEq α] in
theorem eq_from_size (h : A ⊆ B) (e : sz B ≤ sz A) : A = B :=
  eq_of_subset_of_card_le h (Int.ofNat_le.mp e)

omit [DecidableEq α] in
theorem sz_img {β : Type*} [DecidableEq β] (A : Finset α) {f : α → β}
    (hf : Function.Injective f) : sz (A.image f) = sz A := by
  unfold sz; rw [card_image_of_injective _ hf]

end Size

def rev (P : Finset G) := P.image (·⁻¹)
def tr (P : Finset G) (x : G) := P.image (· * x)

theorem sz_tr (P : Finset G) (x) : sz (tr P x) = sz P :=
  sz_img _ (fun _ _ h => mul_right_cancel h)
theorem sz_rev (P : Finset G) : sz (rev P) = sz P := sz_img _ inv_injective
theorem mem_rev {x : G} : x ∈ rev P ↔ x⁻¹ ∈ P := by
  constructor
  · rintro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa
  · exact fun h => mem_image.mpr ⟨_,h,inv_inv x⟩

theorem rev_rev (P : Finset G) : rev (rev P) = P := by
  ext; simp [mem_rev]

def misses (D P Q : Finset G) : Finset (G × G) :=
  (P ×ˢ Q).filter fun t => t.1 * t.2⁻¹ ∉ D
def E (D P Q : Finset G) : ℤ := sz (misses D P Q)
def F (D P Q : Finset G) : ℤ := 2 * (sz P + sz Q) - E D P Q

@[simp] theorem mem_misses {p q : G} : (p,q) ∈ misses D P Q ↔
    p ∈ P ∧ q ∈ Q ∧ p * q⁻¹ ∉ D := by simp [misses,and_assoc]

theorem enn (D P Q : Finset G) : 0 ≤ E D P Q := sz_nn _
theorem emono (D : Finset G) (h : P ⊆ R) (g : Q ⊆ S) : E D P Q ≤ E D R S := by
  apply sz_le
  rintro ⟨p,q⟩ ht
  obtain ⟨hp,hq,e⟩ := mem_misses.mp ht
  exact mem_misses.mpr ⟨h hp,g hq,e⟩

theorem flipE (D P Q : Finset G) : E (rev D) Q P = E D P Q := by
  unfold E sz
  apply congrArg Int.ofNat
  apply card_bij (fun t _ => t.swap)
  · rintro ⟨q,p⟩ h
    simpa [mem_rev,and_comm,and_left_comm,and_assoc] using h
  · exact fun _ _ _ _ e => Prod.swap_injective e
  · rintro ⟨p,q⟩ h
    exact ⟨(q,p),by simpa [mem_rev,and_comm,and_left_comm,and_assoc] using h,rfl⟩

theorem flipF (D P Q : Finset G) : F (rev D) Q P = F D P Q := by
  unfold F; rw [flipE,add_comm (sz Q)]

omit [DecidableEq G] in
theorem mul_shift (p q x : G) : p*x*(q*x)⁻¹ = p*q⁻¹ := by simp [mul_assoc]

theorem shiftE (D P Q : Finset G) (x : G) : E D (tr P x) (tr Q x) = E D P Q := by
  symm
  unfold E sz
  apply congrArg Int.ofNat
  apply card_bij (fun t _ => (t.1*x,t.2*x))
  · rintro ⟨p,q⟩ h
    obtain ⟨hp,hq,e⟩ := mem_misses.mp h
    exact mem_misses.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hq,by rwa [mul_shift]⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    exact Prod.ext (mul_right_cancel (congrArg Prod.fst h)) (mul_right_cancel (congrArg Prod.snd h))
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,e⟩ := mem_misses.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact ⟨(p,q),mem_misses.mpr ⟨hp,hq,by rwa [mul_shift] at e⟩,rfl⟩

end K1926
