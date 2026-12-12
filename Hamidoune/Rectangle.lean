import Hamidoune.Basic

/-! Counting identities. Moving the first coordinate to a union and
the second to an intersection cannot lower the sum of the two scores. -/
namespace K1926
open Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
variable {D P Q R S : Finset G}

theorem eUI (D P R Q : Finset G) :
    E D (P ∪ R) Q + E D (P ∩ R) Q = E D P Q + E D R Q := by
  have u : misses D (P ∪ R) Q = misses D P Q ∪ misses D R Q := by
    ext ⟨p,q⟩; simp [or_and_right]
  have i : misses D (P ∩ R) Q = misses D P Q ∩ misses D R Q := by
    ext ⟨p,q⟩; simp; tauto
  unfold E; rw [u,i]; exact sz_ui _ _

theorem eUI' (D P Q S : Finset G) :
    E D P (Q ∪ S) + E D P (Q ∩ S) = E D P Q + E D P S := by
  simpa only [flipE] using eUI (rev D) Q S P

theorem eSplit (D : Finset G) (h : R ⊆ P) (Q : Finset G) :
    E D (P \ R) Q + E D R Q = E D P Q := by
  have u : (P \ R) ∪ R = P := by ext p; simp; have hh : p ∈ R → p ∈ P := fun a => h a; tauto
  have i : (P \ R) ∩ R = ∅ := by ext p; simp
  have z : E D ∅ Q = 0 := by simp [E,sz,misses]
  have e := eUI D (P \ R) R Q
  rw [u,i,z,add_zero] at e
  exact e.symm

theorem eSplit' (D P : Finset G) (h : S ⊆ Q) :
    E D P (Q \ S) + E D P S = E D P Q := by
  simpa only [flipE] using eSplit (rev D) h P

theorem uncross (D P Q R S : Finset G) :
    F D P Q + F D R S ≤ F D (P ∪ R) (Q ∩ S) + F D (P ∩ R) (Q ∪ S) := by
  have h : P ∩ R ⊆ P := inter_subset_left
  have g : P ∩ R ⊆ R := inter_subset_right
  have h1 := emono D (Subset.refl (P \ (P ∩ R))) (inter_subset_left : Q ∩ S ⊆ Q)
  have h2 := emono D (Subset.refl (R \ (P ∩ R))) (inter_subset_right : Q ∩ S ⊆ S)
  have := eUI D P R (Q ∩ S)
  have h3 := eUI' D (P ∩ R) Q S
  have h4 := eSplit D h Q
  have h5 := eSplit D g S
  have h6 := eSplit D h (Q ∩ S)
  have h7 := eSplit D g (Q ∩ S)
  have h8 := sz_ui P R
  have h9 := sz_ui Q S
  unfold F
  omega

theorem mem_tr {x y : G} : x ∈ tr D y ↔ x*y⁻¹ ∈ D := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    simpa
  · exact fun h => mem_image.mpr ⟨_,h,inv_mul_cancel_right _ _⟩

theorem col_count (D P : Finset G) (q : G) : E D P {q} = sz (P \ tr D q) := by
  have h : misses D P {q} = (P \ tr D q) ×ˢ {q} := by
    ext ⟨a,b⟩; by_cases hb : b = q
    · simp [mem_tr,hb]
    · simp [mem_tr,hb,Ne.symm hb]
  simp [E,h,sz]

theorem col_bound (D P : Finset G) (q : G) : sz P ≤ sz D + E D P {q} := by
  rw [col_count]
  have h := sz_le (inter_subset_right : P ∩ tr D q ⊆ tr D q)
  rw [sz_tr] at h
  have g := card_sdiff_add_card_inter P (tr D q)
  unfold sz at *
  omega

theorem col_total (D P Q : Finset G) : (sz P - sz D) * sz Q ≤ E D P Q := by
  induction Q using Finset.induction_on with
  | empty => simp [sz,E,misses]
  | @insert q Q hq ih =>
    have s : {q} ⊆ insert q Q := singleton_subset_iff.mpr (mem_insert_self _ _)
    have e : insert q Q \ {q} = Q := by
      ext x; simp; by_cases hx : x = q <;> simp [hx,hq]
    have h := eSplit' D P s
    have k := sz_split s
    rw [e] at h
    rw [e,sz_one] at k
    rw [← k,mul_add,mul_one]
    have := col_bound D P q
    omega

theorem two_cols (D P : Finset G) (hq : 2 ≤ sz Q) :
    2 * (sz P - sz D) ≤ E D P Q := by
  by_cases e : sz P ≤ sz D
  · have := enn D P Q; omega
  · rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left hq (by omega)) (col_total D P Q)

theorem two_rows (D Q : Finset G) (hp : 2 ≤ sz P) :
    2 * (sz Q - sz D) ≤ E D P Q := by
  simpa only [sz_rev,flipE] using two_cols (rev D) Q hp

theorem high (hq : 2 ≤ sz Q) (h : 2 * sz D + 4 < F D P Q) :
    sz P ≤ sz D + 1 ∧ 3 ≤ sz Q := by
  have t := two_cols D P hq
  have u := col_total D P Q
  unfold F at h
  constructor
  · by_contra! he
    have ha : 0 ≤ sz P - sz D - 2 := by omega
    have hb : 0 ≤ sz Q - 2 := by omega
    nlinarith [mul_nonneg ha hb]
  · omega

end K1926
