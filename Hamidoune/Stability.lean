import Hamidoune.Extremal

/-! Uncross an optimal rectangle with a right translate of itself.
The one-column case needs its own estimate since admissible rectangles
have at least two rows and two columns. -/
namespace K1926
open Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
variable {D P Q R S : Finset G}

theorem pair_col (D P : Finset G) {q r : G} (hq : q ∈ Q) (hr : r ∈ Q)
    (hne : q ≠ r) : E D P {q} + E D P {r} ≤ E D P Q := by
  have a := eSplit' D P (singleton_subset_iff.mpr hq)
  have b : {r} ⊆ Q \ {q} :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hr,by simpa using Ne.symm hne⟩)
  have c := emono D (Subset.refl P) b
  omega

theorem overlap (h : Thin D P Q) (hi : 2 * sz D + 4 < F D P Q) (le : sz Q ≤ sz P)
    {q r x : G} (hq : q ∈ Q) (hr : r ∈ Q) (hne : q ≠ r) (he : r*x = q) :
    2 ≤ sz (P ∩ tr P x) ∧ E D (P ∪ tr P x) {q} ≤ 2 := by
  have ht := shiftE D P {r} x
  rw [show tr {r} x = {q} by simp [tr,he]] at ht
  have ea := eUI D P (tr P x) {q}
  have eb := enn D (P ∩ tr P x) {q}
  have ec := h.2 q hq
  have ed := h.2 r hr
  have ee := pair_col D P hq hr hne
  have ef := col_bound D (P ∪ tr P x) q
  have eg := sz_ui P (tr P x)
  rw [sz_tr] at eg
  unfold F at hi
  omega

theorem translated (D P Q : Finset G) (x) :
    2 * F D P Q ≤ F D (P ∪ tr P x) (Q ∩ tr Q x) + F D (P ∩ tr P x) (Q ∪ tr Q x) := by
  have hh : F D (tr P x) (tr Q x) = F D P Q := by
    unfold F; rw [sz_tr,sz_tr,shiftE]
  have h := uncross D P Q (tr P x) (tr Q x)
  rwa [hh,← two_mul] at h

theorem stable (h : Best D P Q) (hi : 2 * sz D + 4 < F D P Q)
    (le : sz Q ≤ sz P) {q r x : G} (hq : q ∈ Q) (hr : r ∈ Q) (he : r*x = q) :
    tr Q x = Q := by
  by_cases hqr : q = r
  · have hx : x = 1 := mul_left_cancel (show r*x = r*1 by rw [he,hqr,mul_one])
    simp [hx,tr]
  obtain ⟨hiP,hcol⟩ := overlap (h.thin hi) hi le hq hr hqr he
  have a := sz_le (subset_union_left : Q ⊆ Q ∪ tr Q x)
  have b := sz_le (subset_union_left : P ⊆ P ∪ tr P x)
  have c := sz_le (inter_subset_left : Q ∩ tr Q x ⊆ Q)
  have hu := h.best _ _ hiP (h.hq.trans a)
  have trf := translated D P Q x
  have lo : F D P Q ≤ F D (P ∪ tr P x) (Q ∩ tr Q x) := by omega
  have hq2 : 2 ≤ sz (Q ∩ tr Q x) := by
    by_contra! hs
    have hq' : q ∈ Q ∩ tr Q x := mem_inter.mpr ⟨hq,mem_image.mpr ⟨r,hr,he⟩⟩
    have e := eq_from_size (singleton_subset_iff.mpr hq') (by rw [sz_one]; omega)
    rw [← e] at lo
    have m := col_bound D (P ∪ tr P x) q
    unfold F at lo hi
    rw [sz_one] at lo
    omega
  have hv := h.best _ _ (h.hp.trans b) hq2
  have h1 := hv.2 lo
  have h2 := hu.2 (by omega)
  have t := sz_ui P (tr P x)
  have s := sz_ui Q (tr Q x)
  rw [sz_tr] at t s
  have u := h1.2 (by omega)
  have heq : Q ∩ tr Q x = Q := eq_from_size inter_subset_left (by omega)
  have hsub : Q ⊆ tr Q x := by
    intro y hy
    exact (mem_inter.mp (show y ∈ Q ∩ tr Q x by rwa [heq])).2
  exact (eq_from_size hsub (sz_tr _ _).le).symm

/-- Finite sets closed under the ternary group operation.
Every nonempty such set is a left coset. -/
def Block (C : Finset G) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a*b⁻¹*c ∈ C

theorem Best.block (h : Best D P Q) (hi : 2 * sz D + 4 < F D P Q)
    (le : sz Q ≤ sz P) : Block Q := by
  intro a ha b hb c hc
  have ht := stable h hi le hc hb (x := b⁻¹*c) (by simp)
  rw [mul_assoc]
  exact ht ▸ (show a*(b⁻¹*c) ∈ tr Q (b⁻¹*c) from mem_image_of_mem _ ha)

end K1926
