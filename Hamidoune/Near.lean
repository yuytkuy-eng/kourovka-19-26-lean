import Hamidoune.Stability

/-! If a rectangle beats the coset bound, its score is at most three
times the size of a block with just one element outside D. This bound
allows repeated missing entries. -/
namespace K1926
open Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
variable {D P Q R S : Finset G}
variable {k : ℤ}

theorem Block.inv (h : Block P) : Block (rev P) := by
  intro a ha b hb c hc
  rw [mem_rev] at ha hb hc ⊢
  simpa [mul_assoc] using h _ hc _ hb _ ha

theorem Block.translate (h : Block P) (x) : Block (tr P x) := by
  intro a ha b hb c hc
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
  rw [mul_shift,← mul_assoc]
  exact mem_image_of_mem _ (h r hr s hs t ht)

theorem rev_diff (P Q : Finset G) : rev P \ rev Q = rev (P \ Q) := by
  ext; simp [mem_rev]

theorem col_shape (D P : Finset G) (q) : sz (tr P q⁻¹ \ D) = E D P {q} := by
  have hh : tr P q⁻¹ \ D = tr (P \ tr D q) q⁻¹ := by
    ext x; simp [mem_tr,mul_assoc]
  rw [hh,sz_tr,col_count]

def Bounded (D : Finset G) (k : ℤ) : Prop :=
  ∀ C, Block C → C ⊆ D → sz C ≤ k

def Almost (D : Finset G) (n : ℤ) : Prop :=
  ∃ C, Block C ∧ sz (C \ D) = 1 ∧ n ≤ 3 * sz C

theorem Bounded.inv (h : Bounded D k) : Bounded (rev D) k := by
  intro C hc hs
  rw [← sz_rev C]
  apply h _ hc.inv
  intro a ha
  have e := mem_rev.mp (hs (mem_rev.mp ha))
  simpa using e

theorem Almost.inv {n : ℤ} (h : Almost (rev D) n) : Almost D n := by
  obtain ⟨C,hc,he,hn⟩ := h
  have eq := rev_diff C (rev D)
  rw [rev_rev] at eq
  exact ⟨_,hc.inv,by rw [eq,sz_rev,he],by rwa [sz_rev]⟩

theorem col_sums (D P Q : Finset G) :
    E D P Q = ∑ q ∈ Q, E D P {q} := by
  induction Q using Finset.induction_on with
  | empty => simp [sz,E,misses]
  | @insert q Q hq ih =>
    have e := eSplit' D P
      (show {q} ⊆ insert q Q from singleton_subset_iff.mpr (mem_insert_self _ _))
    rw [sdiff_singleton_eq_erase,erase_insert hq,ih] at e
    rw [sum_insert hq,add_comm]
    exact e.symm

theorem col_caps (D P Q : Finset G) :
    ((∀ q ∈ Q, E D P {q} ≤ 1) → E D P Q ≤ sz Q) ∧
    ((∀ q ∈ Q, 1 ≤ E D P {q}) → sz Q ≤ E D P Q) := by
  rw [col_sums]
  induction Q using Finset.induction_on with
  | empty => simp [sz]
  | @insert q Q hq ih =>
    rw [sum_insert hq]
    have e : sz (insert q Q) = sz Q + 1 := by
      have ee := sz_erase (mem_insert_self q Q)
      rw [erase_insert hq] at ee; omega
    constructor
    · intro h
      have h1 := h q (mem_insert_self _ _)
      have h2 := ih.1 fun x hx => h x (mem_insert_of_mem hx)
      omega
    · intro h
      have h1 := h q (mem_insert_self _ _)
      have h2 := ih.2 fun x hx => h x (mem_insert_of_mem hx)
      omega

theorem Best.almost (h : Best D P Q) (bd : Bounded D k) (hk : 2 ≤ k)
    (big : 2 * (sz D + k) < F D P Q) (le : sz Q ≤ sz P) : Almost D (F D P Q) := by
  have hi : 2 * sz D + 4 < F D P Q := by omega
  have blk := h.block hi le
  have th := h.thin hi
  have large : k < sz Q := by
    have := two_cols D P h.hq
    unfold F at big; omega
  have gap (p) (_ : p ∈ P) : 1 ≤ E D {p} Q := by
    have miss : ¬tr Q p⁻¹ ⊆ rev D := by
      intro e
      have hh := bd.inv _ (blk.translate p⁻¹) e
      rw [sz_tr] at hh
      omega
    obtain ⟨x,hx,hy⟩ := not_subset.mp miss
    have h1 := sz_pos.mpr (show (tr Q p⁻¹ \ rev D).Nonempty from
      ⟨x,mem_sdiff.mpr ⟨hx,hy⟩⟩)
    rw [col_shape,flipE] at h1
    omega
  have up := (col_caps D P Q).1 th.2
  have lo := (col_caps (rev D) Q P).2 (by simpa only [flipE] using gap)
  rw [flipE] at lo
  obtain ⟨p,hp⟩ := sz_pos.mp (show 0 < sz P by have := h.hp; omega)
  have e := le_antisymm (th.1 p hp) (gap p hp)
  apply Almost.inv
  refine ⟨_,blk.translate p⁻¹,by rw [col_shape,flipE,e],?_⟩
  rw [sz_tr]; unfold F; omega

theorem near_block (bd : Bounded D k) (hk : 2 ≤ k) (hp : 2 ≤ sz P) (hq : 2 ≤ sz Q)
    (big : 2 * (sz D + k) < F D P Q) : Almost D (F D P Q) := by
  obtain ⟨A,B,h⟩ := exists_best D hp hq
  have up := (h.best P Q hp hq).1
  have ex : Almost D (F D A B) := by
    rcases le_total (sz B) (sz A) with l|l
    · exact h.almost bd hk (big.trans_le up) l
    · apply Almost.inv
      rw [← flipF D A B]
      exact h.flip.almost bd.inv hk (by rw [sz_rev,flipF]; exact big.trans_le up) l
  obtain ⟨C,hc,he,hn⟩ := ex
  exact ⟨C,hc,he,up.trans hn⟩

theorem rough (bd : Bounded D k) (hk : 2 ≤ k) (hp : 2 ≤ sz P) (hq : 2 ≤ sz Q) :
    F D P Q ≤ 2 * (sz D + k) ∨ F D P Q ≤ 3 * (sz D + 1) := by
  by_cases he : F D P Q ≤ 2 * (sz D + k)
  · exact Or.inl he
  obtain ⟨C,_,h1,h2⟩ := near_block bd hk hp hq (lt_of_not_ge he)
  have hj := sz_le (inter_subset_right : C ∩ D ⊆ D)
  have hj' : sz (C \ D) + sz (C ∩ D) = sz C := by
    unfold sz; exact_mod_cast card_sdiff_add_card_inter C D
  right; omega

end K1926
