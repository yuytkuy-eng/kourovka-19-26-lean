import Hamidoune.Near

/-! Returning to the original product table. The map from missing positions
to group elements is injective. Thus the missing label of a near block
occurs at most once, even inside a smaller rectangle. -/
namespace K1926
open Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
variable {D P Q R S : Finset G}
variable {C A B : Finset G} {k : ℤ}

def Sparse (D P Q : Finset G) := ∀ p ∈ P, ∀ q ∈ Q, ∀ r ∈ P, ∀ s ∈ Q,
  p*q⁻¹ ∉ D → p*q⁻¹ = r*s⁻¹ → p = r ∧ q = s

omit [DecidableEq G] in
theorem Sparse.restrict (h : Sparse D P Q) (a : A ⊆ P) (b : B ⊆ Q) : Sparse D A B :=
  fun p hp q hq r hr s hs => h p (a hp) q (b hq) r (a hr) s (b hs)

theorem Thin.restrict (h : Thin D P Q) (a : A ⊆ P) (b : B ⊆ Q) : Thin D A B :=
  ⟨fun p hp => (emono D (Subset.refl _) b).trans (h.1 p (a hp)),
   fun q hq => (emono D a (Subset.refl _)).trans (h.2 q (b hq))⟩

theorem replace_allowed (D C : Finset G)
    (h : ∀ p ∈ P, ∀ q ∈ Q, p*q⁻¹ ∉ C) :
    misses (D \ C) P Q = misses D P Q := by
  ext ⟨p,q⟩
  simp only [mem_misses,mem_sdiff]
  by_cases hp : p ∈ P
  · by_cases hq : q ∈ Q
    · simp [h _ hp _ hq]
    · simp [hq]
  · simp [hp]

theorem Thin.change (h : Thin D P Q) (hc : ∀ p ∈ P, ∀ q ∈ Q, p*q⁻¹ ∉ C) :
    Thin (D \ C) P Q := by
  constructor
  · intro p hp
    have hh : ∀ a ∈ ({p} : Finset G), ∀ q ∈ Q, a*q⁻¹ ∉ C := by
      intro a ha; rw [mem_singleton.mp ha]; exact hc p hp
    unfold E; rw [replace_allowed D _ hh]; exact h.1 p hp
  · intro q hq
    have hh : ∀ p ∈ P, ∀ b ∈ ({q} : Finset G), p*b⁻¹ ∉ C := by
      intro p hp b hb; rw [mem_singleton.mp hb]; exact hc p hp q hq
    unfold E; rw [replace_allowed D _ hh]; exact h.2 q hq

theorem rough_small (bd : Bounded D k) (hk : 2 ≤ k)
    (hp : P.Nonempty) (hq : Q.Nonempty) (ht : Thin D P Q) :
    F D P Q ≤ 2 * (sz D + k) ∨ F D P Q ≤ 3 * (sz D + 1) := by
  by_cases a : 2 ≤ sz P
  · by_cases b : 2 ≤ sz Q
    · exact rough bd hk a b
    · obtain ⟨q,hq⟩ := hq
      have e := col_bound D P q
      have f := ht.2 q hq
      have := enn D P Q
      left; unfold F; omega
  · obtain ⟨p,hp⟩ := hp
    have e := col_bound (rev D) Q p
    rw [sz_rev,flipE] at e
    have g := ht.1 p hp
    have := enn D P Q
    left; unfold F; omega

theorem inside (hc : Block C) (hole : sz (C \ D) = 1) (sp : Sparse D A B)
    (ha : A.Nonempty) (hb : B.Nonempty) (inside : ∀ a ∈ A, ∀ b ∈ B, a*b⁻¹ ∈ C) :
    sz A + sz B ≤ sz C + 1 := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,hz⟩ := sz_pos.mp (show 0 < sz (C \ D) by omega)
  obtain ⟨zc,zd⟩ := mem_sdiff.mp hz
  let T := B.image (z * ·)
  have ts : sz T = sz B := sz_img _ (fun _ _ h => mul_left_cancel h)
  have u : A ∪ T ⊆ tr C y := by
    intro a h
    rw [mem_tr]
    rcases mem_union.mp h with h|h
    · exact inside a h y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have e := hc z zc _ (inside x hx b hb) _ (inside x hx y hy)
    simpa [mul_assoc] using e
  have m : sz (A ∩ T) ≤ 1 := by
    suffices (A ∩ T).card ≤ 1 by unfold sz; omega
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨ap,tp⟩ := mem_inter.mp hp
    obtain ⟨aq,tq⟩ := mem_inter.mp hq
    obtain ⟨b,hb,rfl⟩ := mem_image.mp tp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp tq
    exact (sp _ ap _ hb _ aq _ hd (by simpa using zd) (by simp)).1
  have t := sz_le u
  rw [sz_tr] at t
  have := sz_ui A T
  omega

theorem slice (hc : Block C) {x y : G} (hx : x ∈ P) (hy : y ∈ Q) (he : x*y⁻¹ ∈ C) :
    ∃ A ⊆ P, ∃ B ⊆ Q, A.Nonempty ∧ B.Nonempty ∧
      (∀ a ∈ A, ∀ b ∈ B, a*b⁻¹ ∈ C) ∧
      (∀ a ∈ A, ∀ b ∈ Q \ B, a*b⁻¹ ∉ C) ∧
      (∀ a ∈ P \ A, ∀ b ∈ B, a*b⁻¹ ∉ C) := by
  let A := P.filter (fun p => p*y⁻¹ ∈ C)
  let B := Q.filter (fun q => x*q⁻¹ ∈ C)
  refine ⟨A,filter_subset _ _,B,filter_subset _ _,⟨x,mem_filter.mpr ⟨hx,he⟩⟩,
    ⟨y,mem_filter.mpr ⟨hy,he⟩⟩,?_,?_,?_⟩
  · intro a ha b hb
    have e := hc _ (mem_filter.mp ha).2 _ he _ (mem_filter.mp hb).2
    simpa [mul_assoc] using e
  · intro a ha b hb h
    obtain ⟨bq,nb⟩ := mem_sdiff.mp hb
    apply nb
    have e := hc _ he _ (mem_filter.mp ha).2 _ h
    exact mem_filter.mpr ⟨bq,by simpa [mul_assoc] using e⟩
  · intro a ha b hb h
    obtain ⟨ap,na⟩ := mem_sdiff.mp ha
    apply na
    have e := hc _ h _ (mem_filter.mp hb).2 _ he
    exact mem_filter.mpr ⟨ap,by simpa [mul_assoc] using e⟩

end K1926
