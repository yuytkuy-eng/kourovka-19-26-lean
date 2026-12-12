import Hamidoune.Slice

/-! A large near block leaves little room for the entries outside it.
Splitting both coordinate sets at a single entry gives two off-diagonal
rectangles to which the rough estimate applies separately. -/
namespace K1926
open Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
variable {D P Q R S : Finset G}
variable {k : ℤ} {C A B : Finset G}

omit [Group G] in
theorem hole_size (hole : sz (C \ D) = 1) : sz (D \ C) + sz C = sz D + 1 := by
  have e := card_sdiff_add_card_inter D C
  have f := card_sdiff_add_card_inter C D
  rw [inter_comm C] at f
  unfold sz at *
  omega

theorem outside_bound (bd : Bounded D k) (hk : 2 ≤ k)
    (hole : sz (C \ D) = 1) (large : 2 * (sz D + k) < 3 * sz C)
    (ha : A.Nonempty) (hb : B.Nonempty) (ht : Thin D A B)
    (ho : ∀ a ∈ A, ∀ b ∈ B, a*b⁻¹ ∉ C) : F D A B ≤ sz D + k := by
  have br : Bounded (D \ C) k := fun T bt h => bd T bt
    (fun _ hx => (mem_sdiff.mp (h hx)).1)
  have eq := hole_size hole
  have e : F (D \ C) A B = F D A B := by unfold F E; rw [replace_allowed D C ho]
  have h := rough_small br hk ha hb (ht.change ho)
  have := sz_nn (D \ C)
  omega

theorem off_diag (i : A ⊆ P) (j : B ⊆ Q) (D : Finset G) :
    F D P Q ≤ F D A (Q \ B) + F D (P \ A) B := by
  have ea := eSplit D i Q
  have eb := emono D (Subset.refl A) (sdiff_subset : Q \ B ⊆ Q)
  have ec := emono D (Subset.refl (P \ A)) j
  have e1 := sz_split i
  have e2 := sz_split j
  unfold F
  omega

theorem no_thin_counterexample (bd : Bounded D k) (hk : 2 ≤ k)
    (hp : 2 ≤ sz P) (hq : 2 ≤ sz Q) (sp : Sparse D P Q) (th : Thin D P Q)
    (big : 2 * (sz D + k) < F D P Q) : False := by
  obtain ⟨C,hc,hole,he⟩ := near_block bd hk hp hq big
  have lg := big.trans_le he
  have pn := sz_pos.mp (show 0 < sz P by omega)
  have qn := sz_pos.mp (show 0 < sz Q by omega)
  obtain ⟨x,hx,y,hy,xy⟩ : ∃ x ∈ P, ∃ y ∈ Q, x*y⁻¹ ∈ C := by
    by_contra! m
    have hh := outside_bound bd hk hole lg pn qn th m
    have := sz_nn D
    omega
  obtain ⟨A,i,B,j,ha,hb,t,c1,c2⟩ := slice hc hx hy xy
  have inn := inside hc hole (sp.restrict i j) ha hb t
  have splitA := sz_split i
  have splitB := sz_split j
  have ed := hole_size hole
  by_cases a : (P \ A).Nonempty
  · by_cases b : (Q \ B).Nonempty
    · have b1 := outside_bound bd hk hole lg ha b (th.restrict i sdiff_subset) c1
      have b2 := outside_bound bd hk hole lg a hb (th.restrict sdiff_subset j) c2
      have := off_diag i j D
      omega
    · have eq : B = Q := eq_from_size j (by
        have : ¬0 < sz (Q \ B) := mt sz_pos.mp b
        omega)
      subst B
      have m := two_cols (D \ C) (P \ A) hq
      have e : E (D \ C) (P \ A) Q = E D (P \ A) Q := by
        unfold E; rw [replace_allowed D C c2]
      have f := emono D (sdiff_subset : P \ A ⊆ P) (Subset.refl Q)
      unfold F at big
      omega
  · have eq : A = P := eq_from_size i (by
      have : ¬0 < sz (P \ A) := mt sz_pos.mp a
      omega)
    subst A
    have m := two_rows (D \ C) (Q \ B) hp
    have e : E (D \ C) P (Q \ B) = E D P (Q \ B) := by
      unfold E; rw [replace_allowed D C c1]
    have f := emono D (Subset.refl P) (sdiff_subset : Q \ B ⊆ Q)
    unfold F at big
    omega

/-- A repeated missing label is impossible in the intended application.
Delete any row or column containing at least two missing entries. -/
theorem sharp (bd : Bounded D k) (hk : 2 ≤ k) (hp : 2 ≤ sz P) (hq : 2 ≤ sz Q)
    (sp : Sparse D P Q) : F D P Q ≤ 2 * (sz D + k) := by
  by_contra! big
  let bad := fun t : Finset G × Finset G => 2 ≤ sz t.1 ∧ 2 ≤ sz t.2 ∧ Sparse D t.1 t.2 ∧
    2 * (sz D + k) < F D t.1 t.2
  obtain ⟨⟨U,V⟩,⟨hu,hv,s,g⟩,mn⟩ := minimize_nat bad (fun t => (sz t.1 + sz t.2).toNat)
    ⟨(P,Q),hp,hq,sp,big⟩
  change 2 ≤ sz U at hu
  change 2 ≤ sz V at hv
  change 2 * (sz D + k) < F D U V at g
  have hi : 2 * sz D + 4 < F D U V := by omega
  apply no_thin_counterexample bd hk hu hv s _ g
  constructor
  · intro u h
    by_contra! e
    have h' : 2 * sz (rev D) + 4 < F (rev D) V U := by rwa [sz_rev,flipF]
    have h3 := (high hu h').2
    have es := sz_erase h
    have w := erase_score (D := rev D) (P := V) h (by rw [flipE]; omega)
    rw [flipF,flipF] at w
    have m := mn (U.erase u,V) ⟨show 2 ≤ sz (U.erase u) by omega,hv,
      s.restrict (erase_subset _ _) (Subset.refl V),g.trans_le w⟩
    dsimp only at m; omega
  · intro v h
    by_contra! e
    have h3 := (high hv hi).2
    have es := sz_erase h
    have w := erase_score (D := D) (P := U) h (by omega)
    have m := mn (U,V.erase v) ⟨hu,show 2 ≤ sz (V.erase v) by omega,
      s.restrict (Subset.refl U) (erase_subset _ _),g.trans_le w⟩
    dsimp only at m; omega

end K1926
