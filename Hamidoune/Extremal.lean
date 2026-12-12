import Hamidoune.Rectangle

/-! An extremum exists even when the ambient group is infinite. The
second and third comparisons break ties in the uncrossing argument. -/
namespace K1926
open Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G]
variable {D P Q R S : Finset G}

theorem minimize_nat {α : Type*} (C : α → Prop) (f : α → ℕ) (h : ∃ a, C a) :
    ∃ a, C a ∧ ∀ b, C b → f a ≤ f b := by
  classical
  let T := fun n => ∃ a, C a ∧ f a = n
  have he : ∃ n, T n := by obtain ⟨a,ha⟩ := h; exact ⟨_,a,ha,rfl⟩
  obtain ⟨a,ha,e⟩ := Nat.find_spec he
  exact ⟨a,ha,fun b hb => by rw [e]; exact Nat.find_min' he ⟨b,hb,rfl⟩⟩

theorem upper (D : Finset G) (hp : 2 ≤ sz P) (hq : 2 ≤ sz Q) :
    F D P Q ≤ 4 * sz D + 4 := by
  by_cases h : 2 * sz D + 4 < F D P Q
  · have u := (high hq h).1
    have e : 2 * sz (rev D) + 4 < F (rev D) Q P := by rwa [sz_rev,flipF]
    have v := (high hp e).1
    rw [sz_rev] at v
    have := enn D P Q
    unfold F; omega
  · have := sz_nn D; omega

structure Best (D P Q : Finset G) : Prop where
  hp : 2 ≤ sz P
  hq : 2 ≤ sz Q
  best : ∀ A B, 2 ≤ sz A → 2 ≤ sz B →
    F D A B ≤ F D P Q ∧ (F D P Q ≤ F D A B →
    sz P + sz Q ≤ sz A + sz B ∧ (sz A + sz B ≤ sz P + sz Q →
      min (sz P) (sz Q) ≤ min (sz A) (sz B)))

theorem exists_best (D : Finset G) (hp : 2 ≤ sz P) (hq : 2 ≤ sz Q) :
    ∃ A B, Best D A B := by
  let ok := fun t : Finset G × Finset G => 2 ≤ sz t.1 ∧ 2 ≤ sz t.2
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,e⟩ := minimize_nat ok
    (fun t => (4 * sz D + 4 - F D t.1 t.2).toNat) ⟨(P,Q),hp,hq⟩
  have mx (x y : Finset G) (hx : 2 ≤ sz x) (hy : 2 ≤ sz y) : F D x y ≤ F D a b := by
    have t := e (x,y) ⟨hx,hy⟩
    dsimp only at t
    have := upper D hx hy
    omega
  let ok' := fun t => ok t ∧ F D a b ≤ F D t.1 t.2
  obtain ⟨⟨c,d⟩,cd,j⟩ := minimize_nat ok' (fun t => (sz t.1 + sz t.2).toNat)
    ⟨(a,b),⟨ha,hb⟩,le_rfl⟩
  let ok'' := fun t => ok' t ∧ sz t.1 + sz t.2 ≤ sz c + sz d
  obtain ⟨⟨u,v⟩,⟨⟨⟨hu,hv⟩,ef⟩,et⟩,l⟩ := minimize_nat ok''
    (fun t => (min (sz t.1) (sz t.2)).toNat) ⟨(c,d),cd,le_rfl⟩
  refine ⟨u,v,hu,hv,?_⟩
  intro x y hx hy
  refine ⟨(mx x y hx hy).trans ef,fun he => ?_⟩
  have ho : ok' (x,y) := ⟨⟨hx,hy⟩,ef.trans he⟩
  have h1 := j (x,y) ho
  dsimp only at h1 et hu hv
  refine ⟨by omega,fun hh => ?_⟩
  have h2 := l (x,y) ⟨ho,hh.trans et⟩
  dsimp only at h2
  omega

theorem Best.flip (h : Best D P Q) : Best (rev D) Q P := by
  refine ⟨h.hq,h.hp,?_⟩
  intro X Y hx hy
  rw [flipF,flipF,add_comm (sz Q),add_comm (sz X),min_comm (sz Q),min_comm (sz X)]
  exact h.best Y X hy hx

def Thin (D P Q : Finset G) : Prop :=
  (∀ p ∈ P, E D {p} Q ≤ 1) ∧ (∀ q ∈ Q, E D P {q} ≤ 1)

theorem erase_score {q : G} (hq : q ∈ Q) (he : 2 ≤ E D P {q}) :
    F D P Q ≤ F D P (Q.erase q) := by
  have hh := eSplit' D P (singleton_subset_iff.mpr hq)
  rw [sdiff_singleton_eq_erase] at hh
  unfold F; rw [sz_erase hq]; omega

theorem Best.col (h : Best D P Q) (hi : 2 * sz D + 4 < F D P Q)
    (q) (hq : q ∈ Q) : E D P {q} ≤ 1 := by
  by_contra! e
  have g := (high h.hq hi).2
  have t := sz_erase hq
  have hh := (h.best P (Q.erase q) h.hp (by omega)).2 (erase_score hq (by omega))
  omega

theorem Best.thin (h : Best D P Q) (hi : 2 * sz D + 4 < F D P Q) : Thin D P Q := by
  refine ⟨?_,h.col hi⟩
  intro p hp
  simpa only [flipE] using h.flip.col (by rwa [sz_rev,flipF]) p hp

end K1926
