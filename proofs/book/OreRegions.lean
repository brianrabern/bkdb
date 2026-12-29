import OreSwitch
import TreePaint

namespace ThreeEdges.Switch.Join
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G F K : SimpleGraph V}
    {S A B : Finset V} {x y v : V} {c : V → ℕ}
variable (j : OreJoin G S F A K B x y)
include j

/-- Both tips have the same colour. Lift the region through the
identification, taking the entire edge side if the split point moves. -/
theorem lift_right (vb : v ∈ B) (sw : Can K (insert x B) c v) (eq : c x = c y)
    (clean : ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → c a ≠ c b) : Can G S c v := by
  obtain ⟨i,small,ne,M,mv,ok⟩ := sw
  let D (a : V) := if a ∈ B then M a else M x
  have da (a) (ha : a ∈ A) : D a ↔ M x := by simp [D,Finset.disjoint_left.mp j.disjoint ha]
  have db (b) (hb : b ∈ B) : D b ↔ M b := by simp [D,hb]
  refine pieces j small ne ((db _ vb).mpr mv) ?_ ?_ ?_
  · intro a ha b hb e _ _
    rw [da _ ha,da _ hb]
    exact ⟨Iff.rfl,fun h => (clean _ ha _ hb e h).elim⟩
  · intro a ha b hb e la lb
    rw [db _ ha,db _ hb]
    exact ok _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb) ((j.interior _ ha _ hb).mpr e) la lb
  intro a ha b hb e la lb
  rw [da _ ha,db _ hb]
  have k : K.Adj x b ∧ c a = c x := by
    rcases j.boundary _ ha _ hb e with rfl | rfl
    · exact ⟨(j.split _ hb).mpr (.inl e),rfl⟩
    exact ⟨(j.split _ hb).mpr (.inr e),eq.symm⟩
  unfold Lit at la
  rw [k.2] at la ⊢
  exact ok _ (mem_insert_self ..) _ (mem_insert_of_mem hb) k.1 la lb

variable [DecidableRel G.Adj]

/-- With distinct colours at the tips there is always a swap confined
to B. If v matches one tip, avoid the colours at its two contacts. -/
theorem inside (vb : v ∈ B) (dif : c x ≠ c y)
    (clean : ∀ b ∈ B, ∀ a ∈ S, G.Adj b a → c b ≠ c a)
    (s : FiveOreOn K (insert x B)) (bd : ∀ a ∈ S, c a < 4)
    (dx : degIn G B x = 2) (dy : degIn G B y = 2) : Can G S c v := by
  have bs : B ⊆ S := j.support.symm ▸ subset_union_right
  have pick (a b : V) (alt : (a = x ∧ b = y) ∨ (a = y ∧ b = x)) (d : degIn G B a = 2)
      (va : c v = c a) :
      ∃ i < 4, i ≠ c v ∧ i ≠ c b ∧ ∀ r ∈ B, G.Adj a r → ¬ Lit c v i r := by
    let D := (anchors G B a).image c
    have size : (insert (c v) D).card < (range 4).card := by
      have le : D.card ≤ 2 := card_image_le.trans d.le
      have := card_insert_le (c v) D
      rw [card_range]
      omega
    obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card size
    have skip (r) (hr : r ∈ B) (e : G.Adj a r) : c r ≠ i :=
      fun h => out (mem_insert_of_mem (mem_image.mpr ⟨_,mem_anchors.mpr ⟨hr,e⟩,h⟩))
    have aa : a ∈ A := by rcases alt with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> first | exact j.hx | exact j.hy
    refine ⟨i,mem_range.mp hi,fun e => out (mem_insert.mpr (.inl e)),?_,fun r hr e h =>
      h.elim (fun f => clean _ hr _ (j.edge_sub aa) e.symm (f.trans va)) (skip r hr e)⟩
    intro ib
    have hit (r) (hr : r ∈ B) (e : K.Adj x r) : c r ≠ i := by
      rcases (j.split _ hr).mp e with k | k <;>
        rcases alt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        first | exact skip _ hr k | exact fun f => clean _ hr _ (j.edge_sub j.hx) k.symm (f.trans ib)
              | exact fun f => clean _ hr _ (j.edge_sub j.hy) k.symm (f.trans ib)
    apply s.not_colourable
    have ok : FourOn K B c := ⟨fun _ h => bd _ (bs h),
      fun _ h _ k e => clean _ h _ (bs k) ((j.interior _ h _ k).mp e)⟩
    have col := Support.Policy.Paint.extend ok j.x_out (mem_range.mp hi) hit
    exact ⟨_,col.bound,col.valid⟩
  have choose : ∃ i < 4, i ≠ c v ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b →
      Lit c v i a → ¬ Lit c v i b := by
    by_cases vx : c v = c x
    · obtain ⟨i,hi,ne,iy,ok⟩ := pick x y (.inl ⟨rfl,rfl⟩) dx vx
      refine ⟨i,hi,ne,?_⟩
      intro a ha b hb e la
      rcases j.boundary _ ha _ hb e with rfl | rfl
      · exact ok _ hb e
      exact (la.elim (fun h => dif.symm (h.trans vx)) iy.symm).elim
    by_cases vy : c v = c y
    · obtain ⟨i,hi,ne,ix,ok⟩ := pick y x (.inr ⟨rfl,rfl⟩) dy vy
      refine ⟨i,hi,ne,?_⟩
      intro a ha b hb e la
      rcases j.boundary _ ha _ hb e with rfl | rfl
      · exact (la.elim (fun h => dif (h.trans vy)) ix.symm).elim
      exact ok _ hb e
    obtain ⟨i,hi,no⟩ := exists_mem_notMem_of_card_lt_card
      (show ({c v,c x,c y} : Finset ℕ).card < (range 4).card by
        rw [card_range]; exact lt_of_le_of_lt (card_insert_le ..)
          (Nat.succ_lt_succ (lt_of_le_of_lt (card_insert_le ..) (by simp))))
    simp only [mem_insert,mem_singleton,not_or] at no
    refine ⟨i,mem_range.mp hi,no.1,?_⟩
    intro a ha b hb e la
    rcases j.boundary _ ha _ hb e with rfl | rfl
    · exact (la.elim (Ne.symm vx) (Ne.symm no.2.1)).elim
    exact (la.elim (Ne.symm vy) (Ne.symm no.2.2)).elim
  obtain ⟨i,hi,ne,ok⟩ := choose
  refine pieces j (M := (· ∈ B)) hi ne vb ?_ ?_ ?_
  · intro a ha b hb _ _ _
    have out := Finset.disjoint_left.mp j.disjoint
    simp [out ha,out hb]
  · intro a ha b hb e _ _
    exact ⟨iff_of_true ha hb,fun h => (clean _ ha _ (bs hb) e h).elim⟩
  exact fun a ha b hb e la lb => (ok a ha b hb e la lb).elim

end ThreeEdges.Switch.Join
