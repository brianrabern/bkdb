import DirectTwoV

/-! # XIV §§4.2–4.4. Local edge tests. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {A B S L : Finset V}
    {q y p z a b x : V} {f : Frame G A q y} {g : Frame G B p z}

namespace Link
variable (l : Link J S L f g)
include l

theorem common (m : Minimum G) (dis : Disjoint f.block g.block)
    (t : f.Twin) (ct : TwinContacts f L) (old : f.E q ⊆ outer f g)
    (i : b ∈ f.E q) (j : b ∈ g.E p) (low : b ∈ L)
    (cross : J.Adj y p ∨ J.Adj y z) : False := by
  have e := cross.imp (fun h => l.sub h) (fun h => l.sub h)
  by_cases w : ∃ a, Wing f a
  · obtain ⟨a,wing⟩ := w
    exact route_shared m t dis (wing.joined m dis old) (Subset.refl _) i j e
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < ((f.E q).erase b).card by
    rw [card_erase_of_mem i,f.pair _ f.tip]; decide)
  obtain ⟨ab,k⟩ := mem_erase.mp h
  have al := (ct t _ k).resolve_right (fun u => w ⟨_,u⟩)
  have miss : ∃ v ∈ f.B, ¬ G.Adj a v := by
    by_contra! full
    exact w ⟨a,t,k,full⟩
  exact route_shared m t dis (l.extra m dis t k al low ab miss)
    (singleton_subset_iff.mpr i) (mem_singleton_self ..) j e

/-- Here the first frame carries the moving end of the mixed edge.
Its opposite frame only has to finish with this moving end still blank.
This works also when the latter is the H member of a six. -/
theorem mixed (m : Minimum G) (dis : Disjoint f.block g.block)
    (ct : TwinContacts f L) (away : f.E q ≠ f.E f.w → Away f g)
    (old : f.E q ⊆ outer f g) (one : ∃ a ∈ f.E q, a ∈ L)
    (xi : x ∈ g.E p) (xl : x ∈ L) (e : J.Adj y p) : False := by
  have ey := l.flip.moving e.symm
  by_cases h : f.E q = f.E f.w
  · have t := f.equal_twin m l.fp.left h
    by_cases i : x ∈ f.E q
    · exact l.common m dis t ct old i xi xl (.inl e)
    obtain ⟨a,ai,b,bi,ab,al,wing,le⟩ := l.choose_extra m t ct one
    have yx := (l.meet _ xl).1.resolve_left fun k => i (l.contact xl k)
    have prep := l.two_v m dis t ai al wing (old bi) xl ab
      (fun k => i (k ▸ ai)) (fun k => i (k.symm ▸ bi)) le
    exact route_distinct m t dis prep xi (mem_inter.mp (l.out xl)).1 (l.sub yx.symm) ey bi
  obtain ⟨a,ai,al⟩ := one
  exact by_stars (e := a) m dis l.gp.left (l.some_old h ai al (away h) m) (.inr (.inl ey))

omit [DecidableRel G.Adj] in
theorem common_low (e : J.Adj y z) (low : f.E q ⊆ L)
    (cap : degIn J S z ≤ 5) : ∃ b ∈ f.E q, b ∈ g.E p := by
  by_contra! none
  have yz := l.fterm.hy
  have yo : y ∉ B := by
    intro i
    exact disjoint_left.mp l.apart (mem_insert_of_mem (mem_insert_self ..))
      (mem_insert_of_mem (mem_insert_of_mem i))
  have dj : Disjoint (f.E q) (insert y B) := by
    apply disjoint_left.mpr
    intro x i h
    obtain ⟨j,k⟩ := l.inside _ (low i)
    rcases mem_insert.mp h with rfl|h
    · exact (mem_sdiff.mp j).2 (mem_insert_of_mem (mem_insert_self ..))
    exact (mem_sdiff.mp k).2 (mem_insert_of_mem (mem_insert_of_mem h))
  have sub : f.E q ∪ insert y B ⊆ S := union_subset
    (fun _ i => (mem_sdiff.mp (l.inside _ (low i)).1).1)
    (insert_subset yz (fun _ i => (mem_filter.mp (l.gterm.low i)).1))
  have le := le_degIn_of_subset (G := J) (v := z) sub (by
    intro x i
    rcases mem_union.mp i with k|k
    · exact (l.meet _ (low k)).2.resolve_left (fun h => none _ k (l.flip.contact (low k) h))
    rcases mem_insert.mp k with rfl|k
    · exact e.symm
    exact l.gterm.second _ k)
  rw [card_union_of_disjoint dj,f.pair _ f.tip,card_insert_of_notMem yo,l.gterm.size] at le
  omega

theorem isolated (m : Minimum G) (dis : Disjoint f.block g.block)
    (one : f.E q ≠ f.E f.w → Away f g) (two : g.E p ≠ g.E g.w → Away g f)
    (e : J.Adj y z) (left : f.E q ⊆ L) (right : g.E p ⊆ L)
    (cap : degIn J S z ≤ 5) : False := by
  obtain ⟨b,i,j⟩ := l.common_low e left cap
  by_cases h : f.E q = f.E f.w
  · exact l.common m dis (f.equal_twin m l.fp.left h) (fun _ _ k => .inl (left k))
      (fun _ k => l.out (left k)) i j (left i) (.inr e)
  by_cases k : g.E p = g.E g.w
  · exact l.flip.common m dis.symm (g.equal_twin m l.gp.left k) (fun _ _ i => .inl (right i))
      (fun _ i => l.flip.out (right i)) j i (right j) (.inr e.symm)
  obtain ⟨a,r⟩ := card_pos.mp (show 0 < ((f.E q).erase b).card by
    rw [card_erase_of_mem i,f.pair _ f.tip]; decide)
  obtain ⟨ab,ai⟩ := mem_erase.mp r
  exact by_stars m dis l.gp.left (l.some_old h ai (left ai) (one h) m)
    (.inr (.inr ⟨l.flip.some_old k j (right j) (two k) m,ab,
      l.sub (l.clique _ (left ai) _ (right j) ab)⟩))

end Link
end BK9.V3.Direct
