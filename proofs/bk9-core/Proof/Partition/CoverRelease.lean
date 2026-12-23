import Partition.Ordinary

/-! # A353 v2 VI §2. Coverage and displacement comparisons for a single release -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i j x y : V} {p q r : Position V} {S T Q R : Finset V}

theorem Stable.release_coverage (g : Stable G p) (m : Reverse.Minimum G)
    (mem : x ∈ actual G p i) (keep : Selected G p i → y ∈ freeRows G p i) (S : Finset V) :
    covered G p S ⊆ covered G p ((insert x S).erase y) := by
  intro j hj
  obtain ⟨selected,v,vf,off⟩ := mem_covered.mp hj
  refine mem_covered.mpr ⟨selected,?_⟩
  by_cases diff : i = j
  · subst j
    exact ⟨y,keep selected,notMem_erase _ _⟩
  have vx : v ≠ x := fun e => disjoint_left.mp (g.terminal.actual_apart m g.toReady diff)
    mem (e ▸ (mem_freeRows.mp vf).1)
  exact ⟨v,vf,fun h => off ((mem_insert.mp (mem_erase.mp h).2).resolve_left vx)⟩

theorem Best.release_compare (b : Best G p q) (m : Reverse.Minimum G)
    (step : Move G q r) (left : r.B = (insert x q.B).erase y) (right : r.H = q.H)
    (mem : x ∈ actual G p i) (keep : Selected G p i → y ∈ freeRows G p i) :
    covered G p ((insert x q.B).erase y) = covered G p q.B ∧
      (assigned G p \ (insert x q.B).erase y).card ≤ (assigned G p \ q.B).card := by
  have sub := b.first.toStable.release_coverage m mem keep q.B
  rw [← left] at sub ⊢
  obtain ⟨eq,_,le⟩ := b.compare step sub (by rw [right])
  unfold displacement at le
  rw [right] at le
  exact ⟨eq,Nat.le_of_add_le_add_right le⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem must_designate (yb : y ∈ S) (yt : y ∈ T)
    (bound : (T \ (insert x S).erase y).card ≤ (T \ S).card) : x ∈ T := by
  by_contra miss
  have inc : insert y (T \ S) ⊆ T \ (insert x S).erase y := by
    refine insert_subset (mem_sdiff.mpr ⟨yt,notMem_erase _ _⟩) ?_
    intro v hv
    obtain ⟨vt,off⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨vt,fun h => off ((mem_insert.mp (mem_erase.mp h).2).resolve_left
      (fun e => miss (e ▸ vt)))⟩
  have le := (card_le_card inc).trans bound
  rw [card_insert_of_notMem (by simp [yb])] at le
  omega

theorem Stable.inter_two (g : Stable G p) (m : Reverse.Minimum G)
    (inc : Q ⊆ actual G p i) (sub : T ⊆ actual G p i)
    (four : Q.card = 4) (many : 4 ≤ T.card) : 2 ≤ (Q ∩ T).card := by
  have le := (card_le_card (union_subset inc sub)).trans (g.terminal.actual_bound m g.toReady i)
  have := card_union_add_card_inter Q T
  omega

theorem free_subset (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i : V) :
    freeRows G p i ⊆ actual G p i := fun _ h => (mem_freeRows.mp h).1

theorem Ordinary.covered_before (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) (selected : Selected G p i) : i ∈ covered G p q.B := by
  obtain ⟨mem,_,sub⟩ := a.reference m b
  have g := b.stable m
  have two := b.first.toStable.inter_two m sub (free_subset G p i)
    (a.record g.toGood).four.card_eq selected.2
  obtain ⟨y,hit,ok⟩ := permission_in m a.unique.five
    (inter_subset_left.trans (subset_insert _ _)) two
  obtain ⟨yr,yf⟩ := mem_inter.mp hit
  obtain ⟨r,step,left,right,_⟩ := a.release m g.toGood yr ok
  have eq := (b.release_compare m step left right mem (fun _ => yf)).1
  rw [← eq]
  exact mem_covered.mpr ⟨selected,y,yf,notMem_erase _ _⟩

theorem Ordinary.designated_of_release (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) (yr : y ∈ R) (ok : Permitted G (insert x R) y)
    (dy : Designates G p i y) (keep : Selected G p i → y ∈ freeRows G p i) :
    x ∈ assigned G p := by
  have g := b.stable m
  obtain ⟨r,step,left,right,_⟩ := a.release m g.toGood yr ok
  have bound := (b.release_compare m step left right (a.reference m b).1 keep).2
  exact must_designate ((a.record g.toGood).sub yr) (mem_assigned.mpr ⟨i,dy⟩) bound

end BK9.V3.Partition
