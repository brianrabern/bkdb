import MarkReduction

/-! # Existing highs under a low split, XV §4 -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G K : SimpleGraph V}
    [dec : DecidableRel G.Adj] {S R T : Finset V} {x y v a b : V}

/-- Transitive adjacency on the highs, for distinct endpoints. -/
def HighClusters (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∀ a b x, HighAt G S a → HighAt G S b → HighAt G S x →
    a ≠ b → G.Adj a x → G.Adj b x → G.Adj a b

omit [DecidableEq V] in
theorem HighClusters.covered (c : HighClusters G S) : SquareCovered G S := by
  intro a b x y sq
  exact (sq.missing₁ (c a b x sq.ha sq.hb sq.hx sq.ab sq.ax sq.bx)).elim

/-- A low seeing a high must also see each of its high mates before it
can split in a graph with clustered highs. -/
def ClosedAt (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  ∀ a b, HighAt G S a → HighAt G S b → G.Adj x a → G.Adj a b → G.Adj x b

def Blocked (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∀ x ∈ lowPart G 4 S, ¬ ClosedAt G S x

namespace LowTriangle
variable [DecidableRel (reduced G S T x y).Adj]
    (d : LowTriangle G S T x y) (h : CriticalOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5)
include d h cap

theorem tip_high : HighAt G S x ∧ HighAt G S y := by
  obtain ⟨dx,dy,_⟩ := d.degrees h (cap _ d.hx) (cap _ d.hy)
  exact ⟨⟨d.hx,dx⟩,⟨d.hy,dy⟩⟩

theorem cluster_reduce (cluster : HighClusters G S) :
    HighClusters (reduced G S T x y) (insert x (rest S T x y)) := by
  intro a b z ha hb hz ne az bz
  obtain ⟨ar,ha⟩ := (d.reduced_high h cap).mp ha
  obtain ⟨br,hb⟩ := (d.reduced_high h cap).mp hb
  obtain ⟨zr,hz⟩ := (d.reduced_high h cap).mp hz
  have j := d.reverse_join h
  exact (j.interior _ ar _ br).mpr (cluster _ _ _ ha hb hz ne
    ((j.interior _ ar _ zr).mp az) ((j.interior _ br _ zr).mp bz))

theorem split_closed (cluster : HighClusters G S) :
    ClosedAt (reduced G S T x y) (insert x (rest S T x y)) x := by
  intro a b ha hb xa ab
  obtain ⟨ar,ha⟩ := (d.reduced_high h cap).mp ha
  obtain ⟨br,hb⟩ := (d.reduced_high h cap).mp hb
  have j := d.reverse_join h
  obtain ⟨dx,dy⟩ := d.tip_high h cap
  have adj := (j.interior _ ar _ br).mp ab
  apply (j.split _ br).mpr
  rcases (j.split _ ar).mp xa with a | a
  · exact .inl (cluster _ _ _ dx hb ha (fun e => j.x_out (e.symm ▸ br)) a adj.symm)
  · exact .inr (cluster _ _ _ dy hb ha (fun e => j.y_out (e.symm ▸ br)) a adj.symm)

end LowTriangle

/-- A noninitial low-split graph has no low with zero high contacts. -/
theorem LowSplitOn.low_sees_high (l : LowSplitOn G S) (ne : S.card ≠ 5) :
    ∀ u ∈ lowPart G 4 S, ∃ v, HighAt G S v ∧ G.Adj u v := by
  classical
  revert dec ne
  induction l with
  | five size _ => intro _ n; exact (n size).elim
  | @split G S T x y inst d h cap child ih =>
    intro de _ u hu
    have same : de = inst := Subsingleton.elim _ _
    subst de
    obtain ⟨dx,dy⟩ := d.tip_high h cap
    have j := d.reverse_join h
    rcases d.low_cases h cap hu with ut | ur
    · exact ⟨x,dx,(d.first _ ut).symm⟩
    have low : u ∈ lowPart (LowTriangle.reduced G S T x y) 4
        (insert x (LowTriangle.rest S T x y)) :=
      mem_filter.mpr ⟨mem_insert_of_mem ur,
        (j.deg_split_interior ur).symm.trans (mem_filter.mp hu).2⟩
    by_cases size : (insert x (LowTriangle.rest S T x y)).card = 5
    · have hit : (LowTriangle.reduced G S T x y).Adj x u := by
        have all : anchors (LowTriangle.reduced G S T x y) (insert x (LowTriangle.rest S T x y)) x =
            LowTriangle.rest S T x y := by
          apply eq_of_subset_of_card_le
          · intro w hw
            obtain ⟨m,e⟩ := mem_anchors.mp hw
            exact (mem_insert.mp m).resolve_left e.ne.symm
          · rw [card_insert_of_notMem j.x_out] at size
            exact le_trans (by omega : (LowTriangle.rest S T x y).card ≤ 4)
              (child.ore.min_degree x (mem_insert_self ..))
        exact (mem_anchors.mp (all.symm ▸ ur : u ∈ anchors
          (LowTriangle.reduced G S T x y) (insert x (LowTriangle.rest S T x y)) x)).2
      rcases (j.split _ ur).mp hit with a | a
      · exact ⟨x,dx,a.symm⟩
      · exact ⟨y,dy,a.symm⟩
    · obtain ⟨v,hv,uv⟩ := ih size _ low
      obtain ⟨vr,high⟩ := (d.reduced_high h cap).mp hv
      exact ⟨v,high,(j.interior _ ur _ vr).mp uv⟩

end BK9.V3
