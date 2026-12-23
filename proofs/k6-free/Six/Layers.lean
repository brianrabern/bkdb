import Six.Compare

/-! # Degrees inside the subgraph induced by the degree-six vertices -/
open Finset
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R C : Finset V} {x p i j v w : V}

/-- Delete degree-six vertices with fewer than five degree-six
neighbours. This is a single deletion round. -/
def layer (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (saturated G).filter (fun v => 5 ≤ degIn G (saturated G) v)

omit [DecidableEq V] in
theorem sat_anchor (g : G.Adj v w) (h : G.degree w = 6) : w ∈ anchors G (saturated G) v :=
  mem_anchors.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,g⟩

omit [DecidableEq V] in
theorem sat_cycle (sat : ∀ i ∈ C, G.degree i = 6) :
    anchors G C v ⊆ anchors G (saturated G) v :=
  filter_subset_filter _ (fun i hi => mem_filter.mpr ⟨mem_univ _,sat i hi⟩)

variable (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
include d f

/-- At least two neighbours of p left the initial rotated side. Each
misses the retained path and is saturated. -/
theorem Trace.losses (r : Trace G J R C p) :
    ∃ W : Finset V, 2 ≤ W.card ∧ W ⊆ anchors G (saturated G) p ∧
      ∀ z ∈ W, z ∉ C ∧ ¬ Ends G C z := by
  obtain ⟨M,N,a,run⟩ := r.atStart
  let W := anchors G M p \ anchors G r.A p
  have eq := card_sdiff_add_card_inter (anchors G M p) (anchors G r.A p)
  have le := card_le_card (show anchors G M p ∩ anchors G r.A p ⊆ anchors G r.A p from inter_subset_right)
  have sz : (anchors G M p).card = 4 := a.high.2
  have small : (anchors G r.A p).card ≤ 2 := (r.old_low d f).2
  have one : ∀ z ∈ W, G.Adj p z ∧ z ∈ M ∧ z ∈ r.B ∧ G.degree z = 6 := by
    intro z hz
    obtain ⟨j,l⟩ := mem_sdiff.mp hz
    obtain ⟨zm,g⟩ := mem_anchors.mp j
    have za : z ∉ r.A := fun h => l (mem_anchors.mpr ⟨h,g⟩)
    have all : z ∈ r.A ∪ r.B := r.active.opt.1.2.1.symm ▸ mem_univ _
    refine ⟨g,zm,(mem_union.mp all).resolve_left za,?_⟩
    by_contra low
    exact za ((r.last.stationary low).mp ((run.stationary low).mp zm))
  refine ⟨W,by unfold W; omega,fun z hz =>
    sat_anchor (one z hz).1 (one z hz).2.2.2,?_⟩
  intro z hz
  obtain ⟨g,zm,zb,_⟩ := one z hz
  have out : z ∉ C := fun h => disjoint_left.mp a.opt.1.1 zm
    (a.piece.sub (mem_erase.mpr ⟨g.ne.symm,h⟩))
  exact ⟨out,fun e => disjoint_left.mp r.active.opt.1.1
    (r.active.resident (touch_erase e p) (fun m => out (mem_erase.mp m).2)) zb⟩

namespace Family
variable (k : Family G J R C x)
include k

omit d f in
theorem root_five : 5 ≤ degIn G (saturated G) x := by
  have two : (anchors G C x).card = 2 := k.odd.2.2.2 x k.root
  obtain ⟨p,hp,q,hq,n⟩ := one_lt_card.mp (show 1 < (anchors G C x).card by omega)
  obtain ⟨pc,e⟩ := mem_anchors.mp hp
  obtain ⟨qc,g⟩ := mem_anchors.mp hq
  let a := k.data p pc e.ne.symm
  let b := k.data q qc g.ne.symm
  obtain ⟨y,out,sy,xy,only,_⟩ := k.clean
  have miss : ¬ Ends G C y := by
    rintro ⟨i,j,r,h,ne,l,m⟩
    exact ne ((only i j l).trans (only r h m).symm)
  have ya : y ≠ a.t := fun l => miss (by rw [l]; exact a.ends k.odd)
  have yb : y ≠ b.t := fun l => miss (by rw [l]; exact b.ends k.odd)
  have ab := a.distinct b k.crit n
  have sub : insert y (insert a.t (insert b.t (anchors G C x))) ⊆
      anchors G (saturated G) x :=
    insert_subset (sat_anchor xy sy)
      (insert_subset (sat_anchor ((a.twin.2.2 x k.root).mpr e) a.twin.2.1)
        (insert_subset (sat_anchor ((b.twin.2.2 x k.root).mpr g) b.twin.2.1)
          (sat_cycle k.sat)))
  have l := card_le_card sub
  rw [card_insert_of_notMem (by simp [ya,yb,mem_anchors,out]),
    card_insert_of_notMem (by simp [ab,mem_anchors,a.twin.1]),
    card_insert_of_notMem (by simp [mem_anchors,b.twin.1]),two] at l
  exact l

theorem five (pc : p ∈ C) : 5 ≤ degIn G (saturated G) p := by
  by_cases eq : p = x
  · subst p; exact k.root_five
  obtain ⟨W,sz,sub,miss⟩ := (k.data p pc eq).losses d f
  have two : (anchors G C p).card = 2 := k.odd.2.2.2 p pc
  obtain ⟨i,hi,j,hj,n⟩ := one_lt_card.mp (show 1 < (anchors G C p).card by omega)
  obtain ⟨q,hq,diff⟩ : ∃ q ∈ anchors G C p, q ≠ x := by
    by_cases m : i = x
    · exact ⟨j,hj,m ▸ n.symm⟩
    exact ⟨i,hi,m⟩
  obtain ⟨qc,e⟩ := mem_anchors.mp hq
  let b := k.data q qc diff
  have dis : Disjoint W (anchors G C p) :=
    disjoint_left.mpr fun i h l => (miss i h).1 (mem_anchors.mp l).1
  have out : b.t ∉ W ∪ anchors G C p := by
    intro l
    rcases mem_union.mp l with m|m
    · exact (miss b.t m).2 (b.ends k.odd)
    exact b.twin.1 (mem_anchors.mp m).1
  have bound := card_le_card (insert_subset
    (sat_anchor ((b.twin.2.2 p pc).mpr e) b.twin.2.1) (union_subset sub (sat_cycle k.sat)))
  rw [card_insert_of_notMem out,card_union_of_disjoint dis,two] at bound
  unfold degIn
  omega

/-- The final root has its two cycle neighbours and at least two
saturated neighbours anticomplete to the cycle. -/
theorem twin_four (pc : p ∈ C) (n : p ≠ x) :
    4 ≤ degIn G (saturated G) (k.data p pc n).t := by
  let a := k.data p pc n
  obtain ⟨y,z,yz,⟨yo,ys,ty,_⟩,tz,zo,zs,_⟩ := k.two d f pc n
  have eq : anchors G C a.t = anchors G C p := by
    ext i
    rw [mem_anchors,mem_anchors,G.adj_comm a.t i,G.adj_comm p i]
    exact and_congr_right (fun j => a.twin.2.2 _ j)
  have two : (anchors G C a.t).card = 2 := by rw [eq]; exact k.odd.2.2.2 p pc
  have bound := card_le_card (insert_subset (sat_anchor ty ys)
    (insert_subset (sat_anchor tz zs) (sat_cycle k.sat)))
  rw [card_insert_of_notMem (by simp [yz,mem_anchors,yo]),
    card_insert_of_notMem (by simp [mem_anchors,zo]),two] at bound
  exact bound

theorem layer_sub : C ⊆ layer G :=
  fun i h => mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,k.sat i h⟩,k.five d f h⟩

end Family

theorem five_of_bipartite_layer (density : DensityFour G) (bip : ColOn G (layer G) 2) :
    G.Colorable 5 := by
  by_contra bad
  obtain ⟨_,_,_,_,⟨k⟩⟩ := trace_family d f density bad
  exact k.crit.1 (bip.mono (k.layer_sub d f))

end BK9.Six
