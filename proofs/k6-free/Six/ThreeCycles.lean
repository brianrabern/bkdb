import Six.TwinPaths

/-! # Three pairwise anticomplete odd cycles with a common neighbour -/
open Finset
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {I L J R C U T W Z : Finset V} {p i j x y u v q : V}

def Apart (G : SimpleGraph V) (W Z : Finset V) : Prop :=
  Disjoint W Z ∧ ∀ w ∈ W, ∀ z ∈ Z, ¬ G.Adj w z

def SixCycle (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) : Prop :=
  OddCycleOn G W ∧ 5 ≤ W.card ∧ ∀ z ∈ W, G.degree z = 6

def ThreeCyclesAt (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) : Prop :=
  ∃ X Y Z : Finset V, SixCycle G X ∧ SixCycle G Y ∧ SixCycle G Z ∧
    Apart G X Y ∧ Apart G X Z ∧ Apart G Y Z ∧
    p ∉ X ∪ Y ∪ Z ∧ Touch G X p ∧ Touch G Y p ∧ Touch G Z p

/-- The root is on the unrestricted side. Off the fixed path U
all its neighbours on the other side lie in a single component W. -/
structure RootedPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (I L U : Finset V) (p u : V) (W : Finset V) : Prop where
  mem : u ∈ I
  edge : G.Adj p u
  piece : Piece G L W
  away : Disjoint U W
  only : ∀ w ∈ L, w ∉ U → G.Adj u w → w ∈ W
  cycle : SixCycle G (insert u W)

variable (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
include f

theorem RootedPath.apart (s : Disjoint I L) (b : RootedPath G I L U p u W)
    (a : RootedPath G I L U p v Z) (ne : u ≠ v) (dis : Disjoint W Z) :
    Apart G (insert u W) (insert v Z) := by
  have uz : u ∉ Z := fun m => disjoint_left.mp s b.mem (a.piece.sub m)
  have vw : v ∉ W := fun m => disjoint_left.mp s a.mem (b.piece.sub m)
  constructor
  · rw [disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun m => uz ((mem_insert.mp m).resolve_left ne),vw,dis⟩
  intro w hw z hz e
  rcases mem_insert.mp hw with rfl|l <;> rcases mem_insert.mp hz with rfl|m
  · exact no_common f a.edge b.edge.symm e
  · exact disjoint_left.mp dis (b.only _ (a.piece.sub m)
      (fun h => disjoint_left.mp a.away h m) e) m
  · exact disjoint_left.mp dis l (a.only _ (b.piece.sub l)
      (fun h => disjoint_left.mp b.away h l) e.symm)
  exact disjoint_left.mp dis (b.piece.closed _ l _ (a.piece.sub m) e) m

include d

namespace Trace
variable {r : Trace G J R C p} (b : Trace G J R C i) (a : Trace G J R C j)

include b in
theorem twin_path (e : G.Adj p i)
    (m : Promotion G r.A r.B r.t (C.erase p) q b.t W) (wl : Piece G r.L W)
    (eq : anchors G b.D b.t \ r.S = anchors G W b.t) :
    RootedPath G r.I r.L (C.erase p) p b.t W := by
  obtain ⟨opt,s,_,lp,_⟩ := r.before
  have pu := (b.twin.2.2 p r.root).mpr e
  have ti : b.t ∈ r.I := by
    have touch : Touch G (C.erase p) b.t := ⟨_,m.pos,m.adj⟩
    obtain ⟨w,h,e'⟩ := touch
    have all : b.t ∈ r.I ∪ r.L := opt.1.2.1.symm ▸ mem_univ _
    exact (mem_union.mp all).resolve_right fun l =>
      b.twin.1 (mem_erase.mp (r.piece.closed _ h _ l e'.symm)).2
  refine ⟨ti,pu,wl,m.split d f,?_,m.dst.ring.odd,m.dst.ring.large,m.dst.ring.sat⟩
  intro w hw out g
  have wc : w ∉ C := fun j => out (mem_erase.mpr ⟨fun l =>
    disjoint_left.mp opt.1.1 (s (low_mem.mp lp).1) (l ▸ hw),j⟩)
  have h : w ∈ anchors G b.D b.t \ r.S := mem_sdiff.mpr
    ⟨mem_anchors.mpr ⟨(b.external d g).mpr wc,g⟩,fun j => disjoint_left.mp opt.1.1 (s j) hw⟩
  rw [eq] at h
  exact (mem_anchors.mp h).1

include b in
theorem misses_departure (o : OddCycleOn G C) (e : G.Adj p i)
    (h : Active G r.I r.L x T) (px : G.Adj p x)
    (m : Promotion G r.A r.B r.t (C.erase p) q b.t W) (wl : Piece G r.L W) :
    Disjoint T W := by
  obtain ⟨_,s,_,_,k⟩ := r.before
  have pu := (b.twin.2.2 p r.root).mpr e
  obtain ⟨us,ud⟩ := low_mem.mp (k _ b.twin.1 (b.ends o) pu)
  have ge := degIn_mono (G := G) s b.t
  rw [ud] at ge
  have ne : b.t ≠ x := by
    intro l
    obtain ⟨_,_,orig,_⟩ := r.atStart
    exact orig.protect d f h.opt r.piece (touch_erase (b.ends o) p) pu (l.symm ▸ h.high)
  refine disjoint_left.mpr fun _ i j => ?_
  exact no_rival d f h (s us) ge ne (no_common f px pu.symm)
    ((h.piece.eq wl i j).symm ▸ m.dst.ends d)

include b a in
theorem Final.three_cycles (last : r.Final) (o : OddCycleOn G C) (c : Crit G 2 C)
    (e : G.Adj p i) (g : G.Adj p j) (n : i ≠ j) : ThreeCyclesAt G p := by
  obtain ⟨_,W,m,wl,eq,_⟩ := last.promote d f b o e
  obtain ⟨_,Z,l,zl,eq',_⟩ := last.promote d f a o g
  obtain ⟨x,T,_,_,_,_,h,miss,_,px,_⟩ := last.tail
  have left := twin_path d f b e m wl eq
  have right := twin_path d f a g l zl eq'
  have top : RootedPath G r.I r.L (C.erase p) p x T :=
    ⟨h.high.1,px,h.piece,(h.away d ⟨r.piece.sub,r.piece.closed⟩ miss).symm,
      fun _ hw _ e => h.sees hw e,h.ring.odd,h.ring.large,h.ring.sat⟩
  have s := h.opt.1.1
  have outside : ∀ {u D}, RootedPath G r.I r.L (C.erase p) p u D → p ∉ insert u D := by
    intro u D k j
    exact disjoint_left.mp s (r.before.2.1 (low_mem.mp r.before.2.2.2.1).1)
      (k.piece.sub ((mem_insert.mp j).resolve_left k.edge.ne))
  have xb : x ≠ b.t := fun t => miss (t.symm ▸ touch_erase (b.ends o) p)
  have xa : x ≠ a.t := fun t => miss (t.symm ▸ touch_erase (a.ends o) p)
  refine ⟨insert x T,insert b.t W,insert a.t Z,top.cycle,left.cycle,right.cycle,
    top.apart f s left xb (misses_departure d f b o e h px m wl),
    top.apart f s right xa (misses_departure d f a o g h px l zl),
    left.apart f s right (b.distinct a c n) (Final.paths_disjoint d f b a o c g n m l),
    ?_,⟨x,mem_insert_self ..,px⟩,⟨b.t,mem_insert_self ..,left.edge⟩,
    ⟨a.t,mem_insert_self ..,right.edge⟩⟩
  simp only [mem_union]
  exact fun w => w.elim (fun j => j.elim (outside top) (outside left)) (outside right)

end Trace

namespace Family
variable (k : Family G J R C x)
include k

/-- Every position except the root and its two neighbours is a centre. -/
theorem three_at (pc : p ∈ C) (n : p ≠ x) (miss : ¬ G.Adj x p) : ThreeCyclesAt G p := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < (anchors G C p).card from
    (show 1 < degIn G C p by rw [k.odd.2.2.2 p pc]; decide))
  obtain ⟨ic,e⟩ := mem_anchors.mp hi
  obtain ⟨jc,g⟩ := mem_anchors.mp hj
  obtain ⟨r,_,_,_,_,_,last⟩ := (k.data p pc n).recut d f
  change r.Final at last
  exact last.three_cycles d f (k.data i ic (fun l => miss (l ▸ e.symm)))
    (k.data j jc (fun l => miss (l ▸ g.symm))) k.odd k.crit e g ne

/-- In particular, two consecutive positions are centres, even for C₅. -/
theorem adjacent_centres :
    ∃ p ∈ C, ∃ j ∈ C, G.Adj p j ∧ ¬ G.Adj x p ∧ ¬ G.Adj x j ∧
      p ≠ x ∧ j ≠ x ∧ ThreeCyclesAt G p ∧ ThreeCyclesAt G j := by
  obtain ⟨i,ic,xi⟩ := degIn_pos_iff.mp (show 0 < degIn G C x by
    rw [k.odd.2.2.2 _ k.root]; decide)
  obtain ⟨p,pc,px,ip,_⟩ := next_on_cycle k.odd ic k.root xi
  obtain ⟨j,jc,_,pj,only⟩ := next_on_cycle k.odd pc ic ip
  have xp := no_common f ip xi
  have jx : j ≠ x := fun l => xp (l ▸ pj.symm)
  have xj : ¬ G.Adj x j := by
    intro e
    apply px
    apply positions_eq k.crit k.odd pc k.root
    intro z zc zp
    rcases only z zc zp with rfl|rfl
    · exact xi.symm
    exact e.symm
  exact ⟨p,pc,j,jc,pj,xp,xj,px,jx,k.three_at d f pc px xp,k.three_at d f jc jx xj⟩

end Family

/-- A test on the degree-six graph alone. Both centres see only
degree-six vertices, and each independently witnesses three cycles. -/
def Centre (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) :=
  G.degree p = 6 ∧ (∀ w, G.Adj p w → G.degree w = 6) ∧ ThreeCyclesAt G p

theorem five_of_independent_centres (density : DensityFour G)
    (ind : ∀ p j, Centre G p → Centre G j → ¬ G.Adj p j) : G.Colorable 5 := by
  by_contra bad
  obtain ⟨_,_,_,_,⟨k⟩⟩ := trace_family d f density bad
  obtain ⟨p,pc,j,jc,e,m,l,h,n,t,u⟩ := k.adjacent_centres d f
  exact ind p j ⟨k.sat _ pc,k.internal _ pc h m,t⟩ ⟨k.sat _ jc,k.internal _ jc n l,u⟩ e

end BK9.Six
