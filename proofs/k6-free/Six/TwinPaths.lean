import Six.Last

/-! # The missing pairs are the ends of distinct paths -/
open Finset
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R C W Z T : Finset V} {p i j x y u v q z : V}
  (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
include d f

namespace Trace.Final
variable {r : Trace G J R C p} (last : r.Final)
  (b : Trace G J R C i) (a : Trace G J R C j)

include last b in
/-- Rotate the final root to the other cycle contact of b.t.
This promotes b.t on the path joining its two missing neighbours. -/
theorem promote (o : OddCycleOn G C) (e : G.Adj p i) :
    ∃ q W, Promotion G r.A r.B r.t (C.erase p) q b.t W ∧
      Piece G r.L W ∧ anchors G b.D b.t \ r.S = anchors G W b.t ∧ Disjoint W r.D := by
  have pu := (b.twin.2.2 p r.root).mpr e
  have touch := touch_erase (b.ends o) p
  have ua := r.active.resident touch (fun l => b.twin.1 (mem_erase.mp l).2)
  have miss : ¬ G.Adj b.t r.t := fun l =>
    r.gone d f pu (b.ends o) ((r.external d l.symm).mpr b.twin.1)
  have fr := last.freeze d f b.twin.1 (b.ends o) pu
  obtain ⟨opt,s,_,_,k⟩ := r.before
  obtain ⟨us,ud⟩ := low_mem.mp (k _ b.twin.1 (b.ends o) pu)
  obtain ⟨_,_,orig,_⟩ := r.atStart
  have three : degIn G r.A b.t = 3 := by
    change (anchors G r.A b.t).card = 3
    rw [← fr.1]
    change degIn G r.I b.t = 3
    have ne : degIn G r.I b.t ≠ 4 := fun l =>
      orig.protect d f opt r.piece touch pu ⟨s us,l⟩
    have := max_four d opt (s us)
    have := degIn_mono (G := G) s b.t
    omega
  obtain ⟨q,hq,g⟩ := touch
  have ne : b.t ≠ r.t := by intro h; rw [h,r.active.high.2] at three; contradiction
  have l := new_degree (t := b.t) r.active hq
  simp only [miss,g,↓reduceIte] at l
  have high : High G (enter r.A r.t q) b.t :=
    ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,ua⟩),by omega⟩
  obtain ⟨W,h⟩ := activity d f (r.active.rotate d f hq).opt high
  have m : Promotion G r.A r.B r.t (C.erase p) q b.t W :=
    ⟨r.active,hq,mem_anchors.mpr ⟨mem_highs.mpr high,g.symm⟩,h⟩
  have wl := (fr.2 W (h.touches d)).mpr (m.back d f)
  refine ⟨q,W,m,wl,?_,disjoint_left.mpr fun _ hw hd =>
    disjoint_left.mp r.active.opt.1.1 (r.sub hd) ((m.back d f).sub hw)⟩
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    obtain ⟨ww,uw⟩ := mem_anchors.mp hw
    have wc : w ∉ C := by
      intro wc
      have wp : w ≠ p := fun z =>
        disjoint_left.mp opt.1.1 (s (low_mem.mp r.before.2.2.2.1).1) (z ▸ wl.sub ww)
      exact disjoint_left.mp (m.split d f) (mem_erase.mpr ⟨wp,wc⟩) ww
    exact mem_sdiff.mpr ⟨mem_anchors.mpr ⟨(b.external d uw).mpr wc,uw⟩,
      fun ws => disjoint_left.mp opt.1.1 (s ws) (wl.sub ww)⟩
  obtain ⟨_,_,_,_,size,_⟩ := r.split d f b o e
  rw [size]
  obtain ⟨t,ht,w,hw,n,g₁,g₂⟩ := h.ends d
  exact one_lt_card.mpr ⟨t,mem_anchors.mpr ⟨ht,g₁⟩,w,mem_anchors.mpr ⟨hw,g₂⟩,n⟩

include b a in
theorem paths_disjoint (o : OddCycleOn G C) (c : Crit G 2 C)
    (g : G.Adj p j) (n : i ≠ j)
    (m : Promotion G r.A r.B r.t (C.erase p) q b.t W)
    (l : Promotion G r.A r.B r.t (C.erase p) z a.t Z) : Disjoint W Z := by
  refine disjoint_left.mpr fun _ hw hz => ?_
  have eq := (m.back d f).eq (l.back d f) hw hz
  subst Z
  have edge := m.shared d f l (b.distinct a c n)
  exact r.gone d f ((a.twin.2.2 p r.root).mpr g) (a.ends o)
    ((r.external d edge.symm).mpr a.twin.1)

include last b a in
/-- In particular there is no longer a case of a shared missing vertex. -/
theorem missing_disjoint (o : OddCycleOn G C) (c : Crit G 2 C)
    (e : G.Adj p i) (g : G.Adj p j) (n : i ≠ j) :
    Disjoint (anchors G b.D b.t \ r.S) (anchors G a.D a.t \ r.S) := by
  obtain ⟨_,_,m,_,eq,_⟩ := last.promote d f b o e
  obtain ⟨_,_,l,_,eq',_⟩ := last.promote d f a o g
  rw [eq,eq']
  exact (paths_disjoint d f b a o c g n m l).mono (filter_subset ..) (filter_subset ..)

end Trace.Final

/-- A bound independent of where the given traces were cut. Any
two common neighbours outside C would both be retained at the last
drop, making the twins indistinguishable in the critical subset. -/
theorem Trace.common_unique (r : Trace G J R C p) (b : Trace G J R C i) (a : Trace G J R C j)
    (o : OddCycleOn G C) (c : Crit G 2 C)
    (e : G.Adj p i) (g : G.Adj p j) (n : i ≠ j)
    (hu : u ∉ C) (bu : G.Adj b.t u) (au : G.Adj a.t u)
    (hv : v ∉ C) (bv : G.Adj b.t v) (av : G.Adj a.t v) : u = v := by
  obtain ⟨l,_,_,_,_,_,last⟩ := r.recut d f
  change l.Final at last
  have dis := last.missing_disjoint d f b a o c e g n
  let P := anchors G b.D b.t ∩ l.S
  let Q := anchors G a.D a.t ∩ l.S
  have shared : ∀ w ∉ C, G.Adj b.t w → G.Adj a.t w → w ∈ P ∧ w ∈ Q := by
    intro w out bw aw
    have m := mem_anchors.mpr ⟨(b.external d bw).mpr out,bw⟩
    have t := mem_anchors.mpr ⟨(a.external d aw).mpr out,aw⟩
    have ws : w ∈ l.S := by
      by_contra no
      exact disjoint_left.mp dis (mem_sdiff.mpr ⟨m,no⟩) (mem_sdiff.mpr ⟨t,no⟩)
    exact ⟨mem_inter.mpr ⟨m,ws⟩,mem_inter.mpr ⟨t,ws⟩⟩
  obtain ⟨up,uq⟩ := shared _ hu bu au
  obtain ⟨vp,vq⟩ := shared _ hv bv av
  obtain ⟨_,_,ep,sp,_,_⟩ := l.split d f b o e
  obtain ⟨_,_,eq,sq,_,_⟩ := l.split d f a o g
  by_contra ne
  have left : ({u,v} : Finset V) = P := eq_of_subset_of_card_le
    (insert_subset up (singleton_subset_iff.mpr vp)) (by rw [card_pair ne]; exact sp.le)
  have right : ({u,v} : Finset V) = Q := eq_of_subset_of_card_le
    (insert_subset uq (singleton_subset_iff.mpr vq)) (by rw [card_pair ne]; exact sq.le)
  apply l.different b a o c e g n
  rw [ep,eq]
  exact congrArg (insert p) (left.symm.trans right)

end BK9.Six
