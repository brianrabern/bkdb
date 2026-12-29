import BlankSupport
import HoleFork

/-! # All spares, and the original blank, over one common coloured graph -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static Relation GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y W : Finset V} {w i j z : V}

namespace Offer
open scoped Classical
variable (o : P.Offer G r K s b w W)
def options := insert o.high o.pool
def atOption (i : V) := if i = o.high then s else o.afterSwap i

/-- A fixed vertex with no hole anywhere in its component. -/
def fullAt (i z : V) : Prop :=
  ∀ C, Component G (fixed G s b) C → z ∈ C → Disjoint C (P.holes G r K (o.atOption i) b)

/-- Retain all coloured releases. Retain a fixed component only
if it can be full for at least two choices of the occupant. -/
noncomputable def outside (Y : Finset V) := by
  classical
  exact Y.filter fun v => v ∉ fixed G s b ∨
    ∃ i ∈ o.options, ∃ j ∈ o.options, i ≠ j ∧ o.fullAt i v ∧ o.fullAt j v

theorem outside_sub : o.outside Y ⊆ Y := filter_subset ..

theorem unique_full (iz : o.fullAt i z) (hi : i ∈ o.options)
    (jz : o.fullAt j z) (hj : j ∈ o.options) (yz : z ∈ Y) (out : z ∉ o.outside Y) :
    i = j := by
  by_contra ne
  exact out (mem_filter.mpr ⟨yz,.inr ⟨i,hi,j,hj,ne,iz,jz⟩⟩)

theorem outside_closed {u : V} (yz : z ∈ Y)
    (uf : u ∈ fixed G s b) (k : u ∈ o.outside Y) (e : G.Adj z u) : z ∈ o.outside Y := by
  obtain ⟨i,hi,j,hj,n,a,b'⟩ := (mem_filter.mp k).2.resolve_left (not_not.mpr uf)
  have lift (q) (h : o.fullAt q u) : o.fullAt q z :=
    fun C c zc => h C c (c.closed z zc u uf e)
  exact mem_filter.mpr ⟨yz,.inr ⟨i,hi,j,hj,n,lift _ a,lift _ b'⟩⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y) (blank : o.high ∈ s b \ Y)
include m sel
theorem path (hi : i ∈ o.options) : ReflTransGen (P.Move G r K b) s (o.atOption i) := by
  unfold atOption
  split
  · exact .refl
  next n => exact .single (o.choose_spare m sel ((mem_insert.mp hi).resolve_left n))

include p blank
theorem option_data (hi : i ∈ o.options) :
    (P.chosen G r).current K (o.atOption i) ∧ insert i Y ⊆ o.atOption i b ∧
    i ∉ Y ∧ Release G (o.atOption i b) i ∧ ¬ ColOn G (insert i Y) 4 := by
  unfold atOption
  split
  next e =>
    subst i
    exact ⟨p.cur,insert_subset (mem_sdiff.mp blank).1 p.sub,(mem_sdiff.mp blank).2,
      p.release blank m sel,p.original blank⟩
  next n =>
    have h := (mem_insert.mp hi).resolve_left n
    let a := o.sibling i h
    obtain ⟨d,next⟩ := a.move_data m sel
    refine ⟨next,?_,fun k => a.away (p.sub k),(d.enters m next).1,
      p.swap blank a.away (o.choose_spare m sel h)⟩
    simp only [afterSwap,exchange,↓reduceIte]
    exact insert_subset_insert _ (fun u hu =>
      mem_erase.mpr ⟨fun eq => (mem_sdiff.mp blank).2 (eq ▸ hu),p.sub hu⟩)

omit blank in
theorem full_seen (hi : i ∈ o.options) (seen : Seen G (o.atOption i b) z) :
    o.fullAt i z := by
  intro C h hz
  have path := o.path m sel hi
  exact component_clear m sel (sink_again p.sink path)
    (h.sub.trans (fixed_eq m sel p.sink path).ge) h.conn hz seen

omit blank in
private theorem away_hole (hi : i ∈ o.pool) (zf : z ∈ fixed G s b)
    (zw : z ∉ W) (e : G.Adj i z) (hj : j ∈ o.options) (ne : j ≠ i) :
    z ∈ P.holes G r K (o.atOption j) b := by
  have xmiss : ¬ G.Adj z o.high := fun h =>
    zw (((o.move_data m sel).1.all_contacts m (mem_filter.mp zf).1 h.symm).1)
  have home := o.path m sel hj
  refine mem_hole_iff.mpr ⟨(fixed_eq m sel p.sink home).ge zf,o.afterSwap i,
    (p.sink _ home).tail (o.choose_spare m sel hi),?_⟩
  have gain := ((o.sibling i hi).move_data m sel).1.step_degree m z
  change degIn G (o.afterSwap i b) z + (if G.Adj z o.high then 1 else 0) = _ at gain
  rw [ite_eq_right xmiss,ite_eq_left e.symm] at gain
  unfold atOption
  split
  · omega
  next jx =>
    have h := (mem_insert.mp hj).resolve_left jx
    have miss : ¬ G.Adj z j := by
      intro adj
      have c : ConnOn G {z} := by
        intro a u b v
        rw [mem_singleton.mp u,mem_singleton.mp v]
      exact ne ((o.sibling j h).private_component m sel p.sink (o.sibling i hi)
        (singleton_subset_iff.mpr zf) c (mem_singleton_self _) zw adj.symm (mem_singleton_self _) zw e)
    have eq := ((o.sibling j h).move_data m sel).1.step_degree m z
    change degIn G (o.afterSwap j b) z + (if G.Adj z o.high then 1 else 0) = _ at eq
    rw [ite_eq_right xmiss,ite_eq_right miss] at eq
    omega

omit blank m sel p in
private theorem omitted (zf : z ∈ fixed G s b)
    (holes : ∀ j ∈ o.options, j ≠ i → z ∈ P.holes G r K (o.atOption j) b) :
    z ∉ o.outside Y := by
  intro h
  obtain ⟨u,hu,v,hv,n,a,d⟩ := (mem_filter.mp h).2.resolve_left (not_not.mpr zf)
  obtain ⟨C,c,zc⟩ := component_exists G zf
  have eq (j) (hj : j ∈ o.options) (f : o.fullAt j z) : j = i :=
    by_contra fun ne => disjoint_left.mp (f C c zc) zc (holes j hj ne)
  exact n ((eq u hu a).trans (eq v hv d).symm)

/-- Every option has at least two fixed contacts outside the common graph. -/
theorem three (hi : i ∈ o.options) : degIn G (o.outside Y) i ≤ 3 := by
  classical
  obtain ⟨cur,sub,_,rel,_⟩ := o.option_data m sel p blank hi
  have five := ((cur.1.1.1 b).1.opposite (m.degree_le _) rel.1 rel.2).1
  have two : 2 ≤ degIn G (fixed G s b \ o.outside Y) i := by
    by_cases eq : i = o.high
    · subst i
      obtain ⟨u,hu,v,hv,ne,h⟩ := o.common_losses m sel p.sink
      have lost (z) (k : z ∈ W ∩ fixed G s b)
          (all : ∀ j ∈ o.pool, z ∈ P.holes G r K (o.afterSwap j) b) :
          z ∈ anchors G (fixed G s b \ o.outside Y) o.high := by
        obtain ⟨zw,zf⟩ := mem_inter.mp k
        have off : z ∉ o.outside Y := o.omitted (i := o.high) zf fun j hj n => by
          rw [atOption,ite_eq_right n]
          exact all j ((mem_insert.mp hj).resolve_left n)
        refine mem_anchors.mpr ⟨mem_sdiff.mpr ⟨zf,off⟩,?_⟩
        have a := ReflTransGen.single (o.choose_spare m sel o.spare)
        have lt := (mem_hole_iff.mp (all w o.spare)).2
        obtain ⟨_,back,more⟩ := lt
        have bound := seen_top m sel p.sink (a.trans back) zf ⟨o.graph,W,o.j,zw⟩
        have eq := (o.move_data m sel).1.step_degree m z
        change degIn G (o.afterSwap w b) z + (if G.Adj z o.high then 1 else 0) = _ at eq
        by_contra no
        rw [ite_eq_right (show ¬ G.Adj z o.high from fun e => no e.symm)] at eq
        omega
      exact one_lt_card.mpr ⟨u,lost u hu (fun _ k => (h _ k).1),
        v,lost v hv (fun _ k => (h _ k).2),ne⟩
    have a := (mem_insert.mp hi).resolve_left eq
    apply le_trans ((o.sibling i a).two_outside m sel)
    apply card_le_card
    intro u k
    obtain ⟨z,e⟩ := mem_anchors.mp k
    obtain ⟨f,n⟩ := mem_sdiff.mp z
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨f,o.omitted (i := i) f (fun _ hj => o.away_hole m sel p a f n e hj)⟩,e⟩
  have together : o.outside Y ∪ (fixed G s b \ o.outside Y) ⊆ o.atOption i b :=
    union_subset (o.outside_sub.trans ((subset_insert ..).trans sub))
      (sdiff_subset.trans ((fixed_eq m sel p.sink (o.path m sel hi)).ge.trans (filter_subset ..)))
  have n := degIn_mono (G := G) together i
  rw [degIn_union disjoint_sdiff,five] at n
  omega

#print axioms three
end Offer
end ThreeEdges.Support.Policy
