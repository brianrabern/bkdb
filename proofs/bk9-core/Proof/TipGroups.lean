import FullTwo
import TriangleReduction

/-! # IX §2. The two tips exhaust all highs off order-four groups -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C T Q : Finset V} {P : Finset (Finset V)} {x y u v : V}

structure Tips (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V))
    (T : Finset V) (x y : V) : Prop where
  data : Static G S P
  low : LowTriangle G S T x y
  pos : 0 < (smallHighs G S P).card

namespace Tips
open LowTriangle
variable (p : Tips G S P T x y)
include p

omit [Finite V] in
theorem high : x ∈ highs G S ∧ y ∈ highs G S := by
  classical
  obtain ⟨dx,dy,_⟩ := p.low.degrees p.data.critical
    (p.data.cap _ p.low.hx) (p.data.cap _ p.low.hy)
  exact ⟨mem_filter.mpr ⟨p.low.hx,dx⟩,mem_filter.mpr ⟨p.low.hy,dy⟩⟩

omit [Finite V] in
theorem triangle_out (q : Q ∈ eights P) : Disjoint T Q := by
  obtain ⟨qp,four⟩ := mem_filter.mp q
  have cl := p.data.clique Q qp
  apply Finset.disjoint_left.mpr
  intro v vt vq
  have sub : Q ⊆ insert x (insert y T) := by
    intro w wq
    by_cases eq : v = w
    · exact mem_insert_of_mem (mem_insert_of_mem (eq ▸ vt))
    have hw : w ∈ anchors G S v := mem_anchors.mpr ⟨p.data.support _ qp wq,cl v vq w wq eq⟩
    rw [p.low.neighbors vt] at hw
    exact (mem_erase.mp hw).2
  have outside : ∃ a ∈ S \ Q, ∀ z ∈ T, G.Adj a z := by
    by_cases xq : x ∈ Q
    · exact ⟨y,mem_sdiff.mpr ⟨p.low.hy,fun yq => p.low.missing (cl x xq y yq p.low.ne)⟩,
        p.low.second⟩
    exact ⟨x,mem_sdiff.mpr ⟨p.low.hx,xq⟩,p.low.first⟩
  obtain ⟨a,ha,adj⟩ := outside
  have cover : Q ⊆ insert x (insert y (anchors G Q a)) := by
    intro w wq
    rcases mem_insert.mp (sub wq) with rfl | h
    · exact mem_insert_self ..
    apply mem_insert_of_mem
    rcases mem_insert.mp h with rfl | wt
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_anchors.mpr ⟨wq,adj w wt⟩)
  have := (card_le_card cover).trans (card_insert_le ..)
  have := card_insert_le y (anchors G Q a)
  have one := p.data.single Q qp four a ha
  unfold degIn at one
  omega

omit [Finite V] in
theorem outside (q : Q ∈ eights P) (hv : v ∈ S) (adj : ∀ z ∈ T, G.Adj v z) : v ∉ Q := by
  intro vq
  have dis : Disjoint T (Q.erase v) := (p.triangle_out q).mono_right (erase_subset ..)
  obtain ⟨qp,four⟩ := mem_filter.mp q
  have sub : T ∪ Q.erase v ⊆ anchors G S v := by
    apply union_subset
    · exact fun z hz => mem_anchors.mpr ⟨(mem_filter.mp (p.low.low hz)).1,adj z hz⟩
    intro w hw
    obtain ⟨ne,wq⟩ := mem_erase.mp hw
    exact mem_anchors.mpr ⟨p.data.support _ qp wq,p.data.clique Q qp v vq w wq ne.symm⟩
  have k := (card_le_card sub).trans (p.data.cap v hv)
  rw [card_union_of_disjoint dis,p.low.size,card_erase_of_mem vq,four] at k
  omega

omit [Finite V] in
theorem retained (q : Q ∈ eights P) : Q ⊆ LowTriangle.rest S T x y := by
  intro v vq
  refine mem_sdiff.mpr ⟨p.data.support _ (mem_filter.mp q).1 vq,?_⟩
  intro h
  rcases mem_insert.mp h with rfl | k
  · exact p.outside q p.low.hx p.low.first vq
  rcases mem_insert.mp k with rfl | vt
  · exact p.outside q p.low.hy p.low.second vq
  exact disjoint_left.mp (p.triangle_out q) vt vq

theorem off : sevenHighs G S P ∪ smallHighs G S P = {x,y} ∧ (eightLows G S P).card = 0 := by
  have off_tip {u} (hi : u ∈ highs G S) (adj : ∀ z ∈ T, G.Adj u z) :
      u ∈ sevenHighs G S P ∪ smallHighs G S P := by
    have q := p.data.group_mem hi
    have ne : (group P u).card ≠ 4 := fun eq => p.outside (mem_filter.mpr ⟨q,eq⟩)
      (mem_filter.mp hi).1 adj (p.data.high_self hi)
    have := p.data.size _ q
    simp only [mem_union,sevenHighs,smallHighs,mem_filter,hi,true_and]
    omega
  have sub : ({x,y} : Finset V) ⊆ sevenHighs G S P ∪ smallHighs G S P :=
    insert_subset (off_tip p.high.1 p.low.first) (singleton_subset_iff.mpr (off_tip p.high.2 p.low.second))
  have le := card_union_le (sevenHighs G S P) (smallHighs G S P)
  have ge := card_le_card sub
  rw [card_pair p.low.ne] at ge
  have cases := (p.data.small_cases p.pos).2
  exact ⟨(eq_of_subset_of_card_le sub (by rw [card_pair p.low.ne];omega)).symm,by omega⟩

theorem full (q : Q ∈ eights P) : Q ⊆ highs G S := by
  obtain ⟨qp,four⟩ := mem_filter.mp q
  intro v vq
  apply (p.data.high_or_low (p.data.support _ qp vq)).resolve_right
  intro lo
  have k : v ∈ eightLows G S P := mem_filter.mpr ⟨lo,by rw [p.data.group_eq qp vq,four]⟩
  rw [card_eq_zero.mp p.off.2] at k
  exact notMem_empty _ k

theorem surviving (hv : v ∈ LowTriangle.rest S T x y) (hi : v ∈ highs G S) :
    group P v ∈ eights P := by
  have q := p.data.group_mem hi
  refine mem_filter.mpr ⟨q,?_⟩
  by_contra ne
  have off : v ∈ sevenHighs G S P ∪ smallHighs G S P := by
    have := p.data.size _ q
    simp only [mem_union,sevenHighs,smallHighs,mem_filter,hi,true_and]
    omega
  rw [p.off.1] at off
  exact (mem_sdiff.mp hv).2 (insert_subset (mem_insert_self ..)
    (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self ..))) off)

end Tips
end BK9.V3.Static
