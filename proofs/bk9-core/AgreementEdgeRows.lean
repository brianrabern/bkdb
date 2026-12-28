import AgreementCutEdge

/-! At a low end of a bridge, either the removable rows all see
the end, or they yield distinct high vertices forced to agree with it. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

variable {H : SimpleGraph V} [DecidableRel H.Adj]

structure LowBridge (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (S D : Finset V) (x y : V) : Prop extends Narrow H S D x y where
  le : H ≤ G
  low : D ⊆ lowPart G 4 S
  lx : x ∈ lowPart G 4 S
  edge : G.Adj x y
  col : ColOn H S 4

namespace LowBridge
variable (p : LowBridge G H S D x y)
include p

omit [Fintype V] in
theorem less : (S \ D).erase y ⊂ S :=
  Finset.ssubset_of_subset_of_ssubset (erase_subset_erase _ sdiff_subset)
    (erase_ssubset p.pin.2.1)

omit [Fintype V] in
theorem small : degIn G ((S \ D).erase y) x ≤ 3 := by
  have := lostOne p.less.1 p.pin.2.1 (notMem_erase _ _) p.edge
  have := (mem_filter.mp p.lx).2
  omega

/-- A single displaced contact uses up all three remaining neighbors
of the low end. Every displaced contact has residual degree four. -/
theorem rigid (h : Least G S) (m : i ∈ D) (k : ConnOn H (D.erase i))
    (n : u ∈ anchors H (S \ D) i) (l : Reach H (S \ D) x u) (ne : x ≠ u) :
    ForcedPair G ((S \ D).erase y) x u ∧
    degIn G ((S \ D).erase y) x = 3 ∧ degIn G ((S \ D).erase y) u = 4 ∧
    HighAt G S u ∧ DoubleAt G S x u := by
  have a := p.original p.le p.col m k n l ne
  have floor := forcedFloor a (h.crit.colour_proper p.less)
  have d := p.small
  have us := p.less.1 a.2.1
  have loss := lostOne p.less.1 (p.toNarrow.toShore.sub m)
    (fun b => (mem_sdiff.mp (mem_erase.mp b).2).2 m) (p.le (mem_anchors.mp n).2).symm
  have := h.frame.cap _ us
  have big : 3 < degIn G ((S \ D).erase y) u := by
    by_contra! small
    obtain ⟨c,g,b⟩ := h.flexible p.less a.1 a.2.1 ne d small
    exact b (a.2.2.2 c g)
  have hi : HighAt G S u := ⟨us,by omega⟩
  exact ⟨a,by omega,by omega,hi,h.mixed p.less p.lx hi d (by omega) a⟩


theorem outcome (h : Least G S) :
    (∃ T ⊆ D, Fan G S T x) ∨
    (degIn G D x = 0 ∧
      ∃ P : Finset V, P.card = 3 ∧ ∀ u ∈ P, HighAt G S u ∧
        degIn G ((S \ D).erase y) u = 4 ∧
        ForcedPair G ((S \ D).erase y) x u ∧ DoubleAt G S x u) := by
  obtain ⟨B,sz,rows⟩ := p.three p.col
  by_cases big : 3 ≤ degIn G D x
  · have cn : ConnOn G D := fun _ m _ n => restrictReach p.le (p.cn _ m _ n)
    obtain ⟨T,s,k,t,f⟩ := h.threeContacts p.low cn p.mx big
    exact .inl ⟨T,s,s.trans p.low,k,t,mem_sdiff.mpr
      ⟨p.pin.1,fun m => (mem_sdiff.mp p.mx).2 (s m)⟩,f⟩
  right
  have bd : B ⊆ D := fun _ m => (rows _ m).1
  have get : ∀ i ∈ B, ∃ u, u ∈ anchors H (S \ D) i ∧ Reach H (S \ D) x u :=
    fun _ m => p.contact (bd m) (rows _ m).2
  choose! f n l using get
  have displaced : ∃ i ∈ B, x ≠ f i := by
    by_contra! same
    apply big
    rw [← sz]
    apply card_le_card
    intro i m
    have e := p.le (mem_anchors.mp (n _ m)).2
    rw [← same _ m] at e
    exact mem_anchors.mpr ⟨bd m,e.symm⟩
  obtain ⟨i,m,ne⟩ := displaced
  have zero : degIn G D x = 0 := by
    have d := (p.rigid h (bd m) (rows _ m).2 (n _ m) (l _ m) ne).2.1
    have sum := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) x
    rw [union_sdiff_of_subset p.sub,(mem_filter.mp p.lx).2] at sum
    have drop := lostOne (erase_subset y (S \ D)) p.my (notMem_erase _ _) p.edge
    omega
  have diff {j} (a : j ∈ B) : x ≠ f j := by
    intro eq
    have e := p.le (mem_anchors.mp (n _ a)).2
    rw [← eq] at e
    exact (Nat.lt_irrefl 0) ((degIn_pos_iff.mpr ⟨j,bd a,e.symm⟩).trans_eq zero)
  have rigid' {j} (a : j ∈ B) :=
    p.rigid h (bd a) (rows _ a).2 (n _ a) (l _ a) (diff a)
  have inj : Set.InjOn f ↑B := by
    intro j a k b eq
    by_contra d
    have e := (p.le (mem_anchors.mp (n _ a)).2).symm
    have g := (p.le (mem_anchors.mp (n _ b)).2).symm
    rw [← eq] at g
    have inc : ({j,k} : Finset V) ⊆ anchors G D (f j) :=
      insert_subset (mem_anchors.mpr ⟨bd a,e⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr ⟨bd b,g⟩))
    have t : 2 ≤ degIn G D (f j) := (card_pair d).symm.le.trans (card_le_card inc)
    have sum := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) (f j)
    rw [union_sdiff_of_subset p.sub,(rigid' a).2.2.2.1.2] at sum
    have := (rigid' a).2.2.1
    have := degIn_mono (G := G) (erase_subset y (S \ D)) (f j)
    omega
  refine ⟨zero,B.image f,(card_image_iff.mpr inj).trans sz,?_⟩
  intro j a
  obtain ⟨k,b,rfl⟩ := mem_image.mp a
  obtain ⟨pin,_,d,hi,dbl⟩ := rigid' b
  exact ⟨hi,d,pin,dbl⟩

end LowBridge
end BK9.V3.Agreement
