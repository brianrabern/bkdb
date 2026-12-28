import AgreementNarrow

/-! A single connected separator makes a smaller agreement of three
exposed vertices. A repeated contact would have to be the terminal. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W A D : Finset V} {x y i u v : V}

def TriplePin (G : SimpleGraph V) [DecidableRel G.Adj] (S W : Finset V) :=
  ∃ P : Finset V, P.card = 3 ∧ P ⊆ W ∧ (∀ i ∈ P, degIn G W i < degIn G S i) ∧
    ∀ c, FourOn G W c → ∀ i ∈ P, ∀ j ∈ P, c i = c j

omit [Fintype V] in
theorem lostOne (s : W ⊆ S) (m : i ∈ S) (o : i ∉ W) (e : G.Adj u i) :
    degIn G W u < degIn G S u := by
  have b := reserve s (singleton_subset_iff.mpr (mem_anchors.mpr ⟨m,e⟩))
    (show Disjoint W {i} by simpa using o)
  rw [card_singleton] at b
  omega

namespace Narrow
variable (p : Narrow G R D x y) (h : Least G S) (sub : R ⊂ S) (hx : degIn G R x < degIn G S x)
    (dx : degIn G R x ≤ 4) (sz : A.card = 3)
    (rows : ∀ i ∈ A, i ∈ D ∧ ConnOn G (D.erase i))
include p h sub hx dx sz rows

theorem side (no : ¬TriplePin G S (R \ D)) : ∀ i ∈ D, ConnOn G (D.erase i) → G.Adj x i := by
  let W := R \ D
  let P := W.filter fun v => Reach G W x v ∧ 0 < degIn G A v
  have sw : W ⊂ S := Finset.ssubset_of_subset_of_ssubset sdiff_subset sub
  have ad : A ⊆ D := fun _ m => (rows _ m).1
  have ar := ad.trans p.sub
  have take {v : V} (m : v ∈ P) := mem_filter.mp m
  have hit {i} (m : i ∈ A) : ∃ v ∈ P, G.Adj v i := by
    obtain ⟨v,n,l⟩ := p.contact (ad m) (rows _ m).2
    obtain ⟨k,e⟩ := mem_anchors.mp n
    exact ⟨v,mem_filter.mpr ⟨k,l,degIn_pos_iff.mpr ⟨i,m,e.symm⟩⟩,e.symm⟩
  have lock {v} (m : v ∈ P) {c} (hc : FourOn G W c) : c v = c x := by
    obtain ⟨k,l,d⟩ := take m
    obtain ⟨i,n,e⟩ := degIn_pos_iff.mp d
    obtain ⟨j,a,r⟩ := p.rev.contact (ad n) (rows _ n).2
    exact p.lock (ad n) (mem_anchors.mpr ⟨k,e.symm⟩) a l r hc
  have loss {v} (m : v ∈ P) : degIn G W v < degIn G S v := by
    obtain ⟨i,n,e⟩ := degIn_pos_iff.mp (take m).2.2
    exact lostOne sw.1 (sub.1 (ar n)) (fun k => (mem_sdiff.mp k).2 (ad n)) e
  have small : P.card < 3 := by
    by_contra! big
    obtain ⟨B,b,k⟩ := exists_subset_card_eq big
    exact no ⟨B,k,fun _ m => (take (b m)).1,fun _ m => loss (b m),
      fun _ g _ m _ n => (lock (b m) g).trans (lock (b n) g).symm⟩
  have many : ∃ v ∈ P, 2 ≤ degIn G A v := by
    by_contra! one
    have inc : A ⊆ P.biUnion (anchors G A) := by
      intro i m
      obtain ⟨v,n,e⟩ := hit m
      exact mem_biUnion.mpr ⟨v,n,mem_anchors.mpr ⟨m,e⟩⟩
    have k : A.card ≤ ∑ _v ∈ P, 1 := (card_le_card inc).trans
      ((card_biUnion_le ..).trans (sum_le_sum fun v n => Nat.le_of_lt_succ (one v n)))
    simp at k
    omega
  obtain ⟨v,m,big⟩ := many
  have bound := reserve (show W ⊆ R from sdiff_subset)
    (show anchors G A v ⊆ anchors G R v from fun _ a =>
      mem_anchors.mpr ⟨ar (mem_anchors.mp a).1,(mem_anchors.mp a).2⟩)
    (show Disjoint W (anchors G A v) from disjoint_sdiff.symm.mono_right
      ((filter_subset ..).trans ad))
  change degIn G W v + degIn G A v ≤ degIn G R v at bound
  have eq : v = x := by
    by_contra ne
    have pair : ForcedPair G W v x := ⟨(take m).1,p.mx,ne,fun _ g => lock m g⟩
    have floor := forcedFloor pair (h.crit.colour_proper sw)
    have s := sw.1 (take m).1
    have := h.frame.cap v s
    have := degIn_mono (G := G) sub.1 v
    have xs := sub.1 p.pin.1
    have wx : degIn G W x ≤ degIn G R x := degIn_mono sdiff_subset _
    by_cases high : degIn G S x = 5
    · exact h.non (forced_ore h.crit h.frame h.ih sw ⟨s,by omega⟩ ⟨xs,high⟩ (by omega)
        (wx.trans dx) pair)
    have := h.frame.cap _ xs
    obtain ⟨c,k,z⟩ := h.flexible sw (take m).1 p.mx ne (by omega) (by omega)
    exact z (lock m k)
  subst v
  intro i a c
  obtain ⟨w,k,e⟩ := p.contact a c
  obtain ⟨j,n,g⟩ := p.rev.contact a c
  by_cases d : x = w
  · exact d.symm ▸ (mem_anchors.mp k).2.symm
  have pair : ForcedPair G W x w := ⟨p.mx,(mem_anchors.mp k).1,d,fun _ hc =>
    (p.lock a k n e g hc).symm⟩
  have := forcedFloor pair (h.crit.colour_proper sw)
  omega

omit hx dx in
theorem drop (lx : degIn G R x < degIn G S x) (ly : degIn G R y < degIn G S y) :
    TriplePin G S (R \ D) := by
  by_contra no
  have xs := sub.1 p.pin.1
  have ys := sub.1 p.pin.2.1
  have col := h.crit.colour_proper sub
  have xl := p.side h sub lx (by have := h.frame.cap _ xs; omega) sz rows no
  have yl := p.rev.side h sub ly (by have := h.frame.cap _ ys; omega) sz rows no
  have g : Common G S A x y := ⟨fun _ m => sub.1 (p.sub (rows _ m).1),sz,
    xs,ys,p.pin.2.2.1,(p.pin.missing col).missing,
    fun _ m => xl _ (rows _ m).1 (rows _ m).2,fun _ m => yl _ (rows _ m).1 (rows _ m).2⟩
  by_cases cover : ∀ i ∈ D, ConnOn G (D.erase i) → i ∈ A
  · by_cases two : TwoConnOn G D
    · have eq : A = D := Subset.antisymm (fun _ m => (rows _ m).1)
        (fun i m => cover _ m (two.2 i m))
      exact h.noOverlap g (eq.symm ▸ p.cn)
    obtain ⟨i,m,k,d,_⟩ := markedEnd (D := A) p.cn two ∅ (by simp [sz])
      (fun _ m k => .inl (cover _ m k))
    rw [p.row col m k] at d
    omega
  push Not at cover
  obtain ⟨i,m,k,o⟩ := cover
  have four {u} (e : G.Adj u i) (all : ∀ j ∈ A, G.Adj u j) : 4 ≤ degIn G R u := by
    have inc : insert i A ⊆ anchors G R u := insert_subset
      (mem_anchors.mpr ⟨p.sub m,e⟩) (fun j n => mem_anchors.mpr ⟨p.sub (rows _ n).1,all j n⟩)
    have b := card_le_card inc
    rw [card_insert_of_notMem o,sz] at b
    exact b
  exact h.noDiamond g (g.highClique h.crit h.frame
    ⟨xs,by have := h.frame.cap _ xs; have := four (xl i m k) g.l; omega⟩
    ⟨ys,by have := h.frame.cap _ ys; have := four (yl i m k) g.r; omega⟩)
end Narrow
end BK9.V3.Agreement
