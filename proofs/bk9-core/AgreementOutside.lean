import AgreementAppend

/-! A third agreeing vertex excludes an exterior common neighbor. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest Function
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T C : Finset V} {F : Finset (Finset V)} {x y z w : V}

namespace Bundle
variable (p : Bundle G R T F x y) (h : Least G S) (sub : R ⊂ S)
    (hx : HighAt G S x) (hy : HighAt G S y)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (size : F.card = 2) (tl : T ⊆ lowPart G 4 S)
    (zm : z ∈ Common.off R T x y) (pin : ForcedPair G R x z)
include p h sub hx hy dx dy a size tl zm pin

theorem noCommonOutside (wm : w ∈ Common.off R T x y)
    (xw : G.Adj x w) (yw : G.Adj y w) : False := by
  let W := Common.off R T x y
  have col := h.crit.colour_proper sub
  have xz := (pin.missing col).missing
  have yz : y ≠ z := fun e => (mem_sdiff.mp zm).2 (by simp [e])
  have zw : z ≠ w := fun e => xz (e.symm ▸ xw)
  have wr := (mem_sdiff.mp (mem_sdiff.mp wm).1).1
  have wt := (mem_sdiff.mp (mem_sdiff.mp wm).1).2
  have wz : degIn G R w ≤ 4 := by
    apply (degIn_mono sub.1 _).trans
    by_contra! big
    have cap := h.frame.cap w (sub.1 wr)
    exact p.miss (h.frame.cluster hx hy ⟨sub.1 wr,by omega⟩ p.sep xw yw)
  have hit (D) (m : D ∈ F) : 0 < degIn G D w := by
    have u := (p.piece _ m).inside
    have zo : z ∉ D := fun n => (mem_sdiff.mp (mem_sdiff.mp zm).1).2 (u n)
    rcases h.gate sub hx hy dx dy a pin yz wr xw yw (u.trans p.sub) (u.trans tl)
        (p.piece _ m).cn zo (by rw [p.first _ m]; decide) (by rw [p.second _ m]; decide)
        with n|⟨i,l,e⟩
    · exact (wt (u n)).elim
    exact degIn_pos_iff.mpr ⟨i,l,e.symm⟩
  obtain ⟨D,m⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨A,n,d⟩ := exists_mem_ne (show 1 < F.card by omega) D
  obtain ⟨i,l,e⟩ := degIn_pos_iff.mp (hit D m)
  obtain ⟨j,k,g⟩ := degIn_pos_iff.mp (hit A n)
  have diff : j ≠ i := fun eq => disjoint_left.mp (p.dis n m d) (eq ▸ k) l
  have many : 2 ≤ degIn G T w := (card_pair diff).ge.trans (card_le_card
    (insert_subset (mem_anchors.mpr ⟨(p.piece _ n).inside k,g⟩)
      (singleton_subset_iff.mpr (mem_anchors.mpr ⟨(p.piece _ m).inside l,e⟩))))
  have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := R)) w
  rw [union_sdiff_of_subset p.sub] at sum
  have u : ({x,y} : Finset V) ⊆ anchors G (R \ T) w :=
    insert_subset (mem_anchors.mpr ⟨p.mx,xw.symm⟩) (singleton_subset_iff.mpr
      (mem_anchors.mpr ⟨p.my,yw.symm⟩))
  have bound := reserve (show W ⊆ R \ T from sdiff_subset) u disjoint_sdiff.symm
  rw [card_pair p.sep] at bound
  have zero : degIn G W w = 0 := by omega
  obtain ⟨c,b,v⟩ := col
  have wc : FourOn G W c := (show FourOn G R c from ⟨b,v⟩).restrict
    (sdiff_subset.trans sdiff_subset) (fun _ _ _ _ l => l)
  have free : c z ∈ Grid.free G W c w := by
    have empty := card_eq_zero.mp (show #(anchors G W w) = 0 from zero)
    simp [Grid.free,empty,wc.bound z zm]
  have br := (stepOrBreaks (show ColOn G R 4 from ⟨c,b,v⟩) a dx dy).resolve_left
    (fun s => s.impossible h sub hx hy)
  obtain ⟨f,hf,eq,_,keep⟩ := p.lift br dx dy a zm pin size (turn wc wm free)
  exact hf.valid _ a.1 _ wr xw (by rw [eq,keep w wm,update_self,update_of_ne zw])
end Bundle
end BK9.V3.Agreement
