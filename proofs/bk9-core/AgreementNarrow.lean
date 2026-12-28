import AgreementShore

/-! The noncut rows of a smallest connected separator have exactly two
exterior contacts. There are at least three such rows. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R D W : Finset V} {x y i u v : V}

omit [DecidableRel G.Adj] [Fintype V] in
theorem enter (mx : x ∈ W) (sep : ¬ Reach G W x y) (_o : i ∉ W)
    (path : Reach G (insert i W) x y) :
    ∃ j ∈ W, G.Adj i j ∧ Reach G W x j := by
  by_contra! no
  apply sep
  clear sep
  induction path with
  | refl => exact .refl
  | @tail a b _ e ih =>
    have am := Reach.mem ih mx
    exact ih.tail ⟨e.1,(mem_insert.mp e.2).resolve_left
      (by rintro rfl; exact no a am e.1.symm ih)⟩

structure Narrow (G : SimpleGraph V) [DecidableRel G.Adj] (R D : Finset V) (x y : V) :
    Prop extends Shore G R D x y where
  minimal : ∀ i ∈ D, ConnOn G (D.erase i) → Reach G (insert i (R \ D)) x y

namespace Narrow
variable (p : Narrow G R D x y)
include p

omit [Fintype V] in
theorem rev : Narrow G R D y x :=
  ⟨p.toShore.rev,fun i m g => Reach.symm (p.minimal i m g) (mem_insert_of_mem p.mx)⟩

omit [Fintype V] in
theorem contact (m : i ∈ D) (k : ConnOn G (D.erase i)) :
    ∃ j ∈ anchors G (R \ D) i, Reach G (R \ D) x j := by
  obtain ⟨j,a,e,l⟩ := enter p.mx p.sep (fun h => (mem_sdiff.mp h).2 m) (p.minimal _ m k)
  exact ⟨j,mem_anchors.mpr ⟨a,e⟩,l⟩

omit [Fintype V] in
theorem row (col : ColOn G R 4) (m : i ∈ D) (k : ConnOn G (D.erase i)) :
    degIn G D i = 2 := by
  obtain ⟨c,l,r⟩ := col
  obtain ⟨f,g,ne⟩ := p.split ((show FourOn G R c from ⟨l,r⟩).restrict
    sdiff_subset (fun _ _ _ _ e => e))
  have bad := p.blocked g ne
  have inj := p.piece.inj bad m
  obtain ⟨a,am,xa⟩ := p.contact m k
  obtain ⟨b,bm,yb⟩ := p.rev.contact m k
  have ma := (mem_anchors.mp am).1
  have ax := p.lock m am bm xa yb g
  have by' := p.rev.lock m bm am yb xa g
  have eq : anchors G (R \ D) i = {a,b} := by
    apply Subset.antisymm _ (insert_subset am (singleton_subset_iff.mpr bm))
    intro w n
    have wm := (mem_anchors.mp n).1
    rw [mem_insert,mem_singleton]
    by_cases xw : Reach G (R \ D) x w
    · exact .inl (inj n am ((p.lock m n bm xw yb g).trans ax.symm))
    by_cases yw : Reach G (R \ D) y w
    · exact .inr (inj n bm ((p.rev.lock m n am yw xa g).trans by'.symm))
    have wx : ¬Reach G (R \ D) w x := fun e => xw (Reach.symm e wm)
    have wy : ¬Reach G (R \ D) w y := fun e => yw (Reach.symm e wm)
    have wa : ¬Reach G (R \ D) w a := fun e => wx (e.trans (Reach.symm xa p.mx))
    have t := swapShore g w (g.bound _ wm) (g.bound _ ma)
    have d := p.blocked t (by simpa only [ite_eq_right wx,ite_eq_right wy] using ne)
    exact .inl (p.piece.inj d m n am (by
      simp only [ite_eq_left (show Reach G (R \ D) w w from .refl),ite_eq_right wa,Equiv.swap_apply_left]))
  have ab : a ≠ b := by rintro rfl; exact p.sep (xa.trans (Reach.symm yb p.my))
  have sum := degIn_union (G := G) (disjoint_sdiff (s := D) (t := R)) i
  rw [union_sdiff_of_subset p.sub,p.piece.full bad _ m] at sum
  have : degIn G (R \ D) i = 2 := by rw [degIn,eq,card_pair ab]
  omega

omit [Fintype V] in
theorem three (col : ColOn G R 4) :
    ∃ A : Finset V, A.card = 3 ∧ ∀ i ∈ A, i ∈ D ∧ ConnOn G (D.erase i) := by
  let E := D.filter fun j => ConnOn G (D.erase j)
  suffices big : 3 ≤ E.card by
    obtain ⟨A,s,k⟩ := exists_subset_card_eq big
    exact ⟨A,k,fun _ m => mem_filter.mp (s m)⟩
  by_contra! small
  by_cases two : TwoConnOn G D
  · have eq : E = D := filter_eq_self.mpr two.2
    rw [eq] at small
    have dn : D.Nonempty := by
      by_contra empty
      have o := not_nonempty_iff_eq_empty.mp empty
      have col' := col
      obtain ⟨c,f,g⟩ := col'
      obtain ⟨a,h,d⟩ := p.split ((show FourOn G R c from ⟨f,g⟩).restrict
        sdiff_subset (fun _ _ _ _ e => e))
      rw [o,sdiff_empty] at h
      exact d (p.pin.2.2.2 _ h)
    obtain ⟨i,m⟩ := dn
    have inc : anchors G D i ⊆ D.erase i := fun _ n =>
      mem_erase.mpr ⟨(mem_anchors.mp n).2.ne.symm,(mem_anchors.mp n).1⟩
    have b : degIn G D i ≤ #(D.erase i) := card_le_card inc
    rw [card_erase_of_mem m,p.row col m (two.2 _ m)] at b
    omega
  obtain ⟨j,m,k,d,_⟩ := markedEnd (D := E) p.cn two ∅ (by simp; omega)
    (fun _ n c => .inl (mem_filter.mpr ⟨n,c⟩))
  rw [p.row col m k] at d
  omega
end Narrow
end BK9.V3.Agreement
