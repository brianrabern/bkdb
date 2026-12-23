import FixedReturn

/-! # The rows exposing a plain candidate in a second state, XV §5.3 -/

namespace BK9.V3.Slots
open Finset SimpleGraph HighLabels BK9.V3.Partition
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G I : SimpleGraph V} [DecidableRel G.Adj]
    {t : A} {W : Finset V} {Q : Finset (Finset V)}
    {a j i h v w : V} {Z : N} {M : MovingFamily G F}

structure PlainWitness (M : MovingFamily G F) (t : A) (I : SimpleGraph V)
    [DecidableRel I.Adj] (W : Finset V) (Q : Finset (Finset V))
    (a j i h v w : V) (Z : N) : Prop where
  occurs : M.occurs t I W Q
  high : HighAt I W a
  other : OffHigh I W Q j
  protected_tip : i ∈ protectedSet I W Q
  red : M.pair t h i
  hn : h ∈ F.family.pool Z
  av : I.Adj a v
  aw : I.Adj a w
  vw : I.Adj v w
  iv : I.Adj i v
  hw : I.Adj h w
  ia : ¬ I.Adj i a
  low_v : v ∈ lowPart I 4 W
  low_w : w ∈ lowPart I 4 W
  fixed_v : ∀ n, v ∉ F.family.pool n
  fixed_w : ∀ n, w ∉ F.family.pool n
  first : anchors I W v ⊆ {a,j,i,w}
  second : anchors I W w ⊆ {a,j,h,v}

omit [Fintype V] in
theorem low_neighbors [DecidableRel I.Adj]
    (low : v ∈ lowPart I 4 W) (ha : HighAt I W a) (hj : HighAt I W j) (hi : HighAt I W i)
    (low' : w ∈ lowPart I 4 W) (aj : a ≠ j) (ai : a ≠ i) (ji : j ≠ i)
    (av : I.Adj a v) (jv : I.Adj j v) (iv : I.Adj i v) (vw : I.Adj v w) :
    anchors I W v ⊆ {a,j,i,w} := by
  have ne {u} (hu : HighAt I W u) : u ≠ w := by
    rintro rfl
    have := hu.2
    have := (mem_filter.mp low').2
    omega
  have sub : ({a,j,i,w} : Finset V) ⊆ anchors I W v :=
    insert_subset (mem_anchors.mpr ⟨ha.1,av.symm⟩)
      (insert_subset (mem_anchors.mpr ⟨hj.1,jv.symm⟩)
        (insert_subset (mem_anchors.mpr ⟨hi.1,iv.symm⟩)
          (singleton_subset_iff.mpr (mem_anchors.mpr ⟨(mem_filter.mp low').1,vw⟩))))
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_eq_four.mpr ⟨_,_,_,_,aj,ai,ne ha,ji,ne hj,ne hi,rfl⟩]
    exact (mem_filter.mp low).2.le)
  exact eq.symm.subset

theorem MovingFamily.plain_witness (plain : M.plain Z a) :
    ∃ (t : A) (I : SimpleGraph V) (_ : DecidableRel I.Adj) (W : Finset V)
      (Q : Finset (Finset V)) (j i h v w : V), PlainWitness M t I W Q a j i h v w Z := by
  obtain ⟨t,I,inst,W,Q,g,m,K,dK,R,T,i,j,occ,p,d,eq,e,az⟩ := plain
  have q := M.positions occ
  have hit := mem_inter.mp (show i ∈ T ∩ protectedSet I W Q by rw [eq]; simp)
  obtain ⟨it,mark⟩ := hit
  obtain ⟨ha,hj⟩ := p.tips d
  have ij : I.Adj i j := by
    rcases p.split_tips q.lone d mark it with r | r
    · exact r.1
    exact (p.moving_cannot_take_both mark ha hj d.ne d.missing e r.2).elim
  have only : ∀ z ∈ T, z ∈ protectedSet I W Q → z = i := by
    intro z zt zz
    have mem := mem_inter.mpr ⟨zt,zz⟩
    rw [eq,mem_singleton] at mem
    exact mem
  obtain ⟨v,vt,w,wt,vw,vo,wo,iv,hw,_⟩ := p.single_oriented q.lone d mark it only ij
  have vr := (mem_filter.mp (d.low vt)).1
  have wr := (mem_filter.mp (d.low wt)).1
  have adj := (p.unmarked vr wr vo wo).mp (d.clique _ vt _ wt vw)
  have av := ((p.restore_tip vr vo ha).mp (d.first _ vt).symm).symm
  have aw := ((p.restore_tip wr wo ha).mp (d.first _ wt).symm).symm
  have jv := ((p.restore_tip vr vo hj).mp (d.second _ vt).symm).symm
  have jw := ((p.restore_tip wr wo hj).mp (d.second _ wt).symm).symm
  have low := p.restore_low (d.low vt) vo
  have low' := p.restore_low (d.low wt) wo
  have hh := p.mate_off mark
  obtain ⟨k,_,mk⟩ := q.moving hh
  have kn := q.same hh (p.sub ha.1) e mk az
  subst k
  have ai : a ≠ i := fun eq => (p.high_iff.mp ha).2.1 (eq.symm ▸ mark)
  have ia : ¬ I.Adj i a := by
    intro f
    exact d.ne (q.lone _ mark _ _ (p.off ha).1 (p.off ha).2 (p.off hj).1 f ij)
  refine ⟨t,I,inst,W,Q,j,i,m i,v,w,occ,(p.off ha).1,p.off hj,mark,
    ⟨I,inst,W,Q,g i,occ,(p.family.terminal _ mark).swap⟩,mk,av,aw,adj,iv,hw,ia,low,low',
    q.fixed_triangle p d vt vo,q.fixed_triangle p d wt wo,?_,?_⟩
  · exact low_neighbors low (p.off ha).1 (p.off hj).1 (mem_protected.mp mark).1 low'
      d.ne ai ij.ne.symm av jv iv adj
  · exact low_neighbors low' (p.off ha).1 (p.off hj).1 hh.1 low d.ne e.ne.symm
      (((p.support _).mp hj.1).2 _ mark).1 aw jw hw adj.symm

end BK9.V3.Slots
