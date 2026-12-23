import OreWitness

/-! # The terminal move without a list of Ore forms -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]


omit [Fintype V] in
/-- The three triangle contacts must lie together on the three-edge
shore. A high neighbour cannot occupy either of the two other slots. -/
theorem safe_tip (h : CriticalOn J W) (cap : ∀ v ∈ W, degIn J W v ≤ 5)
    (d : LowTriangle J W T x y) (ha : HighAt J W a) (xa : J.Adj x a) :
    ¬ Detachable J W x := by
  rintro ⟨z,L,B,p,four⟩
  obtain ⟨three,_,two,_,_,hz⟩ := boundary_count h p (cap _ p.hx) (cap _ p.hy)
  have side (u) (hu : u ∈ T) : u ∈ L ∨ u ∈ B := by
    obtain ⟨uw,low⟩ := mem_filter.mp (d.low hu)
    rw [p.support] at uw
    have ne : u ≠ z := fun e => by subst u; omega
    exact mem_union.mp ((mem_insert.mp ((mem_insert.mp uw).resolve_left (d.first _ hu).ne.symm)).resolve_left ne)
  have sub : T ⊆ L := by
    intro u hu
    by_contra no
    have ub := (side u hu).resolve_left no
    have inc : T ⊆ anchors J B x := by
      intro v hv
      refine mem_anchors.mpr ⟨(side v hv).resolve_left (fun vl => ?_),d.first _ hv⟩
      exact p.apart v vl u ub (d.clique _ hv _ hu (fun e => no (e ▸ vl)))
    have le := card_le_card inc
    rw [d.size] at le
    unfold degIn at two
    omega
  have eq : T = anchors J L x := eq_of_subset_of_card_le
    (fun _ k => mem_anchors.mpr ⟨sub k,d.first _ k⟩) (three.trans d.size.symm).le
  have aw := ha.1
  rw [p.support] at aw
  have az : a ≠ z := fun e => p.missing h (e ▸ xa)
  rcases mem_union.mp ((mem_insert.mp ((mem_insert.mp aw).resolve_left xa.ne.symm)).resolve_left az) with al | ab
  · have := (mem_filter.mp (d.low (eq.ge (mem_anchors.mpr ⟨al,xa⟩)))).2
    have := ha.2
    omega
  have := interior_low h cap a ⟨_,_,_,_,p,four,ab⟩
  have := ha.2
  omega

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s)
include m sel cur

/-- Two movable releases suffice, even if the rest of the row has
not been named. -/
theorem pair_domain (rx : Release G (s b) x) (ra : Release G (s b) a)
    (xa : G.Adj x a) (mx : P.Movable G s b x) (ma : P.Movable G s b a) :
    ∃ D U w, P.Domain G r K b D U s ∧ x ∈ U ∧ a ∈ U ∧ w ∈ U ∧ w ∈ s (!b) := by
  classical
  let R : Finset V := {x,a}
  have hx : x ∈ R := mem_insert_self ..
  have ha : a ∈ R := mem_insert_of_mem (mem_singleton_self _)
  have row : Row G (s b) R x := by
    intro v hv
    rcases mem_insert.mp hv with rfl | e
    · exact ⟨rx,.inl rfl⟩
    rw [mem_singleton.mp e]
    exact ⟨ra,.inr xa⟩
  have use (D T) (sub : T ⊆ s (!b)) (num : R.card ≤ T.card + 1)
      (dom : P.Domain G r K b D (R ∪ T) s) :
      ∃ D U w, P.Domain G r K b D U s ∧ x ∈ U ∧ a ∈ U ∧ w ∈ U ∧ w ∈ s (!b) := by
    have := one_lt_card.mpr ⟨x,hx,a,ha,xa.ne⟩
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨_,_,w,dom,mem_union_left _ hx,mem_union_left _ ha,mem_union_right _ hw,sub hw⟩
  by_cases off : ∀ v ∈ R, P.clear G s b v
  · obtain ⟨T,sub,num,_,dom⟩ := sel.domain m cur hx
      (fun v hv => ⟨(row _ hv).1,off _ hv,(row _ hv).2⟩)
    exact use _ T (fun _ k => (mem_anchors.mp (sub k)).1) num dom
  push Not at off
  obtain ⟨v,hv,no⟩ := off
  have mov : P.Movable G s b v := by
    rcases mem_insert.mp hv with rfl | e
    · exact mx
    rw [mem_singleton.mp e]
    exact ma
  obtain ⟨T,sub,num,dom⟩ := sel.paired m cur hv (row.pivot sel m cur hx hv) (mov.resolve_left no) no
  exact use _ T (fun _ k => (mem_anchors.mp (sub k)).1) num dom

variable (j : Witness G (s b) J W)
include j

theorem tip_walk (sink : Sink (P.Move G r K b) s)
    (d : LowTriangle J W T x y) (ra : Release G (s b) a) (xa : J.Adj x a)
    (out : a ∉ T) (ok : (¬ Detachable J W x) ∨ W.card = 9)
    (mx : P.Movable G s b x) (ma : P.Movable G s b a) :
    ∃ p : ThreeEdges.Walk G (W.erase x) (slack G (s b) J W) x, ∃ z ∈ T, p.Misses z := by
  classical
  have hx := (d.tip_high j.critical (capJ m cur j)).1
  have rx := release_high m cur j hx
  have xt := j.edges xa
  obtain ⟨D,U,w,dom,xu,au,wu,ws⟩ := pair_domain m sel cur rx ra xt mx ma
  obtain ⟨move,_,p,trial⟩ := dom.depart m sel sink j hx.1 hx.2.ge ok xu au ra.1
    xa.ne.symm wu ws (L := slack G (s b) J W) (by
      intro v hv rv out
      apply le_trans _ (card_le_card (j.anchors_le v))
      have lo := j.critical.min_degree hv
      change 5 ≤ degIn J W v
      by_contra! low
      exact out (mem_filter.mpr ⟨mem_filter.mpr ⟨hv,by omega⟩,rv⟩))
  have back := trial w (mem_inter.mpr ⟨wu,by simp [exchange]⟩)
  have no : ∃ z ∈ T, ¬ G.Adj w z := by
    by_contra! all
    have cl : G.IsNClique 3 T := ⟨fun _ h _ k e => j.edges (d.clique _ h _ k e),d.size⟩
    have four := cl.insert (a := x) (fun _ h => j.edges (d.first _ h))
    have hit := (dom.trial m sel xu rx.1 wu ws).hit
    have f : Face G (s b) (insert x T) := by
      refine ⟨insert_subset rx.1 (fun _ k => j.sub (mem_filter.mp (d.low k)).1),four,w,?_⟩
      intro v hv
      rcases mem_insert.mp hv with rfl | k
      · exact (mem_anchors.mp hit).2.symm
      exact all _ k
    have same := sel.separated.common s cur b x a rx ra xt
    have ca : Completes G (anchors G (s (!b)) x) a := by
      rw [same]
      exact fun _ k => (mem_anchors.mp k).2
    have at' := (mem_insert.mp (through_movable m cur.1.1.1
      (sel.backed.transfer sel.best cur.1.1) rx mx ra.1 ca f (mem_insert_self ..))).resolve_left xa.ne.symm
    exact out at'
  obtain ⟨z,zt,miss⟩ := no
  exact ⟨p,⟨z,zt,w,x,back,fun e => Finset.disjoint_left.mp (cur.1.1.1 b).1.disj
      (j.sub (mem_filter.mp (d.low zt)).1) (e.symm ▸ ws),j.edges (d.first _ zt),miss⟩⟩

theorem terminal_large (sink : Sink (P.Move G r K b) s)
    (ore : FiveOreOn J W) (big : 9 < W.card)
    (d : LowTriangle J W T x y) (ha : HighAt J W a) (xa : J.Adj x a)
    (mx : P.Movable G s b x) (ma : P.Movable G s b a) :
    Nonempty (ThreeEdges.Terminal G (W.erase x) (slack G (s b) J W) x) := by
  classical
  have cap := capJ m cur j
  have hx := (d.tip_high j.critical cap).1
  obtain ⟨p,miss⟩ := tip_walk m sel cur j sink d (release_high m cur j ha) xa
    (fun h => by have := (mem_filter.mp (d.low h)).2; have := ha.2; omega)
    (.inl (safe_tip j.critical cap d ha xa)) mx ma
  have one := ore_slack m cur j sel ore big
  have col : ColOn G (W.erase x) 4 := colOn_of_subgraph (j.critical.vertex _ hx.1) Subset.rfl
    (fun _ hv _ hu => induced_of_slack m cur j one (mem_of_mem_erase hv) (mem_of_mem_erase hu))
  refine ⟨⟨p,T,d.size,?_,fun _ hv _ hu ne => j.edges (d.clique _ hv _ hu ne),?_,
    miss,
    .inl ⟨col,one,(degIn_mono (erase_subset ..) _).trans (j.upper (cur.1.1.1 b).1
      (m.degree_le _) hx.1)⟩⟩⟩
  · exact fun _ k => mem_anchors.mpr ⟨mem_erase.mpr ⟨(d.first _ k).ne.symm,
      (mem_filter.mp (d.low k)).1⟩,j.edges (d.first _ k)⟩
  intro v hv
  rw [insert_erase hx.1]
  obtain ⟨_,out,deg⟩ := ore_triangle_fixed m cur j sel d hv
  exact ⟨out,deg.le⟩

#print axioms terminal_large
end ThreeEdges.Support.Policy
