import Persistent

/-! # Capacity only on the overlap, without an ordinary-vertex packing -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A L : Finset V} {I : SimpleGraph V} {t : Sides V}

/-- A release in a counted component after deleting v forces
two contacts to v. One pays for the component, one is extra. -/
theorem double_contact (m : Reverse.Minimum G) (p : Primary G X Y)
    (rv : v ∈ X) (ry : Release G X y)
    (c : C ∈ counted G (X.erase v)) (yc : y ∈ C)
    (u : V) :
    ∃ z ∈ C, G.Adj v z ∧ z ≠ u := by
  obtain ⟨sub,tree,cl⟩ := mem_counted.mp c
  have yv := (mem_erase.mp (sub yc)).1
  obtain ⟨R,rs,f,yr,branch⟩ := tree.root yc
  let S := (X.erase v).erase y
  have eq : X.erase v = insert y S := (insert_erase (sub yc)).symm
  have size := (p.opposite (m.degree_le _) ry.1 ry.2).1
  have deg := add_degree (J := G) (x := y) (notMem_erase v X)
  rw [insert_erase rv,size,eq,add_degree (show y ∉ S from notMem_erase _ _)] at deg
  simp at deg
  have pick {a} (ha : a ∈ anchors G S y \ (R.erase y)) :
      ∃ D ∈ counted G S, D ⊆ C ∧ a ∈ D ∧ (∀ z ∈ D, G.Adj y z → z = a) ∧
        ∃ z ∈ D, G.Adj v z := by
    obtain ⟨h,no⟩ := mem_sdiff.mp ha
    obtain ⟨as',ya⟩ := mem_anchors.mp h
    have ac := cl _ yc _ (mem_of_mem_erase as') ya
    obtain ⟨D,hd,ad,only⟩ := (branch a ac
      (fun ar => no (mem_erase.mpr ⟨ya.ne.symm,ar⟩)) ya).lost (notMem_erase y (X.erase v))
      (by rw [← eq]; exact cl) (by rw [← eq]; exact sub) ya
    have hD := (mem_sdiff.mp hd).1
    obtain ⟨ds,dt,_⟩ := mem_counted.mp hD
    exact ⟨D,hD,dt.in_closed (ds.trans (erase_subset ..)) cl ⟨a,ad,ac⟩,ad,only,
      also_touches m p ry hD ad ya⟩
  have k := card_le_card (inter_subset_right : anchors G S y ∩ R.erase y ⊆ R.erase y)
  rw [card_erase_of_mem yr,f.card_eq] at k
  have num := card_sdiff_add_card_inter (anchors G S y) (R.erase y)
  unfold degIn at deg
  by_cases e : G.Adj y v
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (anchors G S y \ R.erase y).card by rw [ite_eq_left e] at deg; omega)
    obtain ⟨D,hD,dc,_,_,z,zd,vz⟩ := pick ha
    by_cases uy : u = y
    · exact ⟨z,dc zd,vz,uy.symm ▸ (mem_erase.mp ((mem_counted.mp hD).1 zd)).1⟩
    exact ⟨y,yc,e.symm,Ne.symm uy⟩
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp
    (show 1 < (anchors G S y \ R.erase y).card by rw [ite_eq_right e] at deg; omega)
  obtain ⟨D,hD,dc,ad,only,z,zd,vz⟩ := pick ha
  obtain ⟨E,hE,ec,be,_,t,te,vt⟩ := pick hb
  by_cases zu : z = u
  · refine ⟨t,ec te,vt,fun tu => ?_⟩
    have same := counted_unique hD hE zd ((tu.trans zu.symm) ▸ te)
    exact ne (only b (same.symm ▸ be) (mem_anchors.mp (mem_sdiff.mp hb).1).2).symm
  exact ⟨z,dc zd,vz,zu⟩

/-- A fixed witness vertex uses every contact in any connected
remainder containing a release. -/
theorem fixed_capacity (m : Reverse.Minimum G) (p : Primary G X Y)
    (j : Witness G X J T) (vt : v ∈ T) (fixed : ¬ Release G X v)
    (ax : A ⊆ X) (conn : ConnOn I (A.erase v)) (le : I ≤ G)
    (ya : y ∈ A.erase v) (ry : Release G X y) :
    degIn G (A ∪ T) v ≤ 4 := by
  have vx := j.sub vt
  have low : degIn J T v ≤ 4 := by
    by_contra! hi
    exact fixed ⟨vx,(j.saturated p (m.degree_le _) vt hi).1⟩
  apply le_trans _ low
  apply card_le_card
  intro u hu
  obtain ⟨ua,vu⟩ := mem_anchors.mp hu
  by_contra no
  have sub : insert u (anchors J T v) ⊆ anchors G (X.erase v) v := by
    refine insert_subset (mem_anchors.mpr ⟨mem_erase.mpr
      ⟨vu.ne.symm,union_subset ax j.sub ua⟩,vu⟩) ?_
    intro z hz
    obtain ⟨zt,e⟩ := mem_anchors.mp hz
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨e.ne.symm,j.sub zt⟩,j.edges e⟩
  have gain := paid (notMem_erase v X) sub (by
    intro D hD
    have hd := (mem_sdiff.mp hD).1
    have far := j.remainder p (m.degree_le _) vt hd
    have off (z) (zd : z ∈ D) (ne : z ≠ u) : z ∉ insert u (anchors J T v) :=
      fun h => Finset.disjoint_left.mp far zd
        (anchors_subset_erase J T v ((mem_insert.mp h).resolve_left ne))
    by_cases ud : u ∈ D
    · have ua' := (mem_union.mp ua).resolve_right
        (fun ut => Finset.disjoint_left.mp far ud (mem_erase.mpr ⟨vu.ne.symm,ut⟩))
      have yd := conn_in_closed conn le (erase_subset_erase _ ax) (mem_counted.mp hd).2.2
        (not_disjoint_iff.mpr ⟨u,ud,mem_erase.mpr ⟨vu.ne.symm,ua'⟩⟩) ya
      obtain ⟨z,zd,vz,diff⟩ := double_contact m p vx ry hd yd u
      exact ⟨z,zd,vz,off _ zd diff⟩
    obtain ⟨z,zd,vz⟩ := lost_touches hD
    exact ⟨z,zd,vz,off _ zd (fun e => ud (e ▸ zd))⟩)
  rw [insert_erase vx,card_insert_of_notMem no] at gain
  have h := j.critical.min_degree vt
  unfold degIn at h
  exact fixed ⟨vx,le_antisymm (p.saving vx) (by omega)⟩

open Relation

/-- A low in a critical graph of maximum degree five cannot belong to
a separating pair. Both ends would need three edges on one side and
two on the other. -/
theorem low_connected (m : Reverse.Minimum G) (p : Primary G X Y)
    (j : Witness G X J W) (xw : x ∈ W) (vw : v ∈ W) (ne : v ≠ x)
    (low : ¬ Release G X v) : ConnOn J ((W.erase x).erase v) := by
  by_contra no
  obtain ⟨R,T,o⟩ := j.critical.ordered_shores xw vw ne.symm no
  obtain ⟨_,_,_,_,_,five⟩ := boundary_count j.critical o
    ((card_le_card (j.anchors_le _)).trans (j.upper p (m.degree_le _) xw))
    ((card_le_card (j.anchors_le _)).trans (j.upper p (m.degree_le _) vw))
  exact low ⟨j.sub vw,(j.saturated p (m.degree_le _) vw five.ge).1⟩

theorem overlap_capacity (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (home : (P.chosen G r).current K s) (cur : (P.chosen G r).current K t)
    (sink : Sink (P.Move G r K b) s) (path : ReflTransGen (P.Move G r K b) s t)
    (j : Witness G (s b) J W) (xw : x ∈ W)
    (slack : ∀ v ∈ W, Release G (s b) v → v ∉ L → 5 ≤ degIn G W v)
    (stay : W.erase x ⊆ t b) (ya : y ∈ W.erase x) (ry : Release G (t b) y)
    (row : R ⊆ t b) (sees : ∀ u ∈ R, u ≠ y → G.Adj u y)
    {F : SimpleGraph V} (f : Witness G (t b) F T) (hv : v ∈ W.erase x ∩ T) :
    degIn G (W.erase x ∪ R ∪ T) v ≤ degIn G (insert x (W.erase x)) v +
      if v ∈ L then 1 else 0 := by
  classical
  rw [insert_erase xw]
  obtain ⟨ha,vt⟩ := mem_inter.mp hv
  obtain ⟨ne,vw⟩ := mem_erase.mp ha
  have p := (cur.1.1.1 b).1
  have lo := j.lower vw
  by_cases rel : Release G (t b) v
  · have bound := (degIn_mono (G := G) (union_subset (union_subset stay row) f.sub) v).trans
      (p.opposite (m.degree_le _) rel.1 rel.2).1.le
    have before : Release G (s b) v := by
      by_contra no
      have h : v ∈ fixed G s b := mem_filter.mpr ⟨j.sub vw,no⟩
      rw [← fixed_eq m sel sink path] at h
      exact (mem_filter.mp h).2 rel
    split
    · omega
    exact bound.trans (by simpa using slack v vw before (by assumption))
  have old : ¬ Release G (s b) v := by
    have h : v ∈ fixed G t b := mem_filter.mpr ⟨f.sub vt,rel⟩
    rw [fixed_eq m sel sink path] at h
    exact (mem_filter.mp h).2
  have diff : y ≠ v := fun e => rel (e ▸ ry)
  have conn := low_connected m (home.1.1.1 b).1 j xw vw ne old
  have base := mem_erase.mpr ⟨diff,ya⟩
  have sub : (W.erase x).erase v ⊆ (W.erase x ∪ R).erase v := erase_subset_erase _ subset_union_left
  have linked : ConnOn G ((W.erase x ∪ R).erase v) := by
    apply BK9.GallaiForest.connOn_of_root (sub base)
    intro u hu
    obtain ⟨ne,hin⟩ := mem_erase.mp hu
    rcases mem_union.mp hin with a | b
    · exact ReflTransGen.mono (fun _ _ h => ⟨j.edges h.1,sub h.2⟩) _ _
        (conn y base u (mem_erase.mpr ⟨ne,a⟩))
    by_cases same : u = y
    · subst u; exact .refl
    exact .single ⟨(sees u b same).symm,hu⟩
  have bound := fixed_capacity m p f vt rel (union_subset stay row) linked le_rfl (sub base) ry
  omega

#print axioms fixed_capacity
#print axioms overlap_capacity
end ThreeEdges.Support.Policy
