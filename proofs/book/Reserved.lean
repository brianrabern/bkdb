import PairedRow
import Interior

/-! # A small recorded face leaves exactly a twin pair and a fixed triangle -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


/-- At a small nonclear release, one adjacent release determines all the
others. The recorded five meets the opposite six in a twin edge. -/
theorem Selected.twin (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (cur : (P.chosen G r).current K s) (rx : Release G (s b) x)
    (ry : Release G (s b) y) (xy : G.Adj x y)
    (small : ¬ Large G x) (off : ¬ P.clear G s b x) :
    let Q := anchors G (s (!b)) x
    carrier G Q = insert y (insert x Q) ∧ G.IsNClique 6 (carrier G Q) ∧
    (∀ z, Release G (s b) z → G.Adj x z → z = y) ∧
    ∃ w ∈ Q, Twins G x w ∧ ∃ A, Face G (s b) A ∧ x ∈ A ∧ y ∉ A ∧
      carrier G A = insert w A ∧ A.erase x ⊆ fixed G s b := by
  classical
  intro Q
  have cs := cur.1.1
  unfold clear at off
  push Not at off
  obtain ⟨A,a,mark,xa⟩ := off
  obtain ⟨w,wa⟩ := a.extendsTo
  have q := rx.face m cs.1
  have wq := opposite_mem cs.1 a xa wa
  have cx : Completes G Q x := fun _ h => (mem_anchors.mp h).2
  have dis := (cs.1 b).1.disj.mono a.sub q.sub
  have comp (v) (rv : Release G (s b) v) (e : G.Adj x v) : Completes G Q v := by
    unfold Q
    rw [sel.separated.common s cur b x v rx rv e]
    exact fun _ h => (mem_anchors.mp h).2
  have d : Double G A Q x w y :=
    ⟨⟨a.four,q.four,dis,xa,wq,cx,wa,small⟩,comp y ry xy,xy.ne.symm⟩
  have lo := read_support (d.supports m).1
  have hi := read_support (d.supports m).2
  have out : y ∉ A := by
    intro ya
    rw [sel.read s cs] at mark
    apply mark
    rw [lo]
    refine ⟨(a.four.insert wa).card_eq,Q,q,?_⟩
    rw [hi]
    refine ⟨d.six m,?_⟩
    have inc := union_subset (insert_subset (mem_union_right A wq) subset_union_left)
      (insert_subset (mem_union_left _ ya) (insert_subset (mem_union_left _ xa) subset_union_right))
    have le := card_le_card inc
    rw [card_union_of_disjoint dis,a.four.card_eq,q.four.card_eq] at le
    exact le
  have only (v) (rv : Release G (s b) v) (e : G.Adj x v) : v = y := by
    have cv := comp v rv e
    have h := hi.le (mem_carrier.mpr (.inr cv))
    exact (mem_insert.mp h).resolve_right (fun k =>
      cv.outside ((mem_insert.mp k).resolve_left e.ne.symm))
  refine ⟨hi,hi.symm ▸ d.six m,only,w,wq,d.twins m out,A,a,xa,out,lo,?_⟩
  intro v h
  obtain ⟨ne,va⟩ := mem_erase.mp h
  exact mem_filter.mpr ⟨a.sub va,fun rv => out (only v rv (a.four.isClique xa va ne.symm) ▸ va)⟩

/-- Fixed vertices are low and lose no edge inside the witness. -/
theorem fixed_low (m : Reverse.Minimum G) (c : Complete G s)
    (j : Witness G (s b) J W) (vw : v ∈ W) (f : v ∈ fixed G s b) :
    degIn J W v = 4 ∧ anchors J W v = anchors G W v := by
  classical
  have p := (c b).1
  have no := (mem_filter.mp f).2
  have lo := j.critical.min_degree vw
  refine ⟨?_,Subset.antisymm (j.anchors_le _) ?_⟩
  · by_contra ne
    exact no ⟨j.sub vw,(j.saturated p (m.degree_le _) vw (by omega)).1⟩
  intro u h
  obtain ⟨uw,e⟩ := mem_anchors.mp h
  exact mem_anchors.mpr ⟨uw,by
    by_contra miss
    exact no ⟨j.sub vw,(j.omitted p (m.degree_le _) vw uw e miss).2.2.1⟩⟩

def Surviving (J : SimpleGraph V) [DecidableRel J.Adj] (W : Finset V) (x : V) :=
  x ∈ W ∧ 5 ≤ degIn J W x ∧ ¬ Detachable J W x

def Reserved (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (b : Bool)
    (J : SimpleGraph V) [DecidableRel J.Adj] (W R : Finset V) :=
  ∃ x y, R = {x,y} ∧ x ≠ y ∧ ¬ P.Movable G s b x ∧ Surviving J W x ∧ Surviving J W y ∧
    let Q := anchors G (s (!b)) x
    G.IsNClique 6 (carrier G Q) ∧ (∃ w ∈ Q, Twins G x w) ∧
    ∃ T, J.IsNClique 3 T ∧ Disjoint T (carrier G Q) ∧ T ⊆ fixed G s b ∧
      ∀ v ∈ T, v ∈ W ∧ J.Adj x v ∧ degIn J W v = 4 ∧
        anchors J W v = anchors G W v ∧ ¬ Interior J W v

theorem Selected.reserve (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
    (xs : x ∈ R) (row : Row G (s b) R x)
    (small : ¬ Large G x) (off : ¬ P.clear G s b x)
    (hu : u ∈ R) (hv : v ∈ R) (ne : u ≠ v)
    (su : Surviving J W u) (sv : Surviving J W v) : P.Reserved G s b J W R := by
  have mate : ∃ y ∈ R, y ≠ x := by
    by_cases e : u = x
    · exact ⟨v,hv,e ▸ ne.symm⟩
    exact ⟨u,hu,e⟩
  obtain ⟨y,hy,diff⟩ := mate
  have xy := (row _ hy).2.resolve_left diff
  obtain ⟨id,six,only,w,wq,twins,A,a,xa,out,_,f⟩ :=
    sel.twin m cur (row _ xs).1 (row _ hy).1 xy small off
  have pair : R = {x,y} := by
    ext z
    simp only [mem_insert,mem_singleton]
    exact ⟨fun h => (row _ h).2.imp_right (only _ (row _ h).1),
      fun h => h.elim (fun e => e.symm ▸ xs) (fun e => e.symm ▸ hy)⟩
  have both : Surviving J W x ∧ Surviving J W y := by
    rw [pair] at hu hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | contradiction | exact ⟨su,sv⟩ | exact ⟨sv,su⟩
  obtain ⟨sx,sy⟩ := both
  refine ⟨x,y,pair,xy.ne,(fun h => h.elim off small),sx,sy,six,⟨w,wq,twins⟩,A.erase x,?_,?_,f,?_⟩
  all_goals
    have p := (cur.1.1.1 b).1
    have sat := (j.saturated p (m.degree_le _) sx.1 sx.2.1).2.2.1
    have contact (z) (h : z ∈ A.erase x) : z ∈ W ∧ J.Adj x z :=
      mem_anchors.mp (sat.ge (mem_anchors.mpr ⟨a.sub (mem_of_mem_erase h),
        a.four.isClique xa (mem_of_mem_erase h) (mem_erase.mp h).1.symm⟩))
  · refine ⟨?_,(a.four.erase_of_mem xa).card_eq⟩
    intro z hz t ht zt
    have e := (fixed_low m cur.1.1.1 j (contact z hz).1 (f hz)).2
    exact (mem_anchors.mp (e.ge (mem_anchors.mpr ⟨(contact t ht).1,
      (a.four.erase_of_mem xa).isClique hz ht zt⟩))).2
  · rw [id]
    apply Finset.disjoint_left.mpr
    intro z h k
    rcases mem_insert.mp k with rfl | l
    · exact out (mem_of_mem_erase h)
    have zq := (mem_insert.mp l).resolve_left (mem_erase.mp h).1
    exact Finset.disjoint_left.mp p.disj (a.sub (mem_of_mem_erase h)) (mem_anchors.mp zq).1
  intro z hz
  obtain ⟨zw,e⟩ := contact z hz
  obtain ⟨low,all⟩ := fixed_low m cur.1.1.1 j zw (f hz)
  have cap (t) (tw : t ∈ W) := (card_le_card (j.anchors_le t)).trans (j.upper p (m.degree_le _) tw)
  exact ⟨zw,e,low,all,(survives j.critical cap sx.1 sx.2.1 sx.2.2).2 z e⟩

#print axioms Selected.twin
#print axioms Selected.reserve
end ThreeEdges.Support.Policy
