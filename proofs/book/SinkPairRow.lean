import SinkSeparation

/-! # Four interchangeable pairs of fixed blanks -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {D A B Q R Z W F : Finset V} {v w x y z i : V} {c : V → ℕ}

/-- Once the blank is on this row, it can occupy any seat. Each
seat can instead be filled by erasing its two fixed neighbours. -/
structure PairRow (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (b : Bool)
    (D Q : Finset V) (i : V) (c : V → ℕ) (a : ℕ) : Prop where
  here : i ∈ Q
  row : Row G (s b) Q i
  four : Q.card = 4
  exterior : FourOn G (slice G s b D \ Q) c
  pairs : ∀ x ∈ Q, (anchors G D x).card = 2
  mono : ∀ x ∈ Q, ∀ v ∈ anchors G D x, c v = a
  turn : ∀ x ∈ Q, ∃ d, FourOn G ((slice G s b D).erase x) d ∧ ∀ v ∈ D, d v = c v
  repair : ∀ x ∈ Q, ColOn G (slice G s b (D \ anchors G D x)) 4

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s)
    (df : D ⊆ fixed G s b) (stop : Stuck G s b D)

include m sel cur df stop in
theorem Stuck.pair_row (ri : Release G (s b) i)
    (col : FourOn G ((slice G s b D).erase i) c) :
    ∃ Q a, PairRow G s b D Q i c a := by
  obtain ⟨Q,k,row,n,a,l,h⟩ := stop.turn m sel cur df ri col
  have sub : slice G s b D \ Q ⊆ (slice G s b D).erase i := fun _ j =>
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp j).2 (e.symm ▸ k),(mem_sdiff.mp j).1⟩
  refine ⟨Q,a,k,row,n,⟨fun _ g => col.bound _ (sub g),fun _ g _ j =>
    col.valid _ (sub g) _ (sub j)⟩,fun _ g => (h _ g).1,fun _ g => (h _ g).2.1,?_,?_⟩
  · intro x g
    obtain ⟨d,p,e,_⟩ := (h x g).2.2
    exact ⟨d,p,e⟩
  intro x g
  obtain ⟨d,p,_,miss⟩ := (h x g).2.2
  let U := slice G s b (D \ anchors G D x)
  have inc : U.erase x ⊆ (slice G s b D).erase x :=
    erase_subset_erase _ (union_subset_union Subset.rfl sdiff_subset)
  have paint : FourOn G (U.erase x) d :=
    ⟨fun _ j => p.bound _ (inc j),fun _ j _ u => p.valid _ (inc j) _ (inc u)⟩
  have ok (v) (j : v ∈ U.erase x) (e : G.Adj x v) : d v ≠ a := by
    rcases mem_union.mp (mem_of_mem_erase j) with r|q
    · exact miss _ (mem_anchors.mpr ⟨r,e⟩)
    exact ((mem_sdiff.mp q).2 (mem_anchors.mpr ⟨(mem_sdiff.mp q).1,e⟩)).elim
  have q := Paint.extend paint (notMem_erase x U) l ok
  have xu : x ∈ U := mem_union_left _ (row.in_releases g)
  rw [insert_erase xu] at q
  exact ⟨_,q.bound,q.valid⟩

variable {a : ℕ} (p : PairRow G s b D Q i c a)

include m sel cur df stop p in
theorem PairRow.separated (low : ∀ v ∈ D, degIn G (slice G s b D) v ≤ 4) :
    let A := Q.biUnion (anchors G D)
    A.card = 8 ∧ ∀ z ∈ A, ∀ w ∈ A, Reach G D z w → w = z := by
  have sub : D ⊆ slice G s b D \ Q := fun v k => mem_sdiff.mpr ⟨mem_union_right _ k,
    fun l => (mem_sdiff.mp (p.row.in_releases l)).2 (df k)⟩
  have r := stop.separate m sel cur df p.row p.here p.four p.pairs p.exterior p.mono sub low
  refine ⟨r.1,fun z k => r.2 z k ?_⟩
  obtain ⟨x,_,j⟩ := mem_biUnion.mp k
  exact (mem_anchors.mp j).1

include m sel cur df p in
/-- A change of occupant preserves the common exterior colours and
the distinguished colour whenever one fixed deletion is still insufficient.
The two positions need not be consecutive. -/
theorem PairRow.replace (next : (P.chosen G r).current K t)
    (dt : D ⊆ fixed G t b) (blocked : Stuck G t b D)
    (xq : x ∈ Q) (ry : Release G (t b) y)
    (sides : (s b).erase x = (t b).erase y) (fixedEq : fixed G s b = fixed G t b) :
    ∃ T d, PairRow G t b D T y d a ∧ (∀ v ∈ D, d v = c v) ∧ Q.erase x ⊆ T := by
  obtain ⟨d,paint,keep⟩ := p.turn x xq
  have eq : (slice G s b D).erase x = (slice G t b D).erase y := by
    have xd : x ∉ D := fun l => (mem_sdiff.mp (p.row.in_releases xq)).2 (df l)
    have yd : y ∉ D := fun l => (mem_filter.mp (dt l)).2 ry
    ext v
    have h : v ∈ (s b).erase x ↔ v ∈ (t b).erase y := by rw [sides]
    simp only [slice,mem_erase,mem_union,mem_sdiff,fixedEq] at h ⊢
    have off : v ∈ D → v ≠ x ∧ v ≠ y := fun l =>
      ⟨fun e => xd (e ▸ l),fun e => yd (e ▸ l)⟩
    tauto
  rw [eq] at paint
  obtain ⟨T,a',q⟩ := blocked.pair_row m sel next dt ry paint
  have inc : Q.erase x ⊆ T := by
    intro v k
    obtain ⟨n,g⟩ := mem_erase.mp k
    have vs := p.row.in_releases g
    have vt := mem_erase.mp (eq.le (mem_erase.mpr ⟨n,mem_union_left D vs⟩))
    have vr : v ∈ releaseSetAt G t b := (mem_union.mp vt.2).resolve_right
      (fun h => (mem_sdiff.mp vs).2 (df h))
    have r : Release G (t b) v := by_contra fun l =>
      (mem_sdiff.mp vr).2 (mem_filter.mpr ⟨(mem_sdiff.mp vr).1,l⟩)
    have xv := ((p.row.pivot sel m cur p.here xq v g).2).resolve_left n
    have vy : G.Adj y v := by
      by_contra no
      have a := ((cur.1.1.1 b).1.opposite (m.degree_le _) (p.row v g).1.1 (p.row v g).1.2).1
      have h := ((next.1.1.1 b).1.opposite (m.degree_le _) r.1 r.2).1
      have l := add_degree (J := G) (x := v) (notMem_erase x (s b))
      have j := add_degree (J := G) (x := v) (notMem_erase y (t b))
      rw [insert_erase (p.row x xq).1.1,ite_eq_left xv.symm,sides] at l
      rw [insert_erase ry.1,ite_eq_right (fun e : G.Adj v y => no e.symm)] at j
      omega
    exact mem_of_mem_erase ((q.row.full_anchors m sel next q.here q.four q.here).le
      (mem_anchors.mpr ⟨vr,vy⟩))
  obtain ⟨v,k⟩ := card_pos.mp (show 0 < (Q.erase x).card by rw [card_erase_of_mem xq,p.four]; decide)
  obtain ⟨z,l⟩ := card_pos.mp (show 0 < (anchors G D v).card by rw [p.pairs v (mem_of_mem_erase k)]; decide)
  have e := (q.mono v (inc k) z l).symm.trans ((keep z (mem_anchors.mp l).1).trans
    (p.mono v (mem_of_mem_erase k) z l))
  subst a'
  exact ⟨T,d,q,keep,inc⟩

end ThreeEdges.Support.Policy
