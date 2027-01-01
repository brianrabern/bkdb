import SinkContactPath

/-! # Erase all four releases before choosing the exterior colouring -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H Q R : Finset V} {x y i : V} {c : V → ℕ}

/-- Three lists of size at least two suffice unless all are the same
doubleton. In particular two different lists suffice. -/
theorem colour_three (n : R.card = 3) (paint : FourOn G H c)
    (dis : Disjoint R H) (two : ∀ v ∈ R, (anchors G H v).card ≤ 2)
    (hx : x ∈ R) (hy : y ∈ R)
    (ne : (anchors G H x).image c ≠ (anchors G H y).image c) :
    ∃ d, FourOn G (R ∪ H) d ∧ ∀ v ∈ H, d v = c v := by
  let L := fun v => range 4 \ (anchors G H v).image c
  have size (v) (k : v ∈ R) : 2 ≤ (L v).card := by
    have l := le_card_sdiff ((anchors G H v).image c) (range 4)
    have t := card_image_le (f := c) (s := anchors G H v)
    have h := two v k
    rw [card_range] at l
    unfold L
    omega
  have back (v) : range 4 \ L v = (anchors G H v).image c := by
    have g : (anchors G H v).image c ⊆ range 4 := image_subset_iff.mpr
      fun u l => mem_range.mpr (paint.bound _ (mem_anchors.mp l).1)
    ext a
    simp only [L,mem_sdiff]
    exact ⟨fun h => by_contra fun a => h.2 ⟨h.1,a⟩,fun k => ⟨g k,fun h => h.2 k⟩⟩
  have hall (A) (sub : A ⊆ R) : A.card ≤ (A.biUnion L).card := by
    by_contra! lt
    obtain ⟨v,l⟩ := card_pos.mp (Nat.zero_lt_of_lt lt)
    have inc (u) (k : u ∈ A) : L u ⊆ A.biUnion L := fun _ j => mem_biUnion.mpr ⟨u,k,j⟩
    have h := (size _ (sub l)).trans (card_le_card (inc _ l))
    have e : A = R := eq_of_subset_of_card_le sub (by omega)
    have eq (u) (k : u ∈ R) : L u = A.biUnion L :=
      eq_of_subset_of_card_le (inc _ (e.symm ▸ k)) ((show (A.biUnion L).card ≤ 2 by
        have := card_le_card sub; omega).trans (size _ k))
    exact ne (by rw [← back x,← back y,eq x hx,eq y hy])
  obtain ⟨f,legal,inj⟩ := Hyper.clique_sdr hall
  let d := fun v => if v ∈ R then f v else c v
  have old (v) (h : v ∈ H) : d v = c v := ite_eq_right (Finset.disjoint_right.mp dis h)
  have new (v) (h : v ∈ R) : d v = f v := ite_eq_left h
  have cross (v) (l : v ∈ R) (u) (k : u ∈ H) (e : G.Adj v u) : d v ≠ d u := by
    rw [new v l,old u k]
    exact fun g => (mem_sdiff.mp (legal v l)).2 (mem_image.mpr ⟨u,mem_anchors.mpr ⟨k,e⟩,g.symm⟩)
  refine ⟨d,⟨?_,?_⟩,old⟩
  · intro v k
    rcases mem_union.mp k with l|l
    · rw [new v l]; exact mem_range.mp (mem_sdiff.mp (legal v l)).1
    rw [old v l]; exact paint.bound _ l
  intro v k u l e
  rcases mem_union.mp k with h|h <;> rcases mem_union.mp l with j|j
  · rw [new v h,new u j]; exact fun g => e.ne (inj h j g)
  · exact cross v h u j e
  · exact (cross u j v h e.symm).symm
  rw [old v h,old u j]; exact paint.valid v h u j e

variable [Fintype V] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s)
    (row : Row G (s b) Q i) (iq : i ∈ Q) (four : Q.card = 4)

omit [Fintype V] in
include row in
theorem Row.in_releases : Q ⊆ releaseSetAt G s b := fun v h =>
  mem_sdiff.mpr ⟨(row v h).1.1,fun k => (mem_filter.mp k).2 (row v h).1⟩

include m sel cur row iq four

theorem Row.full_anchors (xq : x ∈ Q) :
    anchors G (releaseSetAt G s b) x = Q.erase x := by
  refine (eq_of_subset_of_card_le ?_ ?_).symm
  · intro v h
    obtain ⟨ne,k⟩ := mem_erase.mp h
    exact mem_anchors.mpr ⟨row.in_releases k,
      ((row.pivot sel m cur iq xq v k).2).resolve_left ne⟩
  rw [card_erase_of_mem xq,four]
  exact release_cap m sel cur (row _ xq).1

theorem Row.exterior (df : D ⊆ fixed G s b) (xq : x ∈ Q) :
    anchors G (slice G s b D \ Q) x = anchors G D x := by
  have dis : Disjoint Q D := Finset.disjoint_left.mpr
    (fun _ k l => (mem_sdiff.mp (row.in_releases k)).2 (df l))
  ext v
  rw [mem_anchors,mem_anchors]
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨mem_sdiff.mpr
    ⟨mem_union_right _ h.1,Finset.disjoint_right.mp dis h.1⟩,h.2⟩⟩
  obtain ⟨k,g⟩ := mem_sdiff.mp h.1
  exact (mem_union.mp k).resolve_left fun l =>
    g (mem_of_mem_erase ((row.full_anchors m sel cur iq four xq).le (mem_anchors.mpr ⟨l,h.2⟩)))

/-- A stalled blank forces the four pairs to show the same set of
colours in every colouring after erasing the entire row. -/
theorem Stuck.palette (df : D ⊆ fixed G s b) (stop : Stuck G s b D)
    (pairs : ∀ u ∈ Q, (anchors G D u).card = 2)
    (col : FourOn G (slice G s b D \ Q) c) (xq : x ∈ Q) (yq : y ∈ Q) :
    (anchors G D x).image c = (anchors G D y).image c := by
  by_contra ne
  obtain ⟨u,k⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < Q.card by
      have := card_insert_le x ({y} : Finset V); rw [card_singleton] at this; omega)
  obtain ⟨uq,n⟩ := k
  simp only [mem_insert,mem_singleton,not_or] at n
  have sub : Q ⊆ slice G s b D := row.in_releases.trans subset_union_left
  have eq (v) (l : v ∈ Q) := row.exterior m sel cur iq four df l
  have dis : Disjoint (Q.erase u) (slice G s b D \ Q) :=
    Finset.disjoint_left.mpr fun _ h j => (mem_sdiff.mp j).2 (mem_of_mem_erase h)
  obtain ⟨d,p,keep⟩ := colour_three (by rw [card_erase_of_mem uq,four]) col dis
    (fun v l => by rw [eq v (mem_of_mem_erase l),pairs v (mem_of_mem_erase l)])
    (mem_erase.mpr ⟨Ne.symm n.1,xq⟩) (mem_erase.mpr ⟨Ne.symm n.2,yq⟩)
    (by rw [eq x xq,eq y yq]; exact ne)
  have cov : Q.erase u ∪ (slice G s b D \ Q) = (slice G s b D).erase u := by
    ext v
    simp only [mem_union,mem_sdiff,mem_erase]
    have h := @sub v
    by_cases e : v = u
    · subst v; simp [uq]
    tauto
  rw [cov] at p
  obtain ⟨T,ut,f,g,a,_,same⟩ := stop.four m sel cur df (row _ uq).1 p
  have qt : Q = T := by
    have j := (row.full_anchors m sel cur iq four uq).symm.trans (f.full_anchors m sel cur ut g ut)
    exact (insert_erase uq).symm.trans ((congrArg (insert u) j).trans (insert_erase ut))
  subst T
  have mono (v) (l : v ∈ Q) : (anchors G D v).image c = {a} := by
    have pos := card_pos.mp (show 0 < (anchors G D v).card by rw [pairs v l]; decide)
    have h (z) (k : z ∈ anchors G D v) : c z = a := by
      rw [← keep z (mem_anchors.mp ((eq v l).ge k)).1]
      exact (same v l).2 z k
    obtain ⟨z,k⟩ := pos
    exact Subset.antisymm (image_subset_iff.mpr fun t j => mem_singleton.mpr (h t j))
      (singleton_subset_iff.mpr (mem_image.mpr ⟨z,k,h z k⟩))
  exact ne ((mono x xq).trans (mono y yq).symm)

#print axioms Stuck.palette
end ThreeEdges.Support.Policy
