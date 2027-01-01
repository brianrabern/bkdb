import SinkTwo

/-! # When a blank on a release cannot move to any fixed vertex -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c : V → ℕ}

variable {a : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
/-- If losing any fixed neighbour still leaves every colour, the
two fixed neighbours both have the colour missing on the releases. -/
theorem duplicate_pair (cap : A.card ≤ 5) (df : D ⊆ A)
    (all : range 4 ⊆ A.image c)
    (del : ∀ v ∈ D, range 4 ⊆ (A.erase v).image c)
    (live : a < 4) (miss : ∀ v ∈ A, c v = a → v ∈ D) :
    D.card = 2 ∧ A.card = 5 ∧ ∀ v ∈ D, c v = a := by
  obtain ⟨v,k,e⟩ := mem_image.mp (all (mem_range.mpr live))
  have vd := miss v k e
  obtain ⟨w,l,f⟩ := mem_image.mp (del v vd (mem_range.mpr live))
  obtain ⟨wv,wa⟩ := mem_erase.mp l
  have wd := miss w wa f
  have lo : 4 ≤ ((A.erase v).image c).card := (card_range _).ge.trans (card_le_card (del v vd))
  have le : ((A.erase v).image c).card ≤ (A.erase v).card := card_image_le
  have size := card_erase_add_one k
  have inj : Set.InjOn c ↑(A.erase v) := card_image_iff.mp (by omega)
  have sub : D ⊆ {v,w} := by
    intro u h
    by_cases uv : u = v
    · simp [uv]
    have cu : c u ∈ range 4 := by
      have eq := eq_of_subset_of_card_le (del v vd) (by rw [card_range]; omega)
      exact eq.ge (mem_image_of_mem c (mem_erase.mpr ⟨uv,df h⟩))
    obtain ⟨y,t,eq⟩ := mem_image.mp (del u h cu)
    obtain ⟨yu,ya⟩ := mem_erase.mp t
    have yv : y = v := by_contra fun n =>
      yu (inj (mem_erase.mpr ⟨n,ya⟩) (mem_erase.mpr ⟨uv,df h⟩) eq)
    subst y
    have uw : u = w := inj (mem_erase.mpr ⟨uv,df h⟩) l (eq.symm.trans (e.trans f.symm))
    simp [uw]
  have eq := Subset.antisymm sub (insert_subset vd (singleton_subset_iff.mpr wd))
  rw [eq,card_pair (Ne.symm wv)]
  exact ⟨rfl,by omega,by simp [e,f]⟩

def Stuck (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (b : Bool) (D : Finset V) :=
  ¬ ColOn G (slice G s b D) 4 ∧ ∀ v ∈ D, ¬ ColOn G (slice G s b (D.erase v)) 4

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (df : D ⊆ fixed G s b)
    (stop : Stuck G s b D) (ri : Release G (s b) i)
    (col : FourOn G ((slice G s b D).erase i) c)

include m sel cur ri in
theorem release_cap : (anchors G (releaseSetAt G s b) i).card ≤ 3 := by
  by_contra! big
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq (show 4 ≤ _ from big)
  have hit (x) (k : x ∈ Q) := mem_anchors.mp (sub k)
  have r (x) (k : x ∈ Q) : Release G (s b) x := by
    obtain ⟨l,n⟩ := mem_sdiff.mp (hit _ k).1
    exact by_contra fun t => n (mem_filter.mpr ⟨l,t⟩)
  apply (cur.1.1.1 b).1.left (insert i Q) (insert_subset ri.1 (fun _ k => (r _ k).1))
  refine ⟨?_,by rw [card_insert_of_notMem (fun k => (hit i k).2.ne rfl),num]⟩
  intro x h y k ne
  rcases mem_insert.mp h with rfl|xq
  · exact (hit _ ((mem_insert.mp k).resolve_left (Ne.symm ne))).2
  rcases mem_insert.mp k with rfl|yq
  · exact (hit _ xq).2.symm
  exact link m cur sel (r _ xq) (r _ yq) ri ne (hit _ xq).2 (hit _ yq).2

include m cur df stop ri col in
theorem Stuck.pair (live : a < 4)
    (miss : ∀ y ∈ anchors G (releaseSetAt G s b) i, c y ≠ a) :
    (anchors G D i).card = 2 ∧ (anchors G (releaseSetAt G s b) i).card = 3 ∧
    ∀ y ∈ anchors G D i, c y = a := by
  let U := slice G s b D
  let A := anchors G U i
  have ir : i ∈ releaseSetAt G s b := mem_sdiff.mpr ⟨ri.1,fun f => (mem_filter.mp f).2 ri⟩
  have iu : i ∈ U := mem_union_left _ ir
  have us : U ⊆ s b := union_subset sdiff_subset (df.trans (filter_subset ..))
  have cap : A.card ≤ 5 := (degIn_mono us i).trans
    ((cur.1.1.1 b).1.opposite (m.degree_le _) ri.1 ri.2).1.le
  have del (v) (h : v ∈ anchors G D i) : range 4 ⊆ (A.erase v).image c := by
    obtain ⟨vd,iv⟩ := mem_anchors.mp h
    have eq : insert i ((U.erase i).erase v) = slice G s b (D.erase v) := by
      rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨iv.ne,iu⟩)]
      have no : v ∉ releaseSetAt G s b := fun k => (mem_sdiff.mp k).2 (df vd)
      change (releaseSetAt G s b ∪ D).erase v = releaseSetAt G s b ∪ D.erase v
      ext x
      by_cases e : x = v
      · simp [e,no]
      simp [e]
    have l := erase_cover (i := i) (x := v) (notMem_erase i U) (by rw [eq]; exact stop.2 v vd) col
    exact l.trans (image_mono c (fun y k => by
      obtain ⟨g,e⟩ := mem_anchors.mp k
      exact mem_erase.mpr ⟨(mem_erase.mp g).1,mem_anchors.mpr ⟨mem_of_mem_erase (mem_of_mem_erase g),e⟩⟩))
  have all : range 4 ⊆ A.image c := by
    have l := erase_cover (i := i) (x := i) (notMem_erase i U)
      (by rw [erase_idem,insert_erase iu]; exact stop.1) col
    exact l.trans (image_mono c (filter_subset_filter _ ((erase_subset ..).trans (erase_subset ..))))
  have f := duplicate_pair cap (show anchors G D i ⊆ A from filter_subset_filter _ subset_union_right)
    all del live (fun y k e => by
      obtain ⟨u,g⟩ := mem_anchors.mp k
      exact mem_anchors.mpr ⟨(mem_union.mp u).resolve_left fun l => miss y (mem_anchors.mpr ⟨l,g⟩) e,g⟩)
  have eq := degIn_union (G := G) (show Disjoint (releaseSetAt G s b) D from
    disjoint_sdiff.symm.mono_right df) i
  change A.card = (anchors G (releaseSetAt G s b) i).card + (anchors G D i).card at eq
  exact ⟨f.1,by omega,f.2.2⟩

#print axioms duplicate_pair
#print axioms Stuck.pair
end ThreeEdges.Support.Policy
