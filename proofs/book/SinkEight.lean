import SinkFour

/-! # A stalled transfer forces eight monochromatic fixed contacts -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c : V → ℕ}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (df : D ⊆ fixed G s b)
    (stop : Stuck G s b D) (ri : Release G (s b) i)
    (col : FourOn G ((slice G s b D).erase i) c)

include m sel cur df stop ri col
/-- Moving the blank round its release clique leaves the missing
colour unchanged. All four pairs of contacts must use that colour. -/
theorem Stuck.turn :
    ∃ Q, i ∈ Q ∧ Row G (s b) Q i ∧ Q.card = 4 ∧
      ∃ a < 4, ∀ x ∈ Q, (anchors G D x).card = 2 ∧ (∀ v ∈ anchors G D x, c v = a) ∧
        ∃ d, FourOn G ((slice G s b D).erase x) d ∧
          (∀ v ∈ D, d v = c v) ∧
          ∀ y ∈ anchors G (releaseSetAt G s b) x, d y ≠ a := by
  let R := releaseSetAt G s b
  let T := anchors G R i
  let U := slice G s b D
  have ir : i ∈ R := mem_sdiff.mpr ⟨ri.1,fun f => (mem_filter.mp f).2 ri⟩
  have iu : i ∈ U := mem_union_left _ ir
  have rel (v) (k : v ∈ R) : Release G (s b) v := by
    obtain ⟨l,n⟩ := mem_sdiff.mp k
    exact by_contra fun t => n (mem_filter.mpr ⟨l,t⟩)
  have rt (v) (k : v ∈ T) := rel v (mem_anchors.mp k).1
  have le : (T.image c).card ≤ 3 := card_image_le.trans (release_cap m sel cur ri)
  obtain ⟨a,ha,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (T.image c).card < (range 4).card by rw [card_range]; omega)
  have miss (v) (k : v ∈ T) : c v ≠ a := fun e => n (mem_image.mpr ⟨v,k,e⟩)
  have live := mem_range.mp ha
  obtain ⟨pair,size,f⟩ := stop.pair m cur df ri col live miss
  have off : i ∉ T := fun h => (mem_anchors.mp h).2.ne rfl
  refine ⟨insert i T,mem_insert_self ..,?_,?_,a,live,?_⟩
  · intro v h
    rcases mem_insert.mp h with rfl|l
    · exact ⟨ri,.inl rfl⟩
    exact ⟨rt v l,.inr (mem_anchors.mp l).2⟩
  · rw [card_insert_of_notMem off,show T.card = 3 from size]
  intro x h
  rcases mem_insert.mp h with rfl|k
  · exact ⟨pair,f,c,col,fun _ _ => rfl,miss⟩
  obtain ⟨xr,ix⟩ := mem_anchors.mp k
  have xu : x ∈ U.erase i := mem_erase.mpr ⟨ix.ne.symm,mem_union_left _ xr⟩
  have ok (u) (l : u ∈ (U.erase i).erase x) (e : G.Adj i u) : c u ≠ c x := by
    obtain ⟨ux,g⟩ := mem_erase.mp l
    rcases mem_union.mp (mem_of_mem_erase g) with r|d
    · exact col.valid u g x xu (link m cur sel (rel _ r) (rt _ k) ri ux e ix)
    rw [f _ (mem_anchors.mpr ⟨d,e⟩)]
    exact Ne.symm (miss _ k)
  let d := fun v => if v = i then c x else c v
  have paint : FourOn G ((U.erase i).erase x) c :=
    ⟨fun _ l => col.bound _ (mem_of_mem_erase l),
      fun _ l _ q => col.valid _ (mem_of_mem_erase l) _ (mem_of_mem_erase q)⟩
  have fresh : FourOn G (U.erase x) d := by
    have p := Paint.extend paint (fun l => notMem_erase i U (mem_of_mem_erase l)) (col.bound _ xu) ok
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨ix.ne,iu⟩)] at p
    exact p
  have absent (y) (l : y ∈ anchors G R x) : d y ≠ a := by
    obtain ⟨yr,xy⟩ := mem_anchors.mp l
    by_cases e : y = i
    · simpa [d,e] using miss _ k
    simpa [d,e] using miss y (mem_anchors.mpr
      ⟨yr,link m cur sel ri (rel _ yr) (rt _ k) (Ne.symm e) ix.symm xy⟩)
  obtain ⟨size,_,same⟩ := stop.pair m cur df (rt _ k) fresh live absent
  refine ⟨size,fun v l => ?_,d,fresh,fun v h => ?_,absent⟩
  swap
  · exact ite_eq_right (fun e : v = i => (mem_filter.mp (df h)).2 (e.symm ▸ ri))
  have ne : v ≠ i := fun eq => (mem_filter.mp (df (mem_anchors.mp l).1)).2 (eq.symm ▸ ri)
  simpa [d,ne] using same _ l

theorem Stuck.four :
    ∃ Q, i ∈ Q ∧ Row G (s b) Q i ∧ Q.card = 4 ∧
      ∃ a < 4, ∀ x ∈ Q, (anchors G D x).card = 2 ∧ ∀ v ∈ anchors G D x, c v = a := by
  obtain ⟨Q,k,r,f,a,l,g⟩ := stop.turn m sel cur df ri col
  exact ⟨Q,k,r,f,a,l,fun x h => ⟨(g x h).1,(g x h).2.1⟩⟩

omit stop ri col in
theorem Row.separate_four (row : Row G (s b) Q i) (iq : i ∈ Q) (size : Q.card = 4)
    (xq : x ∈ Q) (yq : y ∈ Q) (ne : x ≠ y) : Disjoint (anchors G D x) (anchors G D y) := by
  let B := anchors G (s (!b)) i
  have face := (row _ iq).1.face m cur.1.1.1
  have sub : Q ⊆ s b := fun a h => (row a h).1.1
  have dis := ((cur.1.1.1 b).1.disj.mono_left sub).mono_right face.sub
  have cross {a v} (k : a ∈ Q) (l : v ∈ B) : G.Adj a v :=
    (mem_anchors.mp ((row.common sel cur iq k).le l)).2
  have eight : G.IsNClique 8 (Q ∪ B) := by
    refine ⟨?_,by rw [card_union_of_disjoint dis,size,face.four.card_eq]⟩
    intro u h v k n
    rcases mem_union.mp h with a|a <;> rcases mem_union.mp k with g|g
    · exact ((row.pivot sel m cur iq a _ g).2).resolve_left (Ne.symm n)
    · exact cross a g
    · exact (cross g a).symm
    exact face.four.isClique a g n
  apply Finset.disjoint_left.mpr
  intro v l g
  have vf := mem_filter.mp (df (mem_anchors.mp l).1)
  have out : v ∉ Q ∪ B := fun h => Finset.disjoint_left.mp (cur.1.1.1 b).1.disj
    vf.1 (face.sub ((mem_union.mp h).resolve_left fun k => vf.2 (row v k).1))
  exact (m.childMinimal.degIn_eight_le_one _ eight v out).not_gt
    (one_lt_card.mpr ⟨x,mem_anchors.mpr ⟨mem_union_left _ xq,(mem_anchors.mp l).2.symm⟩,
      y,mem_anchors.mpr ⟨mem_union_left _ yq,(mem_anchors.mp g).2.symm⟩,ne⟩)

#print axioms Stuck.four
#print axioms Row.separate_four
end ThreeEdges.Support.Policy
