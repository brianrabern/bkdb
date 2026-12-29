import FixedTrace
import PaletteCut
import LowComponents

/-! # Where can the blank be put? -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {U W D : Finset V} {x v : V}

/-- All possible locations of a single blank in U. -/
noncomputable def places (G : SimpleGraph V) (U : Finset V) := by
  classical
  exact U.filter fun v => ColOn G (U.erase v) 4

omit [Fintype V] [DecidableRel G.Adj] [DecidableRel J.Adj] in
theorem places_sub (bad : ¬ ColOn J W 4) (le : J ≤ G) (sub : W ⊆ U) :
    places G U ⊆ W := by
  classical
  intro v h
  by_contra no
  exact bad (colOn_of_subgraph (mem_filter.mp h).2 (fun z k =>
    mem_erase.mpr ⟨fun e => no (e ▸ k),sub k⟩) (fun _ _ _ _ e => le e))

omit [Fintype V] in
private theorem colours {c : V → ℕ} (bad : ¬ ColOn G U 4) (vx : v ∈ U)
    (paint : Palette.Paint G (U.erase v) 4 c) :
    range 4 ⊆ (anchors G U v).image c := by
  intro a ha
  by_contra miss
  have eq : U = insert v (U.erase v ∪ ∅) := by simp [vx]
  obtain ⟨e,h,_⟩ := Palette.clash (mem_range.mp ha) bad eq (by simp) (by simp) paint
    (d := c) (by simp [Palette.Paint]) (fun i hi e k =>
      miss (mem_image.mpr ⟨i,mem_anchors.mpr ⟨mem_of_mem_erase hi,e⟩,k⟩)) (by simp)
  exact notMem_empty _ (mem_cutEdges.mp h).2.1

omit [Fintype V] in
/-- A colour unique around v allows the blank to move to that neighbour.
Any colour that doesn't move it must occur on a spare edge, or twice
in the witness. Here v is low in the witness. -/
theorem three_places (j : Witness G (s b) J W) (sub : W ⊆ U)
    (here : v ∈ places G U) (low : degIn J W v = 4) (cap : degIn G U v ≤ 5) :
    3 ≤ degIn J (places G U) v ∧ 8 ≤ degIn J (places G U) v + degIn G U v := by
  classical
  have vw := places_sub j.critical.bad j.edges sub here
  obtain ⟨vu,c,bd,proper⟩ := mem_filter.mp here
  have cover := colours j.critical.bad vw (c := c)
    ⟨fun i h => bd i (erase_subset_erase v sub h),
     fun i h k l e => proper _ (erase_subset_erase v sub h) _ (erase_subset_erase v sub l) (j.edges e)⟩
  have inj : Set.InjOn c ↑(anchors J W v) := card_image_iff.mp
    (le_antisymm card_image_le (by simpa only [card_range,show (anchors J W v).card = 4 from low]
      using (card_le_card cover)))
  let E := anchors G U v \ anchors J W v
  have incl : anchors J W v ⊆ anchors G U v :=
    (j.anchors_le v).trans (filter_subset_filter _ sub)
  have one : E.card + 4 = degIn G U v := by
    rw [← low]
    exact card_sdiff_add_card_eq_card incl
  have all : range 4 ⊆ (anchors J (places G U) v).image c ∪ E.image c := by
    intro a ha
    obtain ⟨z,zh,za⟩ := mem_image.mp (cover ha)
    obtain ⟨zw,vz⟩ := mem_anchors.mp zh
    by_cases k : z ∈ places G U
    · exact mem_union_left _ (mem_image.mpr ⟨z,mem_anchors.mpr ⟨k,vz⟩,za⟩)
    have bad : ¬ ColOn G (U.erase z) 4 := fun h => k (mem_filter.mpr ⟨sub zw,h⟩)
    have vv := mem_erase.mpr ⟨vz.ne,vu⟩
    have sm := erase_subset_erase v (erase_subset z U)
    obtain ⟨i,hi,eq⟩ := mem_image.mp (colours bad vv (c := c)
      ⟨fun _ h => bd _ (sm h),fun _ h _ l => proper _ (sm h) _ (sm l)⟩ ha)
    obtain ⟨iu,vi⟩ := mem_anchors.mp hi
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_sdiff.mpr
      ⟨mem_anchors.mpr ⟨mem_of_mem_erase iu,vi⟩,fun ij =>
        (mem_erase.mp iu).1 (inj ij zh (eq.trans za.symm))⟩,eq⟩)
  have cost := (card_le_card all).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_range] at cost
  unfold degIn at one cap ⊢
  omega

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
    (sub : W ⊆ U) (us : U ⊆ s b)
include m sel cur j sub us

theorem fixed_places (here : v ∈ places G U) (fix : v ∈ fixed G s b) :
    degIn J (places G U) v = 4 := by
  classical
  have vw := places_sub j.critical.bad j.edges sub here
  refine le_antisymm ((degIn_mono (places_sub j.critical.bad j.edges sub) _).trans
    (fixed_low m cur.1.1.1 j vw fix).1.le) ((j.critical.min_degree vw).trans ?_)
  apply card_le_card
  intro z h
  obtain ⟨zw,vz⟩ := mem_anchors.mp h
  refine mem_anchors.mpr ⟨mem_filter.mpr ⟨sub zw,?_⟩,vz⟩
  by_contra bad
  obtain ⟨T,t,I,k,a,_⟩ := exists_criticalOn bad
  have f : Witness G (s b) I T := ⟨(t.trans (erase_subset ..)).trans us,k,a⟩
  have vt := places_sub a.bad k (t.trans (erase_subset ..)) here
  exact notMem_erase z U (t (fixed_keeps m sel cur cur .refl j f vw vt fix
    (j.sub zw) (.inl zw) (j.edges vz)))

/-- If the blank cannot reach a high, it can occupy every vertex of
a low four, at least three of which release and have a fifth contact in U. -/
theorem high_or_four (start : x ∈ places G U) :
    (∃ v ∈ places G U, HighAt J W v) ∨
    ∃ Q ⊆ places G U, Q.card = 4 ∧ CliqueOn J Q ∧ Q ⊆ lowPart J 4 W ∧
      ∃ z ∈ Q, ∀ v ∈ Q.erase z, Release G (s b) v ∧ degIn J (places G U) v = 3 ∧ degIn G U v = 5 := by
  classical
  by_cases hi : ∃ v ∈ places G U, HighAt J W v
  · exact .inl hi
  right
  have inside := places_sub j.critical.bad j.edges sub
  have low : places G U ⊆ lowPart J 4 W := by
    intro v h
    have le := (card_le_card (j.anchors_le v)).trans (j.upper (cur.1.1.1 b).1 (m.degree_le _) (inside h))
    have lo := j.critical.min_degree (inside h)
    have no : degIn J W v ≠ 5 := fun e => hi ⟨v,h,inside h,e⟩
    exact mem_filter.mpr ⟨inside h,by change degIn J W v ≤ 5 at le; omega⟩
  obtain ⟨D,k,xd⟩ := component_exists J start
  have three (v) (vd : v ∈ D) : 3 ≤ degIn J D v := by
    rw [k.degree vd]
    have h := k.sub vd
    by_cases f : v ∈ fixed G s b
    · rw [fixed_places m sel cur j sub us h f]; decide
    have r : Release G (s b) v := by_contra fun no => f (mem_filter.mpr ⟨j.sub (inside h),no⟩)
    exact (three_places j sub h (mem_filter.mp (low h)).2
      ((degIn_mono us _).trans ((cur.1.1.1 b).1.opposite (m.degree_le _) r.1 r.2).1.le)).1
  obtain ⟨Q,z,e⟩ : ∃ Q z, EndBlock J D Q z := by
    by_cases h : TwoConnOn J D
    · have := three x xd
      have := deg_le_erase (G := J) xd
      exact ⟨D,x,Subset.rfl,by omega,h,xd,fun _ _ _ _ a _ => a⟩
    obtain ⟨B,b,_,_,e,_,_⟩ := exists_two_endBlocks k.conn h
    exact ⟨B,b,e⟩
  obtain ⟨i,a⟩ := card_pos.mp (show 0 < (Q.erase z).card by
    rw [card_erase_of_mem e.mem]; have := e.two_le; omega)
  obtain ⟨ne,iq⟩ := mem_erase.mp a
  have lo := three i (e.subset iq)
  rw [e.degIn_eq iq ne] at lo
  have sQ := e.subset.trans k.sub
  rcases e.clique_or_oddCycle (j.critical.low_gallai.mono (k.sub.trans low)) with cl|odd
  · have size : Q.card = 4 := by
      have ge := cl.degIn_add_one iq
      have lt : Q.card < 5 := by
        by_contra! big
        obtain ⟨R,r,num⟩ := exists_subset_card_eq big
        exact (cur.1.1.1 b).1.left R ((r.trans (sQ.trans inside)).trans j.sub)
          ⟨fun _ h _ l n => j.edges (cl _ (r h) _ (r l) n),num⟩
      omega
    refine ⟨Q,sQ,size,cl,sQ.trans low,z,e.mem,?_⟩
    intro v h
    obtain ⟨nz,vq⟩ := mem_erase.mp h
    have hv := sQ vq
    have eq : degIn J (places G U) v = 3 := by
      rw [← k.degree (e.subset vq),e.degIn_eq vq nz]
      have := cl.degIn_add_one vq
      omega
    have r : Release G (s b) v := by_contra fun no => (show 3 ≠ 4 by decide)
      (eq.symm.trans (fixed_places m sel cur j sub us hv (mem_filter.mpr ⟨j.sub (inside hv),no⟩)))
    have cap := (degIn_mono us v).trans ((cur.1.1.1 b).1.opposite (m.degree_le _) r.1 r.2).1.le
    have := (three_places j sub hv (mem_filter.mp (low hv)).2 cap).2
    exact ⟨r,eq,by omega⟩
  have := odd.2.2.2 _ iq
  omega

#print axioms high_or_four
end ThreeEdges.Support.Policy
