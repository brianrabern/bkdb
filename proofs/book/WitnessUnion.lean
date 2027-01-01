import UnseenCut

/-! # A union of overlapping witnesses saves eight exits -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

/-- Every split of this set is crossed by one of its witnesses.
Equivalently, it is connected by overlapping witness supports
(with the singleton and empty cases left vacuous). -/
def LinkedByWitnesses (G : SimpleGraph V) (X T : Finset V) : Prop :=
  ∀ D : Finset V, (T ∩ D).Nonempty → ¬ T ⊆ D →
    ∃ F A, Witness G X F A ∧ A ⊆ T ∧ (A ∩ D).Nonempty ∧ ¬ A ⊆ D

omit [DecidableRel J.Adj] [DecidableRel G.Adj] [Fintype V] in
theorem witness_linked (j : Witness G (s b) J W) : LinkedByWitnesses G (s b) W :=
  fun _ hit no => ⟨J,W,j,Subset.rfl,hit,no⟩

omit [DecidableRel G.Adj] [Fintype V] in
theorem LinkedByWitnesses.union (a : LinkedByWitnesses G (s b) A)
    (c : LinkedByWitnesses G (s b) B) (hit : (A ∩ B).Nonempty) :
    LinkedByWitnesses G (s b) (A ∪ B) := by
  intro D h no
  have split : ((A ∩ D).Nonempty ∧ ¬ A ⊆ D) ∨ ((B ∩ D).Nonempty ∧ ¬ B ⊆ D) := by
    obtain ⟨u,k⟩ := hit
    obtain ⟨v,l⟩ := h
    by_cases x : A ⊆ D
    · exact .inr ⟨⟨u,mem_inter.mpr ⟨(mem_inter.mp k).2,x (mem_inter.mp k).1⟩⟩,
        fun y => no (union_subset x y)⟩
    by_cases y : B ⊆ D
    · exact .inl ⟨⟨u,mem_inter.mpr ⟨(mem_inter.mp k).1,y (mem_inter.mp k).2⟩⟩,x⟩
    obtain ⟨p,r⟩ := mem_inter.mp l
    rcases mem_union.mp p with m|m
    · exact .inl ⟨⟨v,mem_inter.mpr ⟨m,r⟩⟩,x⟩
    exact .inr ⟨⟨v,mem_inter.mpr ⟨m,r⟩⟩,y⟩
  rcases split with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨F,T,f,k,t,u⟩ := a D l r
    exact ⟨F,T,f,k.trans subset_union_left,t,u⟩
  obtain ⟨F,T,f,k,t,u⟩ := c D l r
  exact ⟨F,T,f,k.trans subset_union_right,t,u⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem LinkedByWitnesses.base (a : LinkedByWitnesses G (s b) A) (more : 1 < A.card) :
    Base G (s b) (· ∈ A) := by
  intro v k
  obtain ⟨F,T,f,sub,⟨w,l⟩,_⟩ := a {v} ⟨v,by simp [k]⟩
    (fun le => more.not_ge ((card_le_card le).trans (card_singleton v).le))
  obtain ⟨t,e⟩ := mem_inter.mp l
  exact ⟨F,T,f,mem_singleton.mp e ▸ t,fun _ h => sub h⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K) (cur : (P.chosen G r).current K s)
include m sel cur

theorem Base.pays (a : Base G (s b) (· ∈ A)) (c : LinkedByWitnesses G (s b) B)
    (hit : (B ∩ A).Nonempty) (no : ¬ B ⊆ A) :
    4 ≤ ((exitSet G s b A).filter fun e => e.2 ∈ B).card := by
  obtain ⟨F,T,f,sub,h,n⟩ := c A hit no
  let _ := Classical.decRel F.Adj
  have strict : T ∩ A ⊂ T := ⟨inter_subset_left,fun le => n (le.trans inter_subset_right)⟩
  have cut := f.critical.cut_sdiff strict h
  rw [← card_cutEdges] at cut
  apply cut.trans
  apply card_le_card
  intro e k
  obtain ⟨v,z,adj⟩ := mem_cutEdges.mp k
  obtain ⟨vt,va⟩ := mem_inter.mp v
  obtain ⟨zt,out⟩ := mem_sdiff.mp z
  obtain ⟨I,Y,j,l,inc⟩ := a _ va
  have off : e.2 ∉ A := fun u => out (mem_inter.mpr ⟨zt,u⟩)
  have rel : e.1 ∉ fixed G s b := fun fix => off (inc _
    (fixed_keeps m sel cur cur .refl f j vt l fix (f.sub zt) (.inl zt) (f.edges adj)))
  exact mem_filter.mpr ⟨mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨va,rel⟩,
    mem_sdiff.mpr ⟨f.sub zt,off⟩,f.edges adj⟩,sub zt⟩

omit m sel cur [Fintype V] in
private theorem not_single (hit : (A ∩ B).Nonempty) (no : ¬ A ⊆ B) : 1 < A.card := by
  obtain ⟨u,k⟩ := hit
  obtain ⟨v,l⟩ := sdiff_nonempty.mpr no
  exact one_lt_card.mpr ⟨u,(mem_inter.mp k).1,v,(mem_sdiff.mp l).1,
    fun h => (mem_sdiff.mp l).2 (h ▸ (mem_inter.mp k).2)⟩

theorem LinkedByWitnesses.merge (a : LinkedByWitnesses G (s b) A)
    (c : LinkedByWitnesses G (s b) B) (hit : (A ∩ B).Nonempty)
    (ab : ¬ A ⊆ B) (ba : ¬ B ⊆ A) :
    exits G s b (A ∪ B) (A ∪ B) + 8 ≤ exits G s b A A + exits G s b B B := by
  have rev : (B ∩ A).Nonempty := by rwa [inter_comm]
  have l := (a.base (not_single hit ab)).pays m sel cur c rev ba
  have r := (c.base (not_single rev ba)).pays m sel cur a hit ab
  let E := exitSet G s b A
  let F := exitSet G s b B
  have sub : exitSet G s b (A ∪ B) ⊆ (E.filter fun e => e.2 ∉ B) ∪ (F.filter fun e => e.2 ∉ A) := by
    intro e h
    obtain ⟨v,z,adj⟩ := mem_cutEdges.mp h
    obtain ⟨k,n⟩ := mem_sdiff.mp v
    obtain ⟨t,u⟩ := mem_sdiff.mp z
    have x := fun p : e.2 ∈ A => u (mem_union_left _ p)
    have y := fun p : e.2 ∈ B => u (mem_union_right _ p)
    rcases mem_union.mp k with p|p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨p,n⟩,
        mem_sdiff.mpr ⟨t,x⟩,adj⟩,y⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨p,n⟩,
      mem_sdiff.mpr ⟨t,y⟩,adj⟩,x⟩)
  have inc := (card_le_card sub).trans (card_union_le ..)
  have left := card_filter_add_card_filter_not (s := E) (fun e : V × V => e.2 ∈ B)
  have right := card_filter_add_card_filter_not (s := F) (fun e : V × V => e.2 ∈ A)
  change 4 ≤ (E.filter fun e => e.2 ∈ B).card at l
  change 4 ≤ (F.filter fun e => e.2 ∈ A).card at r
  simp only [exits,← card_cutEdges]
  change (exitSet G s b (A ∪ B)).card + 8 ≤ E.card + F.card
  omega

/-- The union traps even witnesses of unbounded exit count. -/
theorem LinkedByWitnesses.closed_pair (a : LinkedByWitnesses G (s b) A)
    (c : LinkedByWitnesses G (s b) B) (hit : (A ∩ B).Nonempty)
    (ab : ¬ A ⊆ B) (ba : ¬ B ⊆ A)
    (few : exits G s b A A + exits G s b B B ≤ 11)
    (j : LinkedByWitnesses G (s b) T) (meet : (T ∩ (A ∪ B)).Nonempty) :
    T ⊆ A ∪ B := by
  by_contra no
  have more := (not_single hit ab).trans_le (card_le_card (subset_union_left (s₁ := A) (s₂ := B)))
  have pay := ((a.union c hit).base more).pays m sel cur j meet no
  have hi := a.merge m sel cur c hit ab ba
  have le := pay.trans (card_filter_le ..)
  rw [exitSet,card_cutEdges] at le
  unfold exits at hi few
  omega

/-- In an antichain of supports with at most five exits apiece,
once two meet, any third meeting either completes the very same union. -/
theorem LinkedByWitnesses.same_union (a : LinkedByWitnesses G (s b) A)
    (c : LinkedByWitnesses G (s b) B) (d : LinkedByWitnesses G (s b) T)
    (hit : (A ∩ B).Nonempty) (meet : (T ∩ (A ∪ B)).Nonempty)
    (ab : ¬ A ⊆ B) (ba : ¬ B ⊆ A) (ta : ¬ T ⊆ A) (at' : ¬ A ⊆ T)
    (tb : ¬ T ⊆ B) (bt : ¬ B ⊆ T)
    (fa : exits G s b A A ≤ 5) (fb : exits G s b B B ≤ 5)
    (ft : exits G s b T T ≤ 5) :
    A ∪ T = A ∪ B ∧ B ∪ T = A ∪ B := by
  have sub := a.closed_pair m sel cur c hit ab ba (by omega) d meet
  obtain ⟨x,k⟩ := sdiff_nonempty.mpr tb
  obtain ⟨y,l⟩ := sdiff_nonempty.mpr ta
  obtain ⟨xt,xb⟩ := mem_sdiff.mp k
  obtain ⟨yt,ya⟩ := mem_sdiff.mp l
  have ax : (A ∩ T).Nonempty :=
    ⟨x,mem_inter.mpr ⟨(mem_union.mp (sub xt)).resolve_right xb,xt⟩⟩
  have by' : (B ∩ T).Nonempty :=
    ⟨y,mem_inter.mpr ⟨(mem_union.mp (sub yt)).resolve_left ya,yt⟩⟩
  obtain ⟨z,u⟩ := hit
  obtain ⟨za,zb⟩ := mem_inter.mp u
  have bsub := a.closed_pair m sel cur d ax at' ta (by omega) c
    ⟨z,mem_inter.mpr ⟨zb,mem_union_left _ za⟩⟩
  have asub := c.closed_pair m sel cur d by' bt tb (by omega) a
    ⟨z,mem_inter.mpr ⟨za,mem_union_left _ zb⟩⟩
  exact ⟨Subset.antisymm (union_subset subset_union_left sub) (union_subset subset_union_left bsub),
    Subset.antisymm (union_subset subset_union_right sub) (union_subset asub subset_union_left)⟩

#print axioms LinkedByWitnesses.same_union
#print axioms LinkedByWitnesses.merge
#print axioms LinkedByWitnesses.closed_pair
end ThreeEdges.Support.Policy
