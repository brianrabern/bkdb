import BlankRank

/-! # Turning at a common blank preserves the cut minima -/
namespace ThreeEdges.OneBlank
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static GallaiForest
open ThreeEdges.Support.Policy
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {X Y U D S W A B Q T : Finset V} {x y u v z : V}
open ThreeEdges.SmallCuts

omit [Fintype V] in
theorem ClosedFive.count_eq (h : ClosedFive G U Q) (i : x ∈ Q) :
    (shores G U 0).card = (shores G (U.erase x) 0).card := by
  obtain ⟨k,s,c⟩ := h
  have cl : CliqueOn G Q := fun _ a _ b n => k.1 a b n
  have d := cl.degIn_add_one i
  rw [k.2] at d
  apply drop_eq (s i) (le_trans (by omega : 2*0+1 ≤ degIn G Q x) (degIn_mono s x))
  apply linked_zero ((LowShore.two_connected_clique cl).2 _ i)
    le_rfl (erase_subset_erase x s)
  intro z l
  obtain ⟨a,e⟩ := mem_anchors.mp l
  exact mem_erase.mpr ⟨(mem_erase.mp a).1,c _ i _ (mem_of_mem_erase a) e⟩

theorem Ranked.swing (p : Ranked G X Y x D) (m : Reverse.Minimum G)
    (four : degIn G Y x = 4) (i : y ∈ places G (insert x Y)) :
    Ranked G X ((insert x Y).erase y) y D := by
  have b := (p.toBest.flip.swing m four i).flip
  have h := p.toBest.flip.four_side m four
  have a := h.count_eq (here p.toPair.flip)
  rw [erase_insert p.out] at a
  have num := (p.toBest.flip.compare i).1.trans four.le
  have low := b.toPair.flip.four m
  have eq := edges_erase (G := G) (mem_filter.mp i).1
  have same := edges_insert (G := G) (notMem_erase y (insert x Y))
  rw [insert_erase (mem_filter.mp i).1] at same
  refine ⟨⟨b,fun A B v q => ?_⟩,by omega,p.guard,p.minimum⟩
  have e := p.rank A B v q
  unfold factor at e ⊢
  rwa [← h.count_eq i,a]

theorem Best.clean_five (p : Best G X Y x) (m : Reverse.Minimum G)
    (free : Free G (insert x X)) : degIn G X x = 5 ∧ degIn G Y x = 4 := by
  have a := p.toPair.four m
  have b := p.toPair.flip.four m
  have n : degIn G X x ≠ 4 := by
    intro e
    obtain ⟨k,s,_⟩ := p.four_side m e
    exact free _ s k
  have r := p.bound m x
  have eq : degIn G (insert x X) x = degIn G X x := by simp [degIn,anchors,filter_insert]
  omega

theorem LeastRank.turn (p : LeastRank G X Y x) (m : Reverse.Minimum G)
    (free : Free G (insert x X)) (q : Pivot G (insert x X) v)
    (b : Best G ((insert x X).erase v) Y v) :
    LeastRank G ((insert x X).erase v) Y v ∧
    (shores G (insert x X) 0).card = (shores G X 0).card := by
  have zero : Together G ((insert x X).erase v) v 0 :=
    fun A s h => q.bridges A s (by omega)
  have e := drop_eq (mem_filter.mp q.here).1 (by rw [q.five]; decide) zero
  have d := p.toBest.clean_five m free
  have l : (shores G (insert x X) 0).card ≤ (shores G X 0).card := by
    rw [← count p.off (by rw [d.1]; decide : 2*0 < degIn G X x)]
    exact card_le_card (SmallCuts.restrict p.off)
  have pos : 0 < (shores G Y 0).card := card_pos.mpr ⟨∅,
    SmallCuts.mem.mpr ⟨empty_subset _,by rw [crossing_comm,crossing,sum_empty]⟩⟩
  have h := p.rank _ _ _ b
  unfold factor at h
  rw [← e] at h
  have eq := le_antisymm l (Nat.le_of_mul_le_mul_right h pos)
  refine ⟨⟨b,fun A B w a => ?_⟩,eq⟩
  unfold factor
  rw [← e,eq]
  exact p.rank _ _ _ a

theorem Ranked.advance (p : Ranked G X Y x D) (m : Reverse.Minimum G)
    (free : Free G (insert x X)) (f : Guard G (insert x X) D) :
    (∃ v, Pivot G (insert x X) v ∧ Ranked G ((insert x X).erase v) Y v D) ∧
    Together G X x 1 ∧ Together G (X \ D) x 0 := by
  obtain ⟨v,q,b⟩ := p.toBest.pivot m free
  obtain ⟨r,eq⟩ := p.toLeastRank.turn m free q b
  obtain ⟨sub,t⟩ := q.score_eq free (fun _ k => p.cap m k) f
  have g := f.mono (erase_subset ..) sub
  have hi := p.bound m v
  have lo := b.toPair.flip.four m
  have vy : degIn G Y v = 4 := by rw [q.five] at hi; omega
  have a := p.minimum _ _ _ r vy g
  have five := (p.toBest.clean_five m free).1
  have d : degIn G X x ≤ D.card + degIn G (X \ D) x := by
    have j := degIn_union (G := G) (disjoint_sdiff (s := D) (t := X)) x
    have sub' : D ⊆ X := by
      rcases p.guard with e | h
      · subst D; exact empty_subset _
      exact h.sub
    rw [union_sdiff_of_subset sub'] at j
    have small : degIn G D x ≤ D.card := card_le_card (filter_subset ..)
    omega
  have big : 2*0 < degIn G (X \ D) x := by
    rcases f with e | h
    · subst D; simpa using (by omega : 0 < degIn G X x)
    have := h.four
    omega
  have off : x ∉ D := by
    rcases p.guard with e | h
    · simp [e]
    exact fun k => p.off (h.sub k)
  have out : x ∉ X \ D := fun k => p.off (mem_sdiff.mp k).1
  have s : insert x X \ D = insert x (X \ D) := by ext; simp only [mem_sdiff,mem_insert]; grind
  have u : (shores G (insert x X) 1).card ≤ (shores G X 1).card := by
    rw [← count p.off (by rw [five]; decide : 2*1 < degIn G X x)]
    exact card_le_card (SmallCuts.restrict p.off)
  have w : (shores G (insert x (X \ D)) 0).card ≤ (shores G (X \ D) 0).card := by
    rw [← count out big]
    exact card_le_card (SmallCuts.restrict out)
  have l : score G ((insert x X).erase v) D ≤ score G X D := by
    rw [t,score,score,eq,s]
    omega
  refine ⟨⟨v,q,r,vy,g,fun _ _ _ h a k => l.trans (p.minimum _ _ _ h a k)⟩,?_,?_⟩
  · intro A i j
    rw [t,score,score,eq,s] at a
    rcases Nat.eq_zero_or_pos (crossing G A (X \ A)) with z|z
    · exact read p.off (by omega : 2*0 < degIn G X x) eq.ge A i z
    exact read p.off (by omega : 2*1 < degIn G X x) (by omega) A i (by omega)
  intro A i j
  rw [t,score,score,eq,s] at a
  exact read out big (by omega) A i (by omega)

#print axioms Ranked.advance
end ThreeEdges.OneBlank
