import BlankOpposite

/-! # Follow an exit until the obstruction is an isolated five -/
namespace ThreeEdges.OneBlank
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static GallaiForest
open ThreeEdges.Support.Policy
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {X Y U D S W A B Q T : Finset V} {x y u v z : V}
open Relation

/-- The original blank stays out. A is the currently blocked side. -/
structure Blocked (G : SimpleGraph V) (A B : Finset V) (x : V) : Prop where
  bad : ¬ ColOn G A 4
  one : (places G A).Nonempty
  paint : ColOn G B 4
  off : x ∉ A
  out : x ∉ B
  dis : Disjoint A B
  cover : ∀ v, v = x ∨ v ∈ A ∨ v ∈ B

def Send (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (a b : Finset V × Finset V) : Prop :=
  Blocked G a.1 a.2 x ∧ Blocked G b.1 b.2 x ∧
    ∃ v ∈ places G a.1, ¬ G.Adj v x ∧ degIn G a.1 v = 5 ∧ degIn G a.2 v = 4 ∧
      b = (insert v a.2,a.1.erase v)

omit [Fintype V] [DecidableRel G.Adj] in
theorem Blocked.move (a : Blocked G A B x) (k : v ∈ places G A)
    (bad : ¬ ColOn G (insert v B) 4) : Blocked G (insert v B) (A.erase v) x := by
  obtain ⟨i,c⟩ := mem_filter.mp k
  have o := Finset.disjoint_left.mp a.dis i
  refine ⟨bad,⟨v,mem_filter.mpr ⟨mem_insert_self ..,by rw [erase_insert o];exact a.paint⟩⟩,
    c,fun h => a.out ((mem_insert.mp h).resolve_left (fun e => a.off (e.symm ▸ i))),
    fun h => a.off (mem_of_mem_erase h),
    disjoint_insert_left.mpr ⟨notMem_erase _ _,a.dis.symm.mono_right (erase_subset ..)⟩,?_⟩
  intro z
  have := a.cover z
  simp only [mem_insert,mem_erase]
  tauto

omit [Fintype V] [DecidableRel G.Adj] in
theorem Blocked.delete (a : Blocked G A B x) (k : v ∈ places G A)
    (paint : ColOn G (insert v B) 4) : Pair G (insert v B) (A.erase v) x := by
  obtain ⟨i,c⟩ := mem_filter.mp k
  refine ⟨paint,c,fun h => a.out ((mem_insert.mp h).resolve_left (fun e => a.off (e.symm ▸ i))),
    fun h => a.off (mem_of_mem_erase h),
    disjoint_insert_left.mpr ⟨notMem_erase _ _,a.dis.symm.mono_right (erase_subset ..)⟩,?_⟩
  intro z
  have := a.cover z
  simp only [mem_insert,mem_erase]
  tauto

theorem Blocked.fall (a : Blocked G A B x) (p : Best G X Y x) (m : Reverse.Minimum G)
    (cheap : edges G A + edges G B ≤ edges G X + edges G Y)
    (k : v ∈ places G A) (big : 5 ≤ degIn G A v) :
    Send G x (A,B) (insert v B,A.erase v) ∧
    edges G (insert v B) + edges G (A.erase v) + 1 = edges G A + edges G B := by
  have i := (mem_filter.mp k).1
  have o := Finset.disjoint_left.mp a.dis i
  have cap : degIn G A v + degIn G B v + degIn G {x} v ≤ 9 := by
    rw [← degIn_union a.dis,← degIn_union (disjoint_singleton_right.mpr
      (show x ∉ A ∪ B by simp [a.off,a.out]))]
    exact (degIn_mono (subset_univ _) _).trans (by rw [degIn_univ];exact m.degree_le _)
  have eq := edges_erase (G := G) i
  have bad : ¬ ColOn G (insert v B) 4 := by
    intro c
    have l := p.least _ _ _ (a.delete k c)
    rw [edges_insert o] at l
    omega
  have lo : 4 ≤ degIn G B v := le_of_not_gt fun h => bad (add_four a.paint h)
  have miss : ¬ G.Adj v x := by
    intro e
    have : 0 < degIn G {x} v := degIn_pos_iff.mpr ⟨x,mem_singleton_self _,e⟩
    omega
  exact ⟨⟨a,a.move k bad,v,k,miss,by dsimp;omega,by dsimp;omega,rfl⟩,by rw [edges_insert o];omega⟩

theorem Blocked.finish {A B : Finset V} (a : Blocked G A B x) (p : Best G X Y x) (m : Reverse.Minimum G)
    (cheap : edges G A + edges G B ≤ edges G X + edges G Y) :
    ∃ S T, ReflTransGen (Send G x) (A,B) (S,T) ∧ Blocked G S T x ∧
      ClosedFive G S (places G S) ∧ edges G S + edges G T ≤ edges G A + edges G B := by
  by_cases high : ∃ v ∈ places G A, 5 ≤ degIn G A v
  · obtain ⟨v,k,big⟩ := high
    obtain ⟨step,eq⟩ := a.fall p m cheap k big
    have next : Blocked G (insert v B) (A.erase v) x := step.2.1
    obtain ⟨S,T,path,h,c,l⟩ := next.finish p m (by omega)
    exact ⟨S,T,path.head step,h,c,by omega⟩
  push Not at high
  obtain ⟨v,k⟩ := a.one
  have cl := four_used a.bad k (fun u h =>
    (card_le_card (used_sub G A u)).trans (Nat.le_of_lt_succ (high u h)))
  have sub : places G A ⊆ A := filter_subset ..
  refine ⟨A,B,.refl,a,⟨cl,sub,?_⟩,le_rfl⟩
  intro u i z l e
  have c : CliqueOn G (places G A) := fun _ a _ b n => cl.1 a b n
  have d := c.degIn_add_one i
  rw [cl.2] at d
  have eq := eq_of_subset_of_card_le (filter_subset_filter (G.Adj u) sub)
    (show degIn G A u ≤ degIn G (places G A) u by have := high u i;omega)
  exact (mem_anchors.mp (eq.ge (mem_anchors.mpr ⟨l,e⟩))).1
termination_by edges G A + edges G B
decreasing_by omega

theorem Best.exit_descent (p : Best G X Y x) (m : Reverse.Minimum G)
    (free : Free G (insert x X)) (j : Witness G (insert x X) J W)
    (k : z ∈ exits G X (W.erase x)) :
    ∃ S T, ReflTransGen (Send G x) (insert z Y,X.erase z) (S,T) ∧ Blocked G S T x ∧
      ClosedFive G S (places G S) ∧ edges G S + edges G T ≤ edges G (insert z Y) + edges G (X.erase z) := by
  obtain ⟨i,five⟩ := p.exit_five m j k
  have o := Finset.disjoint_left.mp p.dis i
  obtain ⟨d,bad,_⟩ := p.exit_opposite m free j k
  have h : Blocked G (insert z Y) (X.erase z) x := by
    refine ⟨bad,⟨z,mem_filter.mpr ⟨mem_insert_self ..,by rw [erase_insert o];exact p.right⟩⟩,
      p.left.mono (erase_subset ..),fun r => p.out ((mem_insert.mp r).resolve_left
        (fun e => p.off (e.symm ▸ i))),fun r => p.off (mem_of_mem_erase r),
      disjoint_insert_left.mpr ⟨notMem_erase _ _,p.dis.symm.mono_right (erase_subset ..)⟩,?_⟩
    intro v
    have := p.cover v
    simp only [mem_insert,mem_erase]
    tauto
  apply h.finish p m
  rw [edges_insert o,edges_erase i]
  have eq := K6Free.degIn_insert_of_notMem (G := G) (x := z) p.off
  split_ifs at eq <;> omega

#print axioms Best.exit_descent
end ThreeEdges.OneBlank
