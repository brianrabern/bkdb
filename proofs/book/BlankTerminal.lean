import BlankDescent

/-! # The terminal five avoids the original five for an exit missing the blank -/
namespace ThreeEdges.OneBlank
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static GallaiForest
open ThreeEdges.Support.Policy
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {X Y U D S W A B Q T : Finset V} {x y u v z : V}
open Relation

omit [Fintype V] in
theorem Send.freeze {a b : Finset V × Finset V} (path : ReflTransGen (Send G x) a b)
    (e : G.Adj x u) (i : u ∈ a.1) (d : degIn G a.1 x = 4) :
    (u ∈ b.1 ∧ degIn G b.1 x = 4) ∨ (u ∈ b.2 ∧ degIn G b.2 x = 4) := by
  induction path with
  | refl => exact .inl ⟨i,d⟩
  | tail _ t ih =>
    obtain ⟨_,_,v,_,miss,_,_,rfl⟩ := t
    have n : ¬ G.Adj x v := fun h => miss h.symm
    have ne : u ≠ v := fun h => n (h ▸ e)
    rcases ih with ⟨k,h⟩|⟨k,h⟩
    · right
      refine ⟨mem_erase.mpr ⟨ne,k⟩,?_⟩
      simp only [degIn,anchors,filter_erase] at *
      rwa [erase_eq_of_notMem (fun l => n (mem_filter.mp l).2)]
    left
    exact ⟨mem_insert_of_mem k,by simpa [degIn,anchors,filter_insert,n] using h⟩

omit [Fintype V] in
theorem Blocked.avoid (a : Blocked G A B x) (p : Best G X Y x)
    (cheap : edges G A + edges G B ≤ edges G X + edges G Y)
    (i : u ∈ places G A) (e : G.Adj x u) (d : degIn G A x = 4)
    (four : 4 ≤ degIn G A u) : False := by
  obtain ⟨k,c⟩ := mem_filter.mp i
  have small := degIn_erase_lt k e
  have o : x ∉ A.erase u := fun h => a.off (mem_of_mem_erase h)
  have q : Pair G (insert x (A.erase u)) B u := by
    refine ⟨add_four c (by omega),a.paint,?_,Finset.disjoint_left.mp a.dis k,
      disjoint_insert_left.mpr ⟨a.out,a.dis.mono_left (erase_subset ..)⟩,?_⟩
    · exact fun h => (notMem_erase _ _) ((mem_insert.mp h).resolve_left e.ne.symm)
    intro z
    have := a.cover z
    simp only [mem_insert,mem_erase]
    tauto
  have l := p.least _ _ _ q
  rw [edges_insert o] at l
  rw [edges_erase k] at cheap
  omega

theorem Best.distinct_five (p : Best G X Y x) (m : Reverse.Minimum G)
    (free : Free G (insert x X)) (j : Witness G (insert x X) J W)
    (k : z ∈ exits G X (W.erase x)) (miss : ¬ G.Adj x z) :
    ∃ S T, ReflTransGen (Send G x) (insert z Y,X.erase z) (S,T) ∧ Blocked G S T x ∧
      ClosedFive G S (places G S) ∧ Disjoint (places G S) (places G (insert x Y)) ∧
      edges G S + edges G T < edges G X + edges G Y := by
  obtain ⟨S,T,path,b,c,l⟩ := p.exit_descent m free j k
  have four := (p.clean_five m free).2
  obtain ⟨q,s,_⟩ := p.flip.four_side m four
  obtain ⟨i,five⟩ := p.exit_five m j k
  have o := Finset.disjoint_left.mp p.dis i
  have d := (p.exit_opposite m free j k).1
  have strict : edges G S + edges G T < edges G X + edges G Y := by
    have eq := K6Free.degIn_insert_of_notMem (G := G) (x := z) p.off
    have no : ¬G.Adj z x := fun e => miss e.symm
    rw [ite_eq_right no] at eq
    rw [edges_insert o] at l
    rw [edges_erase i]
    omega
  refine ⟨S,T,path,b,c,?_,strict⟩
  apply Finset.disjoint_left.mpr
  intro u h g
  have us := c.2.1 h
  have ne : u ≠ x := fun e => b.off (e ▸ us)
  have uy := (mem_insert.mp (s g)).resolve_left ne
  have e := q.1 (here p.toPair.flip) g ne.symm
  have dz : degIn G (insert z Y) x = 4 := by
    simpa [degIn,anchors,filter_insert,miss] using four
  rcases Send.freeze path e (mem_insert_of_mem uy) dz with ⟨_,dx⟩|⟨ut,_⟩
  · have cl : CliqueOn G (places G S) := fun _ a _ b n => c.1.1 a b n
    have eq := cl.degIn_add_one h
    rw [c.1.2] at eq
    exact b.avoid p strict.le h e dx (le_trans (by omega :
      4 ≤ degIn G (places G S) u) (degIn_mono c.2.1 _))
  exact Finset.disjoint_left.mp b.dis us ut

#print axioms Best.distinct_five
end ThreeEdges.OneBlank
