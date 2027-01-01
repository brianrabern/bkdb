import UnseenBoundary

/-! # Pay for the new part of a witness in any unseen region -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {H : V → Prop}

/-- A return using a single imported vertex i. The test for z says
that the region contains a vertex unavailable while i is away. -/
structure Entry (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (H : V → Prop) (C : Finset V)
    (i : V) (t : Sides V) (J : SimpleGraph V) (T : Finset V) : Prop where
  cur : (P.chosen G r).current K s
  path : ReflTransGen (P.Move G r K b) s t
  now : (P.chosen G r).current K t
  base : Base G (s b) H
  keep : outside (s b) H ⊆ t b
  side : t b ⊆ insert i (s b)
  wit : Witness G (t b) J T
  mem : i ∈ T
  away : i ∉ s b
  old : ∃ v ∈ T, H v
  new : ∃ z ∈ C, z ∈ T ∧ ∀ u, ReflTransGen (P.Move G r K b) s u → i ∉ u b → ¬ Seen G (u b) z

variable (a : P.Entry G r K s b H C i t J T)
include a

omit [DecidableRel J.Adj] in
theorem Entry.rest : T.erase i ⊆ s b :=
  fun _ h => (mem_insert.mp (a.side (a.wit.sub (mem_of_mem_erase h)))).resolve_left
    (mem_erase.mp h).1

/-- Weight two is automatic. Use weight three on any return
without a four-edge cut separating two nontrivial shores. -/
def Price (J : SimpleGraph V) [DecidableRel J.Adj] (T : Finset V) (n : ℕ) : Prop :=
  n ≤ 2 ∨ (n ≤ 3 ∧ ¬ ProperFour J T)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) {n : ℕ}
include m

theorem Entry.crossing_bound (cost : Price J T n) (bs : B ⊆ T.erase i) (non : B.Nonempty)
    (left : (T.erase i \ B).Nonempty) :
    n ≤ (cutEdges J (T.erase i \ B) B).card := by
  rw [card_cutEdges]
  have cap := capJ m a.now a.wit _ a.mem
  rcases cost with low|⟨hi,no⟩
  · exact low.trans (a.wit.critical.erase_cut a.mem cap (sdiff_union_of_subset bs).symm
      disjoint_sdiff.symm left non)
  rw [crossing_comm]
  have h := insert_erase a.mem
  exact hi.trans (three_at_deleted (by rw [h]; exact a.wit.critical)
    (by rw [h]; exact no) (notMem_erase i T)
    ((degIn_mono (erase_subset ..) _).trans cap) bs non left)

variable {L : V → Finset V}

def Chosen (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (H : V → Prop) (C : Finset V)
    (L : V → Finset V) (i : V) :=
  ∃ t J, P.Entry G r K s b H C i t J (L i)

omit m a in
theorem supported (base : Base G (s b) H) (cur : (P.chosen G r).current K s)
    (prev : ∀ j ∈ Q, P.Chosen G r K s b H C L j) (d : Ink H L Q v) :
    ∃ u, ReflTransGen (P.Move G r K b) s u ∧ (P.chosen G r).current K u ∧
      outside (s b) H ⊆ u b ∧ ∃ F A, Witness G (u b) F A ∧ v ∈ A ∧
      ∀ y ∈ A, Ink H L Q y := by
  rcases d with old|⟨j,k,l⟩
  · obtain ⟨F,A,f,h,sub⟩ := base _ old
    exact ⟨s,.refl,cur,filter_subset ..,F,A,f,h,fun _ y => .inl (sub _ y)⟩
  obtain ⟨u,F,g⟩ := prev _ k
  exact ⟨u,g.path,g.now,g.keep,F,L j,g.wit,l,fun _ y => .inr ⟨j,k,y⟩⟩

include sel sink

theorem Entry.growth_cut {E : Finset V} (early : Q ⊆ E) (eq : T = L i)
    (prev : ∀ j ∈ Q, P.Chosen G r K s b H C L j)
    (area : Region G (s b) H C) (fresh : i ∉ Q) :
    let B := (T.erase i ∩ C).filter fun y => ¬ Ink H L Q y
    B ⊆ T.erase i ∧ B.Nonempty ∧ (T.erase i \ B).Nonempty ∧
      (settled G s b H C L E Q).card + (cutEdges J (T.erase i \ B) B).card ≤
        (settled G s b H C L E (insert i Q)).card := by
  classical
  subst T
  let T := L i
  let B := (T.erase i ∩ C).filter fun y => ¬ Ink H L Q y
  let A := T.erase i \ B
  have bs : B ⊆ T.erase i := (filter_subset ..).trans inter_subset_left
  obtain ⟨z,k,u,priv⟩ := a.new
  have non : B.Nonempty := by
    refine ⟨z,mem_filter.mpr ⟨mem_inter.mpr ⟨mem_erase.mpr
    ⟨fun e => a.away (e ▸ (mem_filter.mp (area.sub k)).1),u⟩,k⟩,?_⟩⟩
    intro ink
    rcases ink with h|⟨j,l,w⟩
    · exact (mem_filter.mp (area.sub k)).2 h
    obtain ⟨u,F,g⟩ := prev _ l
    have off : i ∉ u b := fun d => fresh
      (((mem_insert.mp (g.side d)).resolve_right a.away).symm ▸ l)
    exact priv u g.path off ⟨F,L j,g.wit,w⟩
  obtain ⟨v,l,old⟩ := a.old
  obtain ⟨F,Y,f,y,_⟩ := a.base _ old
  have left : A.Nonempty := ⟨v,mem_sdiff.mpr ⟨mem_erase.mpr
    ⟨fun e => a.away (e ▸ f.sub y),l⟩,
    fun d => (mem_filter.mp d).2 (.inl old)⟩⟩
  refine ⟨bs,non,left,?_⟩
  have edge (e : V × V) (h : e ∈ cutEdges J A B) :
      e.1 ∈ settled G s b H C L E (insert i Q) \ settled G s b H C L E Q ∧
      ∀ y ∈ s b, ¬ Ink H L Q y → G.Adj e.1 y → e.2 = y := by
    obtain ⟨a1,a2,g⟩ := mem_cutEdges.mp h
    obtain ⟨p,out⟩ := mem_sdiff.mp a1
    obtain ⟨q,no⟩ := mem_filter.mp a2
    obtain ⟨x,c⟩ := mem_inter.mp q
    have adj := a.wit.edges g
    have d : Ink H L Q e.1 := by_contra fun r =>
      out (mem_filter.mpr ⟨mem_inter.mpr ⟨p,
        area.closed _ c _ (unseen_of_fresh (a.rest p) r) adj.symm⟩,r⟩)
    obtain ⟨nf,only⟩ := last_neighbour m sel sink (supported a.base a.cur prev d) a.path a.now a.wit (mem_of_mem_erase p)
      (mem_of_mem_erase x) (a.rest x) no adj
    have bk : e.1 ∈ bank G s b C :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨a.rest p,nf⟩,e.2,c,adj⟩
    have ok : e.1 ∈ disputed G s b H C L E (insert i Q) := by
      refine mem_filter.mpr ⟨bk,i,mem_insert_self ..,mem_of_mem_erase p,
        e.2,c,adj,mem_of_mem_erase x,?_⟩
      rcases d with old|⟨j,l,h⟩
      · exact .inl old
      exact .inr ⟨j,mem_insert_of_mem l,early l,h,fun r => no (.inr ⟨j,l,r⟩)⟩
    refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨ok,?_⟩,
      fun t => no ((mem_filter.mp t).2 _ (a.rest x) adj)⟩,only⟩
    intro w t e'
    by_cases j : Ink H L Q w
    · exact j.mono (subset_insert ..)
    exact .inr ⟨i,mem_insert_self ..,(only _ t j e') ▸ mem_of_mem_erase x⟩
  have le : (cutEdges J A B).card ≤ (settled G s b H C L E (insert i Q) \ settled G s b H C L E Q).card := by
    apply card_le_card_of_injOn Prod.fst (fun e h => (edge e h).1)
    intro e h p l eq
    obtain ⟨_,b,adj⟩ := mem_cutEdges.mp l
    obtain ⟨q,o⟩ := mem_filter.mp b
    exact Prod.ext eq ((edge e h).2 _ (a.rest (mem_inter.mp q).1) o
      (by rw [show e.1 = p.1 from eq]; exact a.wit.edges adj))
  rw [card_sdiff_of_subset (settled_mono (subset_insert ..))] at le
  have := card_le_card (settled_mono (E := E) (H := H) (L := L) (G := G) (s := s) (b := b)
    (C := C) (subset_insert i Q))
  change (settled G s b H C L E Q).card + (cutEdges J A B).card ≤ _
  omega

theorem Entry.growth {E : Finset V} (early : Q ⊆ E) (eq : T = L i)
    (prev : ∀ j ∈ Q, P.Chosen G r K s b H C L j)
    (area : Region G (s b) H C) (fresh : i ∉ Q) (cost : Price J T n) :
    (settled G s b H C L E Q).card + n ≤ (settled G s b H C L E (insert i Q)).card := by
  obtain ⟨bs,non,left,step⟩ := a.growth_cut m sel sink early eq prev area fresh
  exact (Nat.add_le_add_left (a.crossing_bound m cost bs non left) _).trans step

#print axioms Entry.growth
end ThreeEdges.Support.Policy
