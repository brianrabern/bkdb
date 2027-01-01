import TransportTrap

/-! # Two exits must remain unless the other witnesses cover all spares -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V}

variable {ι : Type} [DecidableEq ι] {L : Finset ι} {n k : ℕ}
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (cur : (P.chosen G r).current K s)
include m sel sink cur

theorem live_guard (j : Witness G (s b) J W) :
    P.Cohesive G r K s b W 0 ∧ W ∩ P.holes G r K s b = ∅ := by
  have empty : W ∩ P.holes G r K s b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v k
    obtain ⟨w,h⟩ := mem_inter.mp k
    obtain ⟨f,_,path,gt⟩ := mem_hole_iff.mp h
    exact gt.not_ge (seen_top m sel sink path f ⟨J,W,j,w⟩)
  obtain ⟨p,q⟩ := sink_projection m sel sink (.refl (a := s))
  have a : Base G (s b) (· ∈ W) := fun _ h => ⟨J,W,j,h,fun _ k => k⟩
  have c := q.cohesive m sel sink .refl cur a j.sub (witness_linked j)
  rw [q.identifies m sel sink .refl cur cur j j rfl,empty,card_empty] at c
  exact ⟨c,empty⟩

/-- At a minimum, every set of offers on W leaves two exits
in reserve, unless the attached fixed parts cover the entire
set of spares. The covering vertices are distinct old holes. -/
theorem reserve (least : P.LeastSupports G r K s b)
    (j : Witness G (s b) J W) (bad : MinimalBad G W) (eq : W ∩ fixed G s b = D)
    (offers : ∀ i ∈ Q, Nonempty (P.Offer G r K s b i W))
    (Y : ι → Finset V) (e : ι → ℕ)
    (members : ∀ i ∈ L, P.Recorded G r K s b (Y i) (e i))
    (meet : ∀ i ∈ L, (D ∩ Y i).Nonempty) (off : ∀ i ∈ L, ¬ D ⊆ Y i)
    (priv : ∀ i ∈ L, ∃ v ∈ Y i, v ∉ D ∧ ∀ j ∈ L, j ≠ i → v ∉ Y j) :
    2 + 8 * L.card ≤ exits G s b W W + ∑ i ∈ L, (e i + 2 * (Y i ∩ P.holes G r K s b).card) ∨
      (Q.card ≤ (L.biUnion Y ∩ P.holes G r K s b).card ∧
       ∀ i ∈ Q, ∃ z ∈ L.biUnion Y ∩ P.holes G r K s b,
         ∀ t, ReflTransGen (P.Move G r K b) s t → Seen G (t b) z → i ∈ t b) := by
  obtain ⟨a,empty⟩ := live_guard m sel sink cur j
  obtain ⟨U,sub,g,fixedPart,le⟩ := a.draw_family m sel sink cur eq Y e members meet off priv
  simp only [Nat.add_zero] at le
  by_cases ex : 2 ≤ exits G s b U U
  · exact .inl ((Nat.add_le_add_right ex _).trans le)
  have contain : U ∩ P.holes G r K s b ⊆ L.biUnion Y ∩ P.holes G r K s b := by
    intro z h
    obtain ⟨u,k⟩ := mem_inter.mp h
    have c := fixedPart.le (mem_inter.mpr ⟨u,(mem_hole_iff.mp k).1⟩)
    refine mem_inter.mpr ⟨(mem_union.mp c).resolve_left (fun d => ?_),k⟩
    have inW := (mem_inter.mp (eq.ge d)).1
    exact notMem_empty _ (empty.le (mem_inter.mpr ⟨inW,k⟩))
  have cost := g.holes_or_exits m sel sink least (Q := Q)
    (fun i k => ⟨W,sub,bad,offers i k⟩)
  refine .inr ⟨(cost.resolve_left ex).trans (card_le_card contain),?_⟩
  intro i k
  obtain ⟨o⟩ := offers i k
  obtain ⟨z,h,_,force⟩ := o.forced_hole m sel sink least bad g sub (lt_of_not_ge ex)
  exact ⟨z,contain h,force⟩

/-- A witness drawn from any other position that omits a single
offered spare must meet the stronger bound. -/
theorem Offer.ten (o : P.Offer G r K s b i W)
    (least : P.LeastSupports G r K s b) (bad : MinimalBad G W)
    (path : ReflTransGen (P.Move G r K b) s t) (now : (P.chosen G r).current K t)
    (j : Witness G (t b) J T) (miss : i ∉ t b)
    (eq : W ∩ fixed G s b = D) (part : T ∩ fixed G t b = A)
    (meet : (D ∩ A).Nonempty) (off : ¬ D ⊆ A) (out : ¬ A ⊆ D) :
    10 ≤ exits G s b W W + exits G t b T T + 2 * (A ∩ P.holes G r K s b).card := by
  have recA : P.Recorded G r K s b A (exits G t b T T) := ⟨t,path,now,J,T,j,part,rfl⟩
  obtain ⟨v,h⟩ := sdiff_nonempty.mpr out
  have bound := reserve m sel sink cur least o.j bad eq (Q := {i})
    (fun w k => by rw [mem_singleton.mp k]; exact ⟨o⟩)
    (L := {()}) (fun _ => A) (fun _ => exits G t b T T)
    (fun _ _ => recA) (fun _ _ => meet) (fun _ _ => off) (fun u _ =>
      ⟨v,(mem_sdiff.mp h).1,(mem_sdiff.mp h).2,fun l _ ne => (ne (Subsingleton.elim l u)).elim⟩)
  rcases bound with le|⟨_,force⟩
  · simp at le
    omega
  obtain ⟨z,hz,f⟩ := force i (mem_singleton_self _)
  have za : z ∈ A := by simpa using (mem_inter.mp hz).1
  exact (miss (f t path ⟨J,T,j,(mem_inter.mp (part.ge za)).1⟩)).elim

#print axioms reserve
#print axioms Offer.ten
end ThreeEdges.Support.Policy
