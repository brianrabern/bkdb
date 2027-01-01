import TransportCore

/-! # Compare an entire family at a single reference position -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {ι : Type} [DecidableEq ι] {L : Finset ι} {n k l : ℕ}
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (cur : (P.chosen G r).current K s)

theorem Cohesive.family (d : P.Cohesive G r K s b D n) (Y : ι → Finset V) (h : ι → ℕ)
    (members : ∀ i ∈ L, P.Cohesive G r K s b (Y i) (h i))
    (meet : ∀ i ∈ L, (D ∩ Y i).Nonempty) (off : ∀ i ∈ L, ¬ D ⊆ Y i)
    (priv : ∀ i ∈ L, ∃ v ∈ Y i, v ∉ D ∧ ∀ j ∈ L, j ≠ i → v ∉ Y j) :
    P.Guard G r K s b (D ∪ L.biUnion Y) ∧
    exits G s b (D ∪ L.biUnion Y) (D ∪ L.biUnion Y) + 8 * L.card ≤
      exits G s b D D + ∑ i ∈ L, (exits G s b (Y i) (Y i) + n + h i) := by
  induction L using Finset.induction_on with
  | empty => simpa using d.toGuard
  | @insert i L fresh ih =>
    have keep (j) (k : j ∈ L) : j ∈ insert i L := mem_insert_of_mem k
    obtain ⟨g,pay⟩ := ih (fun j k => members j (keep j k)) (fun j k => meet j (keep j k))
      (fun j k => off j (keep j k)) (fun j k => by
        obtain ⟨v,u,l,p⟩ := priv j (keep j k)
        exact ⟨v,u,l,fun a t => p a (keep a t)⟩)
    have a := members i (mem_insert_self ..)
    have new : ¬ Y i ⊆ D ∪ L.biUnion Y := by
      obtain ⟨v,u,l,p⟩ := priv i (mem_insert_self ..)
      intro sub
      obtain ⟨j,k,z⟩ := mem_biUnion.mp ((mem_union.mp (sub u)).resolve_left l)
      exact p j (keep j k) (fun e => fresh (e ▸ k)) z
    have cost := d.attach a g subset_union_left (meet i (mem_insert_self ..))
      (off i (mem_insert_self ..)) new
    rw [biUnion_insert,union_comm (Y i),← union_assoc,card_insert_of_notMem fresh,sum_insert fresh]
    exact ⟨g.union a.toGuard,by omega⟩

include m sel sink cur

/-- The centre can be prescribed. Keep the exit count and the
fixed part of the resulting union. -/
theorem Cohesive.draw_family (a : P.Cohesive G r K s b A n) (eq : A ∩ fixed G s b = D)
    (Y : ι → Finset V) (e : ι → ℕ)
    (members : ∀ i ∈ L, P.Recorded G r K s b (Y i) (e i))
    (meet : ∀ i ∈ L, (D ∩ Y i).Nonempty) (off : ∀ i ∈ L, ¬ D ⊆ Y i)
    (priv : ∀ i ∈ L, ∃ v ∈ Y i, v ∉ D ∧ ∀ j ∈ L, j ≠ i → v ∉ Y j) :
    let h := fun Z => (Z ∩ P.holes G r K s b).card
    ∃ U, A ⊆ U ∧ P.Guard G r K s b U ∧ U ∩ fixed G s b = D ∪ L.biUnion Y ∧
      exits G s b U U + 8 * L.card ≤ exits G s b A A + ∑ i ∈ L, (e i + n + 2 * h (Y i)) := by
  classical
  intro h
  choose! X chooseX using fun i (k : i ∈ L) => (members i k).draw m sel sink cur
  have overlap (i) (k : i ∈ L) : (A ∩ X i).Nonempty := by
    obtain ⟨v,p⟩ := meet i k
    obtain ⟨l,u⟩ := mem_inter.mp p
    exact ⟨v,mem_inter.mpr ⟨(mem_inter.mp (eq.ge l)).1,
      (mem_inter.mp ((chooseX i k).1.ge u)).1⟩⟩
  have out (i) (k : i ∈ L) : ¬ A ⊆ X i := fun sub =>
    off i k (eq.ge.trans ((inter_subset_inter_right sub).trans (chooseX i k).1.le))
  have pr (i) (k : i ∈ L) : ∃ v ∈ X i, v ∉ A ∧ ∀ j ∈ L, j ≠ i → v ∉ X j := by
    obtain ⟨v,p,t,z⟩ := priv i k
    obtain ⟨u,f⟩ := mem_inter.mp ((chooseX i k).1.ge p)
    exact ⟨v,u,fun l => t (eq.le (mem_inter.mpr ⟨l,f⟩)),fun j l ne w =>
      z j l ne ((chooseX j l).1.le (mem_inter.mpr ⟨w,f⟩))⟩
  obtain ⟨guard,bound⟩ := a.family X (fun i => h (Y i)) (fun i k => (chooseX i k).2.1)
    overlap out pr
  refine ⟨_,subset_union_left,guard,?_,bound.trans ?_⟩
  · rw [union_inter_distrib_right,eq]
    congr 1
    ext v
    constructor
    · intro k
      obtain ⟨u,f⟩ := mem_inter.mp k
      obtain ⟨i,l,w⟩ := mem_biUnion.mp u
      exact mem_biUnion.mpr ⟨i,l,(chooseX i l).1.le (mem_inter.mpr ⟨w,f⟩)⟩
    intro k
    obtain ⟨i,l,w⟩ := mem_biUnion.mp k
    obtain ⟨u,f⟩ := mem_inter.mp ((chooseX i l).1.ge w)
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,l,u⟩,f⟩
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i k
  rw [(chooseX i k).2.2]
  dsimp [h]
  omega

/-- Intrinsic exit counts and hole counts at just one position suffice.
The witnesses being compared may occur at unrelated positions of the sink. -/
theorem Recorded.family (d : P.Recorded G r K s b D n) (Y : ι → Finset V) (e : ι → ℕ)
    (members : ∀ i ∈ L, P.Recorded G r K s b (Y i) (e i))
    (meet : ∀ i ∈ L, (D ∩ Y i).Nonempty) (off : ∀ i ∈ L, ¬ D ⊆ Y i)
    (priv : ∀ i ∈ L, ∃ v ∈ Y i, v ∉ D ∧ ∀ j ∈ L, j ≠ i → v ∉ Y j) :
    let h := fun Z => (Z ∩ P.holes G r K s b).card
    8 * L.card ≤ n + h D + ∑ i ∈ L, (e i + h D + 2 * h (Y i)) := by
  classical
  intro h
  obtain ⟨A,eq,a,count⟩ := d.draw m sel sink cur
  obtain ⟨U,_,_,_,cost⟩ := a.draw_family m sel sink cur eq Y e members meet off priv
  rw [count] at cost
  exact (Nat.le_add_left _ _).trans cost

/-- If the first two shadows close, any third meeting them is trapped.
It suffices to test intersection and containment on the fixed parts. -/
theorem Recorded.closure (d : P.Recorded G r K s b D n)
    (a : P.Recorded G r K s b A k) (c : P.Recorded G r K s b C l)
    (hit : (D ∩ A).Nonempty) (da : ¬ D ⊆ A) (ad : ¬ A ⊆ D)
    (touch : (C ∩ D).Nonempty)
    (small : n + k + 2 * (D ∩ P.holes G r K s b).card +
      2 * (A ∩ P.holes G r K s b).card + (C ∩ P.holes G r K s b).card ≤ 11) :
    C ⊆ D ∪ A := by
  obtain ⟨X,dx,g,x⟩ := d.draw m sel sink cur
  obtain ⟨Y,ay,f,y⟩ := a.draw m sel sink cur
  obtain ⟨Z,cz,j,_⟩ := c.draw m sel sink cur
  obtain ⟨v,p⟩ := hit
  obtain ⟨vd,va⟩ := mem_inter.mp p
  obtain ⟨w,u⟩ := touch
  obtain ⟨wc,wd⟩ := mem_inter.mp u
  have xy : (X ∩ Y).Nonempty := ⟨v,mem_inter.mpr
    ⟨(mem_inter.mp (dx.ge vd)).1,(mem_inter.mp (ay.ge va)).1⟩⟩
  have zx : (Z ∩ (X ∪ Y)).Nonempty := ⟨w,mem_inter.mpr
    ⟨(mem_inter.mp (cz.ge wc)).1,mem_union_left _ (mem_inter.mp (dx.ge wd)).1⟩⟩
  have sub := g.closed_pair f xy
    (fun h => da (dx.ge.trans ((inter_subset_inter_right h).trans ay.le)))
    (fun h => ad (ay.ge.trans ((inter_subset_inter_right h).trans dx.le))) j zx (by omega)
  rw [← cz,← dx,← ay,← union_inter_distrib_right]
  exact inter_subset_inter_right sub

#print axioms Recorded.family
#print axioms Recorded.closure
end ThreeEdges.Support.Policy
