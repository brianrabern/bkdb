import TransportFamily

/-! # A numerical obstruction to a failed repair -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {n k l : ℕ}
    (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (cur : (P.chosen G r).current K s)

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
private theorem alone (a : PrivateMark G T D A B v) (sub : D ⊆ T) :
    v ∈ D ∧ v ∉ A ∧ v ∉ B := by
  have conn : ConnOn G {v} := by
    intro u k w h
    rw [mem_singleton.mp k,mem_singleton.mp h]
  obtain ⟨x,y⟩ := a.2 {v} (singleton_subset_iff.mpr (sub a.1)) conn (mem_singleton_self _)
  exact ⟨a.1,disjoint_singleton_left.mp x,disjoint_singleton_left.mp y⟩

theorem Recorded.subset_fixed (a : P.Recorded G r K s b D n)
    (sel : P.Selected G r K) (m : Reverse.Minimum G) (sink : Sink (P.Move G r K b) s) :
    D ⊆ fixed G s b := by
  obtain ⟨t,h,_,_,_,_,rfl,_⟩ := a
  exact inter_subset_right.trans (fixed_eq m sel sink h).le

/-- The three necessary inequalities can be tested at any one
position, even one where all three cores are blocked. -/
def FeasibleTriple (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (D A B : Finset V) (n k l : ℕ) : Prop :=
  let h := fun Z => (Z ∩ P.holes G r K s b).card
  12 ≤ n + k + 2 * h D + 2 * h A + h B ∧
  12 ≤ n + l + 2 * h D + 2 * h B + h A ∧
  16 ≤ n + k + l + 3 * h D + 2 * h A + 2 * h B

include m sel sink cur in
theorem Recorded.triple (d : P.Recorded G r K s b D n)
    (a : P.Recorded G r K s b A k) (c : P.Recorded G r K s b B l)
    (tr : PrivateTriple G (fixed G s b) D A B) :
    P.FeasibleTriple G r K s b D A B n k l := by
  obtain ⟨da,db,_,⟨u,_,_,du,_⟩,⟨v,av⟩,w,bw⟩ := tr
  obtain ⟨ud,ua,ub⟩ := alone du (d.subset_fixed sel m sink)
  obtain ⟨va,vd,vb⟩ := alone av (a.subset_fixed sel m sink)
  obtain ⟨wb,wd,wa⟩ := alone bw (c.subset_fixed sel m sink)
  have x := not_disjoint_iff_nonempty_inter.mp da
  have y := not_disjoint_iff_nonempty_inter.mp db
  unfold FeasibleTriple
  dsimp only
  refine ⟨?_,?_,?_⟩
  · by_contra! low
    have sub := d.closure m sel sink cur a c x (fun h => ua (h ud))
      (fun h => vd (h va)) (by rwa [inter_comm]) (by omega)
    exact wa ((mem_union.mp (sub wb)).resolve_left wd)
  · by_contra! low
    have sub := d.closure m sel sink cur c a y (fun h => ub (h ud))
      (fun h => wd (h wb)) (by rwa [inter_comm]) (by omega)
    exact vb ((mem_union.mp (sub va)).resolve_left vd)
  let Y := fun i : Bool => if i then A else B
  let e := fun i : Bool => if i then k else l
  have many := d.family m sel sink cur (L := {true,false}) Y e
    (fun i _ => by cases i; exact c; exact a)
    (fun i _ => by cases i; exact y; exact x)
    (fun i _ => by cases i; exact fun h => ub (h ud); exact fun h => ua (h ud))
    (fun i _ => by
      cases i
      · exact ⟨w,wb,wd,fun j _ ne => by cases j; exact (ne rfl).elim; exact wa⟩
      exact ⟨v,va,vd,fun j _ ne => by cases j; exact vb; exact (ne rfl).elim⟩)
  simp [Y,e] at many
  omega

include m sel sink in
/-- Different triples may use different reference positions.
Only the numerical tests and the supply of offers are required. -/
theorem colour_by_transport
    (order : ∀ U : Finset (Finset V), (∀ D ∈ U, P.InCatalogue G r K s b D) →
      U.Nonempty → ∃ D ∈ U, P.CanExtend G r K s b U D ∧
        ∀ A ∈ U.erase D, ∀ B ∈ U.erase D, A ≠ B → ¬ Disjoint D A → ¬ Disjoint D B →
          ∃ t n k l, ReflTransGen (P.Move G r K b) s t ∧ (P.chosen G r).current K t ∧
            P.Recorded G r K t b D n ∧ P.Recorded G r K t b A k ∧ P.Recorded G r K t b B l ∧
            ¬ P.FeasibleTriple G r K t b D A B n k l) :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧ ColOn G (t b) 4 := by
  apply colour_by_removal m sel sink
  intro U cat pos
  obtain ⟨D,h,can,test⟩ := order U cat pos
  refine ⟨D,h,can,?_⟩
  intro A ka B kb tr
  obtain ⟨t,n,k,l,path,now,d,a,c,no⟩ := test A ka B kb tr.2.2.1 tr.1 tr.2.1
  rw [← fixed_eq m sel sink path] at tr
  exact no (d.triple m sel (sink_again sink path) now a c tr)

#print axioms Recorded.triple
#print axioms colour_by_transport
end ThreeEdges.Support.Policy
