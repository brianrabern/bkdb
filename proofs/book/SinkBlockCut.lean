import BlockSeparation
import SinkFixedCut
import FixedFour

/-! # Delete a fixed four-clique throughout a closed shuffle -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {D A B Q R Z W F : Finset V} {v w x y z i : V} {c : V → ℕ}

open ThreeEdges.SmallCuts
variable {J : SimpleGraph V} [DecidableRel J.Adj]
    (d : P.Departure G r K s b x w J W) (m : Reverse.Minimum G)
    (next : (P.chosen G r).current K (exchange s b x w)) (sel : P.Selected G r K)
    (size : D.card = 4) (cl : CliqueOn G D)

omit [Fintype V] in
private theorem survives_four {S : Finset V} (h : degIn G S x = 5)
    (few : D.card ≤ 4) : 2*0 < degIn G (S \ D) x := by
  have e := degIn_union (G := G) (disjoint_sdiff (s := S ∩ D) (t := S)) x
  have eq : S \ (S ∩ D) = S \ D := by ext; simp
  rw [union_sdiff_of_subset inter_subset_left,eq] at e
  have l : degIn G (S ∩ D) x ≤ D.card :=
    card_le_card ((filter_subset ..).trans inter_subset_right)
  omega

include m d in
theorem Departure.avoid_block (cn : ConnOn J ((W \ D).erase x)) :
    Together G (((s b).erase x) \ D) x 0 := by
  refine linked_zero cn d.witness.edges ?_ ?_
  · intro v h
    obtain ⟨n,k⟩ := mem_erase.mp h
    obtain ⟨l,o⟩ := mem_sdiff.mp k
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨n,d.witness.sub l⟩,o⟩
  intro v k
  obtain ⟨l,e⟩ := mem_anchors.mp k
  obtain ⟨r,o⟩ := mem_sdiff.mp l
  exact mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr
    ⟨(d.all_contacts m (mem_of_mem_erase r) e).1,o⟩⟩

include m d cl in
theorem Departure.fixed_clique (fix : D ⊆ fixed G s b) (sub : D ⊆ W) :
    D ⊆ lowPart J 4 W ∧ CliqueOn J D := by
  have full (v) (k : v ∈ D) := fixed_low m d.cur.1.1.1 d.witness (sub k) (fix k)
  refine ⟨fun v k => mem_filter.mpr ⟨sub k,(full v k).1⟩,?_⟩
  intro v k u l n
  exact (mem_anchors.mp ((full v k).2.ge (mem_anchors.mpr ⟨sub l,cl v k u l n⟩))).2

include m d size cl in
theorem Departure.avoid_four (fix : D ⊆ fixed G s b) :
    Together G (((s b).erase x) \ D) x 0 := by
  have off : x ∉ D := fun k => (mem_filter.mp (fix k)).2 (d.source m)
  have cn : ConnOn J ((W \ D).erase x) := by
    by_cases dis : Disjoint D W
    · rw [sdiff_eq_self_of_disjoint dis.symm]
      exact d.witness.critical.two_connected.2 _ d.mem
    have sub := four_closed m d.cur d.witness fix size cl dis
    obtain ⟨low,clique⟩ := d.fixed_clique m cl fix sub
    have cap (v) (k : v ∈ W) : degIn J W v ≤ 5 :=
      (card_le_card (d.witness.anchors_le v)).trans
        (d.witness.upper (d.cur.1.1.1 b).1 (m.degree_le _) k)
    exact (LowShore.four_complement d.witness.critical low clique size cap).2 _
      (mem_sdiff.mpr ⟨d.mem,off⟩)
  exact d.avoid_block m cn

include m d next in
theorem Departure.trace_off (few : D.card ≤ 4) (fix : D ⊆ fixed G s b)
    (cn : Together G (((s b).erase x) \ D) x 0) :
    let S := ((s b).erase x) \ D
    s b \ D = insert x S ∧ exchange s b x w b \ D = insert w S ∧
    x ∉ S ∧ w ∉ S ∧ 2*0 < degIn G S x ∧ 2*0 < degIn G S w ∧ Together G S x 0 := by
  intro S
  obtain ⟨out,l,r,_⟩ := d.cut_data m next
  have xs := (d.source m).1
  have xo : x ∉ D := fun k => (mem_filter.mp (fix k)).2 (d.source m)
  have wo : w ∉ D := fun k => d.outside (mem_filter.mp (fix k)).1
  refine ⟨?_,?_,fun h => notMem_erase _ _ (mem_sdiff.mp h).1,
    fun h => out (mem_sdiff.mp h).1,survives_four l few,survives_four r few,cn⟩
  · ext v
    simp only [S,mem_sdiff,mem_erase,mem_insert]
    grind
  ext v
  simp only [S,exchange,↓reduceIte,mem_sdiff,mem_insert]
  grind

/-- A local condition on all departures reachable from one position. -/
def ClearOff (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V)
    (K : Holds V) (b : Bool) (s : Sides V) (D : Finset V) :=
  ∀ t, ReflTransGen (P.Move G r K b) s t →
    ∀ (L : SimpleGraph V) [DecidableRel L.Adj] T y a, P.Departure G r K t b y a L T →
    (P.chosen G r).current K (exchange t b y a) → D ⊆ fixed G t b →
    Together G (((t b).erase y) \ D) y 0

include m sel in
theorem walk_off (few : D.card ≤ 4) (path : ReflTransGen (P.Move G r K b) s t)
    (fix : D ⊆ fixed G t b) (rule : P.ClearOff G r K b s D) :
    ReflTransGen (SmallCuts.Step G 0) (s b \ D) (t b \ D) := by
  induction path with
  | refl => exact .refl
  | @tail u v path e ih =>
    have old := fix.trans (fixed_sub m sel (.single e))
    apply (ih old).tail
    obtain ⟨L,dec,T,y,a,g,rfl,n⟩ := e
    exact ⟨_,_,_,g.trace_off m n few old (rule u path L T y a g n old)⟩

include d m next sel in
theorem Departure.together_off (sink : Sink (P.Move G r K b) s)
    (few : D.card ≤ 4) (fix : D ⊆ fixed G s b) (rule : P.ClearOff G r K b s D) :
    Together G (((s b).erase x) \ D) w 0 := by
  have move : P.Move G r K b s (exchange s b x w) := ⟨J,_,W,x,w,d,rfl,next⟩
  have path := walk_off m sel few (sink _ (.single move)) fix
    (fun u p => rule u ((ReflTransGen.single move).trans p))
  obtain ⟨a,t,o,n,l,r,p⟩ := d.trace_off m next few fix (rule s .refl J W x w d next fix)
  rw [a,t] at path
  exact SmallCuts.recurrent o n l r p path

include d m next sel size cl in
theorem Departure.together_off_four (sink : Sink (P.Move G r K b) s)
    (fix : D ⊆ fixed G s b) :
    Together G (((s b).erase x) \ D) w 0 := by
  apply d.together_off m next sel sink size.le fix
  intro t _ L dec T y a g _ old
  exact g.avoid_four m size cl old

#print axioms Departure.together_off_four
end ThreeEdges.Support.Policy
