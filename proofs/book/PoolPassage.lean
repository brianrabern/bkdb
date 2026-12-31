import RivalPassage

/-! # One exterior component must serve the entire spare pool -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open ThreeEdges.Boundary.Links
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    {Y W D A C : Finset V} {w i j z : V}

variable (o : P.Offer G r K s b w W) (m : Reverse.Minimum G)
    (sel : P.Selected G r K) (p : P.BestPaint G r K s b Y)
    (blank : o.high ∈ s b \ Y)

variable (sink : Sink (P.Move G r K b) s)
    {H : SimpleGraph V} [DecidableRel H.Adj] {U S : Finset V}
include o m sel sink

/-- If the erased piece meets all surviving old exits, every spare
has a private fixed contact in one common component outside W. -/
theorem common_exterior (le : H ≤ G) (sy : S ⊆ (s b).erase o.high)
    (paint : ColOn H S 4) (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn H S z ≤ 4)
    (conn : ConnOn H D) (ne : D.Nonempty)
    (all : ∀ i ∈ o.pool, Blocked H S D i)
    (closed : ∀ y ∈ S \ D, ∀ z ∈ S \ D, H.Adj y z → (y,z) ∉ exitSet G s b W) :
    ∃ U, Component H (S \ D) U ∧ Disjoint U W ∧
      (∀ i ∈ o.pool, ∃ z ∈ U, z ∈ fixed G s b \ W ∧ G.Adj i z) ∧
      ∃ u ∈ U, Release G (s b) u := by
  let R := S \ D
  have rs : R ⊆ (s b).erase o.high := sdiff_subset.trans sy
  have here : R ⊆ s b := rs.trans (erase_subset ..)
  have separate (i) (hi : i ∈ o.pool) (U) (u : Component H R U)
      (hit : ∃ z ∈ U, z ∈ fixed G s b \ W ∧ G.Adj i z) : Disjoint U W := by
    by_contra n
    obtain ⟨y,l,z,k,e,t⟩ := (o.sibling i hi).path_exit m sel sink le (u.sub.trans here)
      u.conn (not_disjoint_iff.mp n) hit
    exact closed _ (u.sub l) _ (u.sub k) e t
  obtain ⟨E,pair⟩ := four_neighbours paint sub cap conn ne
  have split (i) (hi : i ∈ o.pool) :
      ∃ U V, Component H R U ∧ Component H R V ∧ E = {U,V} ∧ 4 ≤ degIn H (U ∪ V) i := by
    obtain ⟨d,next⟩ := (o.sibling i hi).move_data m sel
    have ri := (d.enters m next).1
    have small : degIn H R i ≤ 5 := by
      apply le_trans _ ((next.1.1.1 b).1.opposite (m.degree_le _) ri.1 ri.2).1.le
      apply card_le_card
      intro y a
      obtain ⟨r',g⟩ := mem_anchors.mp a
      refine mem_anchors.mpr ⟨?_,le g⟩
      simp only [sibling,exchange,↓reduceIte]
      exact mem_insert_of_mem (rs r')
    rcases pair i (all i hi) small with ⟨U,u,k⟩|⟨U,V,u,v,n,eq,a,j⟩
    · obtain ⟨y,l,z,k',e,t⟩ := (o.sibling i hi).four_exit m sel sink le (u.sub.trans rs) u.conn k
      exact (closed _ (u.sub l) _ (u.sub k') e t).elim
    refine ⟨U,V,u,v,eq,?_⟩
    have dis : Disjoint U V := Finset.disjoint_left.mpr fun _ l g => n (u.unique v l g)
    rw [degIn_union dis,a]
    omega
  obtain ⟨U,Z,u,q,eq,four⟩ := split w o.spare
  have both := (union_subset u.sub q.sub).trans rs
  have every (i) (hi : i ∈ o.pool) : 4 ≤ degIn H (U ∪ Z) i := by
    obtain ⟨L,M,_,_,t,l⟩ := split i hi
    have r' : U ∪ Z = L ∪ M := by
      have k := congrArg (fun Q : Finset (Finset V) => Q.biUnion id) (show ({U,Z} : Finset (Finset V)) = {L,M} from eq.symm.trans t)
      simpa using k
    rwa [r']
  have hits (i) (hi : i ∈ o.pool) := ((o.sibling i hi).four_hits m sel sink le both (every i hi)).2
  have good : ∃ L, Component H R L ∧ Disjoint L W ∧
      ∀ i ∈ o.pool, ∃ z ∈ L, z ∈ fixed G s b \ W ∧ G.Adj i z := by
    obtain ⟨y,k,yw⟩ := (o.four_hits m sel sink le both four).1
    rcases mem_union.mp k with l|l
    · have get (i) (hi : i ∈ o.pool) : ∃ z ∈ Z, z ∈ fixed G s b \ W ∧ G.Adj i z := by
        obtain ⟨z,g,f,e⟩ := hits i hi
        exact ⟨z,(mem_union.mp g).resolve_left fun a => Finset.disjoint_left.mp
          (separate i hi U u ⟨z,a,f,e⟩) l yw,f,e⟩
      exact ⟨Z,q,separate w o.spare Z q (get w o.spare),get⟩
    have get (i) (hi : i ∈ o.pool) : ∃ z ∈ U, z ∈ fixed G s b \ W ∧ G.Adj i z := by
      obtain ⟨z,g,f,e⟩ := hits i hi
      exact ⟨z,(mem_union.mp g).resolve_right fun a => Finset.disjoint_left.mp
        (separate i hi Z q ⟨z,a,f,e⟩) l yw,f,e⟩
    exact ⟨U,u,separate w o.spare U u (get w o.spare),get⟩
  obtain ⟨L,f,dis,get⟩ := good
  refine ⟨L,f,dis,get,?_⟩
  by_contra! n
  have fix : L ⊆ fixed G s b := fun z l => mem_filter.mpr ⟨here (f.sub l),n _ l⟩
  have path : ConnOn G L := by
    intro x h y k
    have v := f.conn x h y k
    clear k
    induction v with
    | refl => exact .refl
    | tail _ d ih => exact ih.tail ⟨le d.1,d.2⟩
  have size := o.size
  have num := o.ready.size
  obtain ⟨i,a,j,b',diff⟩ := one_lt_card.mp (show 1 < o.pool.card by omega)
  obtain ⟨z,l,g,e⟩ := get i a
  obtain ⟨y,t,h,d⟩ := get j b'
  exact diff ((o.sibling i a).private_component m sel sink (o.sibling j b') fix path
    l (mem_sdiff.mp g).2 e t (mem_sdiff.mp h).2 d)

#print axioms common_exterior
end ThreeEdges.Support.Policy.Offer
