import TransportMap
import HoleReset
import CriticalLists

/-! # Trim the fixed set once for the entire sink -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c : V → ℕ}

/-- Each fixed vertex retained occurs in a witness somewhere in the sink. -/
structure Trim (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (D : Finset V) : Prop where
  sub : D ⊆ fixed G s b
  used : ∀ z ∈ D, ∃ t, ReflTransGen (P.Move G r K b) s t ∧
    ∃ J W, Witness G (t b) J W ∧ W ∩ fixed G t b ⊆ D ∧ z ∈ W

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (cur : (P.chosen G r).current K s) (h : P.Trim G r K s b D)

theorem Trim.along
    (same : fixed G t b = fixed G s b) (back : ReflTransGen (P.Move G r K b) t s)
    (a : P.Trim G r K s b D) : P.Trim G r K t b D := by
  refine ⟨a.sub.trans same.ge,fun z k => ?_⟩
  obtain ⟨u,p,w⟩ := a.used z k
  exact ⟨u,back.trans p,w⟩

include m sel sink cur h
/-- A pendant tree discarded by one witness can never supply even
one fixed vertex to another witness, at any position. -/
theorem Trim.closed (j : Witness G (s b) J W) (vz : v ∈ W) (vf : v ∈ fixed G s b)
    (zd : z ∈ slice G s b D) (e : G.Adj v z) : z ∈ W := by
  rcases mem_union.mp zd with l|k
  · obtain ⟨zs,n⟩ := mem_sdiff.mp l
    exact release_closed m cur j vz vf (by_contra fun a => n (mem_filter.mpr ⟨zs,a⟩)) e
  by_contra out
  obtain ⟨_,_,C,g,zc,only⟩ := pendant_of_missed m cur.1.1.1 j vz vf (mem_filter.mp (h.sub k)).1 e out
  obtain ⟨sub,tree,cl⟩ := mem_counted.mp g
  have cf : C ⊆ fixed G s b := by
    intro u uc
    refine mem_filter.mpr ⟨mem_of_mem_erase (sub uc),fun ru => ?_⟩
    obtain ⟨l,lc,vl,ne⟩ := double_contact m (cur.1.1.1 b).1 (j.sub vz) ru g uc z
    exact ne (only l lc vl)
  obtain ⟨t,path,F,T,f,_,zt⟩ := h.used z k
  have now := (lift_path cur path).choose
  have ct := cf.trans (fixed_eq m sel sink path).ge
  have old := fixed_trace m sel (sink _ path) vf (fun hv => notMem_erase v _ (sub hv)) cf cl
  by_cases vt : v ∈ T
  · have a : C ∈ counted G ((t b).erase v) := mem_counted.mpr
      ⟨fun u hu => mem_erase.mpr ⟨(mem_erase.mp (sub hu)).1,(mem_filter.mp (ct hu)).1⟩,tree,old⟩
    exact disjoint_left.mp (f.remainder (now.1.1.1 b).1 (m.degree_le _) vt a)
      zc (mem_erase.mpr ⟨e.ne.symm,zt⟩)
  have inc := conn_in_closed f.critical.connected f.edges
    (show T ⊆ (t b).erase v from fun u hu =>
      mem_erase.mpr ⟨fun eq => vt (eq ▸ hu),f.sub hu⟩) old (not_disjoint_iff.mpr ⟨z,zc,zt⟩)
  have lt := (tree.sparse inc ⟨z,zt⟩).1
  have le : 4 * T.card ≤ incidences G T := by
    calc
      _ = ∑ _x ∈ T, 4 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun _ a => f.lower a
  omega

/-- Inside the trimmed graph a hole means degree three, everything
else on the fixed side has degree four. -/
theorem Trim.degree (vz : v ∈ D) :
    degIn G (slice G s b D) v + (if v ∈ P.holes G r K s b then 1 else 0) = 4 := by
  obtain ⟨t,path,F,T,f,part,vt⟩ := h.used v vz
  let _ := Classical.decRel F.Adj
  have same := fixed_eq m sel sink path
  have ft := same.ge (h.sub vz)
  have now := (lift_path cur path).choose
  have st := sink_again sink path
  have ht := h.along same (sink _ path)
  have seen : Seen G (t b) v := ⟨F,T,f,vt⟩
  have full : v ∉ P.holes G r K t b := by
    intro a
    obtain ⟨_,u,q,lt⟩ := mem_filter.mp a
    exact (seen_top m sel st q ft seen).not_gt lt
  have inside : T ⊆ slice G t b D := fun y k => by
    by_cases yf : y ∈ fixed G t b
    · exact mem_union_right _ (part (mem_inter.mpr ⟨k,yf⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨f.sub k,yf⟩)
  have four : degIn G (slice G t b D) v = 4 := by
    obtain ⟨a,l⟩ := fixed_low m now.1.1.1 f vt ft
    rw [← a,degIn,degIn,l]
    apply congrArg card
    refine Subset.antisymm ?_ (filter_subset_filter _ inside)
    intro y k
    obtain ⟨yh,vy⟩ := mem_anchors.mp k
    exact mem_anchors.mpr ⟨ht.closed m sel st now f vt ft yh vy,vy⟩
  have split (a : Sides V) (k : D ⊆ fixed G a b) :
      degIn G (slice G a b D) v + degIn G (fixed G a b \ D) v = degIn G (a b) v := by
    have eq : slice G a b D ∪ (fixed G a b \ D) = a b := by
      rw [slice,union_assoc,union_sdiff_of_subset k,sdiff_union_of_subset (show fixed G a b ⊆ a b from filter_subset ..)]
    have dis : Disjoint (slice G a b D) (fixed G a b \ D) :=
      disjoint_union_left.mpr ⟨disjoint_sdiff.symm.mono_right sdiff_subset,disjoint_sdiff⟩
    rw [← degIn_union dis,eq]
  have a := split s h.sub
  have l := split t ht.sub
  rw [same] at l
  have eq := degree_plus_hole m sel sink path (h.sub vz)
  rw [ite_eq_right full] at eq
  omega

#print axioms Trim.closed
#print axioms Trim.degree
end ThreeEdges.Support.Policy
