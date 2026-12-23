import Direct
import NoSecondFive
import LargeFive

/-! # A closed label cannot have one mobile occupant and two away

If only one occupant can move, both ends of an exchange have five
contacts on that side. On the unchanged side they consequently see
four-cliques. A third mobile member of the six would meet both
four-cliques or give a forbidden five through a tip.
-/

namespace ThreeEdges.Support
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X F : Finset V} {v w z : V}

/-- The other side can change in an exchange. X stays fixed. -/
def Tight (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) :=
  ∃ Y, Primary G X Y ∧ Hole X Y v ∧ 5 ≤ degIn G Y v

namespace Tight
variable (m : Reverse.Minimum G)
include m

theorem four (a : Tight G X v) : G.IsNClique 4 (anchors G X v) := by
  obtain ⟨Y,h,hole,d⟩ := a
  have sum := (degIn_le_degree (G := G) (X ∪ Y) v).trans (m.degree_le v)
  rw [degIn_union h.disj] at sum
  have := h.hole_lower hole
  exact h.hole_four (m.degree_le v) hole (by omega)

theorem same (a : Tight G X v) (b : Tight G X w) (hz : z ∈ X)
    (vz : G.Adj v z) (wz : G.Adj w z) : anchors G X w = anchors G X v := by
  have q := a.four m
  obtain ⟨Y,h,hole,_⟩ := a
  obtain ⟨K,u,small⟩ := h.four_ordinary hole (m.degree_le v) q.card_eq
  have five := q.insert (fun _ hv => (mem_anchors.mp hv).2)
  have eq := u.only _ (insert_subset_insert v (show anchors G X v ⊆ X from filter_subset ..)) five
  have key : K.erase v = anchors G X v := by rw [← eq,erase_insert (by simp)]
  rw [← key]
  apply h.nonoverlap hole m.degree_le u (.inl small) (filter_subset ..) (b.four m)
  rw [key]
  exact not_disjoint_iff.mpr ⟨z,mem_anchors.mpr ⟨hz,wz⟩,mem_anchors.mpr ⟨hz,vz⟩⟩

/-- If z misses p, the remaining four are a core with tips z and p.
A second five through z and a core member is impossible. -/
private theorem tip {p : V} (five : G.IsNClique 5 F) (dis : Disjoint F X)
    (hz : z ∈ X) (hp : p ∈ F) (near : ∀ u ∈ F.erase p, G.Adj z u)
    (miss : ¬ G.Adj z p) (hv : v ∈ F.erase p) (a : Tight G X v) : False := by
  have core : G.IsNClique 4 (F.erase p) :=
    ⟨fun _ h _ k => five.isClique (mem_of_mem_erase h) (mem_of_mem_erase k),by rw [card_erase_of_mem hp,five.card_eq]⟩
  have out : Disjoint ((anchors G X v).erase z) (F.erase p ∪ {z,p}) := by
    apply Finset.disjoint_left.mpr
    intro u hu h
    obtain ⟨ne,mem⟩ := mem_erase.mp hu
    have no := disjoint_right.mp dis (mem_anchors.mp mem).1
    rcases mem_union.mp h with h | h
    · exact no (mem_of_mem_erase h)
    rcases mem_insert.mp h with e | e
    · exact ne e
    exact no ((mem_singleton.mp e).symm ▸ hp)
  apply Tips.no_second_five m (b := z) (w := p) core (fun e => Finset.disjoint_left.mp dis hp (e ▸ hz)) miss near
    (fun u hu => five.isClique hp (mem_of_mem_erase hu) (mem_erase.mp hu).1.symm) hv out
  rw [insert_erase (mem_anchors.mpr ⟨hz,(near v hv).symm⟩)]
  exact (a.four m).insert (fun _ h => (mem_anchors.mp h).2)

/-- The third member cannot see four vertices of the exchange five. -/
theorem no_third (five : G.IsNClique 5 F) (dis : Disjoint F X) (hz : z ∈ X)
    (hv : v ∈ F) (hw : w ∈ F) (ne : v ≠ w) (a : Tight G X v) (b : Tight G X w) :
    degIn G F z < 4 := by
  by_contra! many
  by_cases full : ∀ u ∈ F, G.Adj z u
  · have same := a.same m b hz (full v hv).symm (full w hw).symm
    have six := five.insert full
    have q := (a.four m).insert (fun _ h => (mem_anchors.mp h).2)
    have other : G.IsNClique 6 (insert w (insert v (anchors G X v))) := by
      apply q.insert
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact five.isClique hw hv ne.symm
      rw [← same] at hu
      exact (mem_anchors.mp hu).2
    have eq : insert z F ∩ insert w (insert v (anchors G X v)) = {z,w,v} := by
      ext u
      have zv : z ∈ anchors G X v := mem_anchors.mpr ⟨hz,(full v hv).symm⟩
      have no : u ∈ F → u ∉ anchors G X v :=
        fun h h' => disjoint_left.mp dis h (mem_anchors.mp h').1
      simp only [mem_inter,mem_insert,mem_singleton]
      grind
    have three : (insert z F ∩ insert w (insert v (anchors G X v))).card = 3 := by
      rw [eq]
      simp [(full w hw).ne,(full v hv).ne,ne.symm]
    have cap := Tips.union_eight m six other three.ge
    have count := card_union_add_card_inter (insert z F) (insert w (insert v (anchors G X v)))
    rw [three,six.card_eq,other.card_eq] at count
    omega
  push Not at full
  obtain ⟨p,hp,miss⟩ := full
  have sub : anchors G F z ⊆ F.erase p := by
    intro u hu
    obtain ⟨f,e⟩ := mem_anchors.mp hu
    exact mem_erase.mpr ⟨fun eq => miss (eq ▸ e),f⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem hp,five.card_eq]; exact many)
  have near : ∀ u ∈ F.erase p, G.Adj z u := by
    rw [← eq]
    exact fun _ h => (mem_anchors.mp h).2
  by_cases e : v = p
  · exact tip m five dis hz hp near miss (mem_erase.mpr ⟨e ▸ ne.symm,hw⟩) b
  exact tip m five dis hz hp near miss (mem_erase.mpr ⟨e,hv⟩) a

#print axioms no_third
end Tight
end ThreeEdges.Support
