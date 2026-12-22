import FullOne
import AttachSlots

/-! # X §§2 and 5. Intergroup edges when single contact is not assumed -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q C : Finset V} {P : Finset (Finset V)} {v w : V}

structure FourCliques (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) : Prop extends StaticCore G S P where
  clique : ∀ Q ∈ P, CliqueOn G Q
  four : ∀ Q ∈ P, Q.card = 4

def attached (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (P : Finset (Finset V)) :=
  (eightLows G S P).filter fun v => ∃ z ∈ highs G S, (exterior G P).Adj v z

namespace FourCliques
variable (m : FourCliques G S P)
include m

theorem exterior_sum (hv : v ∈ S \ ungrouped S P) :
    degIn G (S \ group P v) v + 3 = degIn G S v := by
  obtain ⟨q,vq⟩ := m.on_group hv
  have add := degIn_union (G := G) (disjoint_sdiff (s := group P v) (t := S)) v
  rw [union_sdiff_of_subset (m.support _ q)] at add
  have := (m.clique _ q).degIn_add_one vq
  have := m.four _ q
  omega

theorem unique (lo : v ∈ eightLows G S P) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (ea : (exterior G P).Adj v a) (eb : (exterior G P).Adj v b) : a = b := by
  have one : degIn G (S \ group P v) v ≤ 1 := by
    have := m.exterior_sum (Eights.low_position lo)
    have := (mem_filter.mp (mem_filter.mp lo).1).2
    omega
  exact card_le_one.mp one a (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨ha,ea.2⟩,ea.1⟩)
    b (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hb,eb.2⟩,eb.1⟩)

theorem inactive (hv : v ∈ attached G S P) : degIn G (ungrouped S P) v = 0 := by
  obtain ⟨lo,a,hi,e⟩ := mem_filter.mp hv
  have q := (m.on_group (Eights.low_position lo)).1
  by_contra! ne
  obtain ⟨w,hw,k⟩ := degIn_pos_iff.mp (Nat.pos_of_ne_zero ne)
  have eq := m.unique lo (mem_filter.mp hi).1 (mem_filter.mp hw).1 e
    ⟨k,ungrouped_out hw q⟩
  exact disjoint_left.mp StaticCore.high_low (eq ▸ hi) (m.ungrouped_low hw)

theorem contact_cap (target : V → V)
    (hit : ∀ v ∈ attached G S P, (exterior G P).Adj v (target v))
    (v) (hv : v ∈ S \ ungrouped S P) :
    degIn G (ungrouped S P) v + edgeDegree (attached G S P) target v ≤ 2 := by
  let A := (attached G S P).filter fun z => target z = v
  have dis : Disjoint (anchors G (ungrouped S P) v) A :=
    Eights.low_disjoint.mono (filter_subset ..) ((filter_subset ..).trans (filter_subset ..))
  have q := (m.on_group hv).1
  have sub : anchors G (ungrouped S P) v ∪ A ⊆ anchors G (S \ group P v) v := by
    apply union_subset
    · intro z hz
      obtain ⟨k,e⟩ := mem_anchors.mp hz
      exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp k).1,ungrouped_out k q⟩,e⟩
    intro z hz
    obtain ⟨k,eq⟩ := mem_filter.mp hz
    have e := (hit _ k).symm
    rw [eq] at e
    have zs := (mem_sdiff.mp (Eights.low_position (mem_filter.mp k).1)).1
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨zs,e.2⟩,e.1⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint dis] at le
  refine le_trans le ?_
  change degIn G (S \ group P v) v ≤ 2
  have := m.exterior_sum hv
  have := m.toStaticCore.cap _ (mem_sdiff.mp hv).1
  omega

theorem low_edge (hv : v ∈ S \ ungrouped S P) (lo : v ∈ lowPart G 4 S) :
    v ∈ eightLows G S P := mem_filter.mpr ⟨lo,m.four _ (m.on_group hv).1⟩

theorem conflict (hv : v ∈ S \ ungrouped S P) (hw : w ∈ S \ ungrouped S P)
    (edge : (exterior G P).Adj v w) : v ∈ eightLows G S P ∨ w ∈ eightLows G S P := by
  rcases m.high_or_low (mem_sdiff.mp hv).1 with hi | lo
  · exact .inr (m.low_edge hw ((m.high_or_low (mem_sdiff.mp hw).1).resolve_left
      (fun wh => edge.2 (m.separate v hi w wh edge.1))))
  exact .inl (m.low_edge hv lo)

theorem low_pair [Finite V] (small : (eightLows G S P).card ≤ 2)
    (reg : ∀ v ∈ ungrouped S P, degIn G (ungrouped S P) v = 2)
    (hv : v ∈ eightLows G S P) (hw : w ∈ eightLows G S P)
    (edge : (exterior G P).Adj v w) : False := by
  have eq : ({v,w} : Finset V) = eightLows G S P :=
    eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.mpr hw))
      (by rw [card_pair edge.1.ne];exact small)
  have cap' (z) (hz : z ∈ S \ ungrouped S P) : degIn G (ungrouped S P) z ≤ 2 := by
    have := StaticCore.degree_ungrouped (G := G) (S := S) (m.on_group hz).1 z
    have := m.exterior_sum hz
    have := m.toStaticCore.cap _ (mem_sdiff.mp hz).1
    omega
  have covers {i j} (k : i ∈ eightLows G S P) (hj : j ∈ S)
      (e : (exterior G P).Adj i j) : (i = v ∧ j = w) ∨ (i = w ∧ j = v) := by
    rw [← eq,mem_insert,mem_singleton] at k
    rcases k with rfl | rfl
    · exact .inl ⟨rfl,m.unique hv hj (mem_sdiff.mp (Eights.low_position hw)).1 e edge⟩
    exact .inr ⟨rfl,m.unique hw hj (mem_sdiff.mp (Eights.low_position hv)).1 e edge.symm⟩
  apply m.critical.bad
  apply colour_cycle_rows (group P) m.ungrouped_low reg cap'
    (m.edge_degree Subset.rfl) (Eights.low_position hv) (Eights.low_position hw) edge.1.ne
  intro a ha b hb e
  by_cases same : b ∈ group P a
  · exact .inl (m.group_eq (m.on_group ha).1 same).symm
  have ext : (exterior G P).Adj a b := ⟨e,same⟩
  right
  rcases m.conflict ha hb ext with k | k
  · exact covers k (mem_sdiff.mp hb).1 ext
  have := covers k (mem_sdiff.mp ha).1 ext.symm
  tauto

end FourCliques
end BK9.V3.Static
