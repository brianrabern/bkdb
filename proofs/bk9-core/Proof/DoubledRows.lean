import SevenMates

/-! # X §5. The input and ordinary rows in the mixed doubled-contact case -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q C : Finset V} {P : Finset (Finset V)} {e w x v z : V}

def remaining (S : Finset V) (P : Finset (Finset V)) (x : V) :=
  ungrouped S P ∪ mates P x

namespace Doubled
variable (m : Doubled G S P e w) (p : SevenPair G S P x)
include m p

omit [Finite V] in
theorem rem_low : remaining S P x ⊆ lowPart G 4 S := union_subset m.ungrouped_low p.lows

theorem mate_zero (hv : v ∈ mates P x) : extra G S P v = 0 := by
  have ne : v ≠ e := fun eq => p.outside hv (eq.symm ▸ m.free)
  have nw : v ≠ w := by
    intro eq
    have four := (mem_filter.mp m.hit).2
    rw [← eq,p.same hv,p.three] at four
    contradiction
  rw [m.exact_charge (p.lows hv),ite_eq_right (not_or.mpr ⟨ne,nw⟩)]

theorem mate_pair : Component G (remaining S P x) (mates P x) :=
  p.component subset_union_right (m.rem_low p) (fun _ h => m.mate_zero p h)

theorem rest_reg (c : Component G (remaining S P x) C) (ne : C ≠ mates P x) :
    C ⊆ ungrouped S P ∧ ∀ v ∈ C, degIn G C v = 2 := by
  have sub : C ⊆ ungrouped S P := fun _ h =>
    (mem_union.mp (c.sub h)).resolve_right (disjoint_left.mp (c.disjoint (m.mate_pair p) ne) h)
  refine ⟨sub,fun v hv => ?_⟩
  have d : Component G (ungrouped S P) C :=
    ⟨sub,c.nonempty,c.conn,fun a ha b hb => c.closed a ha b (mem_union_left _ hb)⟩
  rw [d.degree hv,m.regular v (sub hv)]

omit [Finite V] [DecidableRel G.Adj] m p in
theorem position (hv : v ∈ S \ remaining S P x) : v ∈ S \ ungrouped S P := by
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)⟩

theorem high_or_w (hv : v ∈ S \ remaining S P x) : v ∈ highs G S ∨ v = w := by
  obtain ⟨q,vq⟩ := m.on_group (position hv)
  rcases m.high_or_low (mem_sdiff.mp hv).1 with hi | lo
  · exact .inl hi
  rcases m.three_or_four m.counts.1 q with three | four
  · obtain ⟨u,uq,uh⟩ := m.contains _ q
    have eq : u = x := card_le_one.mp m.mixed.1.le u
      (mem_filter.mpr ⟨uh,by rw [m.group_eq q uq,three]⟩) x p.seven
    subst u
    have ne : v ≠ x := fun eq => disjoint_left.mp StaticCore.high_low (eq.symm ▸ p.high) lo
    have vm : v ∈ mates P x := mem_erase.mpr ⟨ne,by rw [m.group_eq q uq];exact vq⟩
    exact False.elim ((mem_sdiff.mp hv).2 (mem_union_right _ vm))
  exact .inr (card_le_one.mp m.mixed.2.le v (mem_filter.mpr ⟨lo,four⟩) w m.hit)

theorem internal (hv : v ∈ S \ remaining S P x) (hz : z ∈ S \ remaining S P x)
    (edge : G.Adj v z) : group P v = group P z := by
  have at_w {a} (ha : a ∈ S \ remaining S P x) (k : G.Adj w a) : group P a = group P w := by
    obtain ⟨q,wq⟩ := m.on_group (Eights.low_position m.hit)
    have size := (mem_filter.mp m.hit).2
    have lo := (mem_filter.mp m.hit).1
    have only := low_four_contact (m.support _ q) (m.clique _ q) size wq (mem_filter.mp lo).2
    obtain ⟨b,eq⟩ := only
    have be : e ∈ anchors G (S \ group P w) w :=
      mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp m.free).1,ungrouped_out m.free q⟩,m.edge.symm⟩
    rw [eq,mem_singleton] at be
    apply m.group_eq q
    by_contra no
    have ba : a ∈ anchors G (S \ group P w) w :=
      mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,no⟩,k⟩
    rw [eq,mem_singleton] at ba
    exact (mem_sdiff.mp (position ha)).2 ((be.trans ba.symm) ▸ m.free)
  rcases m.high_or_w p hv with vh | eq
  · rcases m.high_or_w p hz with zh | eq
    · exact m.high_edge vh zh edge
    subst z
    exact at_w hv edge.symm
  subst v
  exact (at_w hz edge).symm

theorem cap_rows (v) (hv : v ∈ S \ remaining S P x) :
    degIn (exterior G P) (remaining S P x) v ≤ 2 + if v = x then 1 else 0 := by
  have pos := position hv
  obtain ⟨q,vq⟩ := m.on_group pos
  have le : degIn (exterior G P) (remaining S P x) v ≤ degIn G (S \ group P v) v := by
    apply card_le_card
    intro z hz
    obtain ⟨k,e⟩ := mem_anchors.mp hz
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (m.rem_low p k)).1,e.2⟩,e.1⟩
  have add := degIn_union (G := G) (disjoint_sdiff (s := group P v) (t := S)) v
  rw [union_sdiff_of_subset (m.support _ q)] at add
  have size := (m.clique _ q).degIn_add_one vq
  have cap := m.cap v (mem_sdiff.mp hv).1
  rcases m.three_or_four m.counts.1 q with three | four
  · obtain ⟨a,aq,ah⟩ := m.contains _ q
    have eq : a = x := card_le_one.mp m.mixed.1.le a
      (mem_filter.mpr ⟨ah,by rw [m.group_eq q aq,three]⟩) x p.seven
    have vx : v = x := by
      by_contra no
      have k : v ∈ mates P x := mem_erase.mpr ⟨no,by rw [← eq,m.group_eq q aq];exact vq⟩
      exact (mem_sdiff.mp hv).2 (mem_union_right _ k)
    rw [ite_eq_left vx]
    omega
  split <;> omega

end Doubled
end BK9.V3.Static
