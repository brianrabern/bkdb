import DoubledEdge
import ExtraPosition

/-! # X §5 and XI. The two low mates of a sole seven high -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S D Q : Finset V} {P : Finset (Finset V)} {x y u v : V}

def mates (P : Finset (Finset V)) (x : V) := (group P x).erase x

structure SevenPair (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (x : V) : Prop extends Cliques G S P where
  seven : x ∈ sevenHighs G S P
  lows : mates P x ⊆ lowPart G 4 S

namespace SevenPair
variable (p : SevenPair G S P x)
include p

theorem high : x ∈ highs G S := (mem_filter.mp p.seven).1

theorem group_mem' : group P x ∈ P := p.group_mem p.high

theorem three : (group P x).card = 3 := (mem_filter.mp p.seven).2

theorem size' : (mates P x).card = 2 := by
  rw [mates,card_erase_of_mem (p.high_self p.high),p.three]

theorem same (hv : v ∈ mates P x) : group P v = group P x :=
  p.group_eq p.group_mem' (mem_erase.mp hv).2

theorem first_edge (hv : v ∈ mates P x) : G.Adj v x :=
  p.clique _ p.group_mem' _ (mem_erase.mp hv).2 _ (p.high_self p.high) (mem_erase.mp hv).1

theorem outside (hv : v ∈ mates P x) : v ∉ ungrouped S P :=
  fun free => ungrouped_out free p.group_mem' (mem_erase.mp hv).2

theorem mate_clique : CliqueOn G (mates P x) :=
  fun _ hu _ hv => p.clique _ p.group_mem' _ (mem_erase.mp hu).2 _ (mem_erase.mp hv).2

theorem component (sub : mates P x ⊆ D) (low : D ⊆ lowPart G 4 S)
    (zero : ∀ v ∈ mates P x, extra G S P v = 0) : Component G D (mates P x) := by
  refine ⟨sub,card_pos.mp (by rw [p.size'];decide),(clique_two_conn p.mate_clique).1,?_⟩
  intro v hv z hz edge
  have ne : z ≠ x := fun eq => disjoint_left.mp StaticCore.high_low (eq.symm ▸ p.high) (low hz)
  apply mem_erase.mpr
  refine ⟨ne,?_⟩
  by_contra no
  have k := (p.extra_seven (p.lows hv) p.group_mem' (mem_erase.mp hv).2 p.three).2
  have pos : 0 < degIn (exterior G P) (lowPart G 4 S) v :=
    degIn_pos_iff.mpr ⟨z,low hz,edge,by rw [p.same hv];exact no⟩
  rw [k,zero v hv] at pos
  omega

theorem repeat_colour {c : V → ℕ} (low : D ⊆ lowPart G 4 S) (hv : v ∈ mates P x)
    (yh : y ∈ highs G S) (edge : (exterior G P).Adj v y) (eq : c x = c y) :
    ¬ Set.InjOn c ↑(anchors G (S \ D) v) := by
  have sub : highs G S ⊆ S \ D := fun _ hi => mem_sdiff.mpr
    ⟨(mem_filter.mp hi).1,fun h => disjoint_left.mp StaticCore.high_low hi (low h)⟩
  intro inj
  have xy := inj (mem_anchors.mpr ⟨sub p.high,p.first_edge hv⟩)
    (mem_anchors.mpr ⟨sub yh,edge.1⟩) eq
  exact edge.2 (by rw [p.same hv,← xy];exact p.high_self p.high)

end SevenPair

theorem Cliques.sole_seven (m : Cliques G S P) (one : (sevenHighs G S P).card = 1)
    (hi : x ∈ sevenHighs G S P) : SevenPair G S P x := by
  refine ⟨m,hi,?_⟩
  intro v hv
  obtain ⟨ne,vq⟩ := mem_erase.mp hv
  have q := m.group_mem (mem_filter.mp hi).1
  apply (m.high_or_low (m.support _ q vq)).resolve_left
  intro vh
  apply ne
  exact card_le_one.mp one.le v (mem_filter.mpr ⟨vh,
    (congrArg card (m.group_eq q vq)).trans (mem_filter.mp hi).2⟩) x hi

end BK9.V3.Static
