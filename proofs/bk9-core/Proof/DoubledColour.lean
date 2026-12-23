import DoubledRows

/-! # X §5. Colouring the mixed doubled contact -/

namespace BK9.V3.Static.Doubled
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q C : Finset V} {P : Finset (Finset V)} {e w x v z : V}
variable (m : Doubled G S P e w) (p : SevenPair G S P x)
include m p

omit [Finite V] in
theorem high_outside (hi : v ∈ highs G S) : v ∈ S \ remaining S P x :=
  mem_sdiff.mpr ⟨(mem_filter.mp hi).1,
    fun k => disjoint_left.mp StaticCore.high_low hi (m.rem_low p k)⟩

theorem supplier (hv : v ∈ touching (exterior G P) (S \ remaining S P x) (mates P x)) :
    v ∈ highs G S ∧ group P x ≠ group P v := by
  obtain ⟨va,u,um,edge⟩ := mem_touching.mp hv
  constructor
  · apply (m.high_or_low (mem_sdiff.mp va).1).resolve_right
    intro lo
    have eq := (m.last lo (position va) (p.lows um) edge).2
    exact p.outside um (eq.symm ▸ m.free)
  intro eq
  exact edge.2 (eq ▸ (mem_erase.mp um).2)

theorem supply_pair :
    2 ≤ crossing (exterior G P) (S \ remaining S P x) (mates P x) := by
  have enough (v) (hv : v ∈ mates P x) : 2 ≤ degIn (exterior G P) (S \ remaining S P x) v := by
    have k := m.low_charge (p.lows hv)
    rw [(m.extra_seven (p.lows hv) p.group_mem' (mem_erase.mp hv).2 p.three).1,
      m.mate_zero p hv,Nat.add_zero] at k
    exact k.ge.trans (degIn_mono (G := exterior G P) (fun _ hi => m.high_outside p hi) v)
  have le := sum_le_sum enough
  rw [sum_const,smul_eq_mul,p.size'] at le
  exact le_trans (by decide : 2 ≤ 2 * 2) le

theorem supply_cycle (c : Component G (remaining S P x) C) (ne : C ≠ mates P x) :
    6 ≤ crossing (exterior G P) (S \ remaining S P x) C := by
  obtain ⟨free,reg⟩ := m.rest_reg p c ne
  apply (c.supply (m.rem_low p) reg).trans
  apply sum_le_sum
  intro v hv
  apply card_le_card
  intro z hz
  obtain ⟨k,edge⟩ := mem_anchors.mp hz
  exact mem_anchors.mpr ⟨k,edge,by rw [(mem_filter.mp (free hv)).2];simp⟩

theorem colour_mixed : False := by
  classical
  let D := remaining S P x
  let A := S \ D
  let R := {C // Component G D C}
  let rows (r : R) := r.val
  let q : R := ⟨mates P x,m.mate_pair p⟩
  have inside (r : R) : rows r ⊆ D := r.property.sub
  have dis : Pairwise fun i j => Disjoint (rows i) (rows j) :=
    fun i j ne => i.property.disjoint j.property (fun eq => ne (Subtype.ext eq))
  have supply (r : R) : (if r = q then 2 else 6) ≤ crossing (exterior G P) A (rows r) := by
    split
    · rename_i eq
      subst r
      exact m.supply_pair p
    rename_i ne
    exact m.supply_cycle p r.property (fun eq => ne (Subtype.ext eq))
  have apart (y) (hy : y ∈ touching (exterior G P) A (rows q)) : group P x ≠ group P y :=
    (m.supplier p hy).2
  obtain ⟨c,b,ok,⟨y,hy,eq⟩,many⟩ := input_triples (group P)
    (m.edge_degree (fun _ h => position h)) inside dis (m.high_outside p p.high)
    (m.cap_rows p) q supply apart
  have col : FourOn G A c := ⟨b,fun i hi j hj e h => e.ne (ok i hi j hj (m.internal p hi hj e) h)⟩
  apply m.critical.bad
  apply extend_mixed (m.rem_low p) col
  intro C k
  by_cases same : C = mates P x
  · subst C
    obtain ⟨_,v,hv,edge⟩ := mem_touching.mp hy
    exact .inl ⟨v,hv,p.repeat_colour (m.rem_low p) hv (m.supplier p hy).1 edge.symm eq⟩
  refine .inr ⟨(m.rest_reg p k same).2,?_⟩
  have le := many ⟨C,k⟩ (fun h => same (congrArg Subtype.val h))
  apply le.trans
  apply card_le_card
  apply image_subset_image
  intro z hz
  obtain ⟨za,v,hv,edge⟩ := mem_touching.mp hz
  exact mem_touching.mpr ⟨za,v,hv,edge.1⟩

omit p in
theorem impossible : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (sevenHighs G S P).card by rw [m.mixed.1];decide)
  exact m.colour_mixed (m.sole_seven m.mixed.1 hx)

end BK9.V3.Static.Doubled
