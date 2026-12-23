import GroupedContacts

/-! # X §§1–3 and §5. Pure groups and a doubled contact -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q C : Finset V} {P : Finset (Finset V)} {v w : V}

namespace FourCliques
variable (m : FourCliques G S P)
include m

/-- If all ungrouped rows have degree two among themselves and there are
at most two grouped lows, no single-contact assumption is needed. -/
theorem impossible_regular (small : (eightLows G S P).card ≤ 2)
    (reg : ∀ v ∈ ungrouped S P, degIn G (ungrouped S P) v = 2) : False := by
  classical
  let U := ungrouped S P
  let J := attached G S P
  have js : J ⊆ eightLows G S P := filter_subset ..
  have pick (v) : ∃ z, v ∈ J → z ∈ highs G S ∧ (exterior G P).Adj v z := by
    by_cases h : v ∈ J
    · obtain ⟨z,k,e⟩ := (mem_filter.mp h).2
      exact ⟨z,fun _ => ⟨k,e⟩⟩
    exact ⟨v,fun k => False.elim (h k)⟩
  choose target ok using pick
  have maps (v) (hv : v ∈ J) : target v ∈ S \ U :=
    m.high_position (ok v hv).1
  have fixed (v) (hv : v ∈ J) : target v ∉ J := fun k =>
    disjoint_left.mp StaticCore.high_low (ok _ hv).1 (mem_filter.mp (js k)).1
  let R := {C // Component G U C}
  let rows (r : R) := r.val
  have inside (r : R) : rows r ⊆ U := r.property.sub
  have dis : Pairwise fun i j => Disjoint (rows i) (rows j) :=
    fun i j ne => i.property.disjoint j.property (fun eq => ne (Subtype.ext eq))
  have supply (r : R) : 6 ≤ crossing G (S \ U) (rows r) := by
    apply r.property.supply m.ungrouped_low
    intro v hv
    rw [r.property.degree hv,reg v (r.property.sub hv)]
  obtain ⟨c,b,proper,diff,many⟩ := attached_triples (group P) (m.edge_degree Subset.rfl)
    inside dis supply target maps ((card_le_card js).trans small) fixed
    (fun _ h => m.inactive h) (m.contact_cap target (fun z k => (ok z k).2))
  have safe {i j} (hi : i ∈ eightLows G S P) (hj : j ∈ S \ U)
      (e : (exterior G P).Adj i j) : c i ≠ c j := by
    have jh := (m.high_or_low (mem_sdiff.mp hj).1).resolve_right
      (fun lo => m.low_pair small reg hi (m.low_edge hj lo) e)
    have ij : i ∈ J := mem_filter.mpr ⟨hi,j,jh,e⟩
    have eq := m.unique hi (mem_sdiff.mp hj).1 (mem_sdiff.mp (maps i ij)).1 e (ok i ij).2
    rw [eq]
    exact diff i ij (Eights.low_position hi)
  apply m.critical.bad
  apply extend_cycles m.ungrouped_low reg (c := c) _ (fun C p => many ⟨C,p⟩)
  refine ⟨b,?_⟩
  intro i hi j hj e
  by_cases same : j ∈ group P i
  · have eq := m.group_eq (m.on_group hi).1 same
    exact fun h => e.ne (proper i hi j hj h eq.symm)
  have ext : (exterior G P).Adj i j := ⟨e,same⟩
  rcases m.conflict hi hj ext with k | k
  · exact safe k hj ext
  exact (safe k hi ext.symm).symm

end FourCliques

namespace Eights
variable (m : Eights G S P)
include m

omit [Finite V] in
theorem regular (zero : excess G S P (ungrouped S P) = 0) :
    ∀ v ∈ ungrouped S P, degIn G (ungrouped S P) v = 2 := by
  intro v hv
  obtain ⟨C,p,vc⟩ := component_exists G hv
  have le := excess_mono (G := G) (S := S) (P := P) p.sub
  rw [← p.degree vc]
  exact (m.zero p (by omega)).2 v vc

theorem impossible : False := by
  have cl : FourCliques G S P := ⟨m.toStaticCore,m.clique,m.four⟩
  by_cases two : potential G S = 2
  · exact m.no_potential_two two
  by_cases full : (eightLows G S P).card = 0
  · exact (m.full full).impossible
  have := m.zeros
  have := m.parity
  have := m.bounds
  have := m.bound
  have := m.total_charge
  exact cl.impossible_regular (by omega) (m.regular (by omega))

end Eights

theorem pure_impossible (m : Static G S P) (s : (sevenHighs G S P).card = 0)
    (t : (smallHighs G S P).card = 0) : False :=
  (m.pure s t).impossible

end BK9.V3.Static
