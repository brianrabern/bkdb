import ThreeTipsPersistence

/-! A353 v2 VIII §4. The shared-edge case is active but admits no
initiation. Any adjacent row saving five is the other, nonlarge completion. -/

namespace BK9.V3.Partition
open Finset Static Inactive Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D U Q R X : Finset V}
  {T : V → Finset V} {x y z u v a b i : V} {p q : Position V}

omit [DecidableEq V] [Fintype V] in
theorem EdgeTwin.not_sole (e : EdgeTwin G q x z) : ¬ Sole G (anchors G q.B x) x := by
  obtain ⟨_,_,_,_,d,_⟩ := e
  exact fun one => d.diff (one.2 _ d.sp)

omit [Fintype V] in
theorem EdgeTwin.not_typeU (e : EdgeTwin G q x z) : ¬ UncountedPair G q x := by
  rintro ⟨_,_,_,_,_,_,_,only,_⟩
  exact e.not_sole only

theorem EdgeTwin.no_initiation {r : Position V} (e : EdgeTwin G q x z)
    (m : Reverse.Minimum G) : ¬ Initiate G p D q x y r := by
  intro act
  apply e.not_sole
  apply (act.wide m).on_sole m
  obtain ⟨i,R,_,lab,d,_⟩ := e
  exact fun off => off _ _ _ lab d.xr

theorem EdgeTwin.no_start (e : EdgeTwin G q x z) (m : Reverse.Minimum G) :
    ¬ GroupStart G p q D x := by
  intro st
  cases st with
  | single one => exact e.not_sole one
  | ordinary _ _ _ _ first => exact e.no_initiation m first
  | large _ _ all => exact e.no_initiation m (all _ e.hit)

theorem WitnessGroups.twin_iff (s : WitnessGroups G J p q D W U T) (hx : x ∈ highs J W) :
    (∃ z, EdgeTwin G q x z) ↔ ¬ UncountedPair G q x ∧ ¬ GroupStart G p q D x := by
  constructor
  · rintro ⟨_,e⟩
    exact ⟨e.not_typeU,e.no_start s.min⟩
  exact fun h => s.nonstarter hx h.1 h.2

theorem WitnessGroups.twin_neighbour (s : WitnessGroups G J p q D W U T)
    (hx : x ∈ highs J W) (e : EdgeTwin G q x z) (own : y ∈ q.H)
    (save : cost G q.H = cost G (q.H.erase y) + 5) (adj : G.Adj x y) :
    anchors G q.B x = anchors G q.B y ∧ highGroup G q.B x = {x,y} ∧ ¬ Large G y := by
  have eq := s.twin_same hx ⟨z,e.hit,e.twins s.min⟩ own save adj
  have hit : Completes G (anchors G q.B x) y := by
    rw [eq]; exact fun _ h => (mem_anchors.mp h).2
  obtain ⟨i,R,u,lab,d,_⟩ := e
  have yu := (d.exact_right s.min hit).resolve_left adj.ne.symm
  subst u
  refine ⟨eq,?_,?_⟩
  · ext v
    simp only [highGroup,mem_completions,mem_insert,mem_singleton]
    exact ⟨fun hv => d.exact_right s.min hv,fun h => h.elim (fun h => h.symm ▸ d.xp)
      (fun h => h.symm ▸ hit)⟩
  exact fun big => (d.toPaired.flip s.min).small
    (big.five s.min (d.right.insert hit) (mem_insert_self _ _) (mem_insert_of_mem d.wp))

theorem WitnessGroups.twin_misses_omission (s : WitnessGroups G J p q D W U T)
    (hx : x ∈ highs J W) (e : EdgeTwin G q x z) (large : Large G y)
    (hy : y ∈ W) (ha : a ∈ W) (edge : G.Adj y a) (miss : ¬ J.Adj y a) :
    ¬ G.Adj x y := by
  have save := (s.full.omitted s.stable.primary.flip (s.min.degree_le _) hy ha edge miss).2.2.1
  exact fun adj => (s.twin_neighbour hx e (s.full.sub hy) save adj).2.2 large

end BK9.V3.Partition
