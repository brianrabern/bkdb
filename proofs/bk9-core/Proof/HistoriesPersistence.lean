import HistoriesReroute

/-! VIII §2. A surviving edge cannot become a bridge. Apply simultaneously
to H and to H minus D by permitting every fixed subset T of D. -/

namespace BK9.V3.Histories
open Finset GallaiForest Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {D T : Finset V} {p q r : Position V}
  {L K : Lift V} {x y a b : V}

theorem survives (m : Reverse.Minimum G) (act : Initiate G p D q x y r)
    (sub : T ⊆ D) (old : Cyclic G (q.H \ T) a b)
    (ha : a ∈ r.H \ T) (hb : b ∈ r.H \ T) : Cyclic G (r.H \ T) a b := by
  have ah := (mem_sdiff.mp old.1).1
  obtain ⟨mem,e⟩ := mem_anchors.mp old.2.1
  have bh := (mem_sdiff.mp mem).1
  have nx : x ∉ r.H := by
    rw [(act.wide m).right]
    simp [(mem_anchors.mp ((act.wide m).effect m).hit).2.ne]
  have ax : a ≠ x := fun eq => nx (eq ▸ (mem_sdiff.mp ha).1)
  have bx : b ≠ x := fun eq => nx (eq ▸ (mem_sdiff.mp hb).1)
  apply cyclic_of_cut ha hb e
  intro P c
  let Q := fun u => if u = x then (∃ t ∈ anchors G q.H x, P t) else P u
  have eq (u) (hu : u ∈ q.H \ T) (adj : G.Adj x u) : Q x ↔ Q u := by
    have hit : u ∈ anchors G q.H x := mem_anchors.mpr ⟨(mem_sdiff.mp hu).1,adj⟩
    simp only [Q,ite_true,ite_eq_right adj.ne.symm]
    exact ⟨fun ⟨_,hv,h⟩ => (bypass act m sub ah bh c hv hit).mp h,
      fun h => ⟨u,hit,h⟩⟩
  have cut : OneCut G (q.H \ T) a b Q := by
    intro u v hu hv adj no
    by_cases ux : u = x
    · subst u; exact eq _ hv adj
    by_cases vx : v = x
    · subst v; exact (eq _ hu adj.symm).symm
    simp only [Q,ite_eq_right ux,ite_eq_right vx]
    exact c (residual_sub act m sub (mem_erase.mpr ⟨ux,hu⟩))
      (residual_sub act m sub (mem_erase.mpr ⟨vx,hv⟩)) adj no
  simpa [Q,ax,bx] using cyclic_cut old cut

theorem entrant_cycles (m : Reverse.Minimum G) (g : Stage G p D L)
    (act : Initiate G p D L.state x y r) (sub : T ⊆ D) :
    cyclicRows G (r.H \ T) y = anchors G ((L.state.H \ T).erase x) y := by
  have eq := (act.reduced m sub).1
  have out : y ∉ (L.state.H \ T).erase x := fun h =>
    (act.reduced m sub).2.2.1 (mem_sdiff.mp (mem_erase.mp h).2).1
  have link := g.entry_linked m act sub
  have deg := g.entry_degree m act sub
  rw [eq]
  ext u
  rw [mem_cyclicRows]
  constructor
  · intro h
    obtain ⟨mem,adj⟩ := mem_anchors.mp h.2.1
    exact mem_anchors.mpr ⟨(mem_insert.mp mem).resolve_left adj.ne.symm,adj⟩
  intro hu
  obtain ⟨v,hv,ne⟩ := exists_mem_ne (show 1 < (anchors G ((L.state.H \ T).erase x) y).card by
    change 1 < degIn G _ y; omega) u
  have inc := filter_subset_filter (G.Adj y) (subset_insert y ((L.state.H \ T).erase x))
  exact ⟨mem_insert_self _ _,inc hu,v,inc hv,ne,by rw [erase_insert out]; exact link _ hu _ hv⟩

theorem cyclic_step (m : Reverse.Minimum G) (g : Stage G p D L)
    (act : Initiate G p D L.state x y r) (sub : T ⊆ D)
    (ha : a ∈ r.H \ T) (hb : b ∈ r.H \ T) (adj : G.Adj a b)
    (prior : a ∈ L.state.H \ T → b ∈ L.state.H \ T → Cyclic G (L.state.H \ T) a b) :
    Cyclic G (r.H \ T) a b := by
  have eq := (act.reduced m sub).1
  have hyp : ∀ u ∈ r.H \ T, G.Adj y u → Cyclic G (r.H \ T) y u := by
    intro u hu e
    rw [← mem_cyclicRows,entrant_cycles m g act sub]
    rw [eq] at hu
    exact mem_anchors.mpr ⟨(mem_insert.mp hu).resolve_left e.ne.symm,e⟩
  by_cases ay : a = y
  · subst a; exact hyp _ hb adj
  by_cases by' : b = y
  · subst b; exact cyclic_symm (hyp _ ha adj.symm)
  apply survives m act sub _ ha hb
  rw [eq] at ha hb
  exact prior (mem_erase.mp ((mem_insert.mp ha).resolve_left ay)).2
    (mem_erase.mp ((mem_insert.mp hb).resolve_left by')).2

/-- Also covers edges lost by a departure and later restored, since
the last entry makes every incident edge cyclic. -/
theorem cyclic_path (m : Reverse.Minimum G) (g : Stage G p D L)
    (path : ReflTransGen (Transit G p D) L K) (sub : T ⊆ D)
    (ha : a ∈ K.state.H \ T) (hb : b ∈ K.state.H \ T) (adj : G.Adj a b)
    (prior : a ∈ L.state.H \ T → b ∈ L.state.H \ T → Cyclic G (L.state.H \ T) a b) :
    Cyclic G (K.state.H \ T) a b := by
  induction path with
  | refl => exact prior ha hb
  | tail path step ih =>
    obtain ⟨x,y,act,_⟩ := step
    exact cyclic_step m (g.reached m path) act sub ha hb adj ih

end BK9.V3.Histories
