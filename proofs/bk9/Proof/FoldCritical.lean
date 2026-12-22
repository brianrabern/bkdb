import PairShores

/-!
# Folding one shore of a critical graph to a single vertex

The lemma for criticality only needs equal colours at the boundary vertices
of the folded shore under deletion of a surviving edge. This works both for
a separating pair and for a monochromatic boundary of a four-edge cut.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S A B : Finset V}
    {z u v : V}

theorem criticalOn_of_edge (bad : ¬ ColOn G S 4)
    (links : ∀ u ∈ S, ∃ v ∈ S, G.Adj u v)
    (edge : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ColOn (G.deleteEdges {s(u,v)}) S 4) :
    CriticalOn G S := by
  refine ⟨bad, ?_, edge⟩
  intro u hu
  obtain ⟨v, hv, e⟩ := links u hu
  apply colOn_of_subgraph (edge u hu v hv e) (erase_subset _ _)
  intro a ha b hb f
  refine deleteEdges_adj.mpr ⟨f, ?_⟩
  intro eq
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with h | h
  · exact (mem_erase.mp ha).1 h.1
  · exact (mem_erase.mp hb).1 h.2

theorem CriticalOn.link (h : CriticalOn G S) (hu : u ∈ S) : ∃ v ∈ S, G.Adj u v := by
  classical
  exact degIn_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 4) (h.min_degree hu))

/-- B is the side left unchanged. Every other vertex is sent to z. -/
def foldTo (B : Finset V) (z : V) (u : V) : V := if u ∈ B then u else z

def foldGraph (G : SimpleGraph V) (S B : Finset V) (z : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ foldTo B z a = u ∧ foldTo B z b = v
  symm := by
    constructor
    rintro u v ⟨n, a, ha, b, hb, e, ax, by'⟩
    exact ⟨n.symm, b, hb, a, ha, e.symm, by', ax⟩
  loopless := by
    constructor
    exact fun _ h => h.1 rfl

theorem foldTo.inside (h : u ∈ B) : foldTo B z u = u := ite_eq_left h
theorem foldTo.outside (h : u ∉ B) : foldTo B z u = z := ite_eq_right h
theorem foldTo.mem (B : Finset V) (z u : V) : foldTo B z u ∈ insert z B := by
  unfold foldTo
  split
  · exact mem_insert_of_mem (by assumption)
  · exact mem_insert_self ..

namespace foldGraph
variable (sub : B ⊆ S) (out : z ∉ B)

theorem mapped {a b : V} (ha : a ∈ S) (hb : b ∈ S) (e : G.Adj a b)
    (ne : foldTo B z a ≠ foldTo B z b) :
    (foldGraph G S B z).Adj (foldTo B z a) (foldTo B z b) :=
  ⟨ne, a, ha, b, hb, e, rfl, rfl⟩

include out in
theorem preimage {a : V} (hu : u ∈ B) (eq : foldTo B z a = u) : a = u := by
  by_cases ha : a ∈ B
  · rwa [foldTo.inside ha] at eq
  · rw [foldTo.outside ha] at eq
    exact (out (eq.symm ▸ hu)).elim

include sub out in
theorem interior (hu : u ∈ B) (hv : v ∈ B) :
    (foldGraph G S B z).Adj u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨_, a, _, b, _, e, ea, eb⟩
    rwa [preimage out hu ea, preimage out hv eb] at e
  · exact fun e => ⟨e.ne, u, sub hu, v, sub hv, e, foldTo.inside hu, foldTo.inside hv⟩

include sub out in
theorem boundary (hv : v ∈ B) :
    (foldGraph G S B z).Adj z v ↔ ∃ u ∈ S \ B, G.Adj u v := by
  constructor
  · rintro ⟨_, a, ha, b, _, e, ea, eb⟩
    have na : a ∉ B := by
      intro h
      rw [foldTo.inside h] at ea
      exact out (ea ▸ h)
    exact ⟨a, mem_sdiff.mpr ⟨ha, na⟩, (preimage out hv eb) ▸ e⟩
  · rintro ⟨a, ha, e⟩
    obtain ⟨ha, na⟩ := mem_sdiff.mp ha
    exact ⟨fun eq => out (eq.symm ▸ hv), a, ha, v, sub hv, e,
      foldTo.outside na, foldTo.inside hv⟩

include sub out in
theorem critical (h : CriticalOn G S) (hz : z ∈ S)
    (touch : ∃ v ∈ B, G.Adj z v)
    (bad : ¬ ColOn (foldGraph G S B z) (insert z B) 4)
    (same : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → foldTo B z a ≠ foldTo B z b →
      ∀ c, FourOn (G.deleteEdges {s(a,b)}) S c →
      ∀ u ∈ S \ B, ∀ v ∈ B, G.Adj u v → c u = c z) :
    CriticalOn (foldGraph G S B z) (insert z B) := by
  apply criticalOn_of_edge bad
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · obtain ⟨v, hv, e⟩ := touch
      exact ⟨v, mem_insert_of_mem hv, (boundary sub out hv).mpr
        ⟨_, mem_sdiff.mpr ⟨hz,out⟩, e⟩⟩
    · obtain ⟨v, hv, e⟩ := h.link (sub hu)
      refine ⟨foldTo B z v, foldTo.mem .., ?_, u, sub hu, v, hv, e, foldTo.inside hu, rfl⟩
      intro eq
      exact e.ne (preimage out hu eq.symm).symm
  · rintro x _ y _ ⟨ne, a, ha, b, hb, e, rfl, rfl⟩
    obtain ⟨c, cb, cv⟩ := h.edge a ha b hb e
    have mono := same a ha b hb e ne c ⟨cb,cv⟩
    have eq (u) (hu : u ∈ S) (v) (hv : v ∈ S) (f : G.Adj u v)
        (diff : foldTo B z u ≠ foldTo B z v) : c (foldTo B z u) = c u := by
      by_cases iu : u ∈ B
      · rw [foldTo.inside iu]
      · have iv : v ∈ B := by
          by_contra nv
          exact diff ((foldTo.outside iu).trans (foldTo.outside nv).symm)
        rw [foldTo.outside iu, mono _ (mem_sdiff.mpr ⟨hu, iu⟩) _ iv f]
    refine ⟨c, fun w hw => cb w (insert_subset hz sub hw), ?_⟩
    intro i hi j hj edge
    obtain ⟨⟨diff, u, hu, v, hv, f, rfl, rfl⟩, neq⟩ := deleteEdges_adj.mp edge
    rw [eq u hu v hv f diff, eq v hv u hu f.symm diff.symm]
    refine cv _ hu _ hv (deleteEdges_adj.mpr ⟨f, ?_⟩)
    intro sameEdge
    apply neq
    apply Set.mem_singleton_iff.mpr
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp sameEdge) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact Sym2.eq_swap

end foldGraph
end BK9.V3
