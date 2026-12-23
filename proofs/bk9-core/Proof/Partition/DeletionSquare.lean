import Partition.OppositeStep

/-! # A353 v2 VII §2. Comparing deletion costs without transporting counted trees -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r s : Position V} {x y u v i w : V} {R : Finset V}

namespace Wide

/-- Delete both initiating rows. The same four now gives the same
equal-cost release even in this two-hole state. -/
theorem cost_delete (a : Wide G p q x u r) (m : Reverse.Minimum G)
    (own : y ∈ q.B) (saves : cost G q.B = cost G (q.B.erase y) + 5)
    (out : y ∉ anchors G q.B x) : cost G (r.B.erase y) = cost G (q.B.erase y) := by
  have e := a.effect m
  have g := (a.source.stable m).primary
  have h := ((g.omit_vertex own saves).flip.omit_vertex e.own e.saves).flip
  have hole : Hole (q.B.erase y) (q.H.erase x) x :=
    ⟨fun hx => disjoint_right.mp g.disj e.own (mem_erase.mp hx).2,notMem_erase _ _⟩
  have eq : anchors G (q.B.erase y) x = anchors G q.B x := by
    rw [anchors,filter_erase]
    exact erase_eq_of_notMem out
  have four := a.four m
  have deg : degIn G (q.B.erase y) x = 4 := by rw [degIn,eq,four.card_eq]
  obtain ⟨Q,uniq,small⟩ := h.four_ordinary hole (m.degree_le _) deg
  have sub : anchors G q.B x ⊆ q.B.erase y := by rw [← eq]; exact filter_subset _ _
  have key := uniq.only _ (insert_subset_insert x sub)
    (four.insert (fun _ hv => (mem_anchors.mp hv).2))
  subst Q
  have xy : x ≠ y := fun he => disjoint_right.mp g.disj e.own (he.symm ▸ own)
  rw [a.left,erase_right_comm,erase_insert_of_ne xy]
  exact (h.ordinary_exchange hole uniq small (mem_insert_of_mem e.hit)).1

theorem saves_after (a : Wide G p q x u r) (b : Wide G p.flip q.flip y v s.flip)
    (m : Reverse.Minimum G) : cost G r.B = cost G (r.B.erase y) + 5 := by
  have e := b.effect m
  rw [a.cost_delete m e.own e.saves (a.avoids b m).1,a.left,(a.effect m).second]
  exact e.saves

theorem keeps_label (a : Wide G p q x u r) (m : Reverse.Minimum G)
    (lab : q.left i = some (R,w)) (hit : y ∈ R) (out : y ∉ anchors G q.B x) :
    r.left i = some (R,w) := by
  have g := a.source.stable m
  have e := a.effect m
  have label := g.left.label _ _ _ lab
  have miss : u ∉ R := by
    intro ur
    have eq := g.primary.flip.opp_coincide m.degree_le e.own e.saves label.sub label.four ur
      (mem_anchors.mp e.hit).2
    exact out (eq ▸ hit)
  simp [a.book_left,revise,lab,miss]

theorem keeps_off (a : Wide G p q x u r) (m : Reverse.Minimum G) (own : y ∈ q.B)
    (off : Off q.left y) : Off r.left y := by
  have yx : y ≠ x := fun h => disjoint_right.mp (a.source.stable m).primary.disj
    (a.effect m).own (h ▸ own)
  rw [a.book_left]
  intro i R z lab
  obtain ⟨⟨U,k⟩,old,eq⟩ := Option.map_eq_some_iff.mp lab
  have out := off _ _ _ old
  simp only at eq
  split at eq <;> cases eq <;> simp [yx,out]

end Wide
end BK9.V3.Partition
