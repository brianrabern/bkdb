import Partition.SingleDeparture

/-! # A353 v2 VI §2. Nonspecial original options on different labels are nonadjacent -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i j x y : V} {p q r : Position V}

/-- A B option somewhere in the restricted class reachable from q. -/
def OptionAt (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) (x : V) : Prop :=
  ∃ r, ReflTransGen (Restricted G p) q r ∧ ∃ i R, Ordinary G r i x R

theorem OptionAt.data (o : OptionAt G p q x) (m : Reverse.Minimum G) (c : Chosen G p q) :
    x ∈ assigned G p ∧ (∀ j, x ∉ actual G p.flip j) ∧
      ∃ r, ReflTransGen (Move G) p r ∧ x ∉ r.B := by
  obtain ⟨r,walk,i,R,a⟩ := o
  have g := (c.reached walk).toBest
  exact ⟨mem_assigned.mpr ⟨i,a.designated m g⟩,a.no_opposite m g,r,g.path,a.hole.1⟩

theorem Stable.hole_degree (g : Stable G p) (m : Reverse.Minimum G)
    (hole : Hole p.B p.H x) (out : ∀ j, x ∉ actual G p.flip j) : degIn G p.B x = 4 := by
  have low := g.primary.hole_lower hole
  have right := g.primary.flip.hole_lower hole.flip
  have hi := (degIn_le_degree (G := G) (p.B ∪ p.H) x).trans (m.degree_le x)
  rw [degIn_union g.primary.disj] at hi
  have ne : degIn G p.H x ≠ 4 := by
    intro eq
    obtain ⟨j,T,a⟩ := g.flip.toReady.ordinary_four m hole.flip eq
    exact out j (a.actual_mem m g.flip.toGood)
  omega

/-- Menaced by a still present distinct support, a regular occupant cannot
depart unless it belongs to an opposite support. -/
theorem Regular.stays (a : Regular G p i x) (m : Reverse.Minimum G) (g : Stable G p)
    (out : ∀ k, x ∉ actual G p.flip k) (other : y ∈ actual G p j)
    (ne : i ≠ j) (edge : G.Adj x y) (step : Move G p q) (own : x ∈ p.B)
    (there : y ∈ p.B) : x ∈ q.B := by
  by_contra gone
  obtain ⟨hole,inc⟩ := a.depart m g step own gone
  have one : ReflTransGen (Move G) p q := .single step
  have h := g.reached m one
  have degree := h.hole_degree m hole (fun k => by
    rw [← g.flip.actual_eq (walk_flip one)]; exact out k)
  have mem := (a.reached g one).mem
  obtain ⟨R,z,lab⟩ := h.current_label m mem
  have label := h.left.label _ _ _ lab
  have hit := (h.terminal.actual_support m h.toReady .refl lab mem).resolve_left
    fun xr => gone (label.sub xr)
  have yr : y ∉ R := fun yin =>
    disjoint_left.mp (g.terminal.actual_apart m g.toReady ne) (actual_in one lab yin) other
  have sub : insert y R ⊆ anchors G q.B x := insert_subset
    (mem_anchors.mpr ⟨inc (mem_erase.mpr ⟨edge.ne.symm,there⟩),edge⟩)
    (fun _ hv => mem_anchors.mpr ⟨label.sub hv,hit _ hv⟩)
  have le := card_le_card sub
  rw [card_insert_of_notMem yr,label.four.card_eq] at le
  unfold degIn at degree
  omega

theorem regular_walk (m : Reverse.Minimum G) (g : Stable G p)
    (a : Regular G p i x) (b : Regular G p j y) (ne : i ≠ j) (edge : G.Adj x y)
    (out : ∀ k, x ∉ actual G p.flip k) (out' : ∀ k, y ∉ actual G p.flip k)
    (own : x ∈ p.B) (there : y ∈ p.B) (walk : ReflTransGen (Move G) p r) :
    x ∈ r.B ∧ y ∈ r.B := by
  induction walk with
  | refl => exact ⟨own,there⟩
  | tail up step ih =>
    have h := g.reached m up
    have ar := a.reached g up
    have br := b.reached g up
    exact ⟨ar.stays m h (fun k => by rw [← g.flip.actual_eq (walk_flip up)]; exact out k)
      br.mem ne edge step ih.1 ih.2, br.stays m h
      (fun k => by rw [← g.flip.actual_eq (walk_flip up)]; exact out' k)
      ar.mem ne.symm edge.symm step ih.2 ih.1⟩

theorem first_departure (m : Reverse.Minimum G) (c : Chosen G p q)
    (a : OptionAt G p q x) (b : OptionAt G p q y) (ne : i ≠ j)
    (vx : x ∈ actual G p i) (vy : y ∈ actual G p j)
    (own : x ∈ p.B) (there : y ∈ p.B)
    (sx : ¬ Special G p i x) (sy : ¬ Special G p j y) : ¬ G.Adj x y := by
  intro edge
  obtain ⟨xd,out,r,walk,off⟩ := a.data m c
  obtain ⟨yd,out',_⟩ := b.data m c
  have g := c.first.toStable
  exact off (regular_walk m g ⟨vx,(g.assigned_index m vx xd).1,sx⟩
    ⟨vy,(g.assigned_index m vy yd).1,sy⟩ ne edge out out' own there walk).1

end BK9.V3.Partition
