import Pendant
import FullRows

/-! # Start the board at any position in the sink -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

open Relation
variable {t : Sides V} {h : P.State G r K}


noncomputable def available (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) := by
  classical
  exact univ.filter fun D : Finset V => ∃ T, P.Ready G r K s b (occupantsHere G s b D) D T

structure Layout (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (b : Bool) (h : P.State G r K) where
  pool : Finset V → Finset V
  start : ∀ D ∈ P.available G r K h.val b, P.Ready G r K h.val b
    (occupantsHere G h.val b D) D (pool D)

theorem layout_exists (h : P.State G r K) (b : Bool) : Nonempty (P.Layout G r K b h) := by
  classical
  have pick (D) (hd : D ∈ P.available G r K h.val b) :
      ∃ T, P.Ready G r K h.val b (occupantsHere G h.val b D) D T := (mem_filter.mp hd).2
  choose! pool start using pick
  exact ⟨⟨pool,start⟩⟩

namespace Layout
variable (l : P.Layout G r K b h)

noncomputable abbrev keys (_l : P.Layout G r K b h) := P.available G r K h.val b

noncomputable def domain (D : Finset V) := occupantsHere G h.val b D ∪ l.pool D

abbrev Place := {a : Finset V × V // a.1 ∈ l.keys ∧ a.2 ∈ l.pool a.1}

abbrev label (a : l.Place) := a.val.1

/-- The original names of the spare vertices serve as place indices.
A permutation tracks their current occupants. -/
structure Position where
  state : P.State G r K
  path : ReflTransGen (P.Move G r K b) h.val state.val
  outside : ∀ v, (∀ D ∈ l.keys, v ∉ l.domain D) → ∀ c, v ∈ state.val c → v ∈ h.val c
  perm : Equiv.Perm V
  ready : ∀ D ∈ l.keys, P.Ready G r K state.val b (occupantsHere G state.val b D)
    D ((l.pool D).image perm)
  span : ∀ D ∈ l.keys, occupantsHere G state.val b D ∪ (l.pool D).image perm = l.domain D

noncomputable def initial : l.Position where
  state := h
  path := .refl
  outside _ _ _ hv := hv
  perm := Equiv.refl V
  ready D hd := by simpa using l.start D hd
  span D _ := by simp [domain]

variable {l}
namespace Position
variable (p : l.Position)

noncomputable abbrev row (D : Finset V) := occupantsHere G p.state.val b D
noncomputable abbrev spares (D : Finset V) := (l.pool D).image p.perm
def seat (a : l.Place) := p.perm a.val.2

theorem seat_mem (a : l.Place) : p.seat a ∈ p.spares (l.label a) :=
  mem_image_of_mem _ a.property.2

theorem size (hd : D ∈ l.keys) : (p.row D).card = (l.pool D).card + 1 := by
  rw [← (p.ready _ hd).size,card_image_of_injective _ p.perm.injective]

/-- A new domain would miss every installed domain. Its vertices
would therefore be on their original sides. Carry it back along a
return walk: it was already a full ready row at the start. -/
theorem complete (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (sink : Sink (P.Move G r K b) h.val) : P.available G r K p.state.val b = l.keys := by
  classical
  refine Subset.antisymm ?_ (fun D hd => mem_filter.mpr ⟨mem_univ _,_,p.ready D hd⟩)
  intro D hd
  by_contra missing
  obtain ⟨T,d⟩ := (mem_filter.mp hd).2
  have unchanged (v) (hv : v ∈ p.row D ∪ T) : ∀ c, v ∈ p.state.val c → v ∈ h.val c := by
    apply p.outside
    intro E he
    rw [← p.span E he]
    exact Finset.disjoint_left.mp (d.separate m sel (p.ready E he)
      (fun eq => missing (eq.symm ▸ he))) hv
  have back : P.Ready G r K h.val b (p.row D) D T :=
    ⟨d.domain.along m sel (sink _ p.path),
     fun _ hv => unchanged _ (mem_union_left _ hv) _ (d.here hv),
     fun _ hv => unchanged _ (mem_union_right _ hv) _ (d.away hv),d.size,d.width⟩
  have eq := d.full_row m sel (fixed_eq m sel sink p.path).symm rfl back rfl
  apply missing
  exact mem_filter.mpr ⟨mem_univ _,T,eq ▸ back⟩

theorem active_key (sel : P.Selected G r K) (m : Reverse.Minimum G)
    (sink : Sink (P.Move G r K b) h.val)
    (j : Witness G (p.state.val b) J W) (sx : Surviving J W x) (sy : HighAt J W y)
    (xy : J.Adj x y) (no : ¬ P.Reserved G p.state.val b J W (releaseGroup G (p.state.val b) x)) :
    ∃ D ∈ l.keys, x ∈ p.row D ∧ y ∈ p.row D := by
  classical
  let s := p.state.val
  let D := carrier G (anchors G (s (!b)) x)
  have c := p.state.property
  have rx : Release G (s b) x :=
    ⟨j.sub sx.1,(j.saturated (c.1.1.1 b).1 (m.degree_le _) sx.1 sx.2.1).1⟩
  have ry : Release G (s b) y :=
    ⟨j.sub sy.1,(j.saturated (c.1.1.1 b).1 (m.degree_le _) sy.1 sy.2.ge).1⟩
  have id : releaseGroup G (s b) x = p.row D := sel.read_group m c rx rfl
  obtain ⟨T,a⟩ := (sel.group_cases m c j ⟨sx.1,le_antisymm ((card_le_card (j.anchors_le x)).trans
    (j.upper (c.1.1.1 b).1 (m.degree_le _) sx.1)) sx.2.1⟩ sy xy).2.resolve_left no
  refine ⟨D,?_,id.le (mem_filter.mpr ⟨rx.1,rx,.inl rfl⟩),
    id.le (mem_filter.mpr ⟨ry.1,ry,.inr (j.edges xy)⟩)⟩
  rw [← p.complete sel m sink]
  refine mem_filter.mpr ⟨mem_univ _,T,?_⟩
  change P.Ready G r K s b (p.row D) D T
  rw [← id]
  exact a

end Position
end Layout
#print axioms layout_exists
#print axioms Layout.Position.complete
#print axioms Layout.Position.active_key
end ThreeEdges.Support.Policy
