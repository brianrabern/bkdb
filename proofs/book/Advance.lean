import Layout

/-! # A single transposition updates every place on the board -/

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

namespace Layout
variable {l : P.Layout G r K b h}
namespace Position
variable (p : l.Position)


omit [Fintype V] in
private theorem swap_off (xout : x ∉ T) (wout : w ∉ T) :
    T.image (Equiv.swap x w) = T := by
  have eq : Set.EqOn (Equiv.swap x w) id ↑T := fun _ h =>
    Equiv.swap_apply_of_ne_of_ne (fun e => xout (e ▸ h)) (fun e => wout (e ▸ h))
  rw [image_congr eq,image_id]

omit [Fintype V] in
private theorem swap_on (xout : x ∉ T) (hw : w ∈ T) :
    T.image (Equiv.swap x w) = insert x (T.erase w) := by
  conv => lhs; rw [← insert_erase hw]
  rw [image_insert,Equiv.swap_apply_right,swap_off (fun h => xout (mem_of_mem_erase h))
    (notMem_erase w T)]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) h.val)
include m sel

theorem distinct (a c : l.Place) (ne : c ≠ a) : p.seat c ≠ p.seat a := by
  intro eq
  by_cases same : l.label c = l.label a
  · exact ne (Subtype.ext (Prod.ext same (p.perm.injective eq)))
  have dis := (p.ready _ c.property.1).separate m sel (p.ready _ a.property.1) same
  exact Finset.disjoint_left.mp dis (mem_union_right _ (p.seat_mem c))
    (mem_union_right _ (eq.symm ▸ p.seat_mem a))

include sink
private theorem read_after (hd : D ∈ l.keys)
    (path : ReflTransGen (P.Move G r K b) h.val t)
    (new : P.Ready G r K t b R D T) (size : T.card = (l.pool D).card) :
    R = occupantsHere G t b D := by
  apply (l.start D hd).full_row m sel (fixed_eq m sel sink path) rfl new
  rw [← new.size,size,(l.start D hd).size]

/-- The only changing spare is the selected one. Membership persists
for every other occupant, even when tracking a carrier outside the list. -/
theorem advance (a : l.Place) (hx : x ∈ p.row (l.label a))
    (move : P.Move G r K b p.state.val (exchange p.state.val b x (p.seat a))) :
    ∃ q : l.Position, q.state.val = exchange p.state.val b x (p.seat a) ∧
      q.seat a = x ∧ (∀ c, c ≠ a → q.seat c = p.seat c) ∧
      ∀ D v, v ∈ p.row D → v ≠ x → v ∈ q.row D := by
  classical
  let w := p.seat a
  let t := exchange p.state.val b x w
  have path : ReflTransGen (P.Move G r K b) h.val t := p.path.tail move
  have cur : (P.chosen G r).current K t := by
    obtain ⟨_,_,_,_,_,_,_,next⟩ := move
    exact next
  let perm := p.perm.trans (Equiv.swap x w)
  have act := p.ready (l.label a) a.property.1
  have ws : w ∈ p.spares (l.label a) := p.seat_mem a
  have here := act.here hx
  have far (D) (hd : D ∈ l.keys) : x ∉ p.spares D := fun k =>
    Finset.disjoint_left.mp (p.state.property.1.1.1 b).1.disj here ((p.ready _ hd).away k)
  have install (D) (hd : D ∈ l.keys) :
      P.Ready G r K t b (occupantsHere G t b D) D ((l.pool D).image perm) ∧
      occupantsHere G t b D ∪ (l.pool D).image perm = l.domain D := by
    suffices ∃ R, P.Ready G r K t b R D ((l.pool D).image perm) ∧
        R ∪ (l.pool D).image perm = l.domain D by
      obtain ⟨R,n,eq⟩ := this
      rw [← read_after m sel sink hd path n (card_image_of_injective _ perm.injective)]
      exact ⟨n,eq⟩
    have id : (l.pool D).image perm = (p.spares D).image (Equiv.swap x w) := by
      rw [spares,image_image]; rfl
    rw [id,← p.span D hd]
    by_cases same : D = l.label a
    · subst D
      rw [swap_on (far _ hd) ws]
      obtain ⟨n,eq⟩ := act.turn m sel hx ws move
      exact ⟨_,n,eq⟩
    have old := p.ready D hd
    have dis := old.separate m sel act same
    have xo : x ∉ p.row D := fun k =>
      Finset.disjoint_left.mp dis (mem_union_left _ k) (mem_union_left _ hx)
    have wo : w ∉ p.spares D := fun k =>
      Finset.disjoint_left.mp dis (mem_union_right _ k) (mem_union_right _ ws)
    rw [swap_off (far _ hd) wo]
    exact ⟨_,old.untouched m sel move xo wo,rfl⟩
  have outside (v) (out : ∀ D ∈ l.keys, v ∉ l.domain D) (c) (hv : v ∈ t c) : v ∈ h.val c := by
    have miss := out (l.label a) a.property.1
    rw [← p.span _ a.property.1] at miss
    have nx : v ≠ x := fun e => miss (mem_union_left _ (e.symm ▸ hx))
    have nw : v ≠ w := fun e => miss (mem_union_right _ (e.symm ▸ ws))
    apply p.outside v out c
    by_cases eq : c = b
    · simpa [t,exchange,eq,nw,nx] using hv
    · simpa [t,exchange,eq,Bool.eq_not_of_ne eq,nx,nw] using hv
  let q : l.Position := ⟨⟨t,cur⟩,path,outside,perm,fun D hd => (install D hd).1,
    fun D hd => (install D hd).2⟩
  refine ⟨q,rfl,Equiv.swap_apply_right x w,?_,?_⟩
  · intro c ne
    exact Equiv.swap_apply_of_ne_of_ne
      (show p.seat c ≠ x from fun e => far _ c.property.1 (e ▸ p.seat_mem c))
      (p.distinct m sel a c ne)
  intro D v hv ne
  obtain ⟨k,no⟩ := mem_sdiff.mp hv
  obtain ⟨vd,vs⟩ := mem_inter.mp k
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨vd,?_⟩,fun z => no (fixed_sub m sel (.single move) z)⟩
  change v ∈ exchange p.state.val b x w b
  simp [exchange,vs,ne]

#print axioms advance
end Position
end Layout
end ThreeEdges.Support.Policy
