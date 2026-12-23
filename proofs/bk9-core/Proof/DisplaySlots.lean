import SmallOrders
import Slots.Partners

/-! # Moving edges at the chosen minimum, XV §§3–4 -/

namespace BK9.V3.Slots.Displays
open Finset SimpleGraph
open scoped Classical
variable {V N A : Type*} [DecidableEq V] [Fintype V] [Fintype N] [DecidableEq N]
    {G K : SimpleGraph V} {F : Restriction A N V} (D : Displays G F)
    {s : A} {blocked : N → Finset V} {x y : V} {n m : N}

/-- Pull the XV §3 classification on the original matching back to a row. -/
def exceptional (x : V) : Prop :=
  ∃ n, x ∈ F.family.pool n ∧ D.matching.kind n = .exceptional

omit [Fintype V] [Fintype N] [DecidableEq N] in
theorem pool_unique (hx : x ∈ F.family.pool n) (hy : x ∈ F.family.pool m) : n = m :=
  by_contra fun ne => Finset.disjoint_left.mp (F.disjoint ne) hx hy

theorem exceptional_iff (hx : x ∈ F.family.pool n) :
    D.exceptional x ↔ D.matching.kind n = .exceptional := by
  refine ⟨?_,fun h => ⟨n,hx,h⟩⟩
  rintro ⟨k,hk,kind⟩
  exact pool_unique hk hx ▸ kind

theorem opposing_edge (hx : x ∈ F.family.pool n) (hy : y ∈ F.family.pool m)
    (pair : D.pair s x y) (no : ¬ D.exceptional y) :
    ∃ e : D.Edge, D.matching.against n m e ∧ D.matching.survives F.family s e ∧
      D.candidate n e = x := by
  obtain ⟨e,ord,live⟩ := D.surviving_edge hx hy pair
  have kn := mt (D.exceptional_iff hy).mpr no
  have le := D.left_mem e
  have re := D.right_mem e
  rcases ord with h | h
  · rw [h] at le re
    have nl := pool_unique hx le
    exact ⟨e,⟨.inl ⟨nl,pool_unique hy re⟩,kn⟩,live,by rw [candidate,ite_eq_left nl,h]⟩
  · rw [h] at le re
    have nr := pool_unique hx re
    have nl : n ≠ D.left e := nr ▸ (D.distinct e).symm
    exact ⟨e,⟨.inr ⟨nr,pool_unique hy le⟩,kn⟩,live,by rw [candidate,ite_eq_right nl,h]⟩

variable [DecidableRel K.Adj] {R : Finset V}

/-- Links from N to the matching at a single state. The last clause
requires protection marks on terminal triangles to have been excluded. -/
structure Visible (s : A) (K : SimpleGraph V) [DecidableRel K.Adj] (R : Finset V) : Prop where
  moving : ∀ x, HighAt K R x → ∃ n, F.family.high s n x
  same : ∀ {x y n m}, HighAt K R x → HighAt K R y → K.Adj x y →
    x ∈ F.family.pool n → y ∈ F.family.pool m → n = m
  terminal : ∀ {T x y}, LowTriangle K R T x y → D.pair s x y

theorem terminal_slots (sol : Matching.Solution F.family D.matching blocked s)
    (h : CriticalOn K R) (cap : ∀ v ∈ R, degIn K R v ≤ 5) (vis : D.Visible s K R) :
    TerminalSlots K R D.exceptional := by
  constructor
  · intro T x y d
    obtain ⟨dx,dy⟩ := d.tip_high h cap
    obtain ⟨n,_,hx⟩ := vis.moving _ dx
    obtain ⟨m,_,hy⟩ := vis.moving _ dy
    by_cases no : D.exceptional y
    · exact .inr no
    obtain ⟨e,edge,live,_⟩ := D.opposing_edge hx hy (vis.terminal d) no
    exact .inl ⟨n,hx,(sol.discard n m e edge live).1⟩
  · intro T U x y z w d f xz
    obtain ⟨dx,dy⟩ := d.tip_high h cap
    obtain ⟨fz,fw⟩ := f.tip_high h cap
    obtain ⟨n,_,hx⟩ := vis.moving _ dx
    obtain ⟨m,_,hy⟩ := vis.moving _ dy
    obtain ⟨k,_,hz⟩ := vis.moving _ fz
    obtain ⟨l,_,hw⟩ := vis.moving _ fw
    have eq := vis.same dx fz xz hx hz
    subst k
    by_contra! no
    obtain ⟨e,edge,live,ce⟩ := D.opposing_edge hx hy (vis.terminal d) no.1
    obtain ⟨r,edge',live',cr⟩ := D.opposing_edge hz hw (vis.terminal f) no.2
    have eq := sol.at_most_one n m l e r edge edge' live live'
    subst r
    exact xz.ne (ce.symm.trans cr)

end BK9.V3.Slots.Displays
