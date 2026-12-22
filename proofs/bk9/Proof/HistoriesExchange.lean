import HistoriesRectangle

/-! A353 v2 VII §2. Local consequences of the wider exchange relation. -/

namespace BK9.V3.Histories
open Finset BK9.V3.Partition

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B C D R : Finset V} {x a u : V}

theorem off_revise {F : Book V} (ux : u ≠ x) (ua : u ≠ a) :
    Off (revise F x a) u ↔ Off F u := by
  constructor
  · intro h i Q w lab
    by_cases hit : a ∈ Q
    · exact fun hq => h i ((insert x Q).erase a) a (by simp [revise, lab, hit])
        (mem_erase.mpr ⟨ua,mem_insert_of_mem hq⟩)
    exact h i Q w (by simp [revise, lab, hit])
  intro h i Q w lab
  obtain ⟨⟨A,z⟩,old,eq⟩ := Option.map_eq_some_iff.mp lab
  have out := h _ _ _ old
  simp only at eq
  split at eq <;> cases eq <;> simp [ux,out]

theorem four_degree (sub : R ⊆ B) (four : G.IsNClique 4 R) (hu : u ∈ R) :
    degIn G B u = 3 + degIn G (B \ R) u := by
  have eq : anchors G R u = R.erase u := by
    ext v
    rw [mem_anchors, mem_erase, and_comm]
    exact and_congr_left fun hv => ⟨fun e => e.ne.symm, fun ne => four.isClique hu hv ne.symm⟩
  calc
    _ = degIn G (R ∪ (B \ R)) u := by rw [union_sdiff_of_subset sub]
    _ = _ := by rw [degIn_union disjoint_sdiff, degIn, eq, card_erase_of_mem hu, four.card_eq]

theorem deg_replaced (out : x ∉ B) (ha : a ∈ B)
    (same : G.Adj u x ↔ G.Adj u a) :
    degIn G ((insert x B).erase a) u = degIn G B u := by
  have xa : x ≠ a := fun e => out (e.symm ▸ ha)
  have swap : (insert x B).erase a = insert x (B.erase a) := erase_insert_of_ne xa
  have hit : degIn G (insert x (B.erase a)) u = degIn G (insert a (B.erase a)) u := by
    unfold degIn anchors
    rw [filter_insert,filter_insert]
    by_cases hx : G.Adj u x
    · simp [hx,same.mp hx,show x ∉ B.erase a from fun h => out (mem_erase.mp h).2]
    simp [hx,mt same.mpr hx]
  rw [swap,hit,insert_erase ha]

variable [Fintype V] {q r s : Position V} {W U : Step V} {l k : Trace V}

/-- Data directly supplied by the concrete wide step and the two book updates. -/
structure Geometry (G : SimpleGraph V) [DecidableRel G.Adj] (q : Position V)
    (x a : V) (r : Position V) : Prop where
  primary : Primary G q.H q.B
  effect : SwapEffect G q.H q.B x a
  recv : r.B = (insert x q.B).erase a
  send : r.H = insert a (q.H.erase x)
  left : r.left = revise q.left x a
  right : r.right = revise q.right a x

def Wider (G : SimpleGraph V) [DecidableRel G.Adj] (W : Step V) : Prop :=
  ∀ ⦃q x a r⦄, W q x a r → Geometry G q x a r

namespace Geometry
variable (e : Geometry G q x a r) (m : Reverse.Minimum G)
include e

theorem out : x ∉ q.B := disjoint_left.mp e.primary.disj e.effect.own

theorem mem : a ∈ q.B := (mem_anchors.mp e.effect.hit).1

theorem edge : G.Adj x a := (mem_anchors.mp e.effect.hit).2

include m

theorem four : G.IsNClique 4 (anchors G q.B x) :=
  (e.primary.opposite (m.degree_le _) e.effect.own e.effect.saves).2.1

theorem cap (hu : u ∈ anchors G q.B x) : degIn G q.B u ≤ 4 := by
  have hole : Hole q.B (q.H.erase x) x := ⟨e.out,notMem_erase _ _⟩
  have h := (e.primary.omit_vertex e.effect.own e.effect.saves).flip
  have ex := (h.four_exits m.degree_le hole (e.four m).card_eq).1
  rw [four_degree ex.sub ex.four hu]
  exact Nat.add_le_add_left (ex.exits _ hu) _

theorem three : degIn G q.B a = 3 := by
  rw [four_degree (R := anchors G q.B x) (filter_subset _ _) (e.four m) e.effect.hit,e.effect.zero]

theorem adjacent (hu : u ∈ q.B) (ua : u ≠ a) : G.Adj u x ↔ G.Adj u a := by
  constructor
  · intro h
    exact (e.four m).isClique (mem_anchors.mpr ⟨hu,h.symm⟩) e.effect.hit ua
  intro h
  by_contra no
  have pos : 0 < degIn G (q.B \ anchors G q.B x) a :=
    card_pos.mpr ⟨u,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hu,fun h' =>
      no (mem_anchors.mp h').2.symm⟩,h.symm⟩⟩
  exact pos.ne' e.effect.zero

theorem keeps (hu : u ∈ q.B) (ua : u ≠ a) :
    u ∈ r.B ∧ degIn G r.B u = degIn G q.B u ∧ (Off r.left u ↔ Off q.left u) := by
  have ux : u ≠ x := fun h => e.out (h ▸ hu)
  rw [e.recv,e.left]
  exact ⟨mem_erase.mpr ⟨ua,mem_insert_of_mem hu⟩,
    deg_replaced e.out e.mem (e.adjacent m hu ua),off_revise ux ua⟩

end Geometry

theorem Walk.sides (h : Walk W q l r) (w : Wider G W) (j : Walk W q l s) :
    r.B = s.B ∧ r.H = s.H := by
  suffices ∀ {t s : Position V}, Walk W t l s → q.B = t.B → q.H = t.H → r.B = s.B ∧ r.H = s.H from
    this j rfl rfl
  clear j
  induction h with
  | nil => intro t s walk B H; cases walk; exact ⟨B,H⟩
  | cons step _ ih =>
    intro t s walk B H
    cases walk with
    | cons step' tail =>
      exact ih tail (by rw [(w step).recv, (w step').recv, B])
        (by rw [(w step).send, (w step').send, H])

omit [DecidableRel G.Adj] [Fintype V] in
theorem Squares.reverse (sq : Squares G W (opposite U)) : Squares G U (opposite W) := by
  intro q x a r y b s h j
  obtain ⟨sep,z,w,u⟩ := sq (show W q.flip y b s.flip from j)
    (show opposite U q.flip x a r.flip by simpa [opposite] using h)
  refine ⟨fun v hv t ht => ⟨(sep t ht v hv).1.symm,fun e => (sep t ht v hv).2 e.symm⟩,
    z.flip,by simpa [opposite] using u,by simpa [opposite] using w⟩

end BK9.V3.Histories
