import Partition.ChangingIndex

/-! # A353 v2 VII §3. Locking an indexed four to a protected label on H -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I A K R : Finset V}
  {l k : Lift V} {x y i z : V}

/-- The B four has an index, even if it has no label. The H four is
labelled. Their two supports use exactly eight rows. -/
structure Bond (G : SimpleGraph V) (l : Lift V) (I : Finset V) (i : V)
    (A K : Finset V) : Prop where
  node : FourIndex G l I
  five : G.IsNClique 5 A
  clique : G.IsClique (K : Set V)
  eight : (A ∪ K).card = 8
  left : support G (l.rows I) = (A : Set V)
  right : ∃ R z, l.state.right i = some (R,z) ∧ support G R = (K : Set V)

theorem Stage.books (g : Stage G p D l) (m : Reverse.Minimum G)
    (walk : ReflTransGen (Transit G p D) l k) :
    Fixed G l.state.left k.state.left ∧ Fixed G l.state.right k.state.right := by
  have t := (g.reached m walk).tied
  exact ⟨g.tied.first.terminal.between m g.tied.first.toReady g.tied.path t.path,
    g.tied.flip.first.terminal.between m g.tied.flip.first.toReady g.tied.flip.path t.flip.path⟩

theorem Bond.reached (b : Bond G l I i A K) (m : Reverse.Minimum G) (g : Stage G p D l)
    (walk : ReflTransGen (Transit G p D) l k) : Bond G k I i A K := by
  obtain ⟨R,z,lab,eq⟩ := b.right
  obtain ⟨T,w,other,key⟩ := (g.books m walk).2 _ _ _ lab
  exact ⟨(b.node.walk m walk).1,b.five,b.clique,b.eight,
    (g.support_eq m b.node walk).trans b.left,T,w,other,key.trans eq⟩

theorem Bond.cover (b : Bond G l I i A K) (g : Good G l.state)
    (lab : l.state.right i = some (R,z)) : l.rows I ∪ R = A ∪ K := by
  obtain ⟨T,w,old,key⟩ := b.right
  rw [lab] at old
  cases old
  have u := g.right.label _ _ _ lab
  have sub : l.rows I ⊆ A := (occupants _).trans b.left.le
  have inc : R ⊆ K := (occupants _).trans key.le
  apply eq_of_subset_of_card_le (union_subset_union sub inc)
  rw [card_union_of_disjoint (g.primary.disj.mono b.node.sub u.sub),b.eight,
    b.node.four.card_eq,u.four.card_eq]

theorem Bond.representative (b : Bond G l I i A K) (g : Good G l.state)
    (lab : l.state.right i = some (R,z)) (hit : Completes G (l.rows I) x) : x ∈ R := by
  have xa : x ∈ A := b.left.le (show x ∈ support G (l.rows I) from .inr hit)
  have mem := mem_union_left K xa
  rw [← b.cover g lab] at mem
  exact (mem_union.mp mem).resolve_left hit.outside

theorem Bond.completion (b : Bond G l I i A K) (g : Good G l.state)
    (lab : l.state.right i = some (R,z)) (hit : Completes G R x) : x ∈ l.rows I := by
  obtain ⟨T,w,old,key⟩ := b.right
  rw [lab] at old
  cases old
  have xk : x ∈ K := key.le (show x ∈ support G R from .inr hit)
  have mem := mem_union_right A xk
  rw [← b.cover g lab] at mem
  exact (mem_union.mp mem).resolve_right hit.outside

theorem Bond.paired (b : Bond G l I i A K) (m : Reverse.Minimum G)
    (g : Good G l.state) (lab : l.state.right i = some (R,z)) (own : x ∈ l.state.H)
    (save : cost G l.state.H = cost G (l.state.H.erase x) + 5) :
    x ∈ R ↔ l.rows I = anchors G l.state.B x := by
  have label := g.right.label _ _ _ lab
  constructor
  · intro xr
    exact g.primary.flip.opp_coincide m.degree_le own save b.node.sub b.node.four
      (b.completion g lab label.record) (label.record _ xr).symm
  intro eq
  exact b.representative g lab (by rw [eq]; exact fun _ h => (mem_anchors.mp h).2)

end BK9.V3.Partition
