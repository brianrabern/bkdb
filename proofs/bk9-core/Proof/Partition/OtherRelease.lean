import Partition.ForcedDesignation

/-! # A353 v2 VI §2. Equal-cost releases on the nonordinary side -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i j x y z : V} {p q r : Position V} {Q R T : Finset V}

structure Repair (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (x y : V) : Prop where
  hole : Hole p.B p.H x
  old : y ∈ p.B
  no : ¬ Free G (insert x p.B)
  big : cost G (insert x p.B) = cost G p.B + 5
  free : Free G ((insert x p.B).erase y)
  eq : cost G (insert x p.B) = cost G ((insert x p.B).erase y) + 5

theorem Repair.move (c : Repair G q x y) (m : Reverse.Minimum G) (g : Good G q) :
    ∃ r, Move G q r ∧ r.B = (insert x q.B).erase y ∧ r.H = q.H ∧
      ∀ i Q z, q.left i = some (Q,z) → y ∈ Q → r.left i = some ((insert x Q).erase y,y) := by
  have step := Local.nonordinary m g c.hole c.old c.no c.free (Nat.add_right_cancel
    (c.eq.symm.trans c.big)) c.big
  obtain ⟨r,reg⟩ := (step.good m g).register m
  refine ⟨r,.inl ⟨_,.inl step,reg⟩,reg.1.symm,reg.2.1.symm,?_⟩
  intro i Q z lab yq
  exact reg.2.2.2.1.keep i _ _ (by simp [revise,lab,yq])

theorem Repair.actual_mem (c : Repair G q x y) (m : Reverse.Minimum G) (g : Good G q)
    (lab : q.left i = some (R,z)) (yr : y ∈ R) : x ∈ actual G q i := by
  obtain ⟨r,step,_,_,keep⟩ := c.move m g
  exact actual_in (.single step) (keep i _ _ lab yr) (mem_erase.mpr
    ⟨fun e => c.hole.1 (e.symm ▸ c.old),mem_insert_self _ _⟩)

theorem Ordinary.other_release (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) (sub : Q ⊆ insert x q.H) (five : G.IsNClique 5 Q) :
    ∃ y ∈ Q.erase x, Repair G q.flip x y := by
  have g := (b.stable m).flip
  have h := g.primary
  have hole : Hole q.flip.B q.flip.H x := a.hole.flip
  have xq := five_mem h.left sub five
  have no : ¬ Free G (insert x q.H) := fun f => f _ sub five
  have old (y : V) (hy : y ∈ Q.erase x) : y ∈ q.H :=
    (mem_insert.mp (sub (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
  by_cases uniq : Unique G (insert x q.H) Q
  · have big : cost G (insert x q.H) = cost G q.H + 5 := by
      have high : cost G (insert x q.H) + (lost G q.H x).card = cost G q.H + degIn G q.H x :=
        h.activation_gain hole no
      have deg := (a.degrees m b).2
      have fail : ¬ cost G (insert x q.H) ≤ cost G q.H + 4 := by
        intro small
        obtain ⟨j,ord⟩ := g.toReady.ordinary hole uniq small
        exact a.unique_side m b ⟨j,_,ord⟩
      omega
    obtain ⟨y,hy,eq⟩ := h.second_release hole (m.degree_le _) uniq big
    exact ⟨y,hy,hole,old _ hy,no,big,uniq.release (mem_erase.mp hy).2,eq⟩
  have other : ∃ P ⊆ insert x q.H, G.IsNClique 5 P ∧ Q ≠ P := by
    by_contra! bad
    exact uniq ⟨sub,five,fun P ps pf => (bad _ ps pf).symm⟩
  obtain ⟨P,ps,pf,ne⟩ := other
  have four := (multiple_six h.left (h.hole_upper (m.degree_le _) hole) sub ps five pf ne).1
  obtain ⟨y,hit,diff⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < (Q ∩ P).card by rw [card_singleton,four]; decide)
  have yq := mem_erase.mpr (show y ≠ x ∧ y ∈ Q from
    ⟨fun e => diff (mem_singleton.mpr e),(mem_inter.mp hit).1⟩)
  obtain ⟨next,big,eq,_⟩ := h.multiple_exchange hole m.degree_le sub ps five pf ne hit
  exact ⟨y,yq,hole,old _ yq,no,big,next.left,eq⟩

end BK9.V3.Partition
