import EightPlaces
import Closed

/-! # Keeping the records while moving a single vacancy -/

namespace ThreeEdges.Support
open Finset SimpleGraph BK9 BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Policy V}
    {s t r : Sides V} {b : Bool} {x y : V} {D Q : Finset V}

structure Gap (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) (x : V) : Prop where
  prim : ∀ b, Primary G (s b) (s (!b))
  out : ∀ b, x ∉ s b
  filled : ∀ b v, v ≠ x → v ∈ s b ∨ v ∈ s (!b)

theorem Gap.hole (h : Gap G s x) (b) : Hole (s b) (s (!b)) x := ⟨h.out _,h.out _⟩

namespace Policy

/-- Order the records by inclusion of their upper sets and retention
of the clique carriers. This order applies to partial states too. -/
structure Ext (P : Policy V) (G : SimpleGraph V) (s t : Sides V) : Prop where
  up : P.upper G s ⊆ P.upper G t
  keep : P.retains G s t

omit [DecidableRel G.Adj] in
theorem Ext.refl : P.Ext G s s := ⟨Subset.rfl,fun _ _ _ h => h⟩

omit [DecidableRel G.Adj] in
theorem Ext.trans (a : P.Ext G r s) (b : P.Ext G s t) : P.Ext G r t :=
  ⟨a.up.trans b.up,fun i D cl d => b.keep i D cl (a.keep i D cl d)⟩

omit [DecidableRel G.Adj] in
theorem transfer_record (free : Free G (s b)) (eq : P.upper G s = P.upper G t)
    (h : P.has G s b D) : P.has G t b D := by
  obtain ⟨A,d,sub⟩ := mem_upper.mp (show (b,D) ∈ P.upper G t by
    rw [← eq]; exact mem_upper.mpr ⟨_,h,Subset.rfl⟩)
  obtain ⟨B,k,inc⟩ := mem_upper.mp (show (b,A) ∈ P.upper G s by
    rw [eq]; exact mem_upper.mpr ⟨_,d,Subset.rfl⟩)
  obtain ⟨R,f,rfl⟩ := h.2
  obtain ⟨Q,g,rfl⟩ := k.2
  have same := g.antichain free f (inc.trans sub)
  subst R
  exact (show A = carrier G Q from Subset.antisymm sub inc) ▸ d

/-- The omitted five would need a ninth place for the vacancy. -/
theorem Backed.vacant (a : P.Backed G s) (h : Gap G s x)
    (sub : Q ⊆ s b) (four : G.IsNClique 4 Q) (qd : Q ⊆ D) (xd : x ∈ D) : P b D := by
  by_contra no
  obtain ⟨E,k,le⟩ := a b D no
  have g := (k.occupants (h.prim _).left).1
  have dis := (h.prim b).disj.mono sub g.sub
  have lt := card_le_card (insert_subset (mem_union_left E xd)
    (union_subset_union qd (inter_subset_left (s₁ := E) (s₂ := s (!b)))))
  have out : x ∉ Q ∪ (E ∩ s (!b)) :=
    fun m => (mem_union.mp m).elim (fun u => h.out b (sub u)) (fun u => h.out _ (g.sub u))
  rw [card_insert_of_notMem out,card_union_of_disjoint dis,four.card_eq,g.four.card_eq] at lt
  omega

def Peak (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V) :=
  P.Backed G s ∧ ∀ t y, Gap G t y → P.Ext G s t → P.upper G t = P.upper G s

/-- A legal replacement in one side of a primary pair. -/
structure Turn (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (x y : V) : Prop where
  old : y ∈ B
  blocked : ¬ Free G (insert x B)
  free : Free G ((insert x B).erase y)
  same : cost G ((insert x B).erase y) = cost G B
  perm : ∀ Q ⊆ insert x B, G.IsNClique 5 Q → Permitted G Q y

theorem Turn.step (h : Gap G s x) (d : Turn G (s b) x y) :
    ∃ t, Gap G t y ∧ t b = (insert x (s b)).erase y ∧ t (!b) = s (!b) := by
  let t : Sides V := fun i => if i = b then (insert x (s b)).erase y else s i
  have e : t b = (insert x (s b)).erase y := ite_eq_left rfl
  have o : t (!b) = s (!b) := ite_eq_right (by cases b <;> decide)
  have p : Primary G (t b) (t (!b)) := by
    rw [e,o]
    exact ((h.prim b).release_compare (h.hole b) (mem_insert_of_mem d.old) d.free).2 d.same.le
  have l : y ∉ t b := by rw [e]; exact notMem_erase _ _
  have r : y ∉ t (!b) := by rw [o]; exact disjoint_left.mp (h.prim b).disj d.old
  have fill (v) (ne : v ≠ y) : v ∈ t b ∨ v ∈ t (!b) := by
    rw [e,o]
    by_cases vx : v = x
    · exact .inl (mem_erase.mpr ⟨ne,mem_insert.mpr (.inl vx)⟩)
    exact (h.filled b v vx).imp_left fun hv => mem_erase.mpr ⟨ne,mem_insert_of_mem hv⟩
  refine ⟨t,⟨?_,?_,?_⟩,e,o⟩
  · intro i
    rcases eq_or_ne i b with rfl|ne
    · exact p
    rw [Bool.eq_not_of_ne ne,Bool.not_not]
    exact p.flip
  · intro i
    by_cases a : i = b
    · exact a.symm ▸ l
    rw [Bool.eq_not_of_ne a]
    exact r
  intro i v ne
  by_cases a : i = b
  · subst i; exact fill v ne
  rw [Bool.eq_not_of_ne a,Bool.not_not]
  exact (fill v ne).symm

theorem Turn.grow (m : Reverse.Minimum G) (h : Gap G s x) (a : P.Backed G s)
    (d : Turn G (s b) x y) (e : t b = (insert x (s b)).erase y) (o : t (!b) = s (!b)) :
    P.Ext G s t := by
  have change (i D) (old : P.has G s i D) :
      ∃ A, P.has G t i A ∧ A ⊆ D ∧ (G.IsClique (D : Set V) → A = D) := by
    obtain ⟨mark,R,f,rfl⟩ := old
    by_cases ib : i = b
    · subst i
      by_cases hit : y ∈ R
      · obtain ⟨z,cz⟩ := f.extendsTo
        have c : Completes G R x := (h.prim b).replaces m (h.hole b) d.blocked d.free
          d.same f.sub f.four hit cz
        have five := f.four.insert c
        have ok := d.perm _ (insert_subset_insert _ f.sub) five
        have fresh := f.replace c hit
        rw [erase_insert_of_ne (c y hit).ne] at e
        rw [← e] at fresh
        have sub : insert x R ⊆ carrier G ((insert x R).erase y) := by
          intro v hv
          by_cases ne : v = y
          · subst v
            exact mem_carrier.mpr (.inr fun u hu =>
              five.isClique hv (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm)
          exact contained _ _ (mem_erase.mpr ⟨ne,hv⟩)
        exact ⟨_,⟨a.vacant h f.sub f.four ((subset_insert _ _).trans sub)
          (sub (mem_insert_self _ _)),_,fresh,rfl⟩,f.shrink c ok,fun cl =>
            unchanged f c ok (fun _ hv ne => cl (mem_carrier.mpr (.inr c)) hv ne.symm)⟩
      refine ⟨_,⟨mark,R,⟨?_,f.four,f.extendsTo⟩,rfl⟩,Subset.rfl,fun _ => rfl⟩
      rw [e]
      exact fun v hv => mem_erase.mpr ⟨fun z => hit (z ▸ hv),mem_insert_of_mem (f.sub hv)⟩
    rw [Bool.eq_not_of_ne ib] at f ⊢
    rw [← o] at f
    exact ⟨_,⟨Bool.eq_not_of_ne ib ▸ mark,R,f,rfl⟩,Subset.rfl,fun _ => rfl⟩
  constructor
  · intro p hp
    obtain ⟨_,k,le⟩ := mem_upper.mp hp
    obtain ⟨_,v,sub,_⟩ := change _ _ k
    exact mem_upper.mpr ⟨_,v,sub.trans le⟩
  intro i D cl old
  obtain ⟨_,v,_,eq⟩ := change i D old
  exact eq cl ▸ v

end Policy
end ThreeEdges.Support
