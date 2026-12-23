import Carriers

/-!
# Stabilizing carriers without histories

On each side specify which carriers to record. Among full primary
minima keeping the initial complete carriers, maximize the upward
closure of the recorded carriers. Its minimal members are the carriers
themselves. Replacing one by a subset can therefore only preserve it.
-/

namespace ThreeEdges.Support
open Finset SimpleGraph BK9 BK9.V3.Partition

abbrev Policy (V : Type) := Bool → Finset V → Prop

namespace Policy
variable {V : Type} [DecidableEq V] [Fintype V]
    (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]

def has (s : Sides V) (b : Bool) (D : Finset V) :=
  P b D ∧ ∃ Q, Face G (s b) Q ∧ carrier G Q = D

noncomputable def upper (s : Sides V) : Finset (Bool × Finset V) := by
  classical
  exact univ.filter fun p => ∃ D, P.has G s p.1 D ∧ D ⊆ p.2

/-- Reserve complete carriers already present at the starting state. -/
def retains (s t : Sides V) :=
  ∀ b (D : Finset V), G.IsClique (D : Set V) → P.has G s b D → P.has G t b D

def Best (s : Sides V) :=
  Complete G s ∧ ∀ t, Complete G t → P.retains G s t →
    (P.upper G t).card ≤ (P.upper G s).card

/-- A full state in the chosen family. -/
def With (r s : Sides V) := Complete G s ∧ P.upper G s = P.upper G r

variable {G} {s t r : Sides V} {b : Bool} {D Q : Finset V} {x w : V}

theorem best_exists (seed : Complete G s) : ∃ r, P.Best G r ∧ P.retains G s r := by
  classical
  let choices := univ.filter fun t => Complete G t ∧ P.retains G s t
  have init : s ∈ choices := mem_filter.mpr ⟨mem_univ _,seed,fun _ _ _ d => d⟩
  obtain ⟨r,hr,h⟩ := exists_max_image choices (fun t => (P.upper G t).card) ⟨s,init⟩
  obtain ⟨_,a,u⟩ := mem_filter.mp hr
  exact ⟨r,⟨a,fun t c v => h t (mem_filter.mpr ⟨mem_univ _,c,fun b D f d =>
    v b D f (u b D f d)⟩)⟩,u⟩

variable {P}

omit [DecidableRel G.Adj] in
theorem mem_upper {p : Bool × Finset V} :
    p ∈ P.upper G s ↔ ∃ A, P.has G s p.1 A ∧ A ⊆ p.2 := by
  classical
  simp [upper]

/-- A single inclusion between the two upper sets suffices to recognize
any face of the new side whose carrier came from the old one. -/
theorem recognize (sub : P.upper G t ⊆ P.upper G s) (h : Complete G s)
    (q : Face G (s b) Q) (present : P.has G t b D) (le : D ⊆ carrier G Q) :
    D = carrier G Q ∧ P.has G s b D := by
  obtain ⟨A,a,inc⟩ := mem_upper.mp (sub (mem_upper.mpr
    (show ∃ A, P.has G t b A ∧ A ⊆ D from ⟨D,present,Subset.rfl⟩) :
      (b,D) ∈ P.upper G t))
  obtain ⟨R,f,eq⟩ := a.2
  have small : carrier G R ⊆ D := eq.symm ▸ inc
  have same := f.antichain (h b).1.left q (small.trans le)
  subst R
  have key := Subset.antisymm le small
  exact ⟨key,(eq.symm.trans key.symm) ▸ a⟩

theorem With.transfer (cs : P.With G r s) (ct : P.With G r t) (d : P.has G s b D) :
    P.has G t b D := by
  obtain ⟨A,a,sub⟩ := mem_upper.mp (show (b,D) ∈ P.upper G t by
    rw [ct.2,← cs.2]; exact mem_upper.mpr ⟨D,d,Subset.rfl⟩)
  obtain ⟨Q,f,h⟩ := d.2
  have eq := (recognize (ct.2.trans cs.2.symm).le cs.1 f a (sub.trans h.ge)).1
  exact (eq.trans h) ▸ a

theorem With.best (br : P.Best G r) (cs : P.With G r s) : P.Best G s :=
  by
  refine ⟨cs.1,fun t h u => ?_⟩
  rw [cs.2]
  exact br.2 t h fun b D f d => u b D f (With.transfer ⟨br.1,rfl⟩ cs d)

/-- No recorded four on this side is broken by deleting x. -/
def clear (P : Policy V) (G : SimpleGraph V) (s : Sides V) (b : Bool) (x : V) :=
  ∀ Q, Face G (s b) Q → P b (carrier G Q) → x ∉ Q

/-- A one-step test before any family, score or holds have been selected. -/
def trial (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (x w : V) :=
  let Q := anchors G (s (!b)) x
  w ∈ Q ∧ Free G (insert w ((s b).erase x)) ∧ Permitted G (insert x Q) w ∧
    P (!b) (carrier G ((insert x Q).erase w))

/-- A local test involving no candidate partner or path of moves. -/
def mobile (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (x : V) :=
  let Q := anchors G (s (!b)) x
  P.clear G s b x ∧ P (!b) (carrier G Q) ∧ Permitted G (insert x Q) x

omit [DecidableRel G.Adj] in
/-- If x sees the entire carrier then replacing a permitted occupant
preserves the carrier exactly. -/
theorem unchanged {Y : Finset V} (f : Face G Y Q) (c : Completes G Q x)
    (perm : Permitted G (insert x Q) w)
    (univ : ∀ v ∈ carrier G Q, v ≠ x → G.Adj x v) :
    carrier G ((insert x Q).erase w) = carrier G Q := by
  refine Subset.antisymm (f.shrink c perm) ?_
  intro v hv
  by_cases e : v ∈ insert x Q
  · by_cases a : v = w
    · subst v
      exact mem_carrier.mpr (.inr fun z hz => (f.four.insert c).isClique e
        (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm)
    exact contained _ _ (mem_erase.mpr ⟨a,e⟩)
  apply mem_carrier.mpr
  right
  intro z hz
  rcases mem_insert.mp (mem_of_mem_erase hz) with rfl | h
  · exact (univ _ hv (fun a => e (mem_insert.mpr (.inl a)))).symm
  exact ((mem_carrier.mp hv).resolve_left fun h => e (mem_insert_of_mem h)) z h

/-- On the source side no recorded four is touched. On the other
side only the support can change. Its carrier can only shrink, and
a clique carrier cannot shrink at all. -/
theorem replace_record (m : Reverse.Minimum G) (h : Complete G s) (rx : Release G (s b) x)
    (off : P.clear G s b x) (test : P.trial G s b x w) {i : Bool} (old : P.has G s i D) :
    ∃ A, P.has G (exchange s b x w) i A ∧ A ⊆ D ∧ (G.IsClique (D : Set V) → A = D) := by
  obtain ⟨mark,R,f,rfl⟩ := old
  by_cases e : i = b
  · subst i
    refine ⟨_,⟨mark,R,⟨?_,f.four,f.extendsTo⟩,rfl⟩,Subset.rfl,fun _ => rfl⟩
    simp only [exchange,↓reduceIte]
    exact fun v hv => mem_insert_of_mem (mem_erase.mpr
      ⟨fun e => off R f mark (e ▸ hv),f.sub hv⟩)
  have other : i = !b := Bool.eq_not_of_ne e
  subst i
  obtain ⟨hw,_,perm,tag⟩ := test
  by_cases hit : w ∈ R
  · have eq := rigid m.degree_le (h b).1 rx f.sub f.four (not_disjoint_iff.mpr ⟨w,hit,hw⟩)
    subst R
    have c : Completes G (anchors G (s (!b)) x) x := fun _ hv => (mem_anchors.mp hv).2
    refine ⟨_,⟨tag,_,?_,rfl⟩,f.shrink c perm,fun cl =>
      unchanged f c perm (fun _ hv ne => cl (mem_carrier.mpr (.inr c)) hv ne.symm)⟩
    simpa only [exchange,ite_eq_right e] using f.replace c hw
  refine ⟨_,⟨mark,R,⟨?_,f.four,f.extendsTo⟩,rfl⟩,Subset.rfl,fun _ => rfl⟩
  simp only [exchange,ite_eq_right e]
  exact fun v hv => mem_insert_of_mem (mem_erase.mpr ⟨fun e => hit (e ▸ hv),f.sub hv⟩)

theorem keep_trial (m : Reverse.Minimum G) (br : P.Best G r) (cs : P.With G r s)
    (rx : Release G (s b) x) (off : P.clear G s b x) (test : P.trial G s b x w) :
    P.With G r (exchange s b x w) := by
  have good := (cs.1.swap_iff m.degree_le rx test.1).mpr test.2.1
  have keep : P.retains G s (exchange s b x w) := by
    intro i D cl old
    obtain ⟨_,a,_,e⟩ := replace_record m cs.1 rx off test old
    exact e cl ▸ a
  have grows : P.upper G s ⊆ P.upper G (exchange s b x w) := by
    intro p hp
    obtain ⟨_,old,sub⟩ := mem_upper.mp hp
    obtain ⟨_,a,le,_⟩ := replace_record m cs.1 rx off test old
    exact mem_upper.mpr ⟨_,a,le.trans sub⟩
  exact ⟨good,(eq_of_subset_of_card_le grows ((cs.best br).2 _ good keep)).symm.trans cs.2⟩

#print axioms best_exists
#print axioms keep_trial
end Policy
end ThreeEdges.Support
