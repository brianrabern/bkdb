import HistoriesNodes

/-! A353 v2 VII §4. Transport a declaration past the given opposite
walk, then extend the reduced colouring by that declaration. -/

namespace BK9.V3.Histories
open Finset BK9.V3.Partition

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q r s p : Position V} {W U : Step V} {l k : Trace V}
  {x a u v z b : V} {D E R O P Q B : Finset V}

/-- Old declarations relative to the initiating side. -/
structure Held (G : SimpleGraph V) [DecidableRel G.Adj] (q : Position V)
    (D : Finset V) : Prop where
  sub : D ⊆ q.H
  degree : ∀ d ∈ D, 4 ≤ degIn G q.H d
  off : ∀ d ∈ D, Off q.right d

theorem outside_le (miss : ∀ d ∈ D, ¬ G.Adj u d) :
    degIn G (((B \ E) ∪ D) \ R) u ≤ degIn G (B \ R) u := by
  apply card_le_card
  intro x hx
  obtain ⟨mem,edge⟩ := mem_anchors.mp hx
  obtain ⟨h,out⟩ := mem_sdiff.mp mem
  have base := (mem_union.mp h).resolve_right (fun i => miss _ i edge)
  exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp base).1,out⟩,edge⟩

variable [Fintype V]

theorem Held.fixed (held : Held G q.flip E) (m : Reverse.Minimum G) (w : Wider G W)
    (h : Walk W q l r) : Held G r.flip E := by
  have keep (u) (hu : u ∈ E) := h.heavy w m (held.sub hu) (held.degree _ hu)
  refine ⟨fun u hu => (keep u hu).1,?_,fun u hu => (keep u hu).2.2.mpr (held.off u hu)⟩
  intro u hu
  exact (held.degree u hu).trans (keep u hu).2.1.ge

theorem Held.other (held : Held G q D) (m : Reverse.Minimum G) (w : Wider G U)
    (h : Walk (opposite U) q k s) : Held G s D := by
  have start : Held G q.flip.flip D := by simpa using held
  simpa using start.fixed m w h.unflip

theorem Node.pool (n : Node G W q D v R O) (m : Reverse.Minimum G)
    (w : Wider G W) (w' : Wider G U) (sq : Squares G W (opposite U))
    (j : Walk (opposite U) q k s) (held : Held G s.flip E) (pick : Pick G q v R O z) :
    Pool G ((s.B \ E) ∪ D) v R O z := by
  have rows (u) (hu : u ∈ R) :=
    (n.use u hu).transport m w sq j w' (n.sub hu)
  have sub : R ⊆ s.B := fun u hu => (rows u hu).1
  have free (u) (hu : u ∈ O) :=
    (n.move u hu).transport m w sq j w' (n.sub (n.options hu))
  have here : O ⊆ (s.B \ E) ∪ D := by
    intro u hu
    obtain ⟨mem,_,eq⟩ := free u hu
    refine mem_union_left _ (mem_sdiff.mpr ⟨mem,fun he => ?_⟩)
    have le : 4 ≤ degIn G s.B u := held.degree u he
    omega
  have zr := n.pick_mem pick
  have miss : ¬ G.Adj v z ∧ ∀ d ∈ D, ¬ G.Adj z d := by
    rcases pick with h|h
    · exact ⟨h.2,n.miss _ h.1⟩
    exact (n.full h.1).miss _ h.2
  refine ⟨n.four,n.options,n.two,here,?_,n.hit,zr,?_,miss.1,?_,pick.imp And.left And.left⟩
  · intro u hu
    have eq := (free _ hu).2.2
    rw [four_degree sub n.four (n.options hu)] at eq
    exact Nat.eq_zero_of_le_zero ((outside_le (E := E) (B := s.B) (R := R) (n.miss _ hu)).trans
      (by omega))
  · rcases pick with h|h
    · exact here h.1
    obtain ⟨i,t,lab⟩ := (n.full h.1).label
    exact mem_union_left _ (mem_sdiff.mpr ⟨sub zr,fun he =>
      (rows z zr).2.1.mp (held.off _ he) i R t lab zr⟩)
  have le := (rows z zr).2.2
  rw [four_degree sub n.four zr] at le
  exact (outside_le (B := s.B) miss.2).trans (by omega)

/-- Consequences of a declaration test. Neither the suffix of a history nor
the simultaneous recurrence of the two nodes enters this definition. -/
structure Declare (G : SimpleGraph V) [DecidableRel G.Adj] (W : Step V)
    (q : Position V) (D : Finset V) (v : V) : Prop where
  mem : v ∈ q.H \ D
  off : Off q.right v
  small : ¬ Large G v
  contacts : 4 ≤ degIn G (q.H \ D) v
  pools : ∃ R O P Q, Node G W q D v R O ∧ Node G W q D v P Q ∧ Disjoint R P

omit [Fintype V] in
theorem Declare.held (d : Declare G W q D v) (h : Held G q D) : Held G q (insert v D) := by
  refine ⟨insert_subset (mem_sdiff.mp d.mem).1 h.sub,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | he
    · exact d.contacts.trans (degIn_mono sdiff_subset _)
    exact h.degree _ he
  intro x hx
  rcases mem_insert.mp hx with rfl | he
  · exact d.off
  exact h.off _ he

theorem Declare.bound (d : Declare G W q D v) (m : Reverse.Minimum G)
    (h : Held G q D) (j : Walk (opposite U) q k s) (w' : Wider G U)
    (disj : Disjoint s.B s.H) : degIn G ((s.B \ E) ∪ D) v ≤ 5 := by
  have hi := d.held h
  have sub : D ⊆ s.H := (h.other m w' j).sub
  have eq : degIn G s.H v = degIn G q.H v :=
    (j.unflip.heavy w' m (mem_sdiff.mp d.mem).1 (hi.degree v (mem_insert_self _ _))).2.1
  have start : degIn G q.H v = degIn G D v + degIn G (q.H \ D) v := by
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset h.sub]
  have total := (degIn_le_degree (G := G) ((s.B \ E) ∪ s.H) v).trans (m.degree_le _)
  have sep : Disjoint (s.B \ E) s.H := disj.mono_left sdiff_subset
  rw [degIn_union sep] at total
  rw [degIn_union (sep.mono_right sub)]
  have := d.contacts
  omega

theorem Declare.extend (d : Declare G W q D v) (m : Reverse.Minimum G)
    (w : Wider G W) (w' : Wider G U) (sq : Squares G W (opposite U))
    (good : Good G q) (h : Held G q D) (j : Walk (opposite U) q k s)
    (disj : Disjoint s.B s.H) (held : Held G s.flip E) (col : ColOn G ((s.B \ E) ∪ D) 4) :
    ColOn G ((s.B \ E) ∪ insert v D) 4 := by
  obtain ⟨R,O,P,Q,n,n',sep⟩ := d.pools
  obtain ⟨z,b,hz,hb,miss⟩ := n.compatible m w good n' sep
  rw [union_insert]
  exact extend_two (n.pool m w w' sq j held hz) (n'.pool m w w' sq j held hb)
    sep miss (d.bound m h j w' disj) col

end BK9.V3.Histories
