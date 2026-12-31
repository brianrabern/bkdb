import BoundaryPropagation

/-! # Different roots, different spanning trees, the same exterior -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace Projection
variable {C B : Finset (Finset V)}

/-- A reachability test. From the landing point we can grow to the whole
family, without using either high neighbour of the port under test. -/
def Spans (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (C : Finset (Finset V)) (D : Finset V) (y : V) :=
  ∀ B ⊆ C, D ∈ B → B ≠ C →
    ∃ U ∈ B, ∃ W ∈ C, W ∉ B ∧ ∃ x, Passage G S U W x ∧ Responsive G W x ∧ ¬G.Adj x y

def Law (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (B : Finset (Finset V)) (w : V → ℤ) :=
  Conserved G (outside S B) w ∧ ∀ v ∈ lo G S, v ∈ outside S B → w v = 0

/-- Across the first cut that stops propagation, every outgoing coefficient
is forced, simultaneously for every exterior law. -/
def Stops (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (C B : Finset (Finset V)) (y : V) :=
  ∀ U ∈ B, ∀ W ∈ C, W ∉ B → ∀ x, Passage G S U W x → Responsive G W x →
    G.Adj x y ∧ ∀ w, Law G S B w → w x = w y

theorem maximal (crit : CriticalOn G S) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (all : ∀ U ∈ C, Component G Ll U) (j : P ∉ C)
    (e : Passage G S D P y) (r : Responsive G D y) (i : D ∈ C)
    : ∃ B ⊆ C, D ∈ B ∧ Signal G S B y ∧ Stops G S C B y := by
  let A := C.powerset.filter fun B => D ∈ B ∧ Signal G S B y
  obtain ⟨B,m,h⟩ := exists_max_image A Finset.card ⟨{D},mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr i),mem_singleton_self _,start crit e.left r⟩⟩
  obtain ⟨k,u,s⟩ := mem_filter.mp m
  have sub := mem_powerset.mp k
  refine ⟨B,sub,u,s,?_⟩
  intro U a W b n x f t
  have off (v) (l : v ∈ W) : ¬G.Adj v y := by
    intro adj
    have w := all W b
    rcases e.cover _ (w.sub l) adj.symm with d|p
    · exact n ((w.unique e.left l d).symm ▸ u)
    exact j ((w.unique e.right l p) ▸ b)
  have skip : x ≠ y := by
    obtain ⟨v,l,q⟩ := degIn_pos_iff.mp (mem_filter.mp f.other).2
    rintro rfl
    exact off _ l q.symm
  have forced (w) (law : Law G S B w) : w y = if G.Adj x y then w x else 0 := by
    by_contra neq
    have sig := grow law.1 law.2 (fun _ k => all _ (sub k)) two a n f t skip neq off
    have le := h (insert W B) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset b sub),
      mem_insert_of_mem u,sig⟩)
    rw [card_insert_of_notMem n] at le
    omega
  have adj : G.Adj x y := by
    obtain ⟨w,g,z,v⟩ := s
    by_contra no
    exact v ((forced w ⟨g,z⟩).trans (ite_eq_right no))
  exact ⟨adj,fun w l => by simpa [adj] using (forced w l).symm⟩

theorem propagate (crit : CriticalOn G S) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (all : ∀ U ∈ C, Component G Ll U) (j : P ∉ C)
    (e : Passage G S D P y) (r : Responsive G D y) (i : D ∈ C)
    (span : Spans G S C D y) : Signal G S C y := by
  obtain ⟨B,k,u,s,h⟩ := maximal crit two all j e r i
  by_cases eq : B = C
  · exact eq ▸ s
  obtain ⟨U,a,W,b,n,x,f,t,g⟩ := span B k u eq
  exact (g (h U a W b n x f t).1).elim

/-- A single connected piece cannot send three independent ports to
the family, even if their landing points and repair trees differ. -/
theorem no_three_signals (crit : CriticalOn G S) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (all : ∀ U ∈ C, Component G Ll U) (j : P ∉ C)
    (size : T.card = 3) (ind : ∀ i ∈ T, ∀ j ∈ T, ¬G.Adj i j)
    (send : ∀ y ∈ T, ∃ D ∈ C, Passage G S D P y ∧ Signal G S C y) :
    False := by
  obtain ⟨x,t⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨D,i,e,_⟩ := send _ t
  have base : Base G S D := ⟨crit,e.left.sub,e.left.nonempty,two⟩
  obtain ⟨c,h⟩ := base.start
  have sub (D) (m : D ∈ C) : outside S C ⊆ S \ D := fun _ a =>
    mem_sdiff.mpr ⟨(out_iff.mp a).1,(out_iff.mp a).2 D m⟩
  have inc := still e.right all j
  have piece : Piece G (outside S C \ P) P := by
    refine ⟨e.right.nonempty,e.right.conn,fun v l => ?_⟩
    exact (Nat.add_le_add_left (degIn_mono (G := G)
      (sdiff_subset_sdiff (sub _ i) (Subset.refl P)) v) _).trans (e.piece.2.cap _ l)
  apply no_independent_three piece inc (smaller h (sub D i)) size ind
  · intro y k
    obtain ⟨U,m,f,_⟩ := send _ k
    have a := mem_sdiff.mp (mem_filter.mp f.port).1
    refine ⟨mem_sdiff.mpr ⟨out_iff.mpr ⟨a.1,fun _ h n => a.2 ((all _ h).sub n)⟩,
      fun n => a.2 (e.right.sub n)⟩,?_⟩
    exact (degIn_mono (sdiff_subset_sdiff (sub _ m) (Subset.refl P)) _).trans (f.free two).2
  intro y k
  obtain ⟨_,_,_,w,u,z,n⟩ := send _ k
  exact ⟨w,u,fun _ a => z _ (e.right.sub a) (inc a),n⟩


/-- Three independent arrivals force a cut carried by neighbours of one of them. -/
theorem forced_cut (crit : CriticalOn G S) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (all : ∀ U ∈ C, Component G Ll U) (j : P ∉ C)
    (size : T.card = 3) (ind : ∀ i ∈ T, ∀ j ∈ T, ¬G.Adj i j)
    (send : ∀ y ∈ T, ∃ D ∈ C, Passage G S D P y ∧ Responsive G D y) :
    ∃ y ∈ T, ∃ D ∈ C, Passage G S D P y ∧ Responsive G D y ∧
      ∃ B ⊂ C, D ∈ B ∧ Signal G S B y ∧ Stops G S C B y := by
  by_contra no
  apply no_three_signals crit two all j size ind
  intro y l
  obtain ⟨D,i,e,r⟩ := send _ l
  obtain ⟨B,k,u,s,h⟩ := maximal crit two all j e r i
  by_cases eq : B = C
  · exact ⟨D,i,e,eq ▸ s⟩
  exact (no ⟨y,l,D,i,e,r,B,⟨k,fun z => eq (Subset.antisymm k z)⟩,u,s,h⟩).elim

#print axioms propagate
#print axioms forced_cut
end Projection
end ThreeEdges.Boundary
