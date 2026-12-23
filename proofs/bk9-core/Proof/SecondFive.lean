import IndependentTips
import Tight

/-!
# The contact structure of a proposed second five (C184 v2, first paragraph)

Use the independent-tips bound first on an enlarged core and then on the
original four. The subsequent prescription and colouring argument is separate.
-/

open Finset
namespace BK9.V3.Tips
open Reverse

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {F P : Finset V} {b w x p q : V}

/-- A second five on the edge joining core vertex x to tip b, with P outside
the original four and its two tips. Its order forces P to have three vertices. -/
structure SecondFive (G : SimpleGraph V) (F : Finset V) (b w x : V) (P : Finset V) : Prop where
  display : Display G F b w
  four : F.card = 4
  centre : x ∈ F
  outside : P ⊆ exterior F b w
  five : G.IsNClique 5 (insert x (insert b P))

namespace SecondFive

omit [DecidableRel G.Adj] in
theorem out (s : SecondFive G F b w x P) (hp : p ∈ P) :
    p ∉ F ∧ p ≠ b ∧ p ≠ w := by
  have h := (mem_sdiff.mp (s.outside hp)).2
  simpa only [mem_union, mem_insert, mem_singleton, not_or] using h

omit [DecidableRel G.Adj] in
theorem hits (s : SecondFive G F b w x P) (hp : p ∈ P) :
    G.Adj p x ∧ G.Adj p b := by
  obtain ⟨pf, pb, _⟩ := s.out hp
  have px : p ≠ x := fun h => pf (h.symm ▸ s.centre)
  have i : p ∈ insert x (insert b P) := mem_insert_of_mem (mem_insert_of_mem hp)
  exact ⟨s.five.isClique i (mem_insert_self ..) px,
    s.five.isClique i (mem_insert_of_mem (mem_insert_self ..)) pb⟩

omit [DecidableRel G.Adj] in
theorem three (s : SecondFive G F b w x P) : P.card = 3 := by
  have bp : b ∉ P := fun h => (s.out h).2.1 rfl
  have xp : x ∉ P := fun h => (s.out h).1 s.centre
  have xb := (s.display.left x s.centre).ne.symm
  have card := s.five.card_eq
  rw [card_insert_of_notMem (by simp [xb, xp]), card_insert_of_notMem bp] at card
  omega

/-- If p sees the whole four, then w must see p, so the two original tips
are still independent completions of the enlarged core. -/
theorem enlarged (s : SecondFive G F b w x P) (m : Minimum G) (hp : p ∈ P)
    (full : ∀ v ∈ F, G.Adj p v) : Display G (insert p F) b w := by
  have four : G.IsNClique 4 F :=
    ⟨fun _ i _ j ne => s.display.clique _ i _ j ne, s.four⟩
  have left : ∀ v ∈ insert p F, G.Adj b v := by
    intro v hv
    rcases mem_insert.mp hv with rfl | i
    · exact (s.hits hp).2.symm
    · exact s.display.left v i
  have six : G.IsNClique 6 (insert b (insert p F)) := (four.insert full).insert left
  have wp : G.Adj w p := by
    by_contra miss
    have wo : w ∉ insert b (insert p F) := by
      simp [s.display.ne.symm, (s.out hp).2.2.symm, s.display.out.2]
    have upper := BK9.F.three m six wo (mem_insert_self ..)
      (mem_insert_of_mem (mem_insert_self ..)) (s.out hp).2.1.symm
      (fun h => s.display.nonedge h.symm) miss
    have lower := le_degIn_of_subset (G := G)
      (show F ⊆ insert b (insert p F) from
        (subset_insert p F).trans (subset_insert b _)) s.display.right
    rw [s.four] at lower
    omega
  refine ⟨MuleLemmas.clique_insert s.display.clique (fun v i => (full v i).symm),
    s.display.size.trans (card_le_card (subset_insert p F)), s.display.ne,
    s.display.nonedge, left, ?_⟩
  intro v hv
  rcases mem_insert.mp hv with rfl | i
  · exact wp
  · exact s.display.right _ i

/-- Every other member of P has three contacts with the enlarged display.
It cannot be a partial contact of its core. -/
private theorem other_complete (s : SecondFive G F b w x P) (m : Minimum G)
    (hp : p ∈ P) (large : Display G (insert p F) b w) (hq : q ∈ P) (ne : q ≠ p) :
    ∀ v ∈ F, G.Adj q v := by
  have qout : q ∈ exterior (insert p F) b w := by
    obtain ⟨qf, qb, qw⟩ := s.out hq
    simp [exterior, ne, qf, qb, qw]
  obtain ⟨qx, qb⟩ := s.hits hq
  have qp := s.five.isClique (mem_insert_of_mem (mem_insert_of_mem hq))
    (mem_insert_of_mem (mem_insert_of_mem hp)) ne
  intro v hv
  by_contra miss
  have hi := large.partial_contacts m.childMinimal qout
    (mem_insert_of_mem s.centre) (mem_insert_of_mem hv) qx.symm (fun h => miss h.symm)
  have lo := le_degIn_of_subset (G := G) (v := q)
    (show ({p, x, b} : Finset V) ⊆ insert p F ∪ {b, w} by
      simp [insert_subset_iff, s.centre]) (by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact qp
        · exact qx
        · exact qb)
  have px : p ≠ x := fun eq => (s.out hp).1 (eq.symm ▸ s.centre)
  have xb := (s.display.left x s.centre).ne.symm
  have cnt : ({p, x, b} : Finset V).card = 3 := by simp [px, (s.out hp).2.1, xb]
  rw [cnt] at lo
  omega

/-- No vertex of P is complete to the original core. -/
theorem no_complete (s : SecondFive G F b w x P) (m : Minimum G) (hp : p ∈ P) :
    ¬ ∀ v ∈ F, G.Adj p v := by
  intro full
  have large := s.enlarged m hp full
  have all (q : V) (hq : q ∈ P) : ∀ v ∈ F, G.Adj q v := by
    by_cases h : q = p
    · exact h.symm ▸ full
    · exact s.other_complete m hp large hq h
  have disj : Disjoint F P := disjoint_right.mpr fun _ h => (s.out h).1
  have seven : G.IsNClique 7 (F ∪ P) := by
    refine ⟨?_, by rw [card_union_of_disjoint disj, s.four, s.three]⟩
    intro u hu v hv ne
    rcases mem_union.mp hu with i | i <;> rcases mem_union.mp hv with j | j
    · exact s.display.clique _ i _ j ne
    · exact (all v j _ i).symm
    · exact all u i _ j
    · exact s.five.isClique (mem_insert_of_mem (mem_insert_of_mem i))
        (mem_insert_of_mem (mem_insert_of_mem j)) ne
  have eight : G.IsNClique 8 (insert b (F ∪ P)) := by
    apply seven.insert
    intro v hv
    exact (mem_union.mp hv).elim (s.display.left v) (fun j => (s.hits j).2.symm)
  have wo : w ∉ insert b (F ∪ P) := by
    have wp : w ∉ P := fun h => (s.out h).2.2 rfl
    simp [s.display.ne.symm, s.display.out.2, wp]
  have upper := m.childMinimal.degIn_eight_le_one _ eight w wo
  have lower := le_degIn_of_subset (G := G)
    (show F ⊆ insert b (F ∪ P) from subset_union_left.trans (subset_insert b _))
    s.display.right
  rw [s.four] at lower
  omega

/-- Within the original display each vertex of P sees precisely x and b. -/
theorem contacts (s : SecondFive G F b w x P) (m : Minimum G) (hp : p ∈ P) :
    anchors G (F ∪ {b, w}) p = {x, b} := by
  have h := s.no_complete m hp
  push Not at h
  obtain ⟨v, hv, miss⟩ := h
  obtain ⟨px, pb⟩ := s.hits hp
  have cap := s.display.partial_contacts m.childMinimal (s.outside hp) s.centre hv
    px.symm (fun h => miss h.symm)
  have xb := (s.display.left x s.centre).ne.symm
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [card_pair xb]; exact cap)
  rw [insert_subset_iff, singleton_subset_iff]
  exact ⟨mem_anchors.mpr ⟨mem_union_left _ s.centre, px⟩,
    mem_anchors.mpr ⟨mem_union_right _ (mem_insert_self ..), pb⟩⟩

/-- The form used by the next step of C184 v2. -/
theorem misses (s : SecondFive G F b w x P) (m : Minimum G) (hp : p ∈ P) :
    (∀ t ∈ F.erase x, ¬ G.Adj p t) ∧ ¬ G.Adj p w := by
  have only (t : V) (ht : t ∈ F ∪ {b, w}) (e : G.Adj p t) : t = x ∨ t = b := by
    have i := mem_anchors.mpr ⟨ht, e⟩
    rw [s.contacts m hp, mem_insert, mem_singleton] at i
    exact i
  constructor
  · intro t ht e
    obtain ⟨tx, tf⟩ := mem_erase.mp ht
    have tb := (only t (mem_union_left _ tf) e).resolve_left tx
    exact s.display.out.1 (tb ▸ tf)
  · intro e
    have wx := (only w (by simp) e).resolve_right s.display.ne.symm
    exact s.display.out.2 (wx.symm ▸ s.centre)

end SecondFive
end BK9.V3.Tips
