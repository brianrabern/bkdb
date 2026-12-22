import Reverse.Faces

/-! Local hypotheses for permitting departures. Ordinary means that a
vertex belongs to none of the fixed groups. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J Q R A E : Finset V} {y x p z : V} {X : Finset (Finset V)}

def Member (G : SimpleGraph V) (X : Finset (Finset V)) (x : V) : Prop :=
  ∃ Q, Fixed G Q X ∧ x ∈ Q

def Touch (G : SimpleGraph V) (X : Finset (Finset V)) (x : V) : Prop :=
  ∃ v, Member G X v ∧ G.Adj x v

structure Block (G : SimpleGraph V) [DecidableRel G.Adj] (H Q : Finset V) : Prop where
  sub : Q ⊆ H
  four : G.IsNClique 4 Q
  tight : ∀ x ∈ Q, degIn G H x = 3

theorem Block.closed (a : Block G D Q) (hx : x ∈ Q) (hy : y ∈ D)
    (h : G.Adj x y) : y ∈ Q := by
  have u : anchors G Q x ⊆ anchors G D x := filter_subset_filter _ a.sub
  have l : degIn G D x ≤ degIn G Q x := by
    have := clique_deg a.four hx
    rw [a.tight _ hx]
    omega
  have e := eq_of_subset_of_card_le u l
  have m : y ∈ anchors G Q x := by rw [e]; exact mem_anchors.mpr ⟨hy,h⟩
  exact (mem_anchors.mp m).1

theorem Block.mark_eq (b : Block G D Q) (hy : y ∈ Q) : markSet G (D.erase y) y = Q := by
  apply Subset.antisymm
  · intro v hv
    rcases mem_insert.mp hv with rfl|ha
    · exact hy
    obtain ⟨h,e⟩ := mem_anchors.mp ha
    exact b.closed hy (mem_erase.mp h).2 e
  · intro v hv
    by_cases h : v = y
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_anchors.mpr ⟨mem_erase.mpr ⟨h,b.sub hv⟩,
        b.four.isClique hy hv (Ne.symm h)⟩)

variable [Fintype V]

def Active (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Prop :=
  ∃ y D R, Face G univ y D R ∧ Q = markSet G R y

theorem Stable.ordinary (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (hy : y ∈ removable G Dᶜ 3) (no : ¬ Member G X y) :
    ∃ E, Ordinary G (insert y D) y X E := by
  have n := mem_compl.mp (mem_removable.mp hy).1
  have s' : Stable G ((insert y D).erase y) X := by rwa [erase_insert n]
  have h' : y ∈ removable G ((insert y D).erase y)ᶜ 3 := by rwa [erase_insert n]
  rcases s'.toBest.moves g f (mem_insert_self ..) h' with h|⟨Q,E,Z,a⟩
  · exact h
  exact False.elim (no ⟨Q,a.fixed s' (g.overlap f) f,a.present⟩)

theorem Stable.low (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (hy : y ∈ removable G Dᶜ 3) (no : ¬ Member G X y) :
    degIn G Dᶜ y = 3 ∧ degIn G (cut X) y = 0 ∧ degIn G D y = 6 := by
  obtain ⟨_,o⟩ := s.ordinary g f hy no
  have hi := o.full
  rw [degIn_insert_self] at hi
  have h := (s.split.1.feasible hy).degIn_add_le.trans (g.degree_le y)
  rw [degIn_erase_self] at h
  have := s.split.1.degree g hy
  exact ⟨by omega,o.miss,hi⟩

theorem Block.rem (b : Block G Dᶜ Q) (s : Split G D) (g : Minimum G)
    (hx : x ∈ Q) : x ∈ removable G Dᶜ 3 := by
  obtain ⟨v,hv⟩ := s.2
  have vq : v ∈ Q := by
    by_contra no
    have sub : Q ⊆ Dᶜ.erase v :=
      fun u hu => mem_erase.mpr ⟨by grind,b.sub hu⟩
    obtain ⟨c,hc,ha⟩ := (mem_removable.mp hv).2
    have r : Set.MapsTo c Q (range 3) := fun _ h => mem_range.mpr (hc _ (sub h))
    have i : Set.InjOn c Q := by
      intro a h u k eq
      by_contra ne
      exact ha _ (sub h) _ (sub k) (b.four.isClique h k ne) eq
    have := card_le_card_of_injOn c r i
    rw [b.four.card_eq,card_range] at this
    omega
  by_cases e : v = x
  · exact e ▸ hv
  exact low_propagates (s.not_three g) hv (b.tight _ vq).le (b.sub hx)
    (b.four.isClique vq hx e)

theorem Block.active (b : Block G Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (no : ∀ v ∈ Q, ¬ Member G X v) : Active G Q := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by rw [b.four.card_eq]; decide)
  have eq := b.mark_eq hv
  refine ⟨v,D,Dᶜ.erase v,⟨s.split.1.feasible (b.rem s.split.1 g hv),?_,?_,?_,?_⟩,eq.symm⟩
  · rw [eq,insert_erase (b.sub hv)]
    exact ⟨b.four,b.tight⟩
  · rw [eq]
    exact fun h => (s.low g f (b.rem s.split.1 g h) (no _ h)).2.2
  · rw [eq]
    exact fun h => s.split.1.not_five g (b.rem s.split.1 g h)
  · rw [eq]
    exact fun x hx => mem_compl.mp (b.sub hx)

end BK9.Reverse
