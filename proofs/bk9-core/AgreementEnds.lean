import AgreementCriterion

/-! A connected set with only three contacts at noncut vertices. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {S T A B D : Finset V} {x y i j : V}

theorem connInsert (c : ConnOn G T) (m : j ∈ T) (e : G.Adj i j) :
    ConnOn G (insert i T) := by
  apply connOn_of_root (mem_insert_of_mem m)
  intro k n
  rcases mem_insert.mp n with rfl|l
  · exact .single ⟨e.symm,mem_insert_self ..⟩
  exact Reach.mono (c _ m _ l) (subset_insert ..)

theorem removable (c : ConnOn G T) (p : EndBlock G T A x) (m : i ∈ A.erase x) :
    ConnOn G (T.erase i) := by
  obtain ⟨n,k⟩ := mem_erase.mp m
  have xm := p.subset p.mem
  have within {u} (a : u ∈ A) (b : u ≠ i) : Reach G (T.erase i) x u :=
    Reach.mono (p.twoConn.2 i k x (mem_erase.mpr ⟨n.symm,p.mem⟩) u (mem_erase.mpr ⟨b,a⟩))
      (erase_subset_erase _ p.subset)
  apply connOn_of_root (mem_erase.mpr ⟨n.symm,xm⟩)
  intro u l
  have r := c x xm u (mem_erase.mp l).2
  induction r with
  | refl => exact .refl
  | @tail a b q e ih =>
    by_cases w : b ∈ A
    · exact within w (mem_erase.mp l).1
    have ai : a ≠ i := by
      rintro rfl
      exact w (p.closed _ k n _ e.2 e.1)
    exact (ih (mem_erase.mpr ⟨ai,Reach.mem q xm⟩)).tail ⟨e.1,l⟩

variable [DecidableRel G.Adj]
/-- With at most three marks and all noncut vertices marked, one of
the two ends is a leaf with a single mark. H records double marks. -/
theorem markedEnd (c : ConnOn G T) (nt : ¬ TwoConnOn G T)
    (H : Finset V) (small : D.card + H.card ≤ 3)
    (mark : ∀ i ∈ T, ConnOn G (T.erase i) → i ∈ D ∨ i ∈ H) :
    ∃ i ∈ T, ConnOn G (T.erase i) ∧ degIn G T i ≤ 1 ∧ ¬ (i ∈ D ∧ i ∈ H) := by
  by_contra! no
  have cost {U z} (p : EndBlock G T U z) :
      2 ≤ #((U.erase z) ∩ D) + #((U.erase z) ∩ H) := by
    let E := U.erase z
    have inc : E ⊆ (E ∩ D) ∪ (E ∩ H) := by
      intro u a
      exact (mark u (p.subset (mem_erase.mp a).2) (removable c p a)).elim
        (fun l => mem_union_left _ (mem_inter.mpr ⟨a,l⟩))
        (fun l => mem_union_right _ (mem_inter.mpr ⟨a,l⟩))
    have bound := (card_le_card inc).trans (card_union_le ..)
    by_cases large : 2 ≤ E.card
    · exact large.trans bound
    have one : E.card = 1 := by
      have := p.two_le
      unfold E at *
      rw [card_erase_of_mem p.mem] at *
      omega
    obtain ⟨u,eq⟩ := card_eq_one.mp one
    have a : u ∈ U.erase z := show u ∈ E by rw [eq]; simp
    obtain ⟨diff,m⟩ := mem_erase.mp a
    have deg : degIn G T u ≤ 1 := by
      rw [p.degIn_eq m diff]
      have sub : anchors G U u ⊆ U.erase u := fun v h =>
        mem_erase.mpr ⟨(mem_anchors.mp h).2.ne.symm,(mem_anchors.mp h).1⟩
      apply (card_le_card sub).trans
      rw [card_erase_of_mem m,← card_erase_of_mem p.mem]
      exact one.le
    obtain ⟨l,r⟩ := no u (p.subset m) (removable c p a) deg
    exact Nat.add_le_add (card_pos.mpr ⟨u,mem_inter.mpr ⟨a,l⟩⟩)
      (card_pos.mpr ⟨u,mem_inter.mpr ⟨a,r⟩⟩)
  obtain ⟨U,u,W,w,p,q,s⟩ := exists_two_endBlocks c nt
  have dis : Disjoint (U.erase u) (W.erase w) := by
    apply Finset.disjoint_left.mpr
    intro i a b
    exact (s i (mem_erase.mp a).2 (mem_erase.mp a).1 i (mem_erase.mp b).2 (mem_erase.mp b).1).1 rfl
  have both (K : Finset V) : #(U.erase u ∩ K) + #(W.erase w ∩ K) ≤ K.card := by
    rw [← card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have := cost p
  have := cost q
  have := both D
  have := both H
  omega

end BK9.V3.Agreement
