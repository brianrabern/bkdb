import WingTwins

/-! # A353 v2 III §1, a star together with a prescribed repeat -/

open Finset
namespace BK9.V3.Tips
open Reverse MuleLists MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R X : Finset V} {u v z : V}

/-- Add a star with at most two leaves on R and simultaneously merge a pair
outside R. Degree costs on the star are computed with both endpoints of the
pair present. Removing the star centre from any putative nine through the
merged vertex leaves an original clique of order at least seven. -/
theorem repeat_and_star (m : Minimum G) (hu : u ∉ R) (hv : v ∉ R) (ne : u ≠ v)
    (miss : ¬ G.Adj u v) (cu : degIn G R u ≤ 5) (cv : degIn G R v ≤ 5)
    (cost : degIn G R u + degIn G R v ≤ 9)
    (hz : z ∈ R) (hx : X ⊆ R) (zn : z ∉ X) (small : X.card ≤ 2)
    (center : degIn G (R ∪ {u,v}) z + X.card ≤ 9)
    (leaves : ∀ w ∈ X, degIn G (R ∪ {u,v}) w ≤ 8) :
    ∃ c, Good G c R ∧ (∀ w ∈ X, c z ≠ c w) ∧
      ∃ a < 8, a ∉ seen G c R u ∧ a ∉ seen G c R v := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun i j => G.Adj i j ∨ (i = z ∧ j ∈ X) ∨ (j = z ∧ i ∈ X)
      symm := ⟨fun _ _ h => h.imp (fun e => e.symm) Or.symm⟩
      loopless := ⟨by
        rintro i (e | ⟨rfl,j⟩ | ⟨rfl,j⟩)
        · exact e.ne rfl
        · exact zn j
        · exact zn j⟩ }
  let D := R ∪ {u,v}
  have orig (i j : V) (h : H.Adj i j) (iz : i ≠ z) (jz : j ≠ z) : G.Adj i j :=
    h.resolve_right (fun k => k.elim (fun t => iz t.1) (fun t => jz t.1))
  have old (i j : V) (hi : i ∉ R) (h : H.Adj i j) : G.Adj i j :=
    h.resolve_right (fun k => k.elim (fun t => hi (t.1.symm ▸ hz)) (fun t => hi (hx t.2)))
  have sub : nb H (D \ ({u,v} ∪ ∅)) {u,v} ⊆ nb G R {u,v} := by
    intro i hi
    obtain ⟨j, w, hw, e⟩ := mem_nb.mp hi
    obtain ⟨k,l⟩ := mem_sdiff.mp j
    rw [union_empty] at l
    refine mem_nb.mpr ⟨(mem_union.mp k).resolve_right l, w, hw, old _ _ ?_ e⟩
    rcases mem_insert.mp hw with rfl | hw
    · exact hu
    · rw [mem_singleton.mp hw]; exact hv
  have deg (i : V) : degIn H D i ≤ 9 := by
    by_cases eq : i = z
    · subst i
      refine (card_le_card (t := anchors G D z ∪ X) ?_).trans ((card_union_le ..).trans center)
      intro w hw
      obtain ⟨j, e | h | h⟩ := mem_anchors.mp hw
      · exact mem_union_left _ (mem_anchors.mpr ⟨j,e⟩)
      · exact mem_union_right _ h.2
      · exact (zn h.2).elim
    by_cases j : i ∈ X
    · have step : degIn H D i ≤ degIn G D i + 1 := by
        refine (card_le_card (t := insert z (anchors G D i)) ?_).trans (card_insert_le ..)
        intro w hw
        obtain ⟨k, e⟩ := mem_anchors.mp hw
        by_cases wz : w = z
        · exact mem_insert.mpr (.inl wz)
        exact mem_insert_of_mem (mem_anchors.mpr ⟨k, orig _ _ e eq wz⟩)
      exact step.trans (Nat.add_le_add_right (leaves i j) 1)
    · refine (card_le_card (t := anchors G D i) ?_).trans
        ((degIn_le_degree _ _).trans (m.degree_le _))
      intro w hw
      obtain ⟨k,e⟩ := mem_anchors.mp hw
      exact mem_anchors.mpr ⟨k,e.resolve_right
        (fun h => h.elim (fun t => eq t.1) (fun t => j t.2))⟩
  have erase (K) (cl : CliqueOn H K) : CliqueOn G (K.erase z) :=
    fun _ i _ j h => orig _ _ (cl _ (mem_erase.mp i).2 _ (mem_erase.mp j).2 h)
      (mem_erase.mp i).1 (mem_erase.mp j).1
  have no9 (K) (n : K.card = 9) (cl : CliqueOn H K) : False := by
    by_cases i : z ∈ K
    · have size : (K.erase z).card = 8 := by rw [card_erase_of_mem i,n]
      have eight : G.IsNClique 8 (K.erase z) :=
        ⟨fun _ j _ k => erase K cl _ j _ k, size⟩
      have cap := m.childMinimal.degIn_eight_le_one _ eight z (notMem_erase z K)
      have left := le_card_sdiff X (K.erase z)
      have lower := le_degIn_of_subset (G := G) (v := z)
        (show K.erase z \ X ⊆ K.erase z from sdiff_subset) (by
          intro w hw
          obtain ⟨j,k⟩ := mem_sdiff.mp hw
          have e := cl z i w (mem_erase.mp j).2 (mem_erase.mp j).1.symm
          exact e.resolve_right (fun t => t.elim (fun l => k l.2) (fun l => zn l.2)))
      omega
    · have good := erase K cl
      rw [erase_eq_of_notMem i] at good
      exact no_K9 m.childMinimal n good
  have no8 (K) (i : K ⊆ nb H (D \ ({u,v} ∪ ∅)) {u,v})
      (n : K.card = 8) (cl : CliqueOn H K) : False := by
    apply no_seven_cover m cu cv ((erase_subset z K).trans (i.trans sub)) _ (erase K cl)
    by_cases h : z ∈ K
    · rw [card_erase_of_mem h, n]
    · rw [erase_eq_of_notMem h,n]; decide
  obtain ⟨c, good, pair, _⟩ := merge m.childMinimal H (fun _ _ e => .inl e)
    (R := D) (S := {u,v}) (T := ∅) subset_union_right (empty_subset _) (disjoint_empty_right _)
    (indep_pair (fun e => miss (old _ _ hu e))) indep_empty (Or.inr (by rw [card_pair ne]))
    (fun i _ _ _ => deg i)
    (by rw [card_empty, Nat.add_zero]; exact (card_le_card sub).trans (nb_pair_le.trans cost))
    (by rw [nb_empty, card_empty, card_pair ne]; decide) (fun K _ => no9 K) no8
    (by intro K h n _; rw [nb_empty,subset_empty] at h; rw [h,card_empty] at n; contradiction)
    (by intro K _ h n _; rw [nb_empty,subset_empty] at h; rw [h,card_empty] at n; contradiction)
  have ok : Good G c D := ⟨good.1, fun _ i _ j e => good.2 _ i _ j (.inl e)⟩
  have same := pair u (by simp) v (by simp)
  refine ⟨c, ok.mono subset_union_left,
    fun w i => good.2 _ (mem_union_left _ hz) _ (mem_union_left _ (hx i)) (.inr (.inl ⟨rfl,i⟩)),
    c u, ok.1 _ (by simp [D]), ?_, ?_⟩
  · intro i
    obtain ⟨t, ht, e, eq⟩ := mem_seen.mp i
    exact ok.2 u (by simp [D]) t (mem_union_left _ ht) e eq.symm
  · intro i
    obtain ⟨t, ht, e, eq⟩ := mem_seen.mp i
    exact ok.2 v (by simp [D]) t (mem_union_left _ ht) e (eq.trans same).symm

end BK9.V3.Tips
