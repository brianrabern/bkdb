import Eight.Ore

/-! # A low vertex can see only one neighbour in partially seen triangle components -/
open Finset
open BK9.K6Free (markSet self_mem_markSet colOn_union_of_degIn_lt colOn_of_degIn_lt
  degIn_insert_self colOn_union_add)
namespace BK9.Eight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C D R : Finset V} {v p x : V}

theorem Tri.restore (tc : Tri G C R) (hp : p ∈ C) (no : ¬ G.Adj v p)
    {S : Finset V} (sub : S ⊆ R) (dis : Disjoint S C)
    (col : ColOn G (insert v S) 3) : ColOn G (insert v (S ∪ C)) 3 := by
  let F := C.erase p
  have card : F.card = 2 := by unfold F; rw [card_erase_of_mem hp,tc.2.1]
  have far : ∀ a ∈ C, ∀ b ∈ S, ¬ G.Adj a b :=
    fun a ha b hb ab => disjoint_left.mp dis hb (tc.2.2.2 a ha b (sub hb) ab)
  have c1 : ColOn G (insert v S ∪ F) 3 := by
    refine colOn_union_of_degIn_lt col F fun a ha => ?_
    have l : anchors G (insert v S ∪ F) a ⊆ insert v (F.erase a) := by
      intro b hb
      obtain ⟨m,e⟩ := mem_anchors.mp hb
      rcases mem_union.mp m with h|h
      · rcases mem_insert.mp h with rfl|j
        · exact mem_insert_self _ _
        exact (far a (mem_erase.mp ha).2 b j e).elim
      exact mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,h⟩)
    have e := (card_le_card l).trans (card_insert_le _ _)
    rw [card_erase_of_mem ha,card] at e
    exact lt_of_le_of_lt e (by decide)
  have c2 : ColOn G (insert v S ∪ F ∪ {p}) 3 := by
    refine colOn_union_of_degIn_lt c1 _ fun a ha => ?_
    have eq := mem_singleton.mp ha
    subst a
    have l : anchors G (insert v S ∪ F ∪ {p}) p ⊆ F := by
      intro b hb
      obtain ⟨m,e⟩ := mem_anchors.mp hb
      rcases mem_union.mp m with h|h
      · rcases mem_union.mp h with j|j
        · rcases mem_insert.mp j with rfl|k
          · exact (no e.symm).elim
          exact (far p hp b k e).elim
        exact j
      exact (e.ne.symm (mem_singleton.mp h)).elim
    exact lt_of_le_of_lt (card_le_card l) (by rw [card]; decide)
  apply c2.mono
  intro a ha
  simp only [F,mem_insert,mem_union,mem_singleton,mem_erase] at *
  grind

def Partial (G : SimpleGraph V) (R : Finset V) (v x : V) : Prop :=
  ∃ C, Tri G C R ∧ x ∈ C ∧ ∃ p ∈ C, ¬ G.Adj v p

variable [Fintype V] {U : Finset V} {s : State V} (w : World G U)

namespace World
theorem one (hs : w.Valid s) (hv : Small G s v) {a b : V}
    (aa : G.Adj v a) (ab : G.Adj v b) (pa : Partial G s.2 v a)
    (pb : Partial G s.2 v b) : a = b := by
  by_contra ne
  obtain ⟨C,tc,ac,p,hp,np⟩ := pa
  obtain ⟨D,td,bd,q,hq,nq⟩ := pb
  let S := s.2 \ (C ∪ D)
  have sub : S ⊆ s.2 := sdiff_subset
  have bound : degIn G s.2 v ≤ 4 := by
    have l := (degIn_le_degree (G := G) (s.1 ∪ s.2) v).trans (w.deg v)
    rw [degIn_union (w.part hs).1,hv.2] at l
    omega
  have lt : degIn G S v < 3 := by
    have i : insert a (insert b (anchors G S v)) ⊆ anchors G s.2 v := by
      intro z hz
      rcases mem_insert.mp hz with rfl|j
      · exact mem_anchors.mpr ⟨tc.1 ac,aa⟩
      rcases mem_insert.mp j with rfl|k
      · exact mem_anchors.mpr ⟨td.1 bd,ab⟩
      obtain ⟨r,e⟩ := mem_anchors.mp k
      exact mem_anchors.mpr ⟨sub r,e⟩
    have l := (card_le_card i).trans bound
    rw [card_insert_of_notMem,card_insert_of_notMem] at l
    · unfold degIn; omega
    · exact fun h => (mem_sdiff.mp (mem_anchors.mp h).1).2 (mem_union_right _ bd)
    · intro h
      exact (mem_sdiff.mp (mem_anchors.mp ((mem_insert.mp h).resolve_left ne)).1).2
        (mem_union_left _ ac)
  obtain ⟨_,hx⟩ := w.someHigh hs
  have c : ColOn G (insert v S) 3 := by
    refine colOn_of_degIn_lt (v := v) (hx.2.1.2.2.2.2.mono ?_) (by rw [degIn_insert_self]; exact lt)
    intro z hz
    exact sub ((mem_insert.mp (mem_erase.mp hz).2).resolve_left (mem_erase.mp hz).1)
  have c1 := tc.restore hp np sub (disjoint_left.mpr fun _ h j =>
    (mem_sdiff.mp h).2 (mem_union_left _ j)) c
  have c2 : ColOn G (insert v (S ∪ C ∪ D)) 3 := by
    by_cases eq : C = D
    · rw [← eq,union_assoc,union_self]
      exact c1
    apply td.restore hq nq (union_subset sub tc.1) _ c1
    refine disjoint_left.mpr fun z hz h => ?_
    rcases mem_union.mp hz with j|j
    · exact (mem_sdiff.mp j).2 (mem_union_right _ h)
    exact eq (tc.eq td j h)
  apply w.crit.1
  apply (colOn_union_add hv.1 c2).mono
  rw [← (w.part hs).2]
  intro i hi
  simp only [S,mem_union,mem_insert,mem_erase,mem_sdiff] at hi ⊢
  grind

theorem permitted (hs : w.Valid s) (hx : High G U s.1 s.2 x)
    (hp : p ∈ markSet G s.2 x) (ne : p ≠ x) : Permitted G U (markSet G s.2 x) p := by
  refine ⟨hp,?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨_,_,o⟩ := w.view hs hx
  have vx := hv.2.2.2 x self_mem_markSet ne.symm
  have vj := hx.2.witness_mem w.crit w.deg w.free self_mem_markSet ne.symm hv
  have sm := o.low v (mem_anchors.mpr ⟨(mem_erase.mp vj).2,vx.symm⟩)
  have tr := mark_tri w.toSetup (s := s) hx
  have j := mem_erase.mpr ⟨ne,hp⟩
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp
    (show 1 < (((markSet G s.2 x).erase x).erase p).card by
      rw [card_erase_of_mem j,tr.2.1]; decide)
  have r : ∀ i ∈ ((markSet G s.2 x).erase x).erase p, G.Adj v i ∧ Partial G s.2 v i := by
    intro i hi
    obtain ⟨k,l⟩ := mem_erase.mp hi
    exact ⟨hv.2.2.2 i (mem_erase.mp l).2 k,_,tr,l,p,j,hv.2.2.1⟩
  exact n (w.one hs sm (r a ha).1 (r b hb).1 (r a ha).2 (r b hb).2)

end World
end BK9.Eight
