import AgreementTight

/-! A one-vertex step from (4,4) to (3,4). No criticality or induction
hypothesis on the graph is required. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R D U : Finset V} {x y z : V}

def Step (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (x y : V) :=
  ∃ v ∈ R, G.Adj x v ∧ ForcedPair G (R.erase v) x y ∧
    degIn G (R.erase v) x ≤ 3 ∧ degIn G (R.erase v) y ≤ 4

omit [Fintype V] in
theorem stepOrBreaks (col : ColOn G R 4) (a : ForcedPair G R x y)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4) :
    Step G R x y ∨ Breaks G R x y := by
  apply or_iff_not_imp_left.mpr
  intro fail v m e
  by_contra! no
  have t : y ≠ v := by rintro rfl; exact (a.missing col).missing e
  have eq : anchors G (R.erase v) x = (anchors G R x).erase v := by
    ext; simp only [mem_anchors,mem_erase]; tauto
  have d : degIn G (R.erase v) x ≤ 3 := by
    rw [degIn,eq,card_erase_of_mem (mem_anchors.mpr ⟨m,e⟩)]
    unfold degIn at dx
    omega
  exact fail ⟨v,m,e,⟨mem_erase.mpr ⟨e.ne,a.1⟩,mem_erase.mpr ⟨t,a.2.1⟩,a.2.2.1,no⟩,d,
    (degIn_mono (erase_subset ..) _).trans dy⟩

theorem singleDeletion (col : ColOn G R 4) (a : ForcedPair G R x y)
    (b : ForcedPair G R x z) (ne : y ≠ z)
    (ex : degIn G R x ≤ 4) (ey : degIn G R y ≤ 4) (ez : degIn G R z ≤ 4)
    (p : Apart G R D U) (o : x ∉ D ∪ U) (t : y ∉ D ∪ U) (k : z ∉ D ∪ U)
    (dc : ConnOn G D) (uc : ConnOn G U)
    (dx : 0 < degIn G D x) (dy : 0 < degIn G D y) (dz : 0 < degIn G D z)
    (ux : 0 < degIn G U x) (uy : 0 < degIn G U y) (uz : 0 < degIn G U z) :
    Step G R x y ∨ Step G R y z ∨ Step G R z x := by
  have yz : ForcedPair G R y z :=
    ⟨a.2.1,b.2.1,ne,fun c g => (a.2.2.2 c g).symm.trans (b.2.2.2 c g)⟩
  have zx : ForcedPair G R z x :=
    ⟨b.2.1,b.1,b.2.2.1.symm,fun c g => (b.2.2.2 c g).symm⟩
  rcases stepOrBreaks col a ex ey with s|l
  · exact .inl s
  rcases stepOrBreaks col yz ey ez with s|m
  · exact .inr (.inl s)
  rcases stepOrBreaks col zx ez ex with s|r
  · exact .inr (.inr s)
  have trio : Trio G R x y z := ⟨col,l,m,r,ex,ey,ez,a,b,ne⟩
  exact (trio.separate p o t k dc uc dx dy dz ux uy uz).elim

theorem Step.impossible (s : Step G R x y) (h : Least G S) (sub : R ⊂ S)
    (hx : HighAt G S x) (hy : HighAt G S y) : False := by
  obtain ⟨v,_,_,agree,d,e⟩ := s
  exact h.non (forced_ore h.crit h.frame h.ih
    (Finset.ssubset_of_subset_of_ssubset (erase_subset ..) sub) hx hy d e agree)

end BK9.V3.Agreement
