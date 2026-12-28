import TriClaim

/-! Five possible contacts and two forbidden directions. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}

open LowEdge

noncomputable def fee (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C)
    (r : V) (Q : Finset V) (j x : V) :=
  if x ∈ Rest G Q j then (if ∃ b, Quiet G f r Q ∧ Mark G f r Q j x b then 2 else 1) else (0 : ℕ)

noncomputable def bill (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C)
    (r : V) (Q : Finset V) (x : V) := ∑ j ∈ Q, fee G f r Q j x

theorem Entry.seven (A : Entry G f r Q) (H : Search G f r) (quiet : Quiet G f r Q) :
    ∑ x ∈ field G f r, bill G f r Q x ≤ 7 := by
  let S := field G f r
  let w := fee G f r Q
  have fixed : ∑ x ∈ S, w A.i x ≤ 3 := by
    have eq (x) : w A.i x = if x ∈ Rest G Q A.i then 1 else 0 := by
      have no : ¬∃ b, Quiet G f r Q ∧ Mark G f r Q A.i x b := by
        rintro ⟨_,_,_,⟨k,m,d,t⟩,_⟩
        exact A.fixed H m d t
      simp [w,fee,no]
    simp_rw [eq]
    rw [← card_filter,← A.T.outside A.mi]
    exact card_le_card fun _ m => (mem_filter.mp m).2
  have mobile (j) (l : j ∈ Q.erase A.i) : ∑ x ∈ S, w j x ≤ 2 := by
    obtain ⟨y,b,a⟩ := A.mark H quiet (mem_erase.mp l).2 (mem_erase.mp l).1
    have small (x) (k : x ∈ S) : w j x ≤ if x = y then 2 else 0 := by
      unfold w fee
      split
      next p =>
        obtain ⟨_,_,_,_,walk⟩ := mem_filter.mp k
        rw [ite_eq_left ((a.protect H quiet A.T walk).2.2 p)]
        split <;> decide
      exact Nat.zero_le _
    apply (sum_le_sum small).trans
    rw [sum_ite_eq']
    split <;> decide
  unfold bill
  rw [sum_comm,← add_sum_erase _ _ A.mi]
  have b := sum_le_sum mobile
  rw [sum_const,smul_eq_mul,card_erase_of_mem A.mi,A.T.size] at b
  exact (Nat.add_le_add fixed b).trans (by decide)

noncomputable def colors (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C) (r : V)
    (g : V → C) (x : V) (Q : Finset V) (j : V) : Finset C :=
  if x ∈ Rest G Q j then insert (g j) (univ.filter (fun b => Quiet G f r Q ∧ Mark G f r Q j x b)) else ∅

theorem cheap (T : Triple G Q) :
    #(colors G f r g x Q j) ≤ fee G f r Q j x := by
  unfold colors fee
  split
  next l =>
    apply (card_insert_le ..).trans
    split
    next p =>
      have one : #(univ.filter (fun b => Quiet G f r Q ∧ Mark G f r Q j x b)) ≤ 1 := by
        apply card_le_one.mpr
        intro a s b t
        obtain ⟨mj,_,_,_,left⟩ := (mem_filter.mp s).2.2
        obtain ⟨_,_,_,_,right⟩ := (mem_filter.mp t).2.2
        obtain ⟨y,m,n⟩ := exists_mem_notMem_of_card_lt_card
          (show #({x} : Finset V) < #(Rest G Q j) by rw [card_singleton,Rest,T.outside mj]; decide)
        exact (left _ m (fun e => n (mem_singleton.mpr e))).symm.trans
          (right _ m (fun e => n (mem_singleton.mpr e)))
      omega
    next none =>
      have eq : univ.filter (fun b => Quiet G f r Q ∧ Mark G f r Q j x b) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun a h => none ⟨a,(mem_filter.mp h).2⟩
      simp [eq]
  simp

theorem pay (H : Search G f r) (l : x ∈ field G f r) :
    4 - degIn G (field G f r) x ≤ ∑ Q ∈ liveQ G f r, bill G f r Q x := by
  obtain ⟨_,lo,n,g,p⟩ := mem_filter.mp l
  let B := colors G f r g x
  let A := anchors G (field G f r) x
  let L := liveQ G f r
  have sub : (univ : Finset C) ⊆ A.image g ∪ L.biUnion (fun Q => Q.biUnion (B Q)) := by
    intro b _
    obtain ⟨y,e,rfl⟩ := allSeen H.bad (p.hole H) b
    by_cases a : Allow G f r x (g y)
    · have step := p.step (lowSlide H.bad (p.hole H) lo e) a
      by_cases ly : G.degree y ≤ 4
      · exact mem_union_left _ (mem_image_of_mem _ (show y ∈ A from
          mem_anchors.mpr ⟨mem_filter.mpr ⟨mem_univ _,ly,_,_,step⟩,e⟩))
      obtain ⟨R,m,t⟩ := H.cov y (by have := H.cap y; omega)
      have active : R ∈ L := mem_filter.mpr ⟨mem_univ _,t,_,y,m,_,step⟩
      have hit : x ∈ Rest G R y := mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr e.symm,t.off lo⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨R,active,mem_biUnion.mpr
        ⟨y,m,by simp [B,colors,hit]⟩⟩)
    unfold Allow at a
    push Not at a
    obtain ⟨Q,T,q,j,d⟩ := a
    have k : g y ∈ B Q j := by
      unfold B colors
      rw [ite_eq_left d.2.2.1]
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,q,d⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨Q,d.live T H l,mem_biUnion.mpr ⟨j,d.1,k⟩⟩)
  have small (Q) (m : Q ∈ L) : #(Q.biUnion (B Q)) ≤ bill G f r Q x :=
    card_biUnion_le.trans (sum_le_sum (fun _ _ => cheap (entry m).T))
  have le := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le (card_biUnion_le.trans (sum_le_sum small))))
  rw [card_univ,Fintype.card_fin] at le
  exact Nat.sub_le_iff_le_add'.mpr le

theorem upper (H : Search G f r) (all : ∀ Q, Triple G Q → Quiet G f r Q) :
    LowEdge.cost G (field G f r) ≤ #(liveQ G f r) * 7 := by
  apply (sum_le_sum (fun _ m => pay H m)).trans
  rw [sum_comm]
  apply (sum_le_sum (fun _ m => (entry m).seven H (all _ (entry m).T))).trans
  simp

end Reopen.Door.Clear.Tri
