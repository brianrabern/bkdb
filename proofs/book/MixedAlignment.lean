import AgreeCut
import PairShores
import BK9.Critical

/-! # Mixed cuts at every chromatic number -/
namespace ThreeEdges.Alignment
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Palette
open scoped Classical
variable {k : ℕ} {P Q U W : Finset ℕ} {f : Equiv.Perm ℕ}
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B S X D : Finset V} {x y : V} {c d : V → ℕ}

omit [DecidableRel G.Adj] in
theorem shore (h : Crit G k S) (a : A ⊆ S) (b : B ⊆ S) (sep : Disjoint A B) (ne : B.Nonempty) :
    ∃ c, Paint G A k c := by
  obtain ⟨x,i⟩ := ne
  obtain ⟨c,l,r⟩ := (h.2 x (b i)).mono (show A ⊆ S.erase x from
    subset_erase.mpr ⟨a,Finset.disjoint_right.mp sep i⟩)
  exact ⟨c,l,r⟩

theorem ordinary (h : Crit G k S) (two : 2 ≤ k) (cov : S = A ∪ B) (ab : Disjoint A B)
    (a : A.Nonempty) (b : B.Nonempty) : k ≤ crossing G A B := by
  by_contra! few
  have l : A ⊆ S := subset_union_left.trans cov.ge
  have r : B ⊆ S := subset_union_right.trans cov.ge
  obtain ⟨c,u⟩ := shore h l r ab b
  obtain ⟨d,v⟩ := shore h r l ab.symm a
  have req : Requests k (∅ : Finset ℕ) (fun _ => ∅) (fun _ => ∅) (fun _ => 0) :=
    ⟨by simp,by simp,by simp⟩
  obtain ⟨_,_,p,_⟩ := join ab u v req (by simp) two (Or.inl (by simpa))
  exact h.1 (cov.symm ▸ (show ColOn G (A ∪ B) k from ⟨_,p⟩))

/-- Every mixed cut of cost at most k can be completed to an ordinary
cut of cost exactly k. A low costs one even when other lows are removed. -/
theorem complete_cut {A B X : Finset V} (h : Crit G k S) (two : 2 ≤ k)
    (cov : S = (A ∪ B) ∪ X) (ab : Disjoint A B) (out : Disjoint (A ∪ B) X)
    (a : A.Nonempty) (b : B.Nonempty) (low : ∀ v ∈ X, degIn G S v = k)
    (small : crossing G A B + X.card ≤ k) :
    ∃ L R, A ⊆ L ∧ B ⊆ R ∧ S = L ∪ R ∧ Disjoint L R ∧
      crossing G L R = k ∧ k ≤ crossing G A B + X.card := by
  rcases X.eq_empty_or_nonempty with e|ne
  · subst X
    rw [union_empty] at cov
    rw [card_empty,add_zero] at small ⊢
    have ge := ordinary h two cov ab a b
    exact ⟨A,B,Subset.rfl,Subset.rfl,cov,ab,le_antisymm small ge,ge⟩
  have cheap : ∃ x ∈ X, degIn G A x ≤ 1 ∨ degIn G B x ≤ 1 := by
    by_contra! n
    have sub := (show A ∪ B ⊆ S from subset_union_left.trans cov.ge)
    have l : A ⊆ S := subset_union_left.trans sub
    have r : B ⊆ S := subset_union_right.trans sub
    obtain ⟨_,p⟩ := shore h l r ab b
    obtain ⟨_,q⟩ := shore h r l ab.symm a
    apply small.not_gt
    apply rooted_cut h.1 two cov ab out low p q ne
    intro D d
    obtain ⟨v,i⟩ := d.nonempty
    exact ⟨v,i,n v (d.sub i)⟩
  obtain ⟨x,i,f⟩ := cheap
  have xn := Finset.disjoint_right.mp out i
  simp only [mem_union,not_or] at xn
  have ct := card_erase_add_one i
  have ls (v) (hv : v ∈ X.erase x) := low v (mem_erase.mp hv).2
  have d : Disjoint (insert x (A ∪ B)) (X.erase x) :=
    disjoint_insert_left.mpr ⟨notMem_erase _ _,out.mono_right (erase_subset ..)⟩
  have cv : S = insert x (A ∪ B) ∪ X.erase x := by
    rw [insert_union,← union_insert,insert_erase i,cov]
  rcases f with l|r
  · have cost : crossing G A (insert x B) + (X.erase x).card ≤ crossing G A B + X.card := by
      unfold crossing; rw [sum_insert xn.2]; omega
    rw [← union_insert] at cv d
    obtain ⟨L,R,al,br,c,u,m,t⟩ := complete_cut h two cv (disjoint_insert_right.mpr ⟨xn.1,ab⟩)
      d a (insert_nonempty ..) ls (cost.trans small)
    exact ⟨L,R,al,(subset_insert ..).trans br,c,u,m,t.trans cost⟩
  have cost : crossing G (insert x A) B + (X.erase x).card ≤ crossing G A B + X.card := by
    rw [crossing_comm G _ B,crossing_comm G A B]
    unfold crossing; rw [sum_insert xn.1]; omega
  rw [← insert_union] at cv d
  obtain ⟨L,R,al,br,c,u,m,t⟩ := complete_cut h two cv (disjoint_insert_left.mpr ⟨xn.2,ab⟩)
    d (insert_nonempty ..) b ls (cost.trans small)
  exact ⟨L,R,(subset_insert ..).trans al,br,c,u,m,t.trans cost⟩
termination_by X.card
decreasing_by all_goals exact card_erase_lt_of_mem i

theorem mixed_cut (h : Crit G k S) (two : 2 ≤ k)
    (cov : S = (A ∪ B) ∪ X) (ab : Disjoint A B) (out : Disjoint (A ∪ B) X)
    (a : A.Nonempty) (b : B.Nonempty) (low : ∀ v ∈ X, degIn G S v = k) :
    k ≤ crossing G A B + X.card := by
  by_contra! n
  obtain ⟨_,_,_,_,_,_,_,u⟩ := complete_cut h two cov ab out a b low n.le
  exact n.not_ge u

end ThreeEdges.Alignment
