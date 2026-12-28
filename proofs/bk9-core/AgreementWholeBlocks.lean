import AgreementTileGlue

/-! Tile by WHOLE blocks of a fixed decomposition at cut vertices.
A tile cannot be a proper edge or triangle inside a larger block. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed Function
namespace Column
variable {B : Finset V} {w : V → ℤ} {F : ℕ → V → Finset ℕ}

variable {p q : Finset V → Prop} {L : V → Finset ℕ}

inductive Layout (G : SimpleGraph V) : Finset V → (Finset V → Prop) → Prop where
  | point (x : V) : Layout G {x} (fun X => X = ∅)
  | block {U : Finset V} : 1 < U.card → TwoConnOn G U →
      Layout G U (fun X => X = ∅ ∨ X = U)
  | cut {U A B : Finset V} {z : V} {p q : Finset V → Prop} :
      SplitAt G U A B z → ConnOn G U → Layout G A p → Layout G B q →
      Layout G U (fun X => ∃ I J, p I ∧ q J ∧ Disjoint I J ∧ X = I ∪ J)

omit [Fintype V] [DecidableRel G.Adj] in
theorem layout (t : Balanced G w D) : ∃ p, Layout G D p := by
  induction t with
  | point x => exact ⟨_,.point x⟩
  | @block U n b _ =>
    by_cases big : 1 < U.card
    · exact ⟨_,.block big b⟩
    obtain ⟨i,m⟩ := n
    have eq : U = {i} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr m)
      (by simpa using Nat.le_of_not_gt big)).symm
    rw [eq]; exact ⟨_,.point i⟩
  | cut s a b l r =>
    obtain ⟨_,u⟩ := l
    obtain ⟨_,v⟩ := r
    exact ⟨_,.cut s (Balanced.cut s a b).conn u v⟩

omit [Fintype V] in
theorem Layout.fits (t : Layout G D p) (s : Stuck G D L) (k : ℕ) : p (uses D L k) := by
  induction t generalizing L with
  | point x =>
    have e : L x = ∅ := Binary.Bad.empty ⟨s.room,s.no⟩
    exact eq_empty_iff_forall_notMem.mpr fun i n => by
      obtain ⟨m,h⟩ := mem_filter.mp n
      rw [mem_singleton.mp m,e] at h
      exact notMem_empty _ h
  | @block U big two =>
    have n := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨C,g⟩ := lists_equal two n s.room s.no
    by_cases u : k ∈ C
    · exact .inr (filter_true_of_mem fun _ m => (g _ m).1.symm ▸ u)
    exact .inl (eq_empty_iff_forall_notMem.mpr fun i m =>
      u ((g _ (mem_filter.mp m).1).1 ▸ (mem_filter.mp m).2))
  | @cut U A B v _ _ P cn _ _ a b =>
    refine ⟨_,_,a (s.side P cn),b (s.side P.rev cn),?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro i m n
      obtain ⟨l,x⟩ := mem_filter.mp m
      obtain ⟨r,y⟩ := mem_filter.mp n
      have e := mem_inter.mpr ⟨l,r⟩
      rw [P.meet,mem_singleton] at e
      subst i
      simp only [restrictAt,update_self] at x y
      exact Finset.disjoint_left.mp (exactSplit P cn s.room s.no).1 x y
    ext i
    simp only [uses,mem_filter,mem_union]
    unfold restrictAt
    by_cases d : i = v
    · subst i
      simp only [update_self,P.mem,P.rev.mem,P.sub P.mem,true_and]
      rw [← mem_union,partition P s.no]
    rw [update_of_ne d,update_of_ne d,← P.join,mem_union]
    tauto

omit [Fintype V] in
theorem Layout.realize (t : Layout G D p) (s : Stuck G D L) (k : ℕ)
    (ok : p A) : ∃ M, Stuck G D M ∧ uses D M k = A := by
  induction t generalizing L A with
  | point x =>
    exact ⟨L,s,((Layout.point x).fits s k).trans ok.symm⟩
  | @block U big two =>
    rcases ok with rfl|rfl
    · let f := fun j : ℕ => k+j+1
      have inj : Injective f := by intro i j e; unfold f at e; omega
      refine ⟨_,s.rename inj,eq_empty_iff_forall_notMem.mpr fun i m => ?_⟩
      obtain ⟨j,_,e⟩ := mem_image.mp (mem_filter.mp m).2
      unfold f at e
      omega
    obtain ⟨x,m,y,n,d⟩ := one_lt_card.mp big
    obtain ⟨i,im,j,l,_,e⟩ := exists_crossing two.1
      (singleton_subset_iff.mpr m) (singleton_nonempty _) n (by simp [d.symm])
    obtain ⟨C,g⟩ := lists_equal two ⟨x,m⟩ s.room s.no
    have pos : 0 < C.card := by
      rw [← (g j l).2]
      exact degIn_pos_iff.mpr ⟨i,(mem_singleton.mp im).symm ▸ m,e.symm⟩
    obtain ⟨a,h⟩ := card_pos.mp pos
    refine ⟨_,s.rename (Equiv.swap a k).injective,filter_true_of_mem fun i r => ?_⟩
    exact mem_image.mpr ⟨a,(g i r).1.symm ▸ h,Equiv.swap_apply_left ..⟩
  | cut P cn _ _ a b =>
    obtain ⟨I,J,l,r,d,rfl⟩ := ok
    obtain ⟨M,u,v⟩ := a (s.side P cn) l
    obtain ⟨N,n,m⟩ := b (s.side P.rev cn) r
    rw [← v,← m] at d ⊢
    exact splice P u n d

end Column
end BK9.V3.Agreement
