import AgreementTripod

/-! A minimal connected set reaching three terminals either touches each
once, or every vertex of the set is needed to link the other two. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T D U : Finset V} {x y z : V}

structure TreeOfThree (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (x y z : V) : Prop where
  cn : ConnOn G D
  first : 0 < degIn G D x
  second : 0 < degIn G D y
  third : 0 < degIn G D z
  minimal : ∀ A ⊂ D, ConnOn G A → 0 < degIn G A x → 0 < degIn G A y → 0 < degIn G A z → False

omit [Fintype V] [DecidableEq V] in
theorem shrinkThree (cn : ConnOn G T) (tx : 0 < degIn G T x) (ty : 0 < degIn G T y)
    (tz : 0 < degIn G T z) : ∃ D ⊆ T, TreeOfThree G D x y z := by
  classical
  let F := T.powerset.filter fun D =>
    ConnOn G D ∧ 0 < degIn G D x ∧ 0 < degIn G D y ∧ 0 < degIn G D z
  obtain ⟨D,m,best⟩ := exists_min_image F Finset.card
    (show F.Nonempty from ⟨T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,cn,tx,ty,tz⟩⟩)
  obtain ⟨s,c,a,b,d⟩ := mem_filter.mp m
  have sub := mem_powerset.mp s
  exact ⟨D,sub,c,a,b,d,fun A l g u v w => (card_lt_card l).not_ge
    (best A (mem_filter.mpr ⟨mem_powerset.mpr (l.1.trans sub),g,u,v,w⟩))⟩

namespace TreeOfThree
variable (p : TreeOfThree G D x y z)
include p

omit [Fintype V] [DecidableEq V] in
theorem rotate : TreeOfThree G D y z x :=
  ⟨p.cn,p.second,p.third,p.first,fun A m c u v w => p.minimal A m c w u v⟩

omit [Fintype V] in
theorem full (many : 1 < degIn G D z) (A : Finset V) (sub : A ⊆ D) (c : ConnOn G A)
    (l : 0 < degIn G A x) (r : 0 < degIn G A y) : A = D := by
  classical
  by_contra no
  let F := D.powerset.filter fun B => B ≠ D ∧ ConnOn G B ∧ 0 < degIn G B x ∧ 0 < degIn G B y
  obtain ⟨B,m,best⟩ := exists_max_image F Finset.card
    (show F.Nonempty from ⟨A,mem_filter.mpr ⟨mem_powerset.mpr sub,no,c,l,r⟩⟩)
  obtain ⟨s,d,cn,u,v⟩ := mem_filter.mp m
  have bd := mem_powerset.mp s
  have lt := ssubset_of_subset_of_ne bd d
  obtain ⟨i,im,_⟩ := degIn_pos_iff.mp u
  obtain ⟨j,jm,jo⟩ := exists_of_ssubset lt
  obtain ⟨a,k,b,n,o,e⟩ := exists_crossing p.cn bd ⟨i,im⟩ jm jo
  have eq : insert b B = D := by
    by_contra h
    have t := best _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset n bd),h,
      connInsert cn k e.symm,u.trans_le (degIn_mono (subset_insert ..) _),
      v.trans_le (degIn_mono (subset_insert ..) _)⟩)
    rw [card_insert_of_notMem o] at t
    omega
  have h := degIn_le_erase (G := G) D b z
  have erase : D.erase b = B := by rw [← eq,erase_insert o]
  rw [erase] at h
  exact p.minimal B lt cn u v (by omega)

omit [Fintype V] in
theorem needed (many : 1 < degIn G D z) :
    degIn G D x = 1 ∧ degIn G D y = 1 ∧ ∀ i ∈ D, Essential G D x y i := by
  obtain ⟨A,s,c,l,r⟩ := trim p.cn p.first p.second
  have eq := p.full many A s c (by omega) (by omega)
  subst A
  refine ⟨l,r,fun i m B t b u v => ?_⟩
  have e := p.full many B (t.trans (erase_subset ..)) b u v
  exact notMem_erase i D (t (e.symm ▸ m))
end TreeOfThree
end BK9.V3.Agreement
