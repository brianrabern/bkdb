import TriReserve

/-! A second distinct triangle must admit a fourth departure. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}

noncomputable def guarded (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C) (r : V) :=
  (liveQ G f r).filter (Quiet G f r)

theorem nine (T : Triple G Q) (loud : ¬Quiet G f r Q) :
    ∑ x ∈ field G f r, bill G f r Q x ≤ 9 := by
  have fixed (j) (m : j ∈ Q) : ∑ x ∈ field G f r, fee G f r Q j x ≤ 3 := by
    simp only [fee,loud,false_and,exists_false,ite_false]
    rw [← card_filter,← T.outside m]
    exact card_le_card fun _ a => (mem_filter.mp a).2
  unfold bill
  rw [sum_comm]
  apply (sum_le_sum fixed).trans
  rw [sum_const,smul_eq_mul,T.size]

theorem prices (H : Search G f r) :
    LowEdge.cost G (field G f r) ≤ #(guarded G f r) * 7 +
      #(liveQ G f r \ guarded G f r) * 9 := by
  apply (sum_le_sum (fun _ m => pay H m)).trans
  let L := guarded G f r
  have sub : L ⊆ liveQ G f r := filter_subset ..
  rw [sum_comm,← sum_sdiff sub,add_comm]
  have a (Q) (m : Q ∈ L) := (entry (sub m)).seven H (mem_filter.mp m).2
  have b (Q) (m : Q ∈ liveQ G f r \ L) := nine (entry (mem_sdiff.mp m).1).T
    (show ¬Quiet G f r Q from fun q => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,q⟩))
  simpa only [sum_const,smul_eq_mul,L] using Nat.add_le_add (sum_le_sum a) (sum_le_sum b)

theorem StartAt.balance (D : StartAt G f r Q i) (K : Crit G 4 univ) (free : G.CliqueFree 5) :
    #(guarded G f r) + 10 ≤ #(liveQ G f r \ guarded G f r) * 9 := by
  have sub : guarded G f r ⊆ liveQ G f r := filter_subset ..
  have quiet (R) (m : R ∈ guarded G f r) : Quiet G f r R := (mem_filter.mp m).2
  have low := D.toSearch.claims K free _ sub quiet D.sub
    (fun R m => D.apart _ (quiet _ m))
  have := D.lower K free
  have := prices D.toSearch
  omega


/-- From the low blank of any prescribed rich entry, another
triangle can be reached with a rich entry of its own. -/
theorem second (K : Crit G 4 univ) (free : G.CliqueFree 5) (cap : Cap G)
    (cov : ∀ i, G.degree i = 5 → ∃ Q, i ∈ Q ∧ Triple G Q)
    (single : ∀ Q, Triple G Q → ∀ x ∉ Q, Single G Q x)
    (lo : G.degree r ≤ 4) (h : Hole G f r)
    (T : Triple G Q) (mi : i ∈ Q) (e : G.Adj r i)
    (big : 4 ≤ ways G Q (update f r (f i)) i) :
    ∃ R, R ≠ Q ∧ Triple G R ∧ ∃ g x, Slides G f r g x ∧ Hole G g x ∧ G.degree x ≤ 4 ∧
      ∃ j ∈ R, G.Adj x j ∧ 4 ≤ ways G R (update g x (g j)) j := by
  have bad : ¬G.Colorable 4 := fun c => K.1 ((colOn_univ_iff G 4).mpr c)
  have D : StartAt G f r Q i :=
    ⟨⟨bad,cap,cov,fun R A _ _ _ => single R A _,h,lo⟩,T,mi,e,big,single _ T⟩
  have sz := D.balance K free
  obtain ⟨R,m,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #({Q} : Finset (Finset V)) < #(liveQ G f r \ guarded G f r) by
      rw [card_singleton]; omega)
  obtain ⟨active,out⟩ := mem_sdiff.mp m
  have A := (entry active).T
  have loud : ¬Quiet G f r R := fun q => out (mem_filter.mpr ⟨active,q⟩)
  unfold Quiet at loud
  push Not at loud
  obtain ⟨j,mj,g,x,p,o,a,d⟩ := loud
  exact ⟨R,fun l => n (mem_singleton.mpr l),A,g,x,p,p.valid h,A.low cap ⟨o,j,mj,a.symm⟩,
    j,mj,a,(ninth bad A mj (enter bad A cap (p.valid h) o mj a).1).mpr d⟩

theorem twoRich (K : Crit G 4 univ) (free : G.CliqueFree 5) (cap : Cap G)
    (cov : ∀ i, G.degree i = 5 → ∃ Q, i ∈ Q ∧ Triple G Q)
    (single : ∀ Q, Triple G Q → ∀ x ∉ Q, Single G Q x)
    (lo : G.degree r ≤ 4) (h : Hole G f r) :
    ∃ Q R, Q ≠ R ∧ Triple G Q ∧ Triple G R ∧
      ∃ g x w y, Slides G f r g x ∧ Slides G g x w y ∧
        (∃ i ∈ Q, G.Adj x i ∧ 4 ≤ ways G Q (update g x (g i)) i) ∧
        (∃ j ∈ R, G.Adj y j ∧ 4 ≤ ways G R (update w y (w j)) j) := by
  obtain ⟨g,x,p,o,l,Q,T,a|⟨i,m,e,big⟩⟩ := escape K free cap cov lo h
  · have le : #Q ≤ 1 := card_le_one.mpr fun i mi j mj =>
      single _ T x a.1.1 i mi j mj (a.1.2 i mi) (a.1.2 j mj)
    rw [T.size] at le
    omega
  obtain ⟨R,ne,A,w,y,q,_,_,rest⟩ := second K free cap cov single l o T m e big
  exact ⟨Q,R,ne.symm,T,A,g,x,w,y,p,q,⟨i,m,e,big⟩,rest⟩

end Reopen.Door.Clear.Tri
