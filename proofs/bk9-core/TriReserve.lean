import TriTen

/-! Start at a rich entry. All its exits can be reserved before
the guarded triangles are charged. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}

structure StartAt (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C)
    (r : V) (Q : Finset V) (i : V) : Prop extends Search G f r where
  T : Triple G Q
  mi : i ∈ Q
  adj : G.Adj r i
  rich : 4 ≤ ways G Q (update f r (f i)) i
  singleQ : ∀ x ∉ Q, Single G Q x

noncomputable def reserve (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → C) (r : V) (Q : Finset V) (i : V) :=
  (exitsAt G Q (update f r (f i)) i).biUnion (region G (field G f r))

namespace StartAt
variable (D : StartAt G f r Q i)
include D

theorem init : Trace G f r 1 (update f r (f i)) i := by
  apply Trace.start.step (lowSlide D.bad D.hole D.low D.adj)
  rintro R T _ j ⟨m,⟨k,mk,d,tw⟩,l,_⟩
  exact excluded D.toSearch T m mk d tw .start (T.off D.low)
    ((mem_neighborFinset ..).mp (mem_sdiff.mp l).1)

theorem active : Q ∈ liveQ G f r :=
  mem_filter.mpr ⟨mem_univ _,D.T,1,i,D.mi,_,D.init⟩

theorem loud : ¬Quiet G f r Q := by
  intro q
  exact (ninth D.bad D.T D.mi (D.init.hole D.toSearch)).mp D.rich
    (q i D.mi .start (D.T.off D.low) D.adj)

theorem live (s : x ∈ exitsAt G Q (update f r (f i)) i) : x ∈ field G f r := by
  obtain ⟨u,mu,h⟩ := mem_biUnion.mp s
  obtain ⟨o,g,p,a⟩ := donor_iff.mp h
  obtain ⟨_,w⟩ := p.extend D.toSearch D.mi D.T D.init
  have m := (mem_filter.mp mu).1
  exact mem_filter.mpr ⟨mem_univ _,D.T.low D.cap ⟨o,u,m,a.1⟩,_,_,
    w.step a (allowHigh D.toSearch (D.T.high _ m) _)⟩

theorem sub : reserve G f r Q i ⊆ field G f r := by
  intro x m
  obtain ⟨_,l,t⟩ := mem_biUnion.mp m
  exact regionSub (D.live l) t

theorem lower (K : Crit G 4 univ) (free : G.CliqueFree 5) :
    10 ≤ ∑ v ∈ reserve G f r Q i, (4 - degIn G (field G f r) v) := by
  have data : TourData G Q (update f r (f i)) i :=
    ⟨K,free,D.T,D.mi,D.init.hole D.toSearch,D.singleQ⟩
  have inside : exitsAt G Q (update f r (f i)) i ⊆ reserve G f r Q i :=
    fun x m => mem_biUnion.mpr ⟨x,m,inRegion.mpr .refl⟩
  apply (ten data (fun _ l => fieldLow (D.sub l)) D.rich inside).trans
  apply sum_le_sum
  intro v mv
  obtain ⟨x,mx,l⟩ := mem_biUnion.mp mv
  have eq := regionEq (D.live mx) l
  have sub : region G (field G f r) x ⊆ reserve G f r Q i :=
    fun _ m => mem_biUnion.mpr ⟨x,mx,m⟩
  have := degIn_mono (G := G) sub v
  omega

theorem apart (A : Entry G f r R) (quiet : Quiet G f r R) :
    Disjoint (reserve G f r Q i) A.land := by
  have ne : Q ≠ R := by rintro rfl; exact D.loud quiet
  have off (v) (l : v ∈ Q) : v ∉ R := fun m => ne (D.T.same A.T l m)
  apply Finset.disjoint_left.mpr
  intro z a b
  obtain ⟨x,m,s⟩ := mem_biUnion.mp a
  obtain ⟨y,l,t⟩ := mem_biUnion.mp b
  have mx := D.live m
  have my := A.member D.toSearch l
  have path := fieldPath mx my ((inRegion.mp s).trans (Reach.symm (inRegion.mp t) my))
  obtain ⟨u,_,d⟩ := mem_biUnion.mp m
  obtain ⟨_,w,p,h⟩ := donor_iff.mp d
  obtain ⟨v,mv,o⟩ := mem_biUnion.mp l
  obtain ⟨_,mj,⟨k,mk,n,tw⟩,_⟩ := A.read D.toSearch quiet mv o
  have travel {g b} (q : Turn G Q (update f r (f i)) i g b) : Route G v k f r g b := by
    induction q with
    | start =>
      exact Route.start.step (fun e => off _ D.mi (e.symm ▸ mj))
        (fun e => off _ D.mi (e.symm ▸ mk)) (lowSlide D.bad D.hole D.low D.adj)
    | pivot _ mu e ih =>
      exact ih.step (fun l => off _ mu (l.symm ▸ mj))
        (fun l => off _ mu (l.symm ▸ mk)) e
  have nx := A.T.off (fieldLow mx)
  have run := (travel p).step (fun e : x = v => nx (e.symm ▸ mj)) (fun e : x = k => nx (e.symm ▸ mk)) h
  have e := ((tw.follows D.bad A.T D.cap mj mk n run).lowPath D.bad A.T D.cap mj mk n
    (fieldLow mx) (fieldLow my) path).mp (exits o).symm
  exact n (fieldSingle D.toSearch A.T my _ mj _ mk (exits o) e.symm)

end StartAt
end Reopen.Door.Clear.Tri
