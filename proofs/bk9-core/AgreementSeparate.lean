import AgreementTree

/-! If every single deletion breaks the corresponding agreement,
two connected sets of residual degree at most four reaching all three terminals must intersect or have an edge between them. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T D U : Finset V} {x y z : V}

structure Trio (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (x y z : V) : Prop where
  col : ColOn G R 4
  left : Breaks G R x y
  middle : Breaks G R y z
  right : Breaks G R z x
  dx : degIn G R x ≤ 4
  dy : degIn G R y ≤ 4
  dz : degIn G R z ≤ 4
  xy : ForcedPair G R x y
  xz : ForcedPair G R x z
  yz : y ≠ z

structure Apart (G : SimpleGraph V) [DecidableRel G.Adj] (R D U : Finset V) : Prop where
  ds : D ⊆ R
  us : U ⊆ R
  dl : ∀ i ∈ D, degIn G R i ≤ 4
  ul : ∀ i ∈ U, degIn G R i ≤ 4
  dis : Disjoint D U
  miss : ∀ i ∈ D, ∀ j ∈ U, ¬ G.Adj i j

omit [Fintype V] [DecidableEq V] in
theorem Apart.swap (p : Apart G R D U) : Apart G R U D :=
  ⟨p.us,p.ds,p.ul,p.dl,p.dis.symm,fun i m j n e => p.miss j n i m e.symm⟩

omit [Fintype V] [DecidableEq V] in
theorem Apart.subset {A B} (p : Apart G R D U) (l : A ⊆ D) (r : B ⊆ U) : Apart G R A B :=
  ⟨l.trans p.ds,r.trans p.us,fun i m => p.dl i (l m),fun i m => p.ul i (r m),
    p.dis.mono l r,fun i m j n => p.miss i (l m) j (r n)⟩

namespace Trio
variable (p : Trio G R x y z)
include p
omit [Fintype V] in
theorem rotate : Trio G R y z x :=
  ⟨p.col,p.middle,p.right,p.left,p.dy,p.dz,p.dx,
    ⟨p.xy.2.1,p.xz.2.1,p.yz,fun c h => (p.xy.2.2.2 c h).symm.trans (p.xz.2.2.2 c h)⟩,
    ⟨p.xy.2.1,p.xy.1,p.xy.2.2.1.symm,fun c h => (p.xy.2.2.2 c h).symm⟩,p.xz.2.2.1.symm⟩

omit [Fintype V] in
theorem pair (r : Apart G R D U) (o : x ∉ D ∪ U) (t : y ∉ D ∪ U)
    (dc : ConnOn G D) (uc : ConnOn G U)
    (dx : degIn G D x = 1) (dy : degIn G D y = 1)
    (ux : degIn G U x = 1) (uy : degIn G U y = 1) :
    Bundle G R (D ∪ U) {D,U} x y :=
  twoPieces r.ds r.us r.dl r.ul dc uc r.dis r.miss (mem_sdiff.mpr ⟨p.xy.1,o⟩)
    (mem_sdiff.mpr ⟨p.xy.2.1,t⟩) p.xy.2.2.1 (p.xy.missing p.col).missing
    dx dy ux uy

theorem once (r : Apart G R D U) (o : x ∉ D ∪ U) (t : y ∉ D ∪ U) (k : z ∉ D ∪ U)
    (l : TreeOfThree G D x y z) (u : TreeOfThree G U x y z) : degIn G D z = 1 := by
  by_contra no
  obtain ⟨a,b,w⟩ := l.needed (by have := l.third; omega)
  obtain ⟨A,s,c,i,j⟩ := trim u.cn u.first u.second
  have rs := r.subset (Finset.Subset.refl D) s
  have inc : D ∪ A ⊆ D ∪ U := union_subset_union (Finset.Subset.refl _) s
  have link := p.pair rs (fun m => o (inc m)) (fun m => t (inc m)) l.cn c a b i j
  have zm : z ∈ Common.off R (D ∪ A) x y :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨p.xz.2.1,fun m => k (inc m)⟩,by simp [p.xz.2.2.1.symm,p.yz.symm]⟩
  obtain ⟨v,m,e⟩ := degIn_pos_iff.mp l.third
  have ne : D ≠ A := fun eq => disjoint_left.mp rs.dis m (eq ▸ m)
  exact link.avoid p.left p.dx p.dy p.xy zm p.xz rfl ne m (w _ m) e.symm

theorem singles (r : Apart G R D U) (o : x ∉ D ∪ U) (t : y ∉ D ∪ U) (k : z ∉ D ∪ U)
    (l : TreeOfThree G D x y z) (u : TreeOfThree G U x y z) :
    degIn G D x = 1 ∧ degIn G D y = 1 ∧ degIn G D z = 1 :=
  ⟨p.rotate.once r t k o l.rotate u.rotate,
    p.rotate.rotate.once r k o t l.rotate.rotate u.rotate.rotate,p.once r o t k l u⟩

theorem separate (r : Apart G R D U) (o : x ∉ D ∪ U) (t : y ∉ D ∪ U) (k : z ∉ D ∪ U)
    (dc : ConnOn G D) (uc : ConnOn G U)
    (dx : 0 < degIn G D x) (dy : 0 < degIn G D y) (dz : 0 < degIn G D z)
    (ux : 0 < degIn G U x) (uy : 0 < degIn G U y) (uz : 0 < degIn G U z) : False := by
  obtain ⟨A,l,a⟩ := shrinkThree dc dx dy dz
  obtain ⟨B,m,b⟩ := shrinkThree uc ux uy uz
  have q := r.subset l m
  have inc := union_subset_union l m
  have e : x ∉ A ∪ B := fun n => o (inc n)
  have f : y ∉ A ∪ B := fun n => t (inc n)
  have g : z ∉ A ∪ B := fun n => k (inc n)
  obtain ⟨ax,ay,az⟩ := p.singles q e f g a b
  obtain ⟨bx,by',bz⟩ := p.singles q.swap (by rwa [union_comm]) (by rwa [union_comm])
    (by rwa [union_comm]) b a
  have xy := p.pair q e f a.cn b.cn ax ay bx by'
  have xz := (p.rotate.rotate.pair q g e a.cn b.cn az ax bz bx).rev
  obtain ⟨i,n,_⟩ := degIn_pos_iff.mp a.first
  have ne : A ≠ B := fun d => disjoint_left.mp q.dis n (d ▸ n)
  exact xy.noTripods xz (card_pair ne) p.dx p.dy p.dz p.xy p.xz p.yz
    p.col
end Trio
end BK9.V3.Agreement
