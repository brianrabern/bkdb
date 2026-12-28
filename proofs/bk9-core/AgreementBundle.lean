import AgreementSignal

/-! Projecting all forbidden choices at two vertices to the components between them. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T D : Finset V} {F : Finset (Finset V)} {x y z : V} {c d : V → ℕ}

structure Bundle (G : SimpleGraph V) [DecidableRel G.Adj] (R T : Finset V)
    (F : Finset (Finset V)) (x y : V) : Prop where
  sub : T ⊆ R
  mx : x ∈ R \ T
  my : y ∈ R \ T
  sep : x ≠ y
  miss : ¬ G.Adj x y
  cover : ∀ i ∈ T, ∃ D ∈ F, i ∈ D
  dis : Set.PairwiseDisjoint (↑F : Set (Finset V)) id
  piece : ∀ D ∈ F, Piece G R T D
  first : ∀ D ∈ F, degIn G D x = 1
  second : ∀ D ∈ F, degIn G D y = 1

namespace Bundle
variable (p : Bundle G R T F x y)
include p

omit [Fintype V] in
theorem rev : Bundle G R T F y x :=
  ⟨p.sub,p.my,p.mx,p.sep.symm,fun e => p.miss e.symm,p.cover,p.dis,p.piece,p.second,p.first⟩

omit [Fintype V] in
theorem options (dx : degIn G R x ≤ 4) (c : V → ℕ) :
    F.card ≤ #(Grid.free G (Common.off R T x y) c x) := by
  have inc : F.biUnion (fun D => anchors G D x) ⊆ anchors G T x := by
    intro i m
    obtain ⟨D,k,n⟩ := mem_biUnion.mp m
    obtain ⟨l,e⟩ := mem_anchors.mp n
    exact mem_anchors.mpr ⟨(p.piece D k).inside l,e⟩
  have b := card_le_card inc
  rw [card_biUnion (by
    intro D h E k ne
    exact (p.dis h k ne).mono (filter_subset ..) (filter_subset ..)),
    sum_const_nat (show ∀ D ∈ F, #(anchors G D x) = 1 from p.first),mul_one] at b
  have a := reserve (show Common.off R T x y ⊆ R from sdiff_subset.trans sdiff_subset)
    (show anchors G T x ⊆ anchors G R x from fun _ m =>
      mem_anchors.mpr ⟨p.sub (mem_anchors.mp m).1,(mem_anchors.mp m).2⟩)
    ((disjoint_sdiff.symm.mono_left sdiff_subset).mono_right (filter_subset ..))
  have k : #((anchors G (Common.off R T x y) x).image c) ≤
      degIn G (Common.off R T x y) x := card_image_le
  apply le_trans _ (le_card_sdiff ..)
  rw [card_range]
  omega

omit [Fintype V] in
theorem putBack (hc : FourOn G (R \ T) c)
    (all : ∀ D ∈ F, ListCol G D (residual G R T c)) :
    ∃ d, FourOn G R d ∧ ∀ i ∈ R \ T, d i = c i := by
  classical
  choose! f bound valid using all
  choose! owner mem hit using p.cover
  let d (i : V) := if i ∈ T then f (owner i) i else c i
  have keep (i) (m : i ∈ R \ T) : d i = c i := ite_eq_right (mem_sdiff.mp m).2
  have inside {i} (m : i ∈ T) : d i ∈ residual G R T c i := by
    simp only [d,ite_eq_left m]
    exact bound _ (mem i m) i (hit i m)
  have cross {i j} (m : i ∈ T) (n : j ∈ R \ T) (e : G.Adj i j) : d i ≠ d j := by
    rw [keep j n]
    exact fun eq => (mem_sdiff.mp (inside m)).2
      (mem_image.mpr ⟨j,mem_anchors.mpr ⟨n,e⟩,eq.symm⟩)
  refine ⟨d,⟨?_,?_⟩,keep⟩
  · intro i m
    by_cases a : i ∈ T
    · exact mem_range.mp (mem_sdiff.mp (inside a)).1
    have b := mem_sdiff.mpr ⟨m,a⟩
    rw [keep _ b]
    exact hc.bound _ b
  intro i m j n e
  by_cases a : i ∈ T
  · by_cases b : j ∈ T
    · have l := (p.piece _ (mem i a)).closed i (hit i a) j b e
      have eq : owner i = owner j := by
        by_contra ne
        exact Finset.disjoint_left.mp (p.dis (mem i a) (mem j b) ne) l (hit j b)
      simp only [d,ite_eq_left a,ite_eq_left b,← eq]
      exact valid _ (mem i a) _ (hit i a) _ l e
    exact cross a (mem_sdiff.mpr ⟨n,b⟩) e
  have u := mem_sdiff.mpr ⟨m,a⟩
  by_cases b : j ∈ T
  · exact (cross b u e.symm).symm
  have v := mem_sdiff.mpr ⟨n,b⟩
  rw [keep i u,keep j v]
  exact hc.valid i u j v e

/-- Every choice outside a set of at most |F| signals extends, with
the coloring off the bundle and its two ends held fixed. -/
theorem budget (hc : FourOn G (Common.off R T x y) c) :
    ∃ E : Finset (Finset ℕ), E.card ≤ F.card ∧
      ∀ a ∈ Grid.free G (Common.off R T x y) c x,
      ∀ b ∈ Grid.free G (Common.off R T x y) c y, signal a b ∉ E →
      ∃ d, FourOn G R d ∧ d x = a ∧ d y = b ∧
        ∀ i ∈ Common.off R T x y, d i = c i := by
  classical
  let bad (D : Finset V) (d : V → ℕ) := FourOn G (R \ T) d ∧
    (∀ i ∈ Common.off R T x y, d i = c i) ∧ ¬ ListCol G D (residual G R T d)
  have one (D) (m : D ∈ F) : ∃ e, ∀ d, bad D d → signal (d x) (d y) = e := by
    by_cases k : ∃ d, bad D d
    · obtain ⟨d,g,l,n⟩ := k
      refine ⟨signal (d x) (d y),fun f h => ?_⟩
      exact (p.piece D m).signal_eq p.mx p.my (p.first D m) (p.second D m) h.1 g
        (fun i t => (h.2.1 i t).trans (l i t).symm) h.2.2 n
    exact ⟨∅,fun d a => (k ⟨d,a⟩).elim⟩
  choose! e he using one
  refine ⟨F.image e,card_image_le,?_⟩
  intro a ma b mb fresh
  obtain ⟨d,g,u,v,t⟩ := Grid.choices hc p.sep p.miss ma mb
  have all (D) (m : D ∈ F) : ListCol G D (residual G R T d) := by
    by_contra k
    have eq := he D m d ⟨g,t,k⟩
    rw [u,v] at eq
    exact fresh (mem_image.mpr ⟨D,m,eq.symm⟩)
  obtain ⟨f,l,h⟩ := p.putBack g all
  exact ⟨f,l,(h _ p.mx).trans u,(h _ p.my).trans v,
    fun i m => (h _ (mem_sdiff.mp m).1).trans (t i m)⟩

end Bundle
end BK9.V3.Agreement
