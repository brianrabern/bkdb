import AgreementStart

/-! Turn a bridge left by a connected low deletion into agreements in
the original graph. The deleted edge need not be low-low. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

variable {H : SimpleGraph V} [DecidableRel H.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem restrictReach (le : H ≤ G) (p : Reach H D x y) : Reach G D x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨le e.1,e.2⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem spliceShore (le : H ≤ G) (p : Shore H S D x y) (col : ColOn H S 4)
    (hc : FourOn G ((S \ D).erase y) c) :
    ∃ f, FourOn H (S \ D) f ∧ ∀ u, Reach H (S \ D) x u → f u = c u := by
  obtain ⟨b,m,k⟩ := col
  let f i := if Reach H (S \ D) x i then c i else b i
  have ins {i} (a : i ∈ S \ D) (r : Reach H (S \ D) x i) :
      i ∈ (S \ D).erase y := mem_erase.mpr ⟨by rintro rfl; exact p.sep r,a⟩
  refine ⟨f,⟨?_,?_⟩,fun _ r => ite_eq_left r⟩
  · intro i a
    unfold f
    split
    · exact hc.bound _ (ins a ‹_›)
    exact m _ (mem_sdiff.mp a).1
  intro i a j d e
  unfold f
  split_ifs with l r r
  · exact hc.valid _ (ins a l) _ (ins d r) (le e)
  · exact (r (l.tail ⟨e,d⟩)).elim
  · exact (l (r.tail ⟨e.symm,a⟩)).elim
  exact k _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp d).1 e

omit [Fintype V] [DecidableRel G.Adj] in
theorem Narrow.original (p : Narrow H S D x y) (le : H ≤ G) (col : ColOn H S 4)
    (m : i ∈ D) (k : ConnOn H (D.erase i)) (n : u ∈ anchors H (S \ D) i)
    (l : Reach H (S \ D) x u) (ne : x ≠ u) :
    ForcedPair G ((S \ D).erase y) x u := by
  obtain ⟨v,b,r⟩ := p.rev.contact m k
  refine ⟨mem_erase.mpr ⟨p.pin.2.2.1,p.mx⟩,
    mem_erase.mpr ⟨by rintro rfl; exact p.sep l,(mem_anchors.mp n).1⟩,ne,?_⟩
  intro c hc
  obtain ⟨f,g,t⟩ := spliceShore le p.toShore col hc
  exact (t _ .refl).symm.trans ((p.lock m n b l r g).symm.trans (t _ l))

omit [Fintype V] [DecidableRel G.Adj] in
theorem edgePin (h : CriticalOn G S) (a : x ∈ S) (b : y ∈ S) (e : G.Adj x y) :
    ForcedPair (G.deleteEdges {s(x,y)}) S x y := by
  refine ⟨a,b,e.ne,fun c hc => ?_⟩
  by_contra diff
  apply h.bad
  refine ⟨c,hc.bound,fun i m j n g => ?_⟩
  by_cases pair : (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  · rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact diff
    exact Ne.symm diff
  exact hc.valid _ m _ n (deleteEdges_adj.mpr ⟨g,fun eq =>
    pair (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq))⟩)

omit [Fintype V] in
theorem edgeNarrow (h : CriticalOn G S) (low : D ⊆ lowPart G 4 S) (cn : ConnOn G D)
    (a : x ∈ S \ D) (b : y ∈ S \ D) (e : G.Adj x y)
    (sep : ¬ Reach (G.deleteEdges {s(x,y)}) (S \ D) x y) :
    ∃ A ⊆ D, Narrow (G.deleteEdges {s(x,y)}) S A x y := by
  have sub := low.trans (filter_subset ..)
  apply Shore.shrink
  refine ⟨edgePin h (mem_sdiff.mp a).1 (mem_sdiff.mp b).1 e,sub,?_,?_,a,b,sep⟩
  · intro i m j n
    have path := cn i m j n
    clear n
    induction path with
    | refl => exact .refl
    | tail _ g ih =>
      refine ih.tail ⟨deleteEdges_adj.mpr ⟨g.1,fun k => ?_⟩,g.2⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp k) with ⟨_,l⟩|⟨_,l⟩
      · exact (mem_sdiff.mp b).2 (l ▸ g.2)
      exact (mem_sdiff.mp a).2 (l ▸ g.2)
  · intro i m
    refine le_trans ?_ (mem_filter.mp (low m)).2.le
    exact card_le_card fun _ n => mem_anchors.mpr
      ⟨(mem_anchors.mp n).1,(deleteEdges_adj.mp (mem_anchors.mp n).2).1⟩

end BK9.V3.Agreement
