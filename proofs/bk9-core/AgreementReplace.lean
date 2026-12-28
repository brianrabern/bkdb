import AgreementCross

/-! A matching may use a fourth neighbor at a high endpoint if the
opposite endpoint is low and does not already touch its high four-clique. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G H M : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj] {S R X D : Finset V} {x y u : V}

def SafeEnd (G : SimpleGraph V) [DecidableRel G.Adj] (S R : Finset V) (x y : V) :=
  degIn G R x ≤ 3 ∨ (degIn G R x ≤ 4 ∧ HighAt G S x ∧ y ∈ lowPart G 4 S ∧ ¬DoubleAt G S y x)

structure Replacement (G M : SimpleGraph V) [DecidableRel G.Adj] (S R : Finset V)
    : Prop extends MatchingOn M R where
  safe : ∀ {x y}, x ∈ R → y ∈ R → M.Adj x y → SafeEnd G S R x y

namespace Replacement
variable (p : Replacement G M S R) (h : Least G S) (sub : R ⊂ S)
  (xr : X ⊆ R) (le : H ≤ G ⊔ M)
include p h sub xr le

omit [Fintype V] in
theorem star (m : x ∈ X) :
    degIn H X x ≤ 5 ∧ (HighAt H X x → HighAt G S x ∧
      anchors G R x ⊆ anchors H X x ∧
      ∀ y ∈ X, H.Adj x y → G.Adj x y ∨ (y ∈ lowPart G 4 S ∧ ¬DoubleAt G S y x)) := by
  have sm := sub.1 (xr m)
  by_cases new : ∃ u ∈ X, M.Adj x u
  · obtain ⟨u,n,e⟩ := new
    have inc : anchors H X x ⊆ insert u (anchors G R x) := by
      intro v a
      obtain ⟨k,b⟩ := mem_anchors.mp a
      rcases (show G.Adj x v ∨ M.Adj x v from le b) with g|g
      · exact mem_insert_of_mem (mem_anchors.mpr ⟨xr k,g⟩)
      exact mem_insert.mpr (.inl (p.unique (xr m) (xr k) (xr n) g e))
    have bound : degIn H X x ≤ degIn G R x + 1 :=
      (card_le_card inc).trans (card_insert_le ..)
    rcases p.safe (xr m) (xr n) e with d|⟨d,hi,ok⟩
    · exact ⟨by omega,fun g => by have := g.2; omega⟩
    refine ⟨by omega,fun g => ⟨hi,?_,?_⟩⟩
    · have eq := eq_of_subset_of_card_le inc ((card_insert_le ..).trans
        ((Nat.add_le_add_right d 1).trans g.2.ge))
      rw [eq]
      exact subset_insert ..
    intro y ym a
    rcases (show G.Adj x y ∨ M.Adj x y from le a) with b|b
    · exact .inl b
    exact .inr ((p.unique (xr m) (xr n) (xr ym) e b) ▸ ok)
  have inc : anchors H X x ⊆ anchors G S x := by
    intro v a
    obtain ⟨k,b⟩ := mem_anchors.mp a
    exact mem_anchors.mpr ⟨sub.1 (xr k),(show G.Adj x v ∨ M.Adj x v from le b).resolve_right
      (fun g => new ⟨v,k,g⟩)⟩
  refine ⟨(card_le_card inc).trans (h.frame.cap x sm),fun g => ?_⟩
  have eq := eq_of_subset_of_card_le inc ((h.frame.cap _ sm).trans g.2.ge)
  refine ⟨⟨sm,by unfold degIn; rw [← eq]; exact g.2⟩,?_,fun y n e =>
    .inl (mem_anchors.mp (inc (mem_anchors.mpr ⟨n,e⟩))).2⟩
  rw [eq]
  exact fun y a => mem_anchors.mpr ⟨sub.1 (mem_anchors.mp a).1,(mem_anchors.mp a).2⟩

omit [Fintype V] in
theorem same (a : HighAt H X x) (b : HighAt H X y) : H.Adj x y ↔ G.Adj x y := by
  have l := (p.star h sub xr le a.1).2 a
  have r := (p.star h sub xr le b.1).2 b
  refine ⟨fun e => (l.2.2 _ b.1 e).resolve_right (fun bad => ?_),fun e =>
    (mem_anchors.mp (l.2.1 (mem_anchors.mpr ⟨xr b.1,e⟩))).2⟩
  have := (mem_filter.mp bad.1).2
  have := r.1.2
  omega

omit [Fintype V] in
theorem frame : Frame H X := by
  have high {i} (m : HighAt H X i) := ((p.star h sub xr le m.1).2 m).1
  have iff {i j} (m : HighAt H X i) (n : HighAt H X j) := p.same h sub xr le m n
  constructor
  · exact fun i m => (p.star h sub xr le m).1
  · intro i k u hi hk hu ne l r
    exact (iff hi hk).mpr (h.frame.cluster (high hi) (high hk) (high hu) ne
      ((iff hi hu).mp l) ((iff hk hu).mp r))
  intro Q hi size cl z zm zo a am b bm za zb
  have hc : CliqueOn G Q := fun i m k n d =>
    (iff (hi _ m) (hi _ n)).mp (cl _ m _ n d)
  by_contra ne
  have old {i k} (m : i ∈ Q) (n : k ∈ Q) (d : i ≠ k) (l : H.Adj z i)
      (r : H.Adj z k) : G.Adj z i := by
    have im := hi i m
    have km := hi k n
    by_contra miss
    have g := (((p.star h sub xr le im.1).2 im).2.2 _ zm l.symm).resolve_left
      (fun e => miss e.symm)
    have e := (show G.Adj z i ∨ M.Adj z i from le l).resolve_left miss
    have kold := (show G.Adj z k ∨ M.Adj z k from le r).resolve_right
      (fun f => d (p.unique (xr zm) (xr im.1) (xr km.1) e f))
    exact g.2 ⟨Q,fun w o => high (hi w o),size,hc,m,k,n,kold⟩
  exact ne (h.frame.single (fun i m => high (hi i m)) size hc z (sub.1 (xr zm)) zo
    _ am _ bm (old am bm ne za zb) (old bm am (Ne.symm ne) zb za))

theorem terminal (t : LowTriangle H X D x y) (a : HighAt H X x)
    (b : HighAt H X y) : False := by
  have s := xr.trans sub.1
  have ds : D ⊆ X := t.low.trans (filter_subset ..)
  have cn := p.toMatchingOn.conn (ds.trans xr) t.size
    (fun i m j n d => le (t.clique i m j n d))
  have l := (p.star h sub xr le a.1).2 a
  have r := (p.star h sub xr le b.1).2 b
  have miss : ¬ G.Adj x y := fun e => t.missing ((p.same h sub xr le a b).mpr e)
  have low : D ⊆ lowPart G 4 S := by
    intro i m
    rcases l.2.2 i (ds m) (t.first _ m) with e|e
    · rcases r.2.2 i (ds m) (t.second _ m) with f|f
      · exact cold h.crit h.frame l.1 r.1 t.ne miss (s (ds m)) e f
      exact f.1
    exact e.1
  have two {v} (vm : v ∈ X) (all : ∀ i ∈ D, H.Adj v i) : 2 ≤ degIn G D v := by
    by_cases bad : ∃ i ∈ D, M.Adj v i
    · obtain ⟨i,m,e⟩ := bad
      have inc : D.erase i ⊆ anchors G D v := by
        intro j n
        obtain ⟨d,k⟩ := mem_erase.mp n
        exact mem_anchors.mpr ⟨k,(show G.Adj v j ∨ M.Adj v j from le (all _ k)).resolve_right
          (fun g => d (p.unique (xr vm) (xr (ds k)) (xr (ds m)) g e))⟩
      have k := card_le_card inc
      rw [card_erase_of_mem m,t.size] at k
      exact k
    have inc : D ⊆ anchors G D v := fun i m =>
      mem_anchors.mpr ⟨m,(show G.Adj v i ∨ M.Adj v i from le (all _ m)).resolve_right
        (fun e => bad ⟨i,m,e⟩)⟩
    exact le_trans (by rw [t.size]; decide : 2 ≤ D.card) (card_le_card inc)
  have dx := two t.hx t.first
  have dy := two t.hy t.second
  have both {i} (m : i ∈ D) : G.Adj x i ∨ G.Adj y i := by
    by_contra! no
    exact t.ne (p.unique (xr (ds m)) (xr t.hx) (xr t.hy)
      ((show G.Adj x i ∨ M.Adj x i from le (t.first _ m)).resolve_left no.1).symm
      ((show G.Adj y i ∨ M.Adj y i from le (t.second _ m)).resolve_left no.2).symm)
  have xm := mem_sdiff.mpr (show x ∈ S ∧ x ∉ D from ⟨l.1.1,t.x_out⟩)
  have ym := mem_sdiff.mpr (show y ∈ S ∧ y ∉ D from ⟨r.1.1,t.y_out⟩)
  have cl : CliqueOn G D := by
    intro i m j n ne
    by_contra no
    have e := (show G.Adj i j ∨ M.Adj i j from le (t.clique _ m _ n ne)).resolve_left no
    obtain ⟨w,k,other⟩ := exists_mem_notMem_of_card_lt_card
      ((card_pair ne).trans_lt (show 2 < D.card by rw [t.size]; decide))
    have cover {v} (vm : v ∈ X) (out : v ∈ S \ D) (all : ∀ i ∈ D, H.Adj v i)
        (vw : G.Adj v w) : False := by
      have vi := (show G.Adj v i ∨ M.Adj v i from le (all _ m)).resolve_right
        (fun g => (mem_sdiff.mp out).2 ((p.unique (xr (ds m)) (xr (ds n)) (xr vm) e g.symm) ▸ n))
      have vj := (show G.Adj v j ∨ M.Adj v j from le (all _ n)).resolve_right
        (fun g => (mem_sdiff.mp out).2 ((p.unique (xr (ds n)) (xr (ds m)) (xr vm) e.symm g.symm) ▸ m))
      have hit : ({w,i,j} : Finset V) ⊆ anchors G D v :=
        insert_subset (mem_anchors.mpr ⟨k,vw⟩) (insert_subset (mem_anchors.mpr ⟨m,vi⟩)
          (singleton_subset_iff.mpr (mem_anchors.mpr ⟨n,vj⟩)))
      have count := card_le_card hit
      rw [card_insert_of_notMem other,card_pair ne] at count
      exact no ((h.contactClique low cn out count).2 _ (mem_anchors.mpr ⟨m,vi⟩)
        _ (mem_anchors.mpr ⟨n,vj⟩) ne)
    exact (both k).elim (cover t.hx xm t.first) (cover t.hy ym t.second)
  exact h.noDiamond ⟨ds.trans s,t.size,l.1.1,r.1.1,t.ne,miss,
    fun _ m => (both m).elim id (h.crossed low t.size cl l.1 t.x_out dx ym t.ne dy m),
    fun _ m => (both m).elim (h.crossed low t.size cl r.1 t.y_out dy xm t.ne.symm dx m) id⟩ cl

theorem exclude (ch : CriticalOn H X) : False := by
  have f := p.frame h sub xr le
  have ore := h.ih H X ((card_le_card xr).trans_lt (card_lt_card sub)) ch f
  rcases ore.has_terminal f.cap f.covered with ⟨sz,cl⟩|⟨T,a,b,t,u,v⟩
  · exact p.toMatchingOn.noFive h sub xr le sz cl
  exact p.terminal h sub xr le t ⟨t.hx,u⟩ ⟨t.hy,v⟩
end Replacement

theorem Least.replace (h : Least G S) (sub : R ⊂ S) (p : Replacement G M S R) :
    ColOn (G ⊔ M) R 4 := by
  classical
  by_contra bad
  obtain ⟨X,xr,H,le,ch,_⟩ := exists_criticalOn bad
  exact p.exclude h sub xr le ch

end BK9.V3.Agreement
