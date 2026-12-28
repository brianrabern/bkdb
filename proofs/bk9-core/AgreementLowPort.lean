import AgreementMatching

/-! A forced agreement of a low and a high across a connected low deletion
must make a double contact on a high four-clique. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj] {S R X T D : Finset V} {x y v : V}

def DoubleAt (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x y : V) :=
  ∃ Q : Finset V, (∀ i ∈ Q, HighAt G S i) ∧ Q.card = 4 ∧ CliqueOn G Q ∧ y ∈ Q ∧
    ∃ w ∈ Q, G.Adj x w

namespace Join
variable (j : Join G H R X x y) (h : Least G S) (sub : R ⊂ S)
  (dx : degIn G R x ≤ 3) (dy : degIn G R y ≤ 4) (hy : HighAt G S y)
include j h sub dx hy

omit [Fintype V] in
theorem liftOne {i} (m : HighAt H X i) :
    HighAt G S i ∧ i ≠ x ∧ (i ≠ y → anchors H X i = anchors G S i) := by
  have ne : i ≠ x := by rintro rfl; have := j.bound dx; have := m.2; omega
  have sm := sub.1 (j.sub m.1)
  have eq (d : i ≠ y) : anchors H X i = anchors G S i := by
    apply eq_of_subset_of_card_le _ ((h.frame.cap _ sm).trans m.2.ge)
    intro w k
    obtain ⟨n,e⟩ := mem_anchors.mp k
    exact mem_anchors.mpr ⟨sub.1 (j.sub n),(j.back m.1 n e).resolve_right (by tauto)⟩
  refine ⟨?_,ne,eq⟩
  by_cases d : i = y
  · exact d.symm ▸ hy
  exact ⟨sm,by unfold degIn; rw [← eq d]; exact m.2⟩

omit [Fintype V] in
theorem sameOne {a b} (u : HighAt H X a) (w : HighAt H X b) :
    H.Adj a b ↔ G.Adj a b := by
  have k {i l} (m : HighAt H X i) (n : HighAt H X l) (d : i ≠ y) (e : G.Adj i l) :
      H.Adj i l := by
    have a : l ∈ anchors G S i := mem_anchors.mpr ⟨sub.1 (j.sub n.1),e⟩
    rw [← (j.liftOne h sub dx hy m).2.2 d] at a
    exact (mem_anchors.mp a).2
  have nx {i} (m : HighAt H X i) := (j.liftOne h sub dx hy m).2.1
  constructor
  · exact fun e => (j.back u.1 w.1 e).resolve_right (by have := nx u; have := nx w; tauto)
  intro e
  by_cases d : a = y
  · exact (k w u (by have := e.ne; grind) e.symm).symm
  exact k u w d e

include dy in
omit [Fintype V] in
theorem oneFrame (no : ¬ DoubleAt G S x y) : Frame H X := by
  have high {i} (m : HighAt H X i) := (j.liftOne h sub dx hy m).1
  have same {i k} (m : HighAt H X i) (n : HighAt H X k) := j.sameOne h sub dx hy m n
  constructor
  · intro i m
    by_cases a : i = x
    · subst i; exact (j.bound dx).trans (by decide)
    by_cases b : i = y
    · subst i
      have inc : anchors H X y ⊆ insert x (anchors G R y) := by
        intro w k
        obtain ⟨n,e⟩ := mem_anchors.mp k
        rcases j.swap.back j.ym n e with g|⟨_,rfl⟩|⟨_,rfl⟩
        · exact mem_insert_of_mem (mem_anchors.mpr ⟨j.sub n,g⟩)
        · simp
        exact (e.ne rfl).elim
      exact (card_le_card inc).trans ((card_insert_le ..).trans (Nat.add_le_add_right dy 1))
    apply le_trans _ (h.frame.cap _ (sub.1 (j.sub m)))
    apply card_le_card
    intro w k
    obtain ⟨n,e⟩ := mem_anchors.mp k
    exact mem_anchors.mpr ⟨sub.1 (j.sub n),(j.back m n e).resolve_right (by tauto)⟩
  · intro i k u hi hk hu ne l r
    exact (same hi hk).mpr (h.frame.cluster (high hi) (high hk) (high hu) ne
      ((same hi hu).mp l) ((same hk hu).mp r))
  intro Q hi size cl z zm zo a am b bm za zb
  have hc : CliqueOn G Q := fun i m k n d =>
    (same (hi _ m) (hi _ n)).mp (cl _ m _ n d)
  by_contra ne
  have old {i k} (m : i ∈ Q) (n : k ∈ Q) (d : i ≠ k) (l : H.Adj z i)
      (r : H.Adj z k) : G.Adj z i := by
    have nx {w} (o : w ∈ Q) := (j.liftOne h sub dx hy (hi w o)).2.1
    rcases j.back zm (hi _ m).1 l with g|⟨rfl,rfl⟩|⟨_,eq⟩
    · exact g
    · have e := (j.back zm (hi _ n).1 r).resolve_right (by have := nx n; grind)
      exact (no ⟨Q,fun w o => high (hi w o),size,hc,m,k,n,e⟩).elim
    exact (nx m eq).elim
  exact ne (h.frame.single (fun i m => high (hi i m)) size hc z (sub.1 (j.sub zm)) zo
    _ am _ bm (old am bm ne za zb) (old bm am (Ne.symm ne) zb za))
end Join

namespace Join
variable (j : Join G H (S \ T) X x y) (h : Least G S)
  (sub : S \ T ⊂ S) (dx : degIn G (S \ T) x ≤ 3) (hy : HighAt G S y)
  (low : T ⊆ lowPart G 4 S) (cn : ConnOn G T)
  (lx : x ∈ lowPart G 4 S) (tx : 0 < degIn G T x) (ty : 0 < degIn G T y)
include j h sub dx hy low cn lx tx ty

theorem noTip (d : LowTriangle H X D y v) (xt : x ∈ D)
    (u : HighAt H X y) (w : HighAt H X v) : False := by
  have s := j.sub.trans sub.1
  have tm {i} (m : i ∈ D) := (mem_filter.mp (d.low m)).1
  have hv := (j.liftOne h sub dx hy w).1
  have miss : ¬ G.Adj y v := fun e => d.missing ((j.sameOne h sub dx hy u w).mpr e)
  have old {i} (m : i ∈ D) (n : i ≠ x) : anchors H X i ⊆ anchors G S i := by
    have ny : i ≠ y := fun e => d.x_out (e ▸ m)
    intro k r
    obtain ⟨t,g⟩ := mem_anchors.mp r
    exact mem_anchors.mpr ⟨s t,(j.back (tm m) t g).resolve_right (by tauto)⟩
  have edge {i} (m : i ∈ D) (n : i ≠ x) : G.Adj y i :=
    (mem_anchors.mp (old m n (mem_anchors.mpr ⟨d.hx,(d.first _ m).symm⟩))).2.symm
  have dl : D ⊆ lowPart G 4 S := by
    intro i m
    by_cases n : i = x
    · exact n.symm ▸ lx
    exact cold h.crit h.frame hy hv d.ne miss (s (tm m)) (edge m n)
      (mem_anchors.mp (old m n (mem_anchors.mpr ⟨d.hy,(d.second _ m).symm⟩))).2.symm
  have cl : CliqueOn G D := by
    intro i m k t b
    have a : i ≠ y := fun e => d.x_out (e ▸ m)
    have c : k ≠ y := fun e => d.x_out (e ▸ t)
    exact (j.back (tm m) (tm t) (d.clique _ m _ t b)).resolve_right (by tauto)
  obtain ⟨p,mp,xp⟩ := degIn_pos_iff.mp tx
  obtain ⟨q,mq,yq⟩ := degIn_pos_iff.mp ty
  have cc : ConnOn G (D ∪ T) := by
    apply connOn_of_root (mem_union_left _ xt)
    intro i m
    rcases mem_union.mp m with l|r
    · exact Reach.mono ((clique_two_conn cl).1 _ xt _ l) subset_union_left
    exact Reach.mono ((connInsert cn mp xp) x (mem_insert_self ..) i (mem_insert_of_mem r))
      (insert_subset (mem_union_left _ xt) subset_union_right)
  have out : q ∉ D := fun m => (mem_sdiff.mp (j.sub (tm m))).2 mq
  have inside : insert q (D.erase x) ⊆ anchors G (D ∪ T) y := by
    apply insert_subset (mem_anchors.mpr ⟨mem_union_right _ mq,yq⟩)
    intro i m
    obtain ⟨n,l⟩ := mem_erase.mp m
    exact mem_anchors.mpr ⟨mem_union_left _ l,edge l n⟩
  have big := card_le_card inside
  rw [card_insert_of_notMem (fun k => out (mem_erase.mp k).2),card_erase_of_mem xt,d.size] at big
  have c := (h.contactClique (union_subset dl low) cc
    (mem_sdiff.mpr ⟨hy.1,fun k => (mem_union.mp k).elim d.x_out (mem_sdiff.mp (j.sub u.1)).2⟩) big).2
  obtain ⟨i,m,n⟩ := exists_mem_ne (show 1 < D.card by rw [d.size]; decide) x
  have iq := c i (inside (mem_insert_of_mem (mem_erase.mpr ⟨n,m⟩))) q
    (inside (mem_insert_self ..)) (fun e => out (e ▸ m))
  have eq := eq_of_subset_of_card_le (old m n)
    (((mem_filter.mp (dl m)).2.trans (mem_filter.mp (d.low m)).2.symm).le)
  have hit : q ∈ anchors G S i := mem_anchors.mpr ⟨(mem_filter.mp (low mq)).1,iq⟩
  rw [← eq] at hit
  exact (mem_sdiff.mp (j.sub (mem_anchors.mp hit).1)).2 mq


theorem obstruction (ch : CriticalOn H X) (ne : x ≠ y) (no : ¬ G.Adj x y)
    (dy : degIn G (S \ T) y ≤ 4) : DoubleAt G S x y := by
  by_contra clean
  have f := j.oneFrame h sub dx dy hy clean
  have s := j.sub.trans sub.1
  have ore := h.ih H X ((card_le_card j.sub).trans_lt (card_lt_card sub)) ch f
  rcases ore.has_terminal f.cap f.covered with ⟨sz,cl⟩|⟨A,a,b,t,l,r⟩
  · let B := (X.erase x).erase y
    have m {i} (p : i ∈ B) : i ∈ X ∧ i ≠ x ∧ i ≠ y :=
      ⟨(mem_erase.mp (mem_erase.mp p).2).2,(mem_erase.mp (mem_erase.mp p).2).1,(mem_erase.mp p).1⟩
    have edge {i k} (p : i ∈ B) (n : k ∈ X) (d : i ≠ k) : G.Adj i k :=
      (j.back (m p).1 n (cl _ (m p).1 _ n d)).resolve_right (by have := m p; tauto)
    exact h.noDiamond (T := B)
      ⟨fun _ p => s (m p).1,by unfold B; rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,j.ym⟩),
        card_erase_of_mem j.xm,sz],s j.xm,s j.ym,ne,no,
        fun _ p => (edge p j.xm (m p).2.1).symm,fun _ p => (edge p j.ym (m p).2.2).symm⟩
      (fun _ p _ q d => edge p (m q).1 d)
  have ha : HighAt H X a := ⟨t.hx,l⟩
  have hb : HighAt H X b := ⟨t.hy,r⟩
  have tm {i} (m : i ∈ A) := (mem_filter.mp (t.low m)).1
  by_cases e : x ∈ A ∧ (a = y ∨ b = y)
  · rcases e with ⟨xt,rfl|rfl⟩
    · exact j.noTip h sub dx hy low cn lx tx ty t xt ha hb
    exact j.noTip h sub dx hy low cn lx tx ty t.swap xt hb ha
  have atx := (j.liftOne h sub dx hy ha).2.1
  have btx := (j.liftOne h sub dx hy hb).2.1
  have common : Common G S A a b := ⟨fun _ p => s (tm p),t.size,s t.hx,s t.hy,t.ne,
    fun g => t.missing ((j.sameOne h sub dx hy ha hb).mpr g),
    fun _ p => (j.back t.hx (tm p) (t.first _ p)).resolve_right (by grind),
    fun _ p => (j.back t.hy (tm p) (t.second _ p)).resolve_right (by grind)⟩
  exact h.noDiamond common (common.highClique h.crit h.frame
    (j.liftOne h sub dx hy ha).1 (j.liftOne h sub dx hy hb).1)
end Join

/-- A low and a high touching the same connected low deletion can only
agree if the low already sees another member of the high's four-clique. -/
theorem Least.lowPort (h : Least G S) (low : T ⊆ lowPart G 4 S) (cn : ConnOn G T)
    (lx : x ∈ lowPart G 4 S) (hy : HighAt G S y)
    (tx : 0 < degIn G T x) (ty : 0 < degIn G T y) (a : ForcedPair G (S \ T) x y) :
    DoubleAt G S x y := by
  classical
  have s := low.trans (filter_subset ..)
  obtain ⟨i,m,_⟩ := degIn_pos_iff.mp tx
  have sub := sdiff_ssubset s ⟨i,m⟩
  have sum (v) := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) v
  simp only [union_sdiff_of_subset s] at sum
  have dx : degIn G (S \ T) x ≤ 3 := by have := (mem_filter.mp lx).2; have := sum x; omega
  have dy : degIn G (S \ T) y ≤ 4 := by have := hy.2; have := sum y; omega
  have e := a.missing (h.crit.colour_proper sub)
  obtain ⟨X,xr,H,le,ch,_⟩ := exists_criticalOn (e.bad a)
  have back {u v} (k : u ∈ X) (n : v ∈ X) (g : H.Adj u v) :=
    ((e.adj _ (xr k) _ (xr n)).mp (le g)).imp_right Sym2.eq_iff.mp
  have both : x ∈ X ∧ y ∈ X := by
    by_contra no
    apply ch.bad
    apply colOn_of_subgraph (h.crit.colour_proper sub) xr
    intro u k v n g
    exact (back k n g).resolve_right (by grind)
  exact Join.obstruction ⟨xr,both.1,both.2,back⟩ h sub dx hy low cn lx tx ty ch e.ne e.missing dy

end BK9.V3.Agreement
