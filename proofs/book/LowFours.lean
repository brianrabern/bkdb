import FourBrooks

/-! # All the low fours at once

A cut vertex has three neighbours in its own four, so just one edge
can lead to the far side. Thus the induced subgraph covered by low
fours has exactly the form needed for simultaneous suppression.
-/
namespace ThreeEdges.Fours
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest BK9.V3.Partition ThreeEdges.Cut
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B D : Finset V} {p q : V}

def Covered (G : SimpleGraph V) (D : Finset V) :=
  ∀ i ∈ D, ∃ Q ⊆ D, i ∈ Q ∧ Q.card = 4 ∧ CliqueOn G Q

omit [DecidableRel G.Adj] in
private theorem inside (b : Bridge G A B p q) (cov : Covered G (A ∪ B)) : Covered G A := by
  intro i a
  obtain ⟨Q,sub,u,size,cl⟩ := cov i (mem_union_left _ a)
  refine ⟨Q,?_,u,size,cl⟩
  intro j hj
  rcases mem_union.mp (sub hj) with h|h
  · exact h
  have ne {v w} (vA : v ∈ A) (wB : w ∈ B) : v ≠ w :=
    fun e => disjoint_left.mp b.disj vA (e.symm ▸ wB)
  have small : Q ⊆ {p,q} := by
    intro t ht
    rcases mem_union.mp (sub ht) with l|r
    · exact mem_insert.mpr (.inl (b.only _ l _ h (cl _ ht _ hj (ne l h))).1)
    exact mem_insert.mpr (.inr (mem_singleton.mpr (b.only _ a _ r (cl _ u _ ht (ne a r))).2))
  have := card_le_card small
  rw [card_pair b.adj.ne] at this
  omega

omit [DecidableRel G.Adj] in
private theorem shore (b : Bridge G A B p q) (conn : ConnOn G (A ∪ B)) : ConnOn G B := by
  obtain ⟨C,c,k⟩ := component_exists G b.right
  have f (v) (hv : Reach G (A ∪ B) p v) : v ∈ A ∨ v ∈ C := by
    induction hv with
    | refl => exact .inl b.left
    | tail _ e ih =>
      rcases mem_union.mp e.2 with a|a
      · exact .inl a
      right
      rcases ih with r|r
      · exact (b.only _ r _ a e.1).2.symm ▸ k
      exact c.closed _ r _ a e.1
  apply connOn_of_root b.right
  intro v a
  exact Reach.mono (c.conn _ k _ ((f v (conn _ (mem_union_left _ b.left) v (mem_union_right _ a))).resolve_left
    (fun i => disjoint_left.mp b.disj i a))) c.sub

private theorem split (ds : D ⊆ lo G S) (conn : ConnOn G D)
    (cov : Covered G D) (cut : ¬ TwoConnOn G D) :
    ∃ A B p q, D = A ∪ B ∧ Bridge G A B p q := by
  classical
  have n : ¬ ∀ x ∈ D, ConnOn G (D.erase x) := fun h => cut ⟨conn,h⟩
  push Not at n
  obtain ⟨x,xd,bad⟩ := n
  obtain ⟨Q,sub,xq,size,cl⟩ := cov x xd
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (Q.erase x).card by rw [card_erase_of_mem xq,size]; decide)
  have ud := erase_subset_erase x sub hu
  let T := lobe G D x u
  have ts : T ⊆ D := lobe_subset xd
  have xt : x ∈ T := mem_lobe.mpr (.inl rfl)
  have qt : Q ⊆ T := by
    intro v a
    by_cases e : v = x
    · exact e.symm ▸ xt
    exact mem_lobe.mpr (.inr ⟨mem_erase.mpr ⟨e,sub a⟩,
      Reach.mono ((clique_two_conn cl).2 _ xq _ hu _ (mem_erase.mpr ⟨e,a⟩))
        (erase_subset_erase _ sub)⟩)
  have outside : ∃ v ∈ D, v ∉ T := by
    by_contra! no
    exact bad (connOn_of_root ud fun v hv =>
      ((mem_lobe.mp (no v (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1).2)
  obtain ⟨v,vd,out⟩ := outside
  have rule (a) (at' : a ∈ T) (b) (bd : b ∈ D) (bt : b ∉ T) (e : G.Adj a b) : a = x := by
    have h := mem_erase.mpr (show b ≠ x ∧ b ∈ D from ⟨fun r => bt (r.symm ▸ xt),bd⟩)
    exact (mem_lobe.mp at').resolve_right (fun t => bt (mem_lobe.mpr (.inr ⟨h,t.2.tail ⟨e,h⟩⟩)))
  obtain ⟨a,k,y,ys,yt,e⟩ := exists_crossing conn ts ⟨x,xt⟩ vd out
  have eq := rule a k y ys yt e
  subst a
  obtain ⟨w,one⟩ := low_four_contact (sub.trans (ds.trans low_sub)) cl size xq (mem_filter.mp (ds xd)).2
  have same (z) (d : z ∈ D) (n : z ∉ T) (g : G.Adj x z) : z = w := by
    apply mem_singleton.mp
    rw [← one]
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨low_sub (ds d),fun t => n (qt t)⟩,g⟩
  refine ⟨T,D \ T,x,y,(union_sdiff_of_subset ts).symm,disjoint_sdiff,xt,mem_sdiff.mpr ⟨ys,yt⟩,e,?_⟩
  intro i hi j hj g
  obtain ⟨d,n⟩ := mem_sdiff.mp hj
  have eq := rule i hi j d n g
  subst i
  exact ⟨rfl,(same j d n g).trans (same y ys yt e).symm⟩

theorem covered_tree {D : Finset V} (m : Core G S) (big : 5 < S.card) (ds : D ⊆ lo G S) (pos : D.Nonempty)
    (conn : ConnOn G D) (cov : Covered G D) : FourTree G D := by
  classical
  by_cases two : TwoConnOn G D
  · obtain ⟨x,hx⟩ := pos
    obtain ⟨Q,sub,xq,size,cl⟩ := cov x hx
    have lo := card_le_card sub
    rcases m.crit.low_gallai D ds two with c|o
    · have d := c.degIn_add_one hx
      have le := degIn_mono (G := G) (ds.trans low_sub) x
      rw [(mem_filter.mp (ds hx)).2] at le
      have n : D.card ≠ 5 := fun h => (ne_of_lt big)
        (h.symm.trans (congrArg Finset.card (m.crit.five_eq (ds.trans low_sub) h c)))
      exact .node c (by omega)
    have := o.2.2.2 x hx
    have := degIn_mono (G := G) sub x
    have := cl.degIn_add_one xq
    omega
  obtain ⟨A,B,p,q,rfl,b⟩ := split ds conn cov two
  have ca := shore b.symm (by rwa [union_comm])
  have cb := shore b conn
  exact .join (covered_tree m big (subset_union_left.trans ds) ⟨p,b.left⟩ ca (inside b cov))
    (covered_tree m big (subset_union_right.trans ds) ⟨q,b.right⟩ cb
      (inside b.symm (by rwa [union_comm]))) b
termination_by D.card
decreasing_by
  all_goals
    rw [show D = A ∪ B by assumption,card_union_of_disjoint b.disj]
    have := card_pos.mpr ⟨p,b.left⟩
    have := card_pos.mpr ⟨q,b.right⟩
    omega

open scoped Classical in
noncomputable def packed (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  (lo G S).filter fun v => ∃ Q ⊆ lo G S, v ∈ Q ∧ Q.card = 4 ∧ CliqueOn G Q

/-- A high vertex sees at most one low belonging to any all-low four. -/
theorem sparse_at_high [Fintype V] (m : Core G S) (big : 5 < S.card) (five : FiveAcross G S) :
    ∃ v ∈ hi G S, degIn G (packed G S) v ≤ 1 := by
  classical
  have sub : packed G S ⊆ lo G S := filter_subset ..
  apply exposed m big five sub
  intro D comp
  apply covered_tree m big (comp.sub.trans sub) comp.nonempty comp.conn
  intro i a
  obtain ⟨Q,s,h,n,c⟩ := (mem_filter.mp (comp.sub a)).2
  refine ⟨Q,?_,h,n,c⟩
  intro j b
  by_cases e : i = j
  · exact e ▸ a
  exact comp.closed _ a _ (mem_filter.mpr ⟨s b,Q,s,b,n,c⟩) (c _ h _ b e)

end ThreeEdges.Fours
