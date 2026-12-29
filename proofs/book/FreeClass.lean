import LowEdgeArrows

/-! # One agreement class is free

All but one of the classes may contain at most two highs each. The
exception may have arbitrary size. In a critical quotient every ordinary
class would have degree four. A four-clique of such classes would lift
to eight vertices with four of internal degree two, impossible in a
union of triangles.
-/
namespace ThreeEdges.Arrows
open Finset SimpleGraph BK9 BK9.V3 BK9.GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G F : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel F.Adj] {H W Q : Finset V} {p : V → V}

private theorem fibre_bound (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (le : F ≤ base G H p) (c : CriticalOn F W) {x : V} (a : x ∈ W)
    (small : (bucket H p x).card ≤ 2) :
    degIn F W x = 4 ∧ ∀ U ⊆ W,
      (∑ i ∈ bucket H p x, degIn G (liftSet H p U) i) = degIn F U x := by
  classical
  have b (U : Finset V) : degIn F U x ≤ ∑ i ∈ bucket H p x, degIn G (liftSet H p U) i :=
    le_trans (show degIn F U x ≤ degIn (base G H p) U x from card_le_card
      (fun y h => mem_anchors.mpr ⟨(mem_anchors.mp h).1,le (mem_anchors.mp h).2⟩)) (base_cost _)
  have t := sum_le_sum (s := bucket H p x) (fun i h =>
    (degIn_mono (G := G) (show liftSet H p W ⊆ H from filter_subset ..) i).trans
      (two i (mem_filter.mp h).1))
  rw [sum_const,smul_eq_mul] at t
  have l := c.min_degree a
  have u := b W
  refine ⟨by omega,?_⟩
  intro U sub
  have split (i : V) :
      degIn G (liftSet H p U) i + degIn G (liftSet H p (W \ U)) i =
        degIn G (liftSet H p W) i := by
    have dis : Disjoint (liftSet H p U) (liftSet H p (W \ U)) :=
      Finset.disjoint_left.mpr fun _ h k =>
        (mem_sdiff.mp (mem_filter.mp k).2).2 (mem_filter.mp h).2
    have eq : liftSet H p U ∪ liftSet H p (W \ U) = liftSet H p W := by
      ext j
      simp only [liftSet,mem_union,mem_filter,mem_sdiff]
      have h : p j ∈ U → p j ∈ W := fun k => sub k
      tauto
    rw [← degIn_union dis,eq]
  have s := sum_congr (s₁ := bucket H p x) rfl (fun i _ => split i)
  rw [sum_add_distrib] at s
  have k := degIn_union (G := F) (disjoint_sdiff (s := U) (t := W)) x
  rw [union_sdiff_of_subset sub] at k
  have v := b U
  have d := b (W \ U)
  have r := s.le.trans t
  omega

private theorem no_four (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (le : F ≤ base G H p) (c : CriticalOn F W)
    (sub : Q ⊆ W) (size : Q.card = 4) (cl : CliqueOn F Q)
    (small : ∀ x ∈ Q, (bucket H p x).card ≤ 2) : False := by
  classical
  let T := liftSet H p Q
  let D := T.filter fun i => degIn G T i = 2
  have ts : T ⊆ H := filter_subset ..
  have ds : D ⊆ T := filter_subset ..
  have count (x) (a : x ∈ Q) : (bucket D p x).card = 1 := by
    have s := (fibre_bound two le c (sub a) (small x a)).2 Q sub
    have := cl.degIn_add_one a
    have cap (i) (h : i ∈ bucket H p x) : degIn G T i ≤ 2 :=
      (degIn_mono ts i).trans (two i (mem_filter.mp h).1)
    have b := sum_le_sum cap
    rw [sum_const,smul_eq_mul] at b
    change (∑ i ∈ bucket H p x, degIn G T i) = degIn F Q x at s
    obtain ⟨i,j,n,e⟩ := card_eq_two.mp (show (bucket H p x).card = 2 by
      have := small x a; omega)
    have l := cap i (e.symm ▸ mem_insert_self ..)
    have r := cap j (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    rw [e,sum_pair n] at s
    have eq : bucket D p x = (bucket H p x).filter fun y => degIn G T y = 2 := by
      ext y
      simp only [D,T,bucket,liftSet,mem_filter]
      by_cases k : p y = x
      · simp [k,a,and_comm]
      simp [k]
    rw [eq,e,card_filter,sum_pair n]
    split_ifs <;> omega
  have num := fibres (H := D) (p := p) (W := Q) (fun _ => 1)
  have eq : liftSet D p Q = D := filter_true_of_mem (fun _ a => (mem_filter.mp (ds a)).2)
  simp only [sum_const,smul_eq_mul,mul_one,eq] at num
  rw [sum_congr rfl count,sum_const,smul_eq_mul] at num
  have reg (i) (a : i ∈ D) : degIn G D i = 2 := by
    have ih := ts (ds a)
    have k := (mem_filter.mp a).2
    change degIn G T i = 2 at k
    have inc : anchors G T i ⊆ anchors G D i := by
      intro j h
      obtain ⟨jt,g⟩ := mem_anchors.mp h
      have jh := ts jt
      obtain ⟨v,pv⟩ := card_pos.mp (show 0 < ((anchors G T i).erase j).card by
        rw [card_erase_of_mem h,show (anchors G T i).card = 2 from k]; decide)
      obtain ⟨ne,b⟩ := mem_erase.mp pv
      obtain ⟨vt,iv⟩ := mem_anchors.mp b
      have jv := join _ jh _ (ts vt) _ ih ne.symm g.symm iv.symm
      have pair : ({i,v} : Finset V) ⊆ anchors G T j :=
        insert_subset (mem_anchors.mpr ⟨ds a,g.symm⟩)
          (singleton_subset_iff.mpr (mem_anchors.mpr ⟨vt,jv⟩))
      have lo : 2 ≤ degIn G T j := (card_pair iv.ne).ge.trans (card_le_card pair)
      exact mem_anchors.mpr ⟨mem_filter.mpr ⟨jt,le_antisymm
        ((degIn_mono ts j).trans (two j jh)) lo⟩,g⟩
    exact le_antisymm ((degIn_mono ds i).trans k.le) (k.ge.trans (card_le_card inc))
  have := triples reg (fun i a j b z h => join i (ts (ds a)) j (ts (ds b)) z (ts (ds h)))
  omega

/-- Identify disjoint pairs and one arbitrarily large independent set.
To lift the colouring, the fibres must be independent. -/
theorem free_class [Fintype V] (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (big : V) (small : ∀ x ∈ H.image p, x ≠ big → (bucket H p x).card ≤ 2) :
    ColOn (base G H p) (H.image p) 4 := by
  classical
  by_contra no
  obtain ⟨W,sub,F,le,c,_⟩ := exists_criticalOn no
  let D := W.erase big
  have incl : D ⊆ W := erase_subset ..
  have cap (i) (h : i ∈ D) := small i (sub (incl h)) (mem_erase.mp h).1
  have deg (i) (h : i ∈ D) := (fibre_bound two le c (incl h) (cap i h)).1
  have low : D ⊆ lowPart F 4 W := fun i h => mem_filter.mpr ⟨incl h,deg i h⟩
  have conn : ConnOn F D := by
    by_cases h : big ∈ W
    · exact c.two_connected.2 _ h
    simpa [D,erase_eq_of_notMem h] using c.connected
  have size : 4 ≤ D.card := by
    have := c.order_ge
    unfold D
    by_cases h : big ∈ W
    · rw [card_erase_of_mem h];omega
    rw [erase_eq_of_notMem h];omega
  obtain ⟨B,b,endb⟩ : ∃ B b, EndBlock F D B b := by
    by_cases h : TwoConnOn F D
    · obtain ⟨b,m⟩ := card_pos.mp (show 0 < D.card by omega)
      exact ⟨D,b,Subset.rfl,by omega,h,m,fun _ _ _ _ a _ => a⟩
    obtain ⟨B,b,_,_,e,_,_⟩ := exists_two_endBlocks conn h
    exact ⟨B,b,e⟩
  obtain ⟨i,a⟩ := card_pos.mp (show 0 < (B.erase b).card by
    rw [card_erase_of_mem endb.mem]; have := endb.two_le; omega)
  obtain ⟨n,t⟩ := mem_erase.mp a
  have u := endb.subset t
  have lower := degIn_le_erase (G := F) W big i
  rw [deg i u,show W.erase big = D from rfl,endb.degIn_eq t n] at lower
  rcases endb.clique_or_oddCycle (c.low_gallai.mono low) with cl|odd
  · obtain ⟨Q,q,k⟩ := exists_subset_card_eq
      (show 4 ≤ B.card by have := cl.degIn_add_one t; omega)
    exact no_four two join le c (q.trans (endb.subset.trans incl)) k
      (fun _ h _ g => cl _ (q h) _ (q g)) (fun _ h => cap _ (endb.subset (q h)))
  have := odd.2.2.2 _ t
  omega

end ThreeEdges.Arrows
