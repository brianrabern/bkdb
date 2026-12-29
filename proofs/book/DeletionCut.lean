import MatchingCut
import PairDegrees

/-! # Every one-vertex deletion in a minimum counterexample to 12.1
is 3-edge-connected

A repeated end yields a genuine Ore separation. A matching is handled
by the virtual edge on the monochromatic side.
-/
namespace ThreeEdges.TwoExits.Example12
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G F K : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} {w x y : V}

variable (m : Example12 G S)
include m

/-- Both critical children inherit the restrictions on high vertices.
The high vertices in each child survive with their adjacencies unchanged. -/
theorem join_children [DecidableRel F.Adj] [DecidableRel K.Adj]
    (j : OreJoin G S F A K B x y) (l : CriticalOn F A) (r : CriticalOn K (insert x B)) :
    (¬ FiveOreOn F A → Example12 F A) ∧
    (¬ FiveOreOn K (insert x B) → Example12 K (insert x B)) := by
  have bs : B ⊆ S := j.support.symm ▸ subset_union_right
  obtain ⟨dx,dy,_,_,_,_,fx,fy,kx⟩ := j.critical_degrees l r
    (m.cap _ (j.edge_sub j.hx)) (m.cap _ (j.edge_sub j.hy))
  have hx : HighAt G S x := ⟨j.edge_sub j.hx,dx⟩
  have hy : HighAt G S y := ⟨j.edge_sub j.hy,dy⟩
  obtain ⟨ca,cb⟩ := j.critical_caps l r m.cap
  constructor
  case right =>
    intro non
    have high {a} (h : HighAt K (insert x B) a) : a ∈ B ∧ HighAt G S a := by
      obtain ⟨i,d⟩ := h
      have ab := (mem_insert.mp i).resolve_left (by rintro rfl; omega)
      exact ⟨ab,bs ab,(j.deg_split_interior ab).trans d⟩
    have lift {a b} (ha : HighAt K (insert x B) a) (hb : HighAt K (insert x B) b)
        (e : K.Adj a b) := (j.interior _ (high ha).1 _ (high hb).1).mp e
    refine ⟨r,cb,?_,?_,non⟩
    · intro a b i ha hb hi ne ai bi
      exact (j.interior _ (high ha).1 _ (high hb).1).mpr (m.cl _ _ _ (high ha).2
        (high hb).2 (high hi).2 ne (lift ha hi ai) (lift hb hi bi))
    intro Q four cq all i is' out
    have loc {a} (h : a ∈ Q) := (high (all _ h)).1
    have old : CliqueOn G Q := fun _ ha _ hb ne => lift (all _ ha) (all _ hb) (cq _ ha _ hb ne)
    have tops (a) (h : a ∈ Q) := (high (all _ h)).2
    rcases mem_insert.mp is' with rfl | ib
    · have clear {a} (ha : HighAt G S a) (aq : a ∉ Q) {b} (bq : b ∈ Q) (ab : G.Adj a b) : False := by
        have inc : Q ⊆ anchors G Q a := by
          intro c cQ
          refine mem_anchors.mpr ⟨cQ,?_⟩
          by_cases eq : c = b
          · exact eq.symm ▸ ab
          exact m.cl _ _ _ ha (tops _ cQ) (tops _ bq) (fun e => aq (e.symm ▸ cQ)) ab
            (old _ cQ _ bq eq)
        have := (card_le_card inc).trans (m.sp Q four old tops a ha.1 aq)
        omega
      apply card_le_one.mpr
      intro a k
      obtain ⟨aq,ia⟩ := mem_anchors.mp k
      rcases (j.split _ (loc aq)).mp ia with e | e
      · exact (clear hx out aq e).elim
      exact (clear hy (fun yq => j.y_out (loc yq)) aq e).elim
    apply le_trans _ (m.sp Q four old tops i (bs ib) out)
    apply card_le_card
    intro a k
    obtain ⟨aq,ia⟩ := mem_anchors.mp k
    exact mem_anchors.mpr ⟨aq,(j.interior _ ib _ (loc aq)).mp ia⟩
  intro non
  have high {a} (h : HighAt F A a) : a ≠ x ∧ a ≠ y ∧ HighAt G S a := by
    obtain ⟨i,d⟩ := h
    have ax : a ≠ x := by rintro rfl; omega
    have ay : a ≠ y := by rintro rfl; omega
    exact ⟨ax,ay,j.edge_sub i,(j.deg_edge_interior i ax ay).trans d⟩
  have lift {a b} (ha : HighAt F A a) (bb : b ∈ A) :=
    j.edge_adj ha.1 bb (high ha).1 (high ha).2.1
  refine ⟨l,ca,?_,?_,non⟩
  · intro a b i ha hb hi ne ai bi
    exact (lift ha hb.1).mp (m.cl _ _ _ (high ha).2.2 (high hb).2.2 (high hi).2.2 ne
      ((lift ha hi.1).mpr ai) ((lift hb hi.1).mpr bi))
  intro Q four cq all i ia out
  apply le_trans _ (m.sp Q four (fun _ aq _ bq ne =>
    (lift (all _ aq) (all _ bq).1).mpr (cq _ aq _ bq ne))
    (fun _ k => (high (all _ k)).2.2) i (j.edge_sub ia) out)
  apply card_le_card
  intro a k
  obtain ⟨aq,e⟩ := mem_anchors.mp k
  exact mem_anchors.mpr ⟨aq,((lift (all _ aq) ia).mpr e.symm).symm⟩

theorem smaller_join [DecidableRel F.Adj] [DecidableRel K.Adj]
    (j : OreJoin G S F A K B x y) (l : CriticalOn F A) (r : CriticalOn K (insert x B)) :
    Smaller V S.card := by
  obtain ⟨left,right⟩ := m.join_children j l r
  obtain ⟨_,_,_,_,_,_,fx,fy,kx⟩ := j.critical_degrees l r
    (m.cap _ (j.edge_sub j.hx)) (m.cap _ (j.edge_sub j.hy))
  have size := j.size
  have sa := degIn_card (G := F) j.hx
  have sb := degIn_card (G := K) (mem_insert_self x B)
  by_cases o : FiveOreOn F A
  · exact ⟨K,_,insert x B,by omega,right (fun k => m.non (.join j o k))⟩
  exact ⟨F,_,A,by omega,left o⟩

theorem common (ws : w ∈ S) (cov : S.erase w = A ∪ B) (dis : Disjoint A B)
    (ha : x ∈ A) (pos : B.Nonempty) (only : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = x)
    (cut : crossing G A B = 2) : Smaller V S.card := by
  classical
  have xs := mem_erase.mp (cov.ge (mem_union_left _ ha))
  have left : (A.erase x).Nonempty := by
    obtain ⟨_,k⟩ := rigid m.crit cov ws dis ⟨x,ha⟩ pos cut (m.cap _ ws)
    have lo : 2 ≤ degIn G A w := by
      rcases k with k | k
      · exact le_trans (by decide) k.three.ge
      exact k.two.ge
    obtain ⟨a,i,b,j,ne⟩ := one_lt_card.mp (show 1 < (anchors G A w).card from lo)
    by_cases eq : a = x
    · exact ⟨b,mem_erase.mpr ⟨fun e => ne (eq.trans e.symm),(mem_anchors.mp j).1⟩⟩
    exact ⟨a,mem_erase.mpr ⟨eq,(mem_anchors.mp i).1⟩⟩
  have sep : ¬ ConnOn G ((S.erase w).erase x) := by
    intro connected
    obtain ⟨a,ia⟩ := left
    obtain ⟨b,ib⟩ := pos
    have reach := connected a (mem_erase.mpr ⟨(mem_erase.mp ia).1,
      cov.ge (mem_union_left _ (mem_erase.mp ia).2)⟩) b
      (mem_erase.mpr ⟨fun e => disjoint_left.mp dis ha (e ▸ ib),cov.ge (mem_union_right _ ib)⟩)
    apply disjoint_left.mp dis _ ib
    suffices b ∈ A.erase x from (mem_erase.mp this).2
    clear ib
    induction reach with
    | refl => exact ia
    | tail _ step ih =>
      obtain ⟨ne,k⟩ := mem_erase.mp step.2
      exact mem_erase.mpr ⟨ne,(mem_union.mp (cov.le k)).resolve_right
        (fun l => (mem_erase.mp ih).1 (only _ (mem_erase.mp ih).2 _ l step.1))⟩
  obtain ⟨F,L,K,R,j,l,r,_,_⟩ := m.crit.ore_split ws xs.2 xs.1.symm sep
  exact m.smaller_join j l r

/-- Every two-edge cut after a vertex deletion saves at least four
vertices. In particular a least counterexample has no such cut. -/
theorem reduce [Finite V] (ws : w ∈ S) (cov : S.erase w = A ∪ B)
    (dis : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty)
    (cut : crossing G A B = 2) : Smaller V S.card := by
  obtain ⟨⟨a,b⟩,⟨i,k⟩,ne,pair⟩ := card_eq_two.mp (show (cutEdges G A B).card = 2 by
    rw [card_cutEdges,cut])
  have e : (a,b) ∈ cutEdges G A B := pair.ge (mem_insert_self ..)
  have f : (i,k) ∈ cutEdges G A B := pair.ge (mem_insert_of_mem (mem_singleton_self ..))
  have all {r s} (ra : r ∈ A) (sb : s ∈ B) (rs : G.Adj r s) :
      (r = a ∧ s = b) ∨ (r = i ∧ s = k) := by
    have hit := pair.le (show (r,s) ∈ cutEdges G A B from mem_cutEdges.mpr ⟨ra,sb,rs⟩)
    simpa only [mem_insert,mem_singleton,Prod.mk.injEq] using hit
  by_cases ai : a = i
  · subst i
    exact m.common ws cov dis (mem_cutEdges.mp e).1 hb
      (fun _ ra _ sb rs => (all ra sb rs).elim And.left And.left) cut
  by_cases bk : b = k
  · subst k
    exact m.common ws (cov.trans (union_comm ..)) dis.symm (mem_cutEdges.mp e).2.1 ha
      (fun _ sb _ ra sr => (all ra sb sr.symm).elim And.right And.right)
      ((crossing_comm ..).trans cut)
  exact Boundary.matching (show Boundary G S A B w a b i k from
    ⟨m.crit,m.cap,ws,cov,dis,cut,e,f,bk⟩) ai m.cl m.sp

theorem three [Finite V] (least : ¬ Smaller V S.card) (ws : w ∈ S)
    (cov : S.erase w = A ∪ B) (dis : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty) :
    3 ≤ crossing G A B := by
  have lo := m.crit.erase_cut ws (m.cap _ ws) cov dis ha hb
  exact lt_of_le_of_ne lo (fun eq => least (m.reduce ws cov dis ha hb eq.symm))

#print axioms three
end ThreeEdges.TwoExits.Example12
