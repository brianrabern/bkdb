import DensityTriangle
import TriangleCut
import FourCut

/-! # One redirection per five-clique

In a graph of maximum degree four remove one edge xy from every
five-clique and add xz instead, where z is neither endpoint. These
simultaneous changes always give a four-colourable graph.
-/
namespace ThreeEdges.Repair
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U Y Z : Finset V}

def Five (G : SimpleGraph V) (U Y : Finset V) := Y ⊆ U ∧ Y.card = 5 ∧ CliqueOn G Y

theorem closed (cap : ∀ i ∈ U, degIn G U i ≤ 4) (h : Five G U Y)
    {i j} (a : i ∈ Y) (b : j ∈ U) (e : G.Adj i j) : j ∈ Y := by
  have eq : anchors G Y i = anchors G U i := by
    apply eq_of_subset_of_card_le
    · exact fun _ k => mem_anchors.mpr ⟨h.1 (mem_anchors.mp k).1,(mem_anchors.mp k).2⟩
    change degIn G U i ≤ degIn G Y i
    have := cap i (h.1 a)
    have := h.2.2.degIn_add_one a
    have := h.2.1
    omega
  exact (mem_anchors.mp (eq.ge (mem_anchors.mpr ⟨b,e⟩))).1

theorem unique (cap : ∀ i ∈ U, degIn G U i ≤ 4) (h : Five G U Y) (k : Five G U Z)
    {i} (a : i ∈ Y) (b : i ∈ Z) : Y = Z := by
  apply eq_of_subset_of_card_le _ (k.2.1.trans h.2.1.symm).le
  intro j hj
  by_cases e : i = j
  · exact e ▸ b
  exact closed cap k b (h.1 hj) (h.2.2 i a j hj e)

variable (x y z : Finset V → V)

def redirected (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj i j := (G.Adj i j ∧ ∀ Y, Five G U Y →
    ¬ ((i = x Y ∧ j = y Y) ∨ (j = x Y ∧ i = y Y))) ∨
    (i ≠ j ∧ ∃ Y, Five G U Y ∧ ((i = x Y ∧ j = z Y) ∨ (j = x Y ∧ i = z Y)))
  symm := by
    constructor
    rintro i j (⟨e,a⟩|⟨n,Y,h,t⟩)
    · exact .inl ⟨e.symm,fun Y h s => a Y h s.symm⟩
    exact .inr ⟨n.symm,Y,h,t.symm⟩
  loopless := by constructor; rintro i (⟨e,_⟩|⟨n,_⟩); exact e.ne rfl; exact n rfl

variable [Finite V]
theorem colour (cap : ∀ i ∈ U, degIn G U i ≤ 4)
    (rule : ∀ Y, Five G U Y → x Y ∈ Y ∧ y Y ∈ Y ∧ x Y ≠ y Y ∧ z Y ≠ y Y) :
    ColOn (redirected x y z G U) U 4 := by
  classical
  by_contra no
  obtain ⟨W,wu,F,le,h,_⟩ := exists_criticalOn no
  let B := U.powerset.filter fun D => Five G U D ∧ (W ∩ D).Nonempty
  have mem {D} : D ∈ B ↔ Five G U D ∧ (W ∩ D).Nonempty :=
    ⟨fun a => (mem_filter.mp a).2,fun a => mem_filter.mpr ⟨mem_powerset.mpr a.1.1,a⟩⟩
  have large {D} (d : Five G U D) : ¬ W ⊆ D := by
    intro sub
    have eq := eq_of_subset_of_card_le sub (d.2.1.le.trans h.order_ge)
    have cl := h.five_clique ((congrArg Finset.card eq).trans d.2.1)
    obtain ⟨a,b,n,t⟩ := rule D d
    rcases le (cl _ (eq.ge a) _ (eq.ge b) n) with ⟨_,k⟩|⟨_,E,r,e⟩
    · exact k D d (.inl ⟨rfl,rfl⟩)
    rcases e with ⟨u,v⟩|⟨u,v⟩
    · have same := unique cap d r a (u.symm ▸ (rule E r).1)
      subst E; exact t v.symm
    have same := unique cap d r b (u.symm ▸ (rule E r).1)
    subst E; exact n u.symm
  have pos : B.Nonempty := by
    by_contra empty
    have old {i j} (a : i ∈ W) (b : j ∈ W) (e : F.Adj i j) : G.Adj i j := by
      rcases le e with k | ⟨_,E,r,⟨eq,_⟩|⟨eq,_⟩⟩
      · exact k.1
      · exact (empty ⟨E,mem.mpr ⟨r,i,mem_inter.mpr ⟨a,eq.symm ▸ (rule E r).1⟩⟩⟩).elim
      exact (empty ⟨E,mem.mpr ⟨r,j,mem_inter.mpr ⟨b,eq.symm ▸ (rule E r).1⟩⟩⟩).elim
    have cl := h.crit.clique_of_degIn_le (by decide) (fun i a =>
      le_trans (show degIn F W i ≤ degIn G U i from card_le_card fun j k =>
        mem_anchors.mpr ⟨wu (mem_anchors.mp k).1,old a (mem_anchors.mp k).1 (mem_anchors.mp k).2⟩)
        (cap i (wu a)))
    exact large (D := W) ⟨wu,cl.card_eq,fun _ a _ b n => old a b (cl.isClique a b n)⟩ Subset.rfl
  let cuts := fun D => cutEdges F (W ∩ D) (W \ (W ∩ D))
  have dis : (↑B : Set (Finset V)).PairwiseDisjoint cuts := by
    intro D a E b ne
    apply Finset.disjoint_left.mpr
    intro e p q
    exact ne (unique cap (mem.mp a).1 (mem.mp b).1
      (mem_inter.mp (mem_cutEdges.mp p).1).2 (mem_inter.mp (mem_cutEdges.mp q).1).2)
  have lower : B.card * 4 ≤ (B.biUnion cuts).card := by
    rw [card_biUnion dis]
    simpa using (sum_le_sum (s := B) (f := fun _ => 4) (g := fun D => (cuts D).card)
      (fun D i => by
        unfold cuts; rw [card_cutEdges]
        exact h.cut_sdiff ⟨inter_subset_left,fun t => large (mem.mp i).1
          (t.trans inter_subset_right)⟩ (mem.mp i).2))
  have upper : B.biUnion cuts ⊆ B.image (fun D => (x D,z D)) ∪ B.image (fun D => (z D,x D)) := by
    intro e he
    obtain ⟨D,a,k⟩ := mem_biUnion.mp he
    obtain ⟨l,r,g⟩ := mem_cutEdges.mp k
    obtain ⟨iw,id⟩ := mem_inter.mp l
    obtain ⟨jw,out⟩ := mem_sdiff.mp r
    rcases le g with ⟨f,_⟩|⟨_,E,t,⟨p,q⟩|⟨p,q⟩⟩
    · exact (out (mem_inter.mpr ⟨jw,closed cap (mem.mp a).1 id (wu jw) f⟩)).elim
    · exact mem_union_left _ (mem_image.mpr ⟨E,mem.mpr ⟨t,_,mem_inter.mpr
        ⟨iw,p.symm ▸ (rule E t).1⟩⟩,Prod.ext p.symm q.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨E,mem.mpr ⟨t,_,mem_inter.mpr
      ⟨jw,p.symm ▸ (rule E t).1⟩⟩,Prod.ext q.symm p.symm⟩)
  have := lower.trans ((card_le_card upper).trans ((card_union_le ..).trans
    (Nat.add_le_add card_image_le card_image_le)))
  have := card_pos.mpr pos
  omega

end ThreeEdges.Repair
