import TriangleWings
import WingNeighbor
import SmallTests

/-! # XIV §§1–2. Colouring centres with a prescribed repeat on the wings. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {R T U : Finset V}
    {E : V → Finset V} {c : V → ℕ}

def Extends (G : SimpleGraph V) (c : V → ℕ) (R T : Finset V) : Prop :=
  ∃ d, (∀ v ∈ R, d v = c v) ∧ Good G d (R ∪ T)

theorem fill_lists [DecidableRel G.Adj] (hc : Good G c R) (dis : Disjoint T R)
    {L : V → Finset ℕ} (legal : ∀ v ∈ T, L v ⊆ range 8 \ seen G c R v)
    (hall : ∀ S ⊆ T, S.card ≤ (S.biUnion L).card) : Extends G c R T := by
  classical
  obtain ⟨f,mem,inj⟩ := Hyper.clique_sdr hall
  let d (v : V) := if v ∈ T then f v else c v
  have old (v) (i : v ∈ R) : d v = c v := ite_eq_right (disjoint_right.mp dis i)
  have fresh (v) (i : v ∈ T) : d v = f v := ite_eq_left i
  have prop (v) (i : v ∈ T) := mem_sdiff.mp (legal v i (mem v i))
  have diff (v) (i : v ∈ T) (u) (j : u ∈ R) (e : G.Adj v u) : d v ≠ d u := by
    rw [fresh _ i, old _ j]
    exact fun eq => (prop _ i).2 (mem_seen.mpr ⟨u,j,e,eq.symm⟩)
  refine ⟨d,old,?_,?_⟩
  · intro v i
    rcases mem_union.mp i with h | h
    · rw [old _ h]; exact hc.1 _ h
    rw [fresh _ h]; exact mem_range.mp (prop _ h).1
  · intro v i u j e
    rcases mem_union.mp i with a | a <;> rcases mem_union.mp j with b | b
    · rw [old _ a,old _ b]; exact hc.2 _ a _ b e
    · exact (diff _ b _ a e.symm).symm
    · exact diff _ a _ b e
    rw [fresh _ a,fresh _ b]
    exact fun h => e.ne (inj a b h)

/-- The two exterior contacts at each centre must both still be coloured,
and the two colours have to agree across all centres. -/
structure Forced (T U : Finset V) (E : V → Finset V) (c : V → ℕ) (R : Finset V) : Prop where
  full : ∀ x ∈ T, E x ⊆ R
  two : ∀ x ∈ T, ((E x).image c).card = 2
  equal : ∀ x ∈ T, ∀ y ∈ T, (E x).image c = (E y).image c
  avoid : ∀ x ∈ T, Disjoint ((E x).image c) (U.image c)

structure Centre (G : SimpleGraph V) (T U : Finset V) (E : V → Finset V) : Prop where
  size : 2 ≤ T.card
  total : U.card + T.card = 8
  outside : ∀ x ∈ T, (E x).card ≤ 2
  cover : ∀ x ∈ T, ∀ a, G.Adj x a → a ∉ T → a ∈ U ∨ a ∈ E x
  full : ∀ x ∈ T, ∀ a ∈ U, G.Adj x a

theorem Centre.failure [DecidableRel G.Adj] (f : Centre G T U E) (hc : Good G c R)
    (dis : Disjoint T R) (repeatWing : (U.image c).card < U.card)
    (fail : ¬ Extends G c R T) : Forced T U E c R := by
  let W := U.image c
  let L := fun x => range 8 \ (W ∪ ((E x ∩ R).image c))
  have bad : ¬ ∀ S ⊆ T, S.card ≤ (S.biUnion L).card := by
    apply mt (fill_lists hc dis (L := L) ?_) fail
    intro v i d j
    obtain ⟨a,b⟩ := mem_sdiff.mp j
    refine mem_sdiff.mpr ⟨a,?_⟩
    intro k
    obtain ⟨w,l,e,rfl⟩ := mem_seen.mp k
    exact b (mem_union.mpr ((f.cover v i w e (disjoint_right.mp dis l)).imp
      (mem_image_of_mem c) (fun h => mem_image_of_mem c (mem_inter.mpr ⟨h,l⟩))))
  push Not at bad
  obtain ⟨S,sub,short⟩ := bad
  let P := S.biUnion L
  let C := range 8 \ (W ∪ P)
  have lower := le_card_sdiff (W ∪ P) (range 8)
  rw [card_range] at lower
  have wc : W.card < U.card := repeatWing
  have pc : P.card < S.card := short
  have sum : 8 - (W ∪ P).card ≤ C.card := lower
  have := card_union_le W P
  have := card_le_card sub
  have := f.total
  have low : 2 ≤ C.card := by omega
  have incl (x) (i : x ∈ S) : C ⊆ (E x ∩ R).image c := by
    intro a j
    obtain ⟨r,n⟩ := mem_sdiff.mp j
    by_contra k
    have l : a ∈ L x := mem_sdiff.mpr ⟨r,fun e => (mem_union.mp e).elim
      (fun b => n (mem_union_left _ b)) k⟩
    exact n (mem_union_right _ (mem_biUnion.mpr ⟨x,i,l⟩))
  have cap (x) (i : x ∈ S) :=
    (card_le_card (incl x i)).trans (card_image_le.trans
      ((card_le_card inter_subset_left).trans (f.outside _ (sub i))))
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < S.card by omega)
  have high := cap x i
  have eq : S = T := eq_of_subset_of_card_le sub (by omega)
  have row (z) (j : z ∈ T) : E z ⊆ R ∧ (E z).image c = C := by
    have le := card_le_card (incl z (eq.symm ▸ j))
    have a := card_image_le (f := c) (s := E z ∩ R)
    have b := f.outside z j
    have e : E z ∩ R = E z := eq_of_subset_of_card_le inter_subset_left (by omega)
    have k := incl z (eq.symm ▸ j)
    rw [e] at k
    exact ⟨e ▸ inter_subset_right (s₁ := E z) (s₂ := R),
      (eq_of_subset_of_card_le k (card_image_le.trans (by omega))).symm⟩
  exact ⟨fun z j => (row _ j).1,fun z j => by rw [(row _ j).2]; omega,
    fun z j y k => (row _ j).2.trans (row _ k).2.symm,fun z j => by
      rw [(row _ j).2]
      exact disjoint_left.mpr (fun _ k l => (mem_sdiff.mp k).2 (mem_union_left _ l))⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem restore (m : Minimum G) (hc : Good G c R)
    (blanks : ∀ v ∈ T, v ∉ R → ∃ A : Finset V, 2 ≤ A.card ∧
       Disjoint A (R ∪ T) ∧ ∀ a ∈ A, G.Adj v a) : Extends G c R T := by
  obtain ⟨d,old,good⟩ := extend_greedy hc (sdiff_disjoint (s := R) (t := T)) (by
    intro v i
    obtain ⟨j,k⟩ := mem_sdiff.mp i
    obtain ⟨A,n,dis,h⟩ := blanks _ j k
    have le := deleted_neighbors m (S := R ∪ (T \ R)) (fun w l =>
      mem_sdiff.mpr ⟨mem_univ _,fun a => disjoint_left.mp dis a
        ((union_subset_union (Subset.refl R) sdiff_subset) l)⟩) h
    omega)
  rw [union_sdiff_self_eq_union] at good
  exact ⟨d,old,good⟩

theorem restore_one (m : Minimum G) (hc : Good G c R) {v a b : V}
    (ha : a ∉ R) (hb : b ∉ R) (ne : a ≠ b) (ea : G.Adj v a) (eb : G.Adj v b) :
    ∃ d, (∀ x ∈ R, d x = c x) ∧ Good G d (insert v R) := by
  have h : Extends G c R {v} := restore m hc (by
    intro u i _
    rw [mem_singleton.mp i]
    exact ⟨{a,b},by rw [card_pair ne],by simp [ha,hb,ea.ne,eb.ne],by simp [ea,eb]⟩)
  simpa [Extends] using h

theorem Centre.wings (f : Centre G T U E) (m : Minimum G) (hc : Good G c R)
    (dis : Disjoint T R) : Extends G c R U := by
  apply restore m hc
  intro v i _
  exact ⟨T,f.size,disjoint_union_right.mpr ⟨dis,
    disjoint_left.mpr (fun _ j k => (f.full _ j _ k).ne rfl)⟩,fun _ j => (f.full _ j _ i).symm⟩

end BK9.V3.Direct
