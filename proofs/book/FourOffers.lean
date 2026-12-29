import FourForest
import CutBalance
import Slots.Assignment

/-! # Reserving two contacts of each low component

No outside vertex accounts for more than half the exits. Split
the exits into two bundles of weight at least two, keeping repeated
terminals together, then round the half-loads simultaneously.
-/

namespace ThreeEdges.Fours
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition ThreeEdges.Cut
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S : Finset V} {x : V}

abbrev lo (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) := lowPart G 4 S
abbrev hi (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) := S \ lo G S
local notation "L" => lo G S
local notation "H" => hi G S

omit [DecidableEq V] in
theorem low_sub : L ⊆ S := filter_subset ..

theorem high (m : Core G S) (hx : x ∈ H) : HighAt G S x := by
  obtain ⟨s,n⟩ := mem_sdiff.mp hx
  exact ⟨s,le_antisymm (m.degree _ s) (lt_of_le_of_ne (m.crit.min_degree s)
    (fun eq => n (mem_filter.mpr ⟨s,eq.symm⟩)))⟩

theorem part (v : V) : degIn G L v + degIn G H v = degIn G S v := by
  rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset low_sub]

private theorem second (m : Core G S) (hx : x ∈ H) : ∃ y ∈ H, y ≠ x := by
  by_contra! no
  have one : (H) = {x} := eq_singleton_iff_unique_mem.mpr ⟨hx,no⟩
  have sum := potential_eq G S
  have d := card_sdiff_add_card_eq_card (low_sub (G := G) (S := S))
  change (hi G S).card + _ = _ at d
  unfold potential at sum
  rw [← sum_sdiff (low_sub (G := G) (S := S))] at sum
  have val (i) (a : i ∈ L) : 9 - 2 * (degIn G S i : ℤ) = 1 := by
    rw [(mem_filter.mp a).2]; decide
  rw [sum_congr rfl val,sum_const,show S \ L = {x} from one,sum_singleton,(high m hx).2] at sum
  rw [one,card_singleton] at d
  simp only [nsmul_eq_mul,mul_one] at sum
  omega

theorem other (m : Core G S) (big : 5 < S.card) (v : V) : ∃ y ∈ hi G S, y ≠ v := by
  by_cases h : v ∈ hi G S
  · exact second m h
  by_contra! no
  have d (i) (k : i ∈ S) : degIn G S i ≤ 4 := by
    by_contra! large
    have ih : i ∈ hi G S := mem_sdiff.mpr ⟨k,fun a => large.ne (mem_filter.mp a).2.symm⟩
    exact h ((no i ih) ▸ ih)
  have := (m.crit.crit.clique_of_degIn_le (by decide) d).card_eq
  omega

end ThreeEdges.Fours
namespace ThreeEdges.Fours
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition ThreeEdges.Cut
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L : Finset V} {x : V}
local notation "H" => S \ L

theorem degrees (ls : L ⊆ lo G S) (v : V) :
    degIn G L v + degIn G (S \ L) v = degIn G S v := by
  rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset (ls.trans low_sub)]

theorem exits (ls : L ⊆ lo G S) (d : Component G L D) (tree : FourTree G D) : 4 ≤ crossing G D H := by
  have k (i) (a : i ∈ D) : degIn G D i + degIn G H i = 4 := by
    rw [d.degree a,degrees ls]; exact (mem_filter.mp (ls (d.sub a))).2
  have sum := sum_congr (s₁ := D) rfl k
  rw [sum_add_distrib,sum_const,smul_eq_mul,← incidences,← crossing] at sum
  rw [crossing_comm]
  have := tree.boundary
  omega

/-- Isolating the component together with one terminal costs at least five. -/
theorem half (m : Core G S) (big : 5 < S.card) (five : FiveAcross G S) (ls : L ⊆ lo G S)
    (d : Component G L D) (hx : x ∈ H) :
    2 * degIn G D x ≤ crossing G D H := by
  obtain ⟨y,yh,ne⟩ := other m big x
  let A := insert x D
  let B := S \ A
  have xs := (mem_sdiff.mp hx).1
  have sub : A ⊆ S := insert_subset xs (d.sub.trans (ls.trans low_sub))
  have ax : x ∈ A := mem_insert_self ..
  have xn := fun i => (mem_sdiff.mp hx).2 (d.sub i)
  have yb : y ∈ B := mem_sdiff.mpr ⟨(high m yh).1,fun a =>
    (mem_sdiff.mp yh).2 (ls (d.sub ((mem_insert.mp a).resolve_left ne)))⟩
  have cov : A ∪ B = S := union_sdiff_of_subset sub
  have dis : Disjoint A B := disjoint_sdiff
  have le : degIn G S x ≤ crossing G B A := by
    rw [crossing_comm]
    by_cases low : degIn G S x = 4
    · rw [low]; exact m.crit.cut_lower cov.symm dis ⟨x,ax⟩ ⟨y,yb⟩
    have k := five A B ∅ (by rw [union_empty,cov]) dis (by simp) (by simp)
      (fun t => low (t.2 x ax))
      (fun t => by have := t.2 y yb; have := (high m yh).2; omega)
    simpa using (m.degree x xs).trans k
  have val : degIn G B x + degIn G D x = degIn G S x := by
    have k := degIn_union (G := G) dis x
    have e : degIn G A x = degIn G D x := by simp [A,degIn,anchors,filter_insert]
    rw [cov,e] at k
    omega
  have rest (i) (a : i ∈ D) : degIn G H i = degIn G B i + degIn G {x} i := by
    have u := degIn_union (G := G) dis i
    have e : degIn G A i = degIn G {x} i + degIn G D i := by
      rw [← degIn_union (disjoint_singleton_left.mpr xn), singleton_union]
    rw [cov,e,d.degree a] at u
    have := degrees ls i
    omega
  have last : (∑ i ∈ D, degIn G {x} i) = degIn G D x := by
    change crossing G {x} D = _
    rw [crossing_comm,crossing,sum_singleton]
  rw [crossing_comm,crossing,sum_congr rfl rest,sum_add_distrib,last]
  unfold crossing A at le
  rw [sum_insert xn] at le
  omega

abbrev Row (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  {D : Finset V // Component G S D}

private theorem divide {J : Finset V} (f : V → ℕ) (big : 4 ≤ ∑ i ∈ J, f i)
    (half : ∀ i ∈ J, 2 * f i ≤ ∑ j ∈ J, f j) :
    ∃ P ⊆ J, 2 ≤ ∑ i ∈ P, f i ∧ 2 ≤ ∑ i ∈ J \ P, f i := by
  suffices ∃ P ⊆ J, 2 ≤ ∑ i ∈ P, f i ∧ 2 + (∑ i ∈ P, f i) ≤ ∑ i ∈ J, f i by
    obtain ⟨P,sub,k,n⟩ := this
    exact ⟨P,sub,k,by rw [← sum_sdiff sub] at n; omega⟩
  by_cases large : ∃ i ∈ J, 2 ≤ f i
  · obtain ⟨i,hi,d⟩ := large
    refine ⟨{i},singleton_subset_iff.mpr hi,by simpa using d,?_⟩
    rw [sum_singleton]
    have := half i hi
    omega
  push Not at large
  let U := J.filter (fun i => f i = 1)
  have small (i) (hi : i ∈ J) : f i = if f i = 1 then 1 else 0 := by
    have := large i hi
    split <;> omega
  rw [sum_congr rfl small,← card_filter] at big
  obtain ⟨P,pu,size⟩ := exists_subset_card_eq (show 2 ≤ U.card by exact le_trans (by decide) big)
  refine ⟨P,pu.trans (filter_subset ..),?_⟩
  have k (i) (hi : i ∈ P) := (mem_filter.mp (pu hi)).2
  rw [sum_congr rfl k,sum_const,smul_eq_mul,size,sum_congr rfl small,← card_filter]
  omega

abbrev Allow (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :=
  (degIn G S x + 1) / 2

variable [Fintype V]
open scoped Classical

/-- One edge per component. At each terminal we spend at most half the
contacts, rounded up. A repeated terminal cannot become a loop. -/
theorem choose (m : Core G S) (big : 5 < S.card) (five : FiveAcross G S) (ls : L ⊆ lo G S)
    (trees : ∀ D, Component G L D → FourTree G D) :
    ∃ f : Row G L × Bool → V,
      (∀ e, f e ∈ H ∧ 0 < degIn G e.1.val (f e)) ∧
      (∀ d, f (d,false) ≠ f (d,true)) ∧
      ∀ v, (univ.filter fun e => f e = v).card ≤ Allow G L v := by
  classical
  let I := Row G L
  have sets (d : I) := divide (degIn G d.val) (exits ls d.property (trees _ d.property))
    (fun _ i => half m big five ls d.property i)
  choose P sub a b using sets
  let side (d : I) (i : Bool) := if i then P d else H \ P d
  let w (e : I × Bool) (v : V) := if v ∈ side e.1 e.2 then degIn G e.1.val v else 0
  have pay (e) : 2 ≤ ∑ v, w e v := by
    unfold w
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rcases e with ⟨d,_|_⟩
    · exact b d
    exact a d
  have load (v) : (∑ e, w e v) ≤ Allow G L v * 2 := by
    have one (d : I) : (∑ i, w (d,i) v) ≤ degIn G d.val v := by
      simp only [Fintype.sum_bool,w,side,ite_true,Bool.false_eq_true,ite_false,mem_sdiff]
      by_cases h : v ∈ P d <;> simp [h]
      split <;> omega
    rw [Fintype.sum_prod_type]
    apply le_trans (sum_le_sum (fun d _ => one d))
    let g (d : I) := anchors G d.val v
    have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint g := by
      intro d _ e _ ne
      exact disjoint_left.mpr fun i x y => ne (Subtype.ext
        (d.property.unique e.property (mem_anchors.mp x).1 (mem_anchors.mp y).1))
    have k : univ.biUnion g ⊆ anchors G L v := by
      intro i hi
      obtain ⟨d,_,h⟩ := mem_biUnion.mp hi
      exact mem_anchors.mpr ⟨d.property.sub (mem_anchors.mp h).1,(mem_anchors.mp h).2⟩
    have t := card_le_card k
    rw [card_biUnion dis] at t
    apply le_trans t
    unfold Allow degIn; omega
  obtain ⟨f,inj,hit⟩ := Slots.assign (Allow G L) w (by decide : 0 < 2) pay load
  have pos (e) : (f e).1 ∈ side e.1 e.2 ∧ 0 < degIn G e.1.val (f e).1 := by
    have t := hit e
    unfold w at t
    split at t
    · exact ⟨by assumption,t⟩
    omega
  refine ⟨fun e => (f e).1,?_,?_,Slots.count_assigned inj⟩
  · intro e
    refine ⟨?_,(pos e).2⟩
    have k := (pos e).1
    unfold side at k
    split at k
    · exact sub _ k
    exact (mem_sdiff.mp k).1
  intro d h
  have l : (f (d,false)).1 ∈ H \ P d := (pos (d,false)).1
  have r : (f (d,true)).1 ∈ P d := (pos (d,true)).1
  dsimp only at h
  exact (mem_sdiff.mp l).2 (h.symm ▸ r)

end ThreeEdges.Fours
