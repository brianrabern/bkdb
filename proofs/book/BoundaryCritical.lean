import BoundaryFour
import CriticalCut

/-! # A critical graph must send two edges from one clique to one component -/
namespace ThreeEdges.Boundary
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S L D : Finset V}

/-- Simple incidence between the cliques and the components. -/
def SimpleAt (G : SimpleGraph V) (H D : Finset V) :=
  ∀ x ∈ H, ∀ y ∈ H, x = y ∨ G.Adj x y →
    ∀ i ∈ D, ∀ j ∈ D, G.Adj x i → G.Adj y j → x = y ∧ i = j

omit [DecidableEq V] in
theorem simple_ports {H : Finset V} (a : SimpleAt G H D) :
    ports G H D ⊆ single G H D := by
  intro x m
  obtain ⟨h,k⟩ := mem_filter.mp m
  obtain ⟨i,l,e⟩ := degIn_pos_iff.mp k
  refine mem_filter.mpr ⟨m,⟨i,l,mem_anchors.mpr ⟨h,e.symm⟩,fun j b n r =>
    n (a x h x h (.inl rfl) j b i l (mem_anchors.mp r).2.symm e).2⟩,fun y p g => ?_⟩
  obtain ⟨u,v⟩ := mem_filter.mp p
  obtain ⟨j,b,f⟩ := degIn_pos_iff.mp v
  exact g.ne (a x h y u (.inr g) i l j b e f).1

theorem cut_once (crit : CriticalOn G S) (ls : L ⊆ S) (ne : (S \ L).Nonempty)
    (d : Component G L D) (a : ∀ v ∈ ports G (S \ L) D, Once G (S \ L) D v) :
    4 ≤ (ports G (S \ L) D).card := by
  obtain ⟨x,h⟩ := ne
  have sub : D ⊂ S := ⟨d.sub.trans ls,
    fun k => (mem_sdiff.mp h).2 (d.sub (k (mem_sdiff.mp h).1))⟩
  have out {p : V × V} (m : p ∈ cutEdges G D (S \ D)) : p.2 ∈ S \ L := by
    obtain ⟨i,j,e⟩ := mem_cutEdges.mp m
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp j).1,fun b =>
      (mem_sdiff.mp j).2 (d.closed _ i _ b e)⟩
  have k := crit.cut_sdiff sub d.nonempty
  rw [← card_cutEdges] at k
  refine k.trans (card_le_card_of_injOn Prod.snd ?_ ?_)
  · intro p m
    obtain ⟨i,_,e⟩ := mem_cutEdges.mp m
    exact mem_filter.mpr ⟨out m,degIn_pos_iff.mpr ⟨_,i,e.symm⟩⟩
  intro p m q n eq
  obtain ⟨i,_,e⟩ := mem_cutEdges.mp m
  obtain ⟨j,_,g⟩ := mem_cutEdges.mp n
  obtain ⟨v,_,_,u⟩ := a p.2 (mem_filter.mpr ⟨out m,degIn_pos_iff.mpr ⟨_,i,e.symm⟩⟩)
  have k : p.1 = v := by
    by_contra d
    exact u _ i d (mem_anchors.mpr ⟨out m,e⟩)
  have l : q.1 = v := by
    by_contra d
    exact u _ j d (by rw [eq]; exact mem_anchors.mpr ⟨out n,g⟩)
  exact Prod.ext (k.trans l.symm) eq

theorem cut_ports (crit : CriticalOn G S) (ls : L ⊆ S) (ne : (S \ L).Nonempty)
    (d : Component G L D) (a : SimpleAt G (S \ L) D) :
    4 ≤ (ports G (S \ L) D).card := by
  exact cut_once crit ls ne d fun _ h => once_of_single (simple_ports a h)

variable [Fintype V]

theorem cost (x : V) :
    (visits G (S \ L) (fun d : Row G L => d.val) x).card +
    (waste G (S \ L) (fun d : Row G L => d.val) x).card ≤ degIn G L x := by
  classical
  let J := visits G (S \ L) (fun d : Row G L => d.val) x
  have lim := (sum_le_sum_of_subset (f := fun d : Row G L => degIn G d.val x)
    (subset_univ J)).trans (contact_sum x)
  have pos (d : Row G L) (i : d ∈ J) :
      1 + (if ¬Once G (S \ L) d.val x then 1 else 0) ≤ degIn G d.val x := by
    obtain ⟨h,k⟩ := mem_filter.mp (visits_iff.mp i)
    split
    next no =>
      by_contra! l
      obtain ⟨v,e⟩ := card_eq_one.mp (show (anchors G d.val x).card = 1 from
        (show degIn G d.val x = 1 by omega))
      obtain ⟨m,a⟩ := mem_anchors.mp (show v ∈ anchors G d.val x by simp [e])
      refine no ⟨v,m,mem_anchors.mpr ⟨h,a.symm⟩,fun w b n r => ?_⟩
      have u : w ∈ anchors G d.val x := mem_anchors.mpr ⟨b,(mem_anchors.mp r).2.symm⟩
      rw [e] at u
      exact n (mem_singleton.mp u)
    exact k
  have t := (sum_le_sum pos).trans lim
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter] at t
  exact t

/-- Other cliques may send arbitrarily many edges within the degree budget. -/
theorem four_singles (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (three : ∀ x ∈ S \ L, degIn G L x ≤ 3)
    (large : ∀ D, Component G L D → 4 ≤ (single G (S \ L) D).card) : ColOn G S 4 :=
  four ls two join (fun x h => (cost x).trans (three x h)) (fun d => large d.val d.property)

theorem repeat_clique (crit : CriticalOn G S) (ls : L ⊆ lo G S) (ne : (S \ L).Nonempty)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (three : ∀ x ∈ S \ L, degIn G L x ≤ 3) :
    ∃ D, Component G L D ∧ (single G (S \ L) D).card ≤ 3 ∧ ¬SimpleAt G (S \ L) D := by
  classical
  by_contra! no
  apply crit.bad
  refine four_singles ls two join three (fun D d => ?_)
  by_contra! small
  have a := no D d (by omega)
  have k := (cut_ports crit (ls.trans low_sub) ne d a).trans (card_le_card (simple_ports a))
  exact small.not_ge k

#print axioms four_singles
#print axioms repeat_clique
#print axioms six

end ThreeEdges.Boundary
