import AgreementLocalPins

/-! Each repetition pins two positions. Apply the local pin lemma
to all remaining contacts of a two-connected low component. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Static Triples Reopen.Door.Clear.Tri.Signed

noncomputable def partialContacts (G : SimpleGraph V) [DecidableRel G.Adj] (S D : Finset V) :=
  (highs G S).filter fun u => (∃ i ∈ D, G.Adj i u) ∧ ∃ j ∈ D, ¬ G.Adj j u

theorem Least.leaveOne (h : Least G S) (hc : Proper (cloud G S) (highs G S) c)
    (all : ∀ E ∈ (components G (lowPart G 4 S)).erase D, Repeated G S E c) :
    ¬ListCol G D (residual G S (lowPart G 4 S) c) := by
  intro ok
  let L := lowPart G 4 S
  have sub : L ⊆ S := filter_subset ..
  have lo (i) (l : i ∈ L) := (mem_filter.mp l).2.le
  have proper : FourOn G (S \ L) c := by
    rw [h.outsideHigh]
    exact ⟨hc.1,fun _ m _ n e k =>
      e.ne (hc.2 _ m _ n ((h.nearby m n e.ne).mpr e) k)⟩
  have finish : ListCol G L (residual G S L c) := by
    apply byRegion
    intro E n
    by_cases eq : E = D
    · exact eq.symm ▸ ok
    obtain ⟨i,m,k⟩ := all E (mem_erase.mpr ⟨eq,n⟩)
    by_contra no
    have u := (district sub lo n).2.inj no m
    rw [h.outsideHigh] at u
    exact k u
  obtain ⟨d,k,_⟩ := restore proper finish
  exact h.crit.bad ⟨d,k.bound,k.valid⟩

variable {J : Finset (Finset V)}

theorem Least.pinCover (h : Least G S) (m : D ∈ components G (lowPart G 4 S))
    (two : TwoConnOn G D) (rest : J = (components G (lowPart G 4 S)).erase D)
    (hc : Proper (cloud G S) (highs G S) c)
    (all : ∀ E ∈ J, Repeated G S E c) :
    ∃ P ⊆ highs G S, P.card ≤ J.card * 2 ∧
      (∀ v, #(P.filter (fun w => cloud G S w = cloud G S v)) ≤ J.card) ∧
      ∀ u ∈ partialContacts G S D, u ∈ P ∨
        3 ≤ #(P.filter (fun w => cloud G S w = cloud G S u)) := by
  let H := highs G S
  let q := cloud G S
  have one (E) (n : E ∈ J) : ∃ B ⊆ H, B.card ≤ 2 ∧ Set.InjOn q ↑B ∧
      ∀ d : V → ℕ, (∀ x ∈ B, d x = c x) → Repeated G S E d := by
    obtain ⟨i,a,k⟩ := all E n
    unfold Set.InjOn at k
    push Not at k
    obtain ⟨x,l,y,r,e,d⟩ := k
    have mx := (mem_anchors.mp l).1
    have my := (mem_anchors.mp r).1
    have ne : q x ≠ q y := fun eq => d (hc.2 _ mx _ my eq e)
    refine ⟨{x,y},insert_subset mx (singleton_subset_iff.mpr my), (card_pair d).le,?_,?_⟩
    · intro u s v t
      simp only [mem_coe,mem_insert,mem_singleton] at s t
      grind
    intro f same
    exact ⟨i,a,fun g => d (g l r ((same _ (mem_insert_self ..)).trans
      (e.trans (same _ (by simp)).symm)))⟩
  choose! b inc size inj keep using one
  let P := J.biUnion b
  have sub : P ⊆ H := biUnion_subset.mpr inc
  have sz : P.card ≤ J.card * 2 := by
    refine (card_biUnion_le ..).trans ((sum_le_sum size).trans ?_)
    simp
  have bound (u) : #(P.filter (fun w => q w = q u)) ≤ J.card := by
    let t := fun E => (b E).filter (fun w => q w = q u)
    have cover : P.filter (fun w => q w = q u) ⊆ J.biUnion t := by
      intro w k
      obtain ⟨a,e⟩ := mem_filter.mp k
      obtain ⟨E,n,l⟩ := mem_biUnion.mp a
      exact mem_biUnion.mpr ⟨E,n,mem_filter.mpr ⟨l,e⟩⟩
    have sm (E) (n : E ∈ J) : (t E).card ≤ 1 := card_le_one.mpr fun _ l _ r =>
      inj E n (mem_filter.mp l).1 (mem_filter.mp r).1
        ((mem_filter.mp l).2.trans (mem_filter.mp r).2.symm)
    exact (card_le_card cover).trans ((card_biUnion_le ..).trans
      ((sum_le_sum sm).trans (by simp)))
  refine ⟨P,sub,sz,bound,?_⟩
  intro u n
  obtain ⟨mu,⟨i,l,a⟩,miss⟩ := mem_filter.mp n
  refine or_iff_not_imp_right.mpr fun few => h.localPins m two l
    (mem_anchors.mpr ⟨mu,a⟩) miss hc ?_ sub (by omega)
  intro d hd eq
  refine h.leaveOne hd fun E k => ?_
  rw [← rest] at k
  exact keep E k d (fun _ z => eq _ (mem_biUnion.mpr ⟨E,k,z⟩))

theorem Least.fourPins (h : Least G S) (m : D ∈ components G (lowPart G 4 S))
    (two : TwoConnOn G D) (size : (components G (lowPart G 4 S)).card = 3)
    (rich : ∀ E ∈ (components G (lowPart G 4 S)).erase D, (offers G S E).Nonempty) :
    (partialContacts G S D).card ≤ 4 := by
  have k : ((components G (lowPart G 4 S)).erase D).card = 2 := by
    rw [card_erase_of_mem m,size]
  obtain ⟨c,hc,ok⟩ := h.arrange (erase_subset ..) (smallHall k.le rich)
  obtain ⟨P,_,sz,b,cover⟩ := h.pinCover m two rfl hc (ok c (fun _ _ _ => rfl))
  have inc : partialContacts G S D ⊆ P := fun u n =>
    (cover u n).resolve_right (by have := b u; omega)
  exact (card_le_card inc).trans (by omega)

/-- Two other components offering triples rule out every long cycle. -/
theorem Least.noLongCycle (h : Least G S) (m : D ∈ components G (lowPart G 4 S))
    (two : TwoConnOn G D) (size : (components G (lowPart G 4 S)).card = 3)
    (rich : ∀ E ∈ (components G (lowPart G 4 S)).erase D, (offers G S E).Nonempty)
    (reg : ∀ i ∈ D, degIn G D i = 2) (long : 5 ≤ D.card) : False := by
  let L := lowPart G 4 S
  let P := partialContacts G S D
  have sub : L ⊆ S := filter_subset ..
  have lo (i) (l : i ∈ L) := (mem_filter.mp l).2.le
  have p := (district sub lo m).2
  have cap (u) (n : u ∈ highs G S) : degIn G D u ≤ 2 := by
    by_contra! big
    have ext : u ∈ S \ D := mem_sdiff.mpr ⟨(mem_filter.mp n).1,
      fun e => disjoint_left.mp h.parts.1 (p.inside e) n⟩
    obtain ⟨T,s,k,cl,_⟩ := h.threeContacts p.inside p.cn ext big
    obtain ⟨j,a,b⟩ := exists_mem_notMem_of_card_lt_card (show T.card < D.card by omega)
    obtain ⟨i,l,v,r,out,e⟩ := exists_crossing p.cn s (card_pos.mp (by omega)) a b
    have more : anchors G T i ⊂ anchors G D i :=
      ⟨fun _ w => mem_anchors.mpr ⟨s (mem_anchors.mp w).1,(mem_anchors.mp w).2⟩,
        fun inc => out (mem_anchors.mp (inc (mem_anchors.mpr ⟨r,e⟩))).1⟩
    have lt : degIn G T i < degIn G D i := card_lt_card more
    have := cl.degIn_add_one l
    have := reg i (s l)
    omega
  have demand (i) (a : i ∈ D) : 2 ≤ degIn G P i := by
    have inc : anchors G (highs G S) i ⊆ anchors G P i := by
      intro u l
      obtain ⟨n,e⟩ := mem_anchors.mp l
      obtain ⟨j,r,o⟩ := exists_mem_notMem_of_card_lt_card
        (show #(anchors G D u) < D.card from (cap _ n).trans_lt (by omega))
      exact mem_anchors.mpr ⟨mem_filter.mpr ⟨n,⟨i,a,e⟩,j,r,
        fun g => o (mem_anchors.mpr ⟨r,g.symm⟩)⟩,e⟩
    have same : degIn G L i = 2 := by
      rw [← reg i a]
      exact congrArg Finset.card (Subset.antisymm
        (show anchors G L i ⊆ anchors G D i from fun _ l => mem_anchors.mpr
          ⟨p.closed _ a _ (mem_anchors.mp l).1 (mem_anchors.mp l).2,(mem_anchors.mp l).2⟩)
        (fun _ l => mem_anchors.mpr ⟨p.inside (mem_anchors.mp l).1,(mem_anchors.mp l).2⟩))
    have sum := degIn_union (G := G) (disjoint_sdiff (s := L) (t := S)) i
    rw [union_sdiff_of_subset sub,same,(mem_filter.mp (p.inside a)).2,h.outsideHigh] at sum
    exact le_trans (show 2 ≤ degIn G (highs G S) i by omega) (card_le_card inc)
  have bound : P.card ≤ 4 := h.fourPins m two size rich
  have high : P ⊆ highs G S := filter_subset ..
  have lower : D.card * 2 ≤ crossing G P D := by simpa [crossing] using sum_le_sum demand
  have upper : crossing G D P ≤ P.card * 2 := by
    simpa [crossing] using sum_le_sum (fun u n => cap u (high n))
  rw [crossing_comm] at upper
  omega

end BK9.V3.Agreement
