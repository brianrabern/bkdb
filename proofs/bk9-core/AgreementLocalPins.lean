import AgreementMarriage

/-! A local constraint for simultaneous agreements. In a blocked
two-connected low component every contact short of universal has
to be pinned, unless three other positions of its clique are pinned. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Static Triples Reopen.Door.Clear.Tri.Signed

variable {P : Finset V}

/-- Pinned positions can use different colors in different cliques.
Only the number of pins in the clique in question matters. -/
theorem Least.localPins (h : Least G S) (m : D ∈ components G (lowPart G 4 S))
    (two : TwoConnOn G D) (l : i ∈ D) (a : u ∈ anchors G (highs G S) i)
    (miss : ∃ j ∈ D, ¬G.Adj j u)
    (base : Proper (cloud G S) (highs G S) c)
    (stuck : ∀ d, Proper (cloud G S) (highs G S) d → (∀ x ∈ P, d x = c x) →
      ¬ListCol G D (residual G S (lowPart G 4 S) d))
    (sub : P ⊆ highs G S)
    (few : #(P.filter (fun x => cloud G S x = cloud G S u)) ≤ 2) :
    u ∈ P := by
  by_contra free
  obtain ⟨j,r,away⟩ := miss
  let L := lowPart G 4 S
  let H := highs G S
  let q := cloud G S
  let F := H.filter (fun x => q x = q u)
  let B := P.filter (fun x => q x = q u)
  have mu := (mem_anchors.mp a).1
  have fu : u ∈ F := mem_filter.mpr ⟨mu,rfl⟩
  have lo (t) (k : t ∈ L) := (mem_filter.mp k).2.le
  have p := (district (G := G) (show L ⊆ S from filter_subset ..) lo m).2
  have bad := stuck c base (fun _ _ => rfl)
  have force (k : ℕ) (bd : k < 4) (out : k ∉ B.image c) (ne : c u ≠ k) :
      ∃ v ∈ F, G.Adj i v ∧ c v = k := by
    let d := shiftAt q c u k
    have fixed : ∀ v ∈ P, d v = c v := by
      intro v n
      by_cases e : q v = q u
      · exact moveFix base mu (sub n) (fun f => free (f ▸ n))
          (fun f => out (mem_image.mpr ⟨v,mem_filter.mpr ⟨n,e⟩,f⟩))
      exact ite_eq_right e
    have block := stuck d (move base mu bd) fixed
    have hit : d u = k := moveSelf
    have prev : k ∈ (anchors G H i).image c := by
      by_contra no
      obtain ⟨C,g⟩ := lists_equal two ⟨i,l⟩ (fun _ z => p.room c z) bad
      obtain ⟨T,t⟩ := lists_equal two ⟨i,l⟩ (fun _ z => p.room d z) block
      have mi : k ∈ residual G S L c i := by
        unfold residual left L
        rw [h.outsideHigh]
        exact mem_sdiff.mpr ⟨mem_range.mpr bd,no⟩
      have mj : k ∈ residual G S L c j := by rwa [(g _ r).1,← (g _ l).1]
      have ni : k ∉ residual G S L d i := by
        unfold residual left L
        rw [h.outsideHigh]
        exact fun f => (mem_sdiff.mp f).2 (mem_image.mpr ⟨u,a,hit⟩)
      have nj : k ∉ residual G S L d j := by rwa [(t _ r).1,← (t _ l).1]
      unfold residual left L at mj nj
      rw [h.outsideHigh] at mj nj
      obtain ⟨w,s,e⟩ := mem_image.mp (show k ∈ (anchors G H j).image d from
        Classical.byContradiction fun f => nj (mem_sdiff.mpr ⟨mem_range.mpr bd,f⟩))
      obtain ⟨mw,b⟩ := mem_anchors.mp s
      unfold d shiftAt at e
      split at e
      next eq =>
        have same := base.2 w mw u mu eq
          ((Equiv.swap (c u) k).injective (e.trans (Equiv.swap_apply_left ..).symm))
        exact away (same ▸ b)
      exact (mem_sdiff.mp mj).2 (mem_image.mpr ⟨w,s,e⟩)
    obtain ⟨v,b,e⟩ := mem_image.mp prev
    obtain ⟨mv,iv⟩ := mem_anchors.mp b
    refine ⟨v,mem_filter.mpr ⟨mv,?_⟩,iv,e⟩
    by_contra dif
    have inj := p.inj block l
    unfold L at inj
    rw [h.outsideHigh] at inj
    have same := inj a b (hit.trans ((show d v = c v from ite_eq_right dif).trans e).symm)
    exact ne (same.symm ▸ e)
  have cover : range 4 ⊆ F.image c := by
    intro k n
    by_cases e : c u = k
    · exact mem_image.mpr ⟨u,fu,e⟩
    by_cases o : k ∈ B.image c
    · obtain ⟨v,b,eq⟩ := mem_image.mp o
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨sub (mem_filter.mp b).1,(mem_filter.mp b).2⟩,eq⟩
    obtain ⟨v,b,_,eq⟩ := force k (mem_range.mp n) o e
    exact mem_image.mpr ⟨v,b,eq⟩
  have sz : F.card = 4 := by
    have eq : (F.image c).card = F.card := card_image_iff.mpr (by
      intro x k y n e
      exact base.2 _ (mem_filter.mp k).1 _ (mem_filter.mp n).1
        ((mem_filter.mp k).2.trans (mem_filter.mp n).2.symm) e)
    have upper : F.image c ⊆ range 4 := image_subset_iff.mpr
      (fun _ n => mem_range.mpr (base.1 _ (mem_filter.mp n).1))
    rw [Subset.antisymm upper cover,card_range] at eq
    exact eq.symm
  have high : F ⊆ H := filter_subset ..
  have cl : CliqueOn G F := fun _ w _ s ne => (h.nearby (high w) (high s) ne).mp
    ((mem_filter.mp w).2.trans (mem_filter.mp s).2.symm)
  have outside : i ∉ F := fun n => disjoint_left.mp h.parts.1 (p.inside l) (high n)
  have small : #(insert (c u) (B.image c)) < #(range 4) := by
    have t : B.card ≤ 2 := few
    rw [card_range]
    exact (card_insert_le ..).trans_lt (by have := card_image_le (s := B) (f := c); omega)
  obtain ⟨k,b,e⟩ := exists_mem_notMem_of_card_lt_card small
  rw [mem_insert,not_or] at e
  obtain ⟨v,n,iv,eq⟩ := force k (mem_range.mp b) e.2 (Ne.symm e.1)
  have same := h.frame.single (fun _ w => mem_filter.mp (high w)) sz cl
    i (mem_filter.mp (p.inside l)).1 outside u fu v n (mem_anchors.mp a).2 iv
  exact e.1 (eq.symm.trans (congrArg c same.symm))

end BK9.V3.Agreement
