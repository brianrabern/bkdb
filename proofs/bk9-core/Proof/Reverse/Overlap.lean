import Reverse.Merge

/-! A-045, specialised to the absence of K₇. A single pair-merging
argument covers intersections of sizes two, three and four. -/
open Finset
namespace BK9.Reverse
open MuleLists MuleLemmas
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R D U F : Finset V} {p q r s : V}

theorem extend_pairs (g : Minimum G) {c : V → ℕ} (hc : Good G c R)
    (hd : Disjoint D R) (hp : p ∈ R) (hr : r ∈ R) (hq : q ∈ R) (hs : s ∈ R)
    (pq : p ≠ q) (ps : p ≠ s) (rq : r ≠ q) (rs : r ≠ s) (qs : q ≠ s)
    (cp : c p = c q) (cr : c r = c s)
    (h : ∀ v ∈ D, G.Adj v q ∧ G.Adj v s ∧ G.Adj v p ∧ G.Adj v r) :
    ∃ f, (∀ v ∈ R, f v = c v) ∧ Good G f (R ∪ D) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨c,fun _ _ => rfl,by simpa using hc⟩
  | insert v D hv ih =>
    obtain ⟨f,e,d⟩ := ih (hd.mono_left (subset_insert ..)) fun x hx => h x (mem_insert_of_mem hx)
    have vr := disjoint_left.mp hd (mem_insert_self v D)
    have v0 : v ∉ R ∪ D := by simp [vr,hv]
    obtain ⟨vq,vs,_,_⟩ := h v (mem_insert_self ..)
    let N := anchors G (R ∪ D) v
    have sub : ({q,s} : Finset V) ⊆ N := insert_subset
      (mem_anchors.mpr ⟨mem_union_left _ hq,vq⟩)
      (singleton_subset_iff.mpr (mem_anchors.mpr ⟨mem_union_left _ hs,vs⟩))
    have small := card_sdiff_add_card_eq_card sub
    rw [card_pair qs] at small
    have deg : N.card ≤ 9 := (degIn_le_degree _ _).trans (g.degree_le v)
    have sz : (seen G f (R ∪ D) v).card ≤ 7 := by
      have t : seen G f (R ∪ D) v ⊆ (N \ {q,s}).image f := by
        intro a ha
        obtain ⟨x,hx,vx,rfl⟩ := mem_seen.mp ha
        by_cases xq : x = q
        · subst x
          exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨mem_anchors.mpr
            ⟨mem_union_left _ hp,(h v (mem_insert_self ..)).2.2.1⟩,by simp [pq,ps]⟩,
            by rw [e _ hp,e _ hq,cp]⟩
        by_cases xs : x = s
        · subst x
          exact mem_image.mpr ⟨r,mem_sdiff.mpr ⟨mem_anchors.mpr
            ⟨mem_union_left _ hr,(h v (mem_insert_self ..)).2.2.2⟩,by simp [rq,rs]⟩,
            by rw [e _ hr,e _ hs,cr]⟩
        exact mem_image_of_mem f (mem_sdiff.mpr ⟨mem_anchors.mpr ⟨hx,vx⟩,by simp [xq,xs]⟩)
      exact (card_le_card t).trans (card_image_le.trans (by omega))
    obtain ⟨a,ha,n⟩ := exists_notMem_of_card (L := range 8) (F := seen G f (R ∪ D) v)
      (by rw [card_range]; omega)
    refine ⟨Function.update f v a,fun u hu => ?_,?_⟩
    · rw [Function.update_of_ne (fun e : u = v => vr (e ▸ hu)),e u hu]
    · rw [union_insert]
      exact extend_one d v0 (mem_range.mp ha) n


end BK9.Reverse
