import BK9.MuleLemmas
import Hyper.Hall

/-!
# Two independent completions of a clique (A348 §2, A048)

The core has at least four vertices. When the tips' lists are disjoint, any set
containing both tips satisfies Hall's inequality, even for distinct colours on
the entire display. When they meet, first use their shared colour. In both cases
a Hall obstruction forces identical tight lists on the core.
-/

open Finset
namespace BK9.V3.Tips
open MuleLists MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {F : Finset V} {x y : V} {c : V → ℕ}

/-- A clique with two distinct nonadjacent common neighbours. -/
structure Display (G : SimpleGraph V) (F : Finset V) (x y : V) : Prop where
  clique : CliqueOn G F
  size : 4 ≤ F.card
  ne : x ≠ y
  nonedge : ¬ G.Adj x y
  left : ∀ v ∈ F, G.Adj x v
  right : ∀ v ∈ F, G.Adj y v

def exterior (F : Finset V) (x y : V) : Finset V := univ \ (F ∪ {x, y})

/-- A fixed exterior colouring that cannot extend yields a deficient family
of available lists. No assumption about edges within S is needed. -/
private theorem deficient (bad : ¬ G.Colorable 8) {S : Finset V}
    (hc : Good G c (univ \ S)) :
    ∃ A ⊆ S, ∃ P : Finset ℕ, P.card < A.card ∧
      ∀ v ∈ A, range 8 \ seen G c (univ \ S) v ⊆ P := by
  let L := fun v => range 8 \ seen G c (univ \ S) v
  by_cases hall : ∀ A ⊆ S, A.card ≤ (A.biUnion L).card
  · obtain ⟨g, legal, inj⟩ := Hyper.clique_sdr hall
    have out (u : V) (hu : u ∉ S) : u ∈ univ \ S :=
      mem_sdiff.mpr ⟨mem_univ _, hu⟩
    have cross (u v : V) (hu : u ∈ S) (hv : v ∉ S) (e : G.Adj u v) : g u ≠ c v :=
      fun eq => (mem_sdiff.mp (legal _ hu)).2 (mem_seen.mpr ⟨v, out v hv, e, eq.symm⟩)
    exfalso
    apply bad
    apply (colOn_univ_iff G 8).mp
    refine ⟨fun v => if v ∈ S then g v else c v, ?_, ?_⟩
    · intro u _
      by_cases h : u ∈ S <;> simp only [h, ite_true, ite_false]
      · exact mem_range.mp (mem_sdiff.mp (legal _ h)).1
      · exact hc.1 _ (out _ h)
    · intro u _ v _ e
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, ite_true, ite_false]
      · exact fun eq => e.ne (inj hu hv eq)
      · exact cross u v hu hv e
      · exact (cross v u hv hu e.symm).symm
      · exact hc.2 _ (out _ hu) _ (out _ hv) e
  push Not at hall
  obtain ⟨A, ha, h⟩ := hall
  exact ⟨A, ha, _, h, fun _ hv => subset_biUnion_of_mem L hv⟩

namespace Display

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem out (D : Display G F x y) : x ∉ F ∧ y ∉ F :=
  ⟨fun h => (D.left _ h).ne rfl, fun h => (D.right _ h).ne rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem disjoint (D : Display G F x y) : Disjoint F {x, y} := by
  rw [disjoint_right]
  intro v hv
  rcases mem_insert.mp hv with rfl | h
  · exact D.out.1
  · rw [mem_singleton.mp h]
    exact D.out.2

theorem core_degree (D : Display G F x y) {v : V} (hv : v ∈ F) :
    degIn G (exterior F x y) v + F.card + 1 ≤ G.degree v := by
  have eq := degIn_union (G := G) (sdiff_disjoint (s := F ∪ {x, y}) (t := univ)) v
  rw [sdiff_union_of_subset (subset_univ _), degIn_univ, degIn_union D.disjoint] at eq
  have both : degIn G {x, y} v = 2 := by
    simp [degIn, anchors, filter_insert, filter_singleton, (D.left _ hv).symm,
      (D.right _ hv).symm, D.ne]
  have := clique_degIn D.clique hv
  unfold exterior
  omega

/-- The list obstruction in A048 §1, directly by Hall's theorem. -/
theorem core_lists (D : Display G F x y) (hG : Counterexample G)
    (hc : Good G c (exterior F x y)) :
    ∃ W : Finset ℕ, W.card = F.card ∧
      ∀ v ∈ F, range 8 \ seen G c (exterior F x y) v = W := by
  let R := exterior F x y
  let L := fun v => range 8 \ seen G c R v
  have list_bound (v : V) : 8 ≤ (L v).card + degIn G R v := by
    have h := le_card_sdiff (seen G c R v) (range 8)
    rw [card_range] at h
    have := card_seen_le (G := G) c R v
    unfold L
    omega
  have core (v : V) (h : v ∈ F) : F.card ≤ (L v).card := by
    have := list_bound v
    have h1 : degIn G R v + F.card + 1 ≤ 9 := (D.core_degree h).trans (hG.degree_le _)
    omega
  have tip (z : V) (h : ∀ v ∈ F, G.Adj z v) : F.card ≤ (L z).card + 1 := by
    have eq := degIn_union (G := G) (sdiff_disjoint (s := F ∪ {x, y}) (t := univ)) z
    rw [sdiff_union_of_subset (subset_univ _), degIn_univ] at eq
    have lo := le_degIn_of_subset (G := G) (subset_union_left (s₂ := {x, y})) h
    have hi : degIn G R z + degIn G (F ∪ {x, y}) z ≤ 9 := eq.ge.trans (hG.degree_le _)
    have := list_bound z
    omega
  have big := D.size
  by_cases sep : Disjoint (L x) (L y)
  · -- A deficient family cannot contain both tips.
    obtain ⟨A, sub, P, small, incl⟩ :=
      deficient hG.not_colorable (S := F ∪ {x, y}) hc
    change ∀ v ∈ A, L v ⊆ P at incl
    have tx := tip _ D.left
    have ty := tip _ D.right
    have apart : x ∉ A ∨ y ∉ A := by
      by_contra! h
      have m := card_le_card (union_subset (incl x h.1) (incl y h.2))
      rw [card_union_of_disjoint sep] at m
      have n := (card_le_card sub).trans (card_union_le F {x, y})
      have := card_le_two (a := x) (b := y)
      omega
    obtain ⟨z, hz, tz⟩ : ∃ z, A ⊆ insert z F ∧ F.card ≤ (L z).card + 1 := by
      rcases apart with a | b
      · refine ⟨y, ?_, ty⟩
        intro v hv
        have h := sub hv
        simp only [mem_union, mem_insert, mem_singleton] at h
        rcases h with i | rfl | e
        · exact mem_insert_of_mem i
        · exact (a hv).elim
        · exact mem_insert.mpr (.inl e)
      · refine ⟨x, ?_, tx⟩
        intro v hv
        have h := sub hv
        simp only [mem_union, mem_insert, mem_singleton] at h
        rcases h with i | e | rfl
        · exact mem_insert_of_mem i
        · exact mem_insert.mpr (.inl e)
        · exact (b hv).elim
    have lo : F.card ≤ P.card := by
      by_contra! lt
      have only : A ⊆ {z} := by
        intro v hv
        rcases mem_insert.mp (hz hv) with e | i
        · exact mem_singleton.mpr e
        · exact (not_le_of_gt lt ((core v i).trans (card_le_card (incl _ hv)))).elim
      have n := card_le_card only
      rw [card_singleton] at n
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < A.card by omega)
      have h := card_le_card (incl v hv)
      rw [mem_singleton.mp (only hv)] at h
      omega
    have n := card_insert_le z F
    have eq := eq_of_subset_of_card_le hz (by omega)
    have sz : P.card = F.card := by have := card_le_card hz; omega
    refine ⟨P, sz, fun v hv => eq_of_subset_of_card_le (incl _ ?_) (sz.le.trans (core v hv))⟩
    rw [eq]
    exact mem_insert_of_mem hv
  -- The tips can share a colour. Restore that colour to the union of the
  -- deficient lists on the remaining core.
  obtain ⟨a, ax, ay⟩ := not_disjoint_iff.mp sep
  obtain ⟨g, old, good, gx, gy⟩ := colour_pair hc
    (show x ∉ exterior F x y by simp [exterior])
    (show y ∉ exterior F x y by simp [exterior]) D.ne D.nonedge
    (mem_range.mp (mem_sdiff.mp ax).1) (mem_sdiff.mp ax).2 (mem_sdiff.mp ay).2
  have split : exterior F x y ∪ {x, y} = univ \ F := by
    ext v
    simp only [exterior, mem_union, mem_sdiff, mem_univ, mem_insert, mem_singleton]
    have := D.out
    grind
  rw [split] at good
  obtain ⟨A, sub, P, small, incl⟩ := deficient hG.not_colorable good
  have cover (v : V) (hv : v ∈ A) : L v ⊆ insert a P := by
    intro d hd
    by_cases da : d = a
    · exact mem_insert.mpr (.inl da)
    refine mem_insert_of_mem (incl v hv (mem_sdiff.mpr ⟨(mem_sdiff.mp hd).1, ?_⟩))
    intro seenD
    obtain ⟨w, hw, e, eq⟩ := mem_seen.mp seenD
    rw [← split] at hw
    rcases mem_union.mp hw with i | j
    · exact (mem_sdiff.mp hd).2 (mem_seen.mpr ⟨w, i, e, (old w i).symm.trans eq⟩)
    · rcases mem_insert.mp j with rfl | j
      · exact da (eq.symm.trans gx)
      · rw [mem_singleton.mp j] at eq
        exact da (eq.symm.trans gy)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < A.card by omega)
  have lo := (core v (sub hv)).trans (card_le_card (cover v hv))
  have hi := card_insert_le a P
  have sz := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  subst A
  have card : (insert a P).card = F.card := by omega
  exact ⟨_, card, fun w hw => eq_of_subset_of_card_le (cover w hw)
    (card.le.trans (core w hw))⟩

/-- In every colouring off the display, the same 8 − |F| colours occur on
the exterior neighbours of each core vertex, once each. All core vertices
have degree nine. -/
theorem rows (D : Display G F x y) (hG : Counterexample G)
    (hc : Good G c (exterior F x y)) :
    ∃ B : Finset ℕ, B.card = 8 - F.card ∧ ∀ v ∈ F,
      seen G c (exterior F x y) v = B ∧ G.degree v = 9 ∧
      Set.InjOn c ↑(anchors G (exterior F x y) v) := by
  obtain ⟨W, size, lists⟩ := D.core_lists hG hc
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < F.card from lt_of_lt_of_le (by decide) D.size)
  have inRange : W ⊆ range 8 := by rw [← lists u hu]; exact sdiff_subset
  have sz : (range 8 \ W).card = 8 - F.card := by
    rw [card_sdiff_of_subset inRange, card_range, size]
  refine ⟨_, sz, fun v hv => ?_⟩
  have eq : seen G c (exterior F x y) v = range 8 \ W := by
    rw [← lists v hv]
    apply (Finset.sdiff_sdiff_eq_self ?_).symm
    intro a ha
    obtain ⟨w, hw, _, rfl⟩ := mem_seen.mp ha
    exact mem_range.mpr (hc.1 w hw)
  have ub := hG.degree_le v
  have lo := D.core_degree hv
  have bound := card_seen_le (G := G) c (exterior F x y) v
  have count := congrArg Finset.card eq
  refine ⟨eq, by omega, card_image_iff.mp ?_⟩
  change (seen G c (exterior F x y) v).card = degIn G (exterior F x y) v
  omega

/-- A row touching part, but not all, of the core has at most two neighbours
in the display, including both tips in that count. -/
theorem partial_contacts (D : Display G F x y) (hG : ChildMinimal G)
    {w u v : V} (hw : w ∈ exterior F x y) (hu : u ∈ F) (hv : v ∈ F)
    (hit : G.Adj u w) (miss : ¬ G.Adj v w) :
    degIn G (F ∪ {x, y}) w ≤ 2 := by
  let R := exterior F x y
  have proper : R ≠ univ := by
    intro h
    have : x ∈ R := h.symm ▸ mem_univ x
    simp [R, exterior] at this
  obtain ⟨c, hc⟩ : ∃ c, Good G c R := hG.colOn proper
  obtain ⟨B, _, rows⟩ := D.rows hG.toCounterexample hc
  -- Find a second colour at w if it has three or more display neighbours.
  by_contra! many
  have bound : degIn G R w + degIn G (F ∪ {x, y}) w ≤ 9 :=
    deg_compl hG _ w
  have seenBound := (card_seen_le (G := G) c (R.erase w) w).trans
    (degIn_mono (erase_subset w R) w)
  have sz := card_insert_le (c w) (seen G c (R.erase w) w)
  obtain ⟨a, ha, avoid⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert (c w) (seen G c (R.erase w) w)).card < (range 8).card by
      rw [card_range]; omega)
  have diff : a ≠ c w := fun e => avoid (mem_insert.mpr (.inl e))
  have new := extend_one (hc.mono (erase_subset w R)) (notMem_erase w R)
    (mem_range.mp ha) (fun h => avoid (mem_insert_of_mem h))
  rw [insert_erase hw] at new
  obtain ⟨C, _, rows'⟩ := D.rows hG.toCounterexample new
  -- The colour c w must persist at u because it persists at v.
  have oldU : c w ∈ seen G c R u := mem_seen.mpr ⟨w, hw, hit, rfl⟩
  have oldV : c w ∈ seen G c R v := by
    rw [show R = exterior F x y from rfl, (rows v hv).1, ← (rows u hu).1]
    exact oldU
  obtain ⟨p, hp, e, eq⟩ := mem_seen.mp oldV
  have pw : p ≠ w := fun h => miss (h ▸ e)
  have newV : c w ∈ seen G (Function.update c w a) R v :=
    mem_seen.mpr ⟨p, hp, e, by rw [Function.update_of_ne pw, eq]⟩
  have newU : c w ∈ seen G (Function.update c w a) R u := by
    rw [show R = exterior F x y from rfl, (rows' u hu).1, ← (rows' v hv).1]
    exact newV
  obtain ⟨q, hq, edge, same⟩ := mem_seen.mp newU
  by_cases qw : q = w
  · rw [qw, Function.update_self] at same
    exact diff same
  rw [Function.update_of_ne qw] at same
  exact qw ((rows u hu).2.2 (mem_anchors.mpr ⟨hq, edge⟩) (mem_anchors.mpr ⟨hw, hit⟩) same)

end Display
end BK9.V3.Tips
