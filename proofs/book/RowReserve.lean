import Borrow

/-! # Colouring from a family of independent rows

The same conclusion works for arbitrary low components. One incidence
with a repeated colour is enough to start the greedy extension.
-/
namespace ThreeEdges.Borrow
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Arrows ThreeEdges.Fours ThreeEdges.Cut
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H S L : Finset V} {R : T → Finset V}

omit [DecidableRel G.Adj] in
/-- Realise a cover as independent fibres. The exceptional fibre may
also be empty, in which case the old pairing lemma suffices. -/
theorem collapse (sub : ∀ i, R i ⊆ H)
    (ind : ∀ i, ∀ x ∈ R i, ∀ y ∈ R i, ¬G.Adj x y)
    (cov : Cover G R) :
    ∃ p : V → V, (∀ x ∈ H, ∀ y ∈ H, G.Adj x y → p x ≠ p y) ∧
      (∀ i, ∃ x ∈ R i, ∃ y ∈ R i, x ≠ y ∧ p x = p y) ∧
      ((∀ x ∈ H.image p, (bucket H p x).card ≤ 2) ∨
        ∃ u, ∀ x ∈ H.image p, x ≠ u → (bucket H p x).card ≤ 2) := by
  classical
  obtain ⟨P,U,pack,good,hit⟩ := cov
  let J := {i : T // ¬Hit R U i}
  have keep (i : J) := (hit i.val).resolve_left i.property
  choose a b ne eq using (fun i : J => card_eq_two.mp (keep i).1)
  have left (i : J) : a i ∈ P i.val := by rw [eq];simp
  have right (i : J) : b i ∈ P i.val := by rw [eq];simp
  have sep (i j : J) : a i ≠ b j := by
    intro e
    have k : i = j := Subtype.ext (pack.unique (left i) (show a i ∈ P j.val from e.symm ▸ right j))
    exact ne j (k ▸ e)
  have ia : Function.Injective a := fun i j e => Subtype.ext
    (pack.unique (left i) (show a i ∈ P j.val from e.symm ▸ left j))
  have ib : Function.Injective b := fun i j e => Subtype.ext
    (pack.unique (right i) (show b i ∈ P j.val from e.symm ▸ right j))
  obtain ⟨p,cap,proper,same,free⟩ := matching a b ia ib sep
    (fun i => ind i.val _ (pack.sub _ (left i)) _ (pack.sub _ (right i))) H
  have loose (x) (h : x ∈ H) (k : x ∈ U) := free x h
    (fun i e => Finset.disjoint_left.mp (keep i).2 (left i) (e.symm ▸ k))
    (fun i e => Finset.disjoint_left.mp (keep i).2 (right i) (e.symm ▸ k))
  rcases (H ∩ U).eq_empty_or_nonempty with empty|⟨u,m⟩
  · refine ⟨p,proper,?_,.inl cap⟩
    intro i
    have n : ¬Hit R U i := by
      rintro ⟨x,t,_,_,_,k,_⟩
      exact notMem_empty x (empty ▸ mem_inter.mpr (show x ∈ H ∧ x ∈ U from ⟨sub _ t,k⟩))
    let j : J := ⟨i,n⟩
    exact ⟨_,pack.sub _ (left j),_,pack.sub _ (right j),ne j,same j⟩
  let q := fun x => if x ∈ U then u else p x
  have only (x) (hx : x ∈ H) (out : x ∉ U) : p x ≠ u := by
    intro e
    have t : x ∈ bucket H p u := mem_filter.mpr ⟨hx,e⟩
    obtain ⟨v,w⟩ := mem_inter.mp m
    rw [(loose u v w).2,mem_singleton] at t
    exact out (t.symm ▸ w)
  refine ⟨q,?_,?_,.inr ⟨u,?_⟩⟩
  · intro x hx y hy e
    unfold q
    split_ifs with r s t
    · exact (good x r y s e).elim
    · exact (only _ hy s).symm
    · exact only _ hx r
    exact proper _ hx _ hy e
  · intro i
    by_cases r : Hit R U i
    · obtain ⟨x,h,y,k,n,t,v⟩ := r
      exact ⟨_,h,_,k,n,by simp [q,t,v]⟩
    let j : J := ⟨i,r⟩
    refine ⟨_,pack.sub _ (left j),_,pack.sub _ (right j),ne j,?_⟩
    simp only [q,ite_eq_right (Finset.disjoint_left.mp (keep j).2 (left j)),
      ite_eq_right (Finset.disjoint_left.mp (keep j).2 (right j)),same j]
  intro x h n
  have inc : bucket H q x ⊆ bucket H p x := by
    intro y k
    obtain ⟨v,e⟩ := mem_filter.mp k
    unfold q at e
    split at e
    · exact (n e.symm).elim
    exact mem_filter.mpr ⟨v,e⟩
  obtain ⟨y,k,e⟩ := mem_image.mp h
  obtain ⟨v,t⟩ := mem_filter.mp (inc (mem_filter.mpr ⟨k,e⟩))
  exact (card_le_card inc).trans (cap _ (mem_image.mpr ⟨_,v,t⟩))

variable [Fintype V]

theorem colour_shared (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (sub : ∀ t, R t ⊆ S \ L)
    (ind : ∀ t, ∀ x ∈ R t, ∀ y ∈ R t, ¬G.Adj x y)
    (use : ∀ d : Row G L, ∃ i ∈ d.val, ∃ t, R t ⊆ anchors G (S \ L) i)
    (cov : Cover G R) : ColOn G S 4 := by
  classical
  obtain ⟨p,proper,hit,cap⟩ := collapse sub ind cov
  have rep (D) (h : Component G L D) : Repeat G (S \ L) D p := by
    obtain ⟨i,a,t,k⟩ := use ⟨D,h⟩
    obtain ⟨x,b,y,c,n,e⟩ := hit t
    exact ⟨i,a,x,k b,y,k c,n,e⟩
  rcases cap with pairs|⟨u,small⟩
  · exact repeat_all ls two join pairs proper rep
  obtain ⟨f,b,g⟩ := free_class two join u small
  refine Arrows.extend ls proper (f := id) (fun D h => .inl (rep D h)) ⟨f,b,?_⟩
  intro x a y k e
  rcases e with t|⟨n,r|r⟩
  · exact g _ a _ k t
  · exact (n r).elim
  exact (n r.symm).elim

theorem colour_cover (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (R : Row G L → Finset V)
    (row : ∀ d, ∃ i ∈ d.val, R d ⊆ anchors G (S \ L) i)
    (ind : ∀ d, ∀ x ∈ R d, ∀ y ∈ R d, ¬G.Adj x y)
    (cov : Cover G R) : ColOn G S 4 := by
  classical
  have sub (d) : R d ⊆ S \ L := by
    obtain ⟨i,_,k⟩ := row d
    exact k.trans (filter_subset ..)
  exact colour_shared ls two join sub ind (fun d => by
    obtain ⟨i,a,k⟩ := row d
    exact ⟨i,a,d,k⟩) cov

theorem one_short (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (R : Row G L → Finset V)
    (row : ∀ d, ∃ i ∈ d.val, R d ⊆ anchors G (S \ L) i)
    (ind : ∀ d, ∀ x ∈ R d, ∀ y ∈ R d, ¬G.Adj x y)
    (large : ∀ d, 3 ≤ (R d).card)
    (hall : ∀ A : Finset (Row G L), 2 * A.card ≤ (A.biUnion R).card + 1) :
    ColOn G S 4 := by
  have sub (d) : R d ⊆ S \ L := by
    obtain ⟨i,_,k⟩ := row d
    exact k.trans (filter_subset ..)
  exact colour_cover ls two join R row ind (almost sub two join ind large hall)

theorem two_short (m : Core G S) (two : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2)
    (R : Row G (lo G S) → Finset V)
    (row : ∀ d, ∃ i ∈ d.val, R d ⊆ anchors G (hi G S) i)
    (ind : ∀ d, ∀ x ∈ R d, ∀ y ∈ R d, ¬G.Adj x y)
    (large : ∀ d, 3 ≤ (R d).card) :
    ∃ A : Finset (Row G (lo G S)), (A.biUnion R).card + 2 ≤ 2 * A.card := by
  by_contra! fail
  exact m.crit.bad (one_short (L := lo G S) Subset.rfl two
    (fun x a y b z d => m.cluster x y z (high m a) (high m b) (high m d))
    R row ind large (fun A => by have := fail A; omega))

end ThreeEdges.Borrow
