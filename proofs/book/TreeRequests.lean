import ReverseHall
import AgreeRows
import LowFours

/-! # Local expansion after suppressing low fours

An old edge and a whole tree of fours each make one request. Only
requests meeting the vertices we recolour need to be paid for.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Bits ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {S L D H X : Finset V}
  {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev Request (G : SimpleGraph V) [DecidableRel G.Adj] (H L : Finset V) :=
  ↥(oldPairs G H) ⊕ Row G L

noncomputable def request (G : SimpleGraph V) [DecidableRel G.Adj] (H L : Finset V) :
    Request G H L → Finset V :=
  Sum.elim Subtype.val (fun t => ports G H t.val)

theorem ports_two (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S)
    (d : Component G L D) : 2 ≤ (ports G (S \ L) D).card := by
  have sub : ports G (S \ L) D ⊆ S \ L := filter_subset ..
  have pos : (S \ L).Nonempty := by
    obtain ⟨v,a⟩ := m.crit.crit.nonempty
    obtain ⟨x,h,_⟩ := other m big v
    exact ⟨x,mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun i => (mem_sdiff.mp h).2 (ls i)⟩⟩
  by_contra! small
  obtain ⟨Q,u,s,k⟩ := exists_subsuperset_card_eq sub (by omega : _ ≤ 1) (card_pos.mpr pos)
  obtain ⟨x,rfl⟩ := card_eq_one.mp k
  obtain ⟨xs,xo⟩ := mem_sdiff.mp (s (mem_singleton_self x))
  obtain ⟨y,b,n⟩ := other m big x
  obtain ⟨v,a⟩ := d.nonempty
  have va : v ∈ S.erase x := mem_erase.mpr ⟨fun e => xo (e ▸ d.sub a),low_sub (ls (d.sub a))⟩
  have yb : y ∈ S.erase x := mem_erase.mpr ⟨n,(high m b).1⟩
  have stuck (w) (p : Reach G (S.erase x) v w) : w ∈ D := by
    induction p with
    | refl => exact a
    | @tail l t _ e ih =>
      obtain ⟨ne,h⟩ := mem_erase.mp e.2
      by_cases i : t ∈ L
      · exact d.closed _ ih _ i e.1
      exact (ne (mem_singleton.mp (u (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨h,i⟩,degIn_pos_iff.mpr ⟨l,ih,e.1.symm⟩⟩)))).elim
  exact (mem_sdiff.mp b).2 (ls (d.sub (stuck _ (m.crit.two_connected.2 x xs v va y yb))))

theorem request_free (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S) :
    RigidFree (S \ L) (request G (S \ L) L) := by
  intro W s k
  by_contra! full
  have c : CliqueOn G W := by
    intro x a y b n
    have u := insert_subset a (singleton_subset_iff.mpr b)
    obtain ⟨e,h⟩ := full {x,y} (mem_powersetCard.mpr ⟨u,card_pair n⟩)
    cases e with
    | inl q =>
      have g := (old_iff.mp q.property).2.2
      change q.val = _ at h
      rw [h] at g
      exact g _ (mem_insert_self ..) _ (mem_insert_of_mem (mem_singleton_self _)) n
    | inr t =>
      have cnt := ports_three m ls t.property (le_trans (by omega : 3 ≤ W.card) (card_le_card s))
      change ports G (S \ L) t.val = _ at h
      rw [h,card_pair n] at cnt
      omega
  exact big.ne (k.symm.trans (congrArg card (m.crit.five_eq (s.trans sdiff_subset) k c)))

variable [Fintype V]

def satisfied (G : SimpleGraph V) [DecidableRel G.Adj] (S L : Finset V) :
    Request G (S \ L) L → (V → ℕ) → Prop :=
  Sum.elim (fun e c => ∃ x ∈ e.val, ∃ y ∈ e.val, c x ≠ c y)
    (fun t c => ListCol G t.val (residual G S L c))

theorem no_extension {Y : Finset V} (m : Core G S) (ls : L ⊆ lo G S)
    (sub : Y ⊆ S \ L) (pos : Y.Nonempty)
    (ext : ∀ c : V → ℕ, (∀ x ∈ (S \ L) \ Y, c x < 4) →
      ∃ d : V → ℕ, (∀ x ∈ (S \ L) \ Y, d x = c x) ∧ (∀ x ∈ S \ L, d x < 4) ∧
        ∀ e ∈ touched (request G (S \ L) L) Y, satisfied G S L e d) : False := by
  let H := S \ L
  let P := request G H L
  obtain ⟨v,i⟩ := pos
  have vh := sub i
  obtain ⟨c,k,p⟩ := m.crit.crit.2 v (mem_sdiff.mp vh).1
  have away (x) (a : x ∈ H) (o : x ∉ Y) : x ∈ S.erase v :=
    mem_erase.mpr ⟨fun e => o (e.symm ▸ i),(mem_sdiff.mp a).1⟩
  obtain ⟨d,keep,b,good⟩ := ext c (fun x a =>
    k _ (away x (mem_sdiff.mp a).1 (mem_sdiff.mp a).2))
  have proper (x) (a : x ∈ H) (y) (j : y ∈ H) (g : G.Adj x y) : d x ≠ d y := by
    have mem : ({x,y} : Finset V) ∈ oldPairs G H := by
      refine old_iff.mpr ⟨insert_subset a (singleton_subset_iff.mpr j),card_pair g.ne,?_⟩
      intro l t r f o
      simp only [mem_insert,mem_singleton] at t f
      rcases t with rfl|rfl <;> rcases f with rfl|rfl <;> first | contradiction | exact g | exact g.symm
    let e : Request G H L := .inl ⟨_,mem⟩
    by_cases h : e ∈ touched P Y
    · obtain ⟨r,l,z,n,ne⟩ := show ∃ r ∈ ({x,y} : Finset V), ∃ z ∈ ({x,y} : Finset V), d r ≠ d z from good e h
      change r ∈ ({x,y} : Finset V) at l
      change z ∈ ({x,y} : Finset V) at n
      simp only [mem_insert,mem_singleton] at l n
      intro eq
      apply ne
      rcases l with rfl|rfl <;> rcases n with rfl|rfl <;> first | rfl | exact eq | exact eq.symm
    have ox : x ∉ Y := fun l => h (touches.mpr ⟨x,l,mem_insert_self ..⟩)
    have oy : y ∉ Y := fun l => h (touches.mpr ⟨y,l,mem_insert_of_mem (mem_singleton_self _)⟩)
    rw [keep _ (mem_sdiff.mpr ⟨a,ox⟩),keep _ (mem_sdiff.mpr ⟨j,oy⟩)]
    exact p _ (away _ a ox) _ (away _ j oy) g
  have finish : ListCol G L (residual G S L d) := by
    apply list_components
    intro D t
    let e : Request G H L := .inr ⟨D,t⟩
    by_cases h : e ∈ touched P Y
    · exact good e h
    have inside (x) (a : x ∈ D) : x ∈ S.erase v :=
      mem_erase.mpr ⟨fun l => (mem_sdiff.mp vh).2 (l ▸ t.sub a),low_sub (ls (t.sub a))⟩
    refine ⟨c,fun x a => mem_sdiff.mpr ⟨mem_range.mpr (k _ (inside x a)),?_⟩,
      fun x a y r => p _ (inside x a) _ (inside y r)⟩
    intro hit
    obtain ⟨y,m,eq⟩ := mem_image.mp hit
    obtain ⟨j,g⟩ := mem_anchors.mp m
    have out : y ∉ Y := fun l => h (touches.mpr ⟨y,l,
      mem_filter.mpr ⟨j,degIn_pos_iff.mpr ⟨x,a,g.symm⟩⟩⟩)
    exact p _ (away y j out) _ (inside x a) g.symm ((keep y (mem_sdiff.mpr ⟨j,out⟩)).symm.trans eq)
  obtain ⟨g,r,t⟩ := glue (fun x a => mem_range.mpr (b x a)) proper finish
  exact m.crit.bad ⟨g,fun _ a => mem_range.mp (r _ a),t⟩

theorem tree_expansion (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S)
    (trees : ∀ D, Component G L D → FourTree G D)
    (sub : X ⊆ S \ L) (pos : X.Nonempty) :
    2 * X.card < (touched (request G (S \ L) L) X).card := by
  classical
  let H := S \ L
  let P := request G H L
  have inc (e : Request G H L) : P e ⊆ H := by
    cases e with
    | inl q => exact (old_iff.mp q.property).1
    | inr t => exact filter_subset _ _
  have size (e : Request G H L) : 2 ≤ (P e).card := by
    cases e with
    | inl q => exact (old_iff.mp q.property).2.1.ge
    | inr t => exact ports_two m big ls t.property
  by_contra! few
  obtain ⟨Y,u,i,ext⟩ := extend_requests sub pos few inc size (request_free m big ls)
  apply no_extension m ls (u.trans sub) i
  intro c pre
  obtain ⟨d,keep,bnd,good⟩ := ext c
  have b (x) (a : x ∈ H) : d x < 4 := by
    by_cases o : x ∈ Y
    · exact bnd x o
    rw [keep _ (mem_sdiff.mpr ⟨a,o⟩)]
    exact pre x (mem_sdiff.mpr ⟨a,o⟩)
  refine ⟨d,keep,b,fun e h => ?_⟩
  cases e with
  | inl q => exact good _ h
  | inr t =>
    obtain ⟨x,l,y,r,n⟩ := good _ h
    exact of_not_not fun bad => n (tree_block ls t.property (trees _ t.property) d b bad x l y r)

end ThreeEdges.Slots
