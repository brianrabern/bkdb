import MixedHall
import SwingRows

/-! # A common test for the low components -/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Bits ThreeEdges.Rotate ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {n : ℕ} {H W S L D : Finset V}
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The contacts in U would have to agree if the component were blocked.
Count the incidences with U, including repetitions. -/
def Agree (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (S L D : Finset V) :=
  ∃ U ⊆ S \ L, 2 ≤ U.card ∧ n+2 ≤ ∑ x ∈ U, degIn G D x ∧
    ∀ c : V → ℕ, (∀ x ∈ S \ L, c x < 4) →
      ¬ListCol G D (residual G S L c) → ∀ x ∈ U, ∀ y ∈ U, c x = c y

theorem common_nat (ls : L ⊆ lo G S) (d : Component G L D) {B : Finset V}
    (u : B ⊆ D) (conn : TwoConnOn G B) (pos : B.Nonempty)
    {c : V → ℕ} (k : ∀ x ∈ S \ L, c x < 4)
    (no : ¬ ListCol G D (residual G S L c)) :
    ∃ A, ∀ i ∈ inside G D B, (anchors G (S \ L) i).image c = A ∧
      Set.InjOn c ↑(anchors G (S \ L) i) := by
  let F := residual G S L c
  have enough (w) (a : w ∈ D) : degIn G D w ≤ (F w).card := by
    rw [d.degree a]
    exact residual_degree ls c w (d.sub a)
  obtain ⟨g,r,p⟩ := listCol_sdiff d.conn u pos enough
  have bad : ¬ListCol G B (left G D B F g) := fun m => no (glue r p m)
  obtain ⟨A,h⟩ := lists_equal conn pos (fun w a => card_left u g (enough _ (u a))) bad
  refine ⟨range 4 \ A,fun i m => ?_⟩
  obtain ⟨a,e⟩ := mem_filter.mp m
  have s : F i = A := by simpa [GallaiForest.left,e] using (h _ a).1
  have bound : (anchors G (S \ L) i).image c ⊆ range 4 := image_subset_iff.mpr
    (fun x l => mem_range.mpr (k _ (mem_anchors.mp l).1))
  refine ⟨by rw [← s];exact (Finset.sdiff_sdiff_eq_self bound).symm,?_⟩
  by_contra q
  have extra := residual_surplus (c := c) ls (d.sub (u a)) q
  rw [← d.degree (u a)] at extra
  exact no (listCol_of_surplus d.conn enough (u a) extra)

theorem within (G : SimpleGraph V) [DecidableRel G.Adj] (H W : Finset V) (x : V) (m : ℕ) :
    (∑ e : ↥(oldPairs G H), if e.val ⊆ W then (if x ∈ e.val then m else 0) else 0)
      ≤ m * degIn G W x := by
  classical
  let A := (oldPairs G H).attach.filter fun e => e.val ⊆ W ∧ x ∈ e.val
  have sub : A.image Subtype.val ⊆ (anchors G W x).image (fun y => ({x,y} : Finset V)) := by
    intro Q h
    obtain ⟨e,k,rfl⟩ := mem_image.mp h
    obtain ⟨_,two,cl⟩ := old_iff.mp e.property
    obtain ⟨u,a⟩ := (mem_filter.mp k).2
    obtain ⟨y,b⟩ := card_eq_one.mp (show (e.val.erase x).card = 1 by rw [card_erase_of_mem a,two])
    obtain ⟨ne,v⟩ := mem_erase.mp (b.ge (mem_singleton_self y))
    exact mem_image.mpr ⟨y,mem_anchors.mpr ⟨u v,cl _ a _ v ne.symm⟩,by rw [← b,insert_erase a]⟩
  have count := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ Subtype.val_injective] at count
  simp_rw [← ite_and]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left m count

variable [Fintype V]

theorem mix (ls : L ⊆ lo G S)
    (budget : ∀ x ∈ S \ L, (n+2)*degIn G (S \ L) x + 2*degIn G L x ≤ 4*(n+2))
    (room : ∀ W ⊆ S \ L, W.card = 5 → ∃ x ∈ W, (n+2)*degIn G W x + 2*degIn G L x < 4*(n+2))
    (pieces : ∀ D, Component G L D → Agree n G S L D ∨ Rows n G (S \ L) D) :
    ColOn G S 4 := by
  classical
  let H := S \ L
  let pred := fun d : Row G L => Agree n G S L d.val
  let K := {d : Row G L // pred d}
  let T := {d : Row G L // ¬pred d}
  choose U sub big exits forced using fun e : K => show Agree n G S L e.val.val from e.property
  choose B inD conn v member size dis using fun t : T =>
    (pieces _ t.val.property).resolve_left t.property
  let R := fun t i => anchors G H (v t i)
  let E := ↥(oldPairs G H) ⊕ K
  let P : E → Finset V := Sum.elim Subtype.val U
  let w : E → V → ℕ := Sum.elim (fun e x => if x ∈ e.val then n+2 else 0)
    (fun e x => if x ∈ U e then 2*degIn G e.val.val x else 0)
  have inc (e) : P e ⊆ H := by
    cases e with
    | inl q => exact (old_iff.mp q.property).1
    | inr k => exact sub k
  have large (e) : 2 ≤ (P e).card := by
    cases e with
    | inl q => exact (old_iff.mp q.property).2.1.ge
    | inr k => exact big k
  have pays (e) : 2*(n+2) ≤ ∑ x ∈ P e, w e x := by
    cases e with
    | inl q => simp [P,w,(old_iff.mp q.property).2.1]
    | inr k =>
      simpa [P,w,← sum_filter,← mul_sum] using Nat.mul_le_mul_left 2 (exits k)
  have load (W) (x) :
      Load P w W x + (∑ t : T, ∑ i, if x ∈ R t i then 2 else 0) ≤
      (n+2)*degIn G W x + 2*degIn G L x := by
    have single (e : K) : (if P (.inr e) ⊆ W then w (.inr e) x else 0)
        ≤ 2*degIn G e.val.val x := by simp only [w,Sum.elim_inr];split_ifs <;> omega
    have pair (t : T) : (∑ i, if x ∈ R t i then 2 else 0) ≤ 2*degIn G t.val.val x := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      apply Nat.mul_le_mul_left
      let A := univ.filter fun i => x ∈ R t i
      have one : A.card ≤ 1 := card_le_one.mpr fun i m j l => by
        by_contra ne
        exact Finset.disjoint_left.mp (dis t _ _ ne) (mem_filter.mp m).2 (mem_filter.mp l).2
      rcases A.eq_empty_or_nonempty with e|⟨i,m⟩
      · exact (card_eq_zero.mpr e).le.trans (Nat.zero_le _)
      exact one.trans (degIn_pos_iff.mpr ⟨_,inD t (mem_filter.mp (member t i)).1,
        (mem_anchors.mp (mem_filter.mp m).2).2.symm⟩)
    unfold Load
    rw [Fintype.sum_sum_type,add_assoc]
    refine Nat.add_le_add (within G H W x (n+2)) ?_
    refine (Nat.add_le_add (sum_le_sum (s := univ) fun e _ => single e)
      (sum_le_sum (s := univ) fun t _ => pair t)).trans ?_
    rw [← mul_sum,← mul_sum,← Nat.left_distrib]
    apply Nat.mul_le_mul_left
    have z := Fintype.sum_subtype_add_sum_subtype pred (fun d => degIn G d.val x)
    exact z.le.trans (contact_sum x)
  have cap (x) (a : x ∈ H) : (∑ e, w e x) +
      (∑ t, ∑ i, if x ∈ R t i then 2 else 0) ≤ 4*(n+2) := by
    have h := (load H x).trans (budget x a)
    simpa [Load,inc] using h
  have slack (W) (u : W ⊆ H) (h : W.card = 5) : ∃ x ∈ W, Load P w W x < 4*(n+2) := by
    obtain ⟨x,m,l⟩ := room W u h
    exact ⟨x,m,(Nat.le_add_right _ _).trans_lt ((load W x).trans_lt l)⟩
  obtain ⟨c,bnd,good,flex⟩ := ThreeEdges.Slots.weighted inc large
    (show ∀ t i, R t i ⊆ H from fun _ _ => filter_subset ..) size dis pays cap slack
  have proper (x) (a : x ∈ H) (y) (b : y ∈ H) (g : G.Adj x y) : c x ≠ c y := by
    have mem : ({x,y} : Finset V) ∈ oldPairs G H := by
      refine old_iff.mpr ⟨insert_subset a (singleton_subset_iff.mpr b),card_pair g.ne,?_⟩
      intro i l j m o
      simp only [mem_insert,mem_singleton] at l m
      rcases l with rfl|rfl <;> rcases m with rfl|rfl <;> first | contradiction | exact g | exact g.symm
    obtain ⟨u,l,z,m,ne⟩ := good (.inl ⟨_,mem⟩)
    simp only [P,Sum.elim_inl,mem_insert,mem_singleton] at l m
    intro eq
    apply ne
    rcases l with rfl|rfl <;> rcases m with rfl|rfl <;> first | rfl | exact eq | exact eq.symm
  have finish : ListCol G L (residual G S L c) := by
    apply list_components
    intro D d
    by_contra no
    by_cases a : pred ⟨D,d⟩
    · let e : K := ⟨⟨D,d⟩,a⟩
      obtain ⟨x,l,y,m,ne⟩ := good (.inr e)
      exact ne (forced e c bnd no x l y m)
    let t : T := ⟨⟨D,d⟩,a⟩
    obtain ⟨Y,h⟩ := common_nat ls d (inD t) (conn t)
      ⟨_,(mem_filter.mp (member t 0)).1⟩ bnd no
    exact flex t (fun i => (h _ (member t i)).2)
      (fun i j => (h _ (member t i)).1.trans (h _ (member t j)).1.symm)
  obtain ⟨g,m,p⟩ := glue (fun x a => mem_range.mpr (bnd x a)) proper finish
  exact ⟨g,fun _ a => mem_range.mp (m _ a),p⟩

end ThreeEdges.Slots
