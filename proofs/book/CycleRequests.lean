import PartialRows
import TreeCount

/-! # Two requests per low cycle

Assume that no two contacts meet every row of the cycle. The groups
come from one failed colouring. They cover the whole boundary, so
an untouched component can keep its original colouring.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Bits ThreeEdges.Rotate ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {S L D H U : Finset V}
  {G : SimpleGraph V} [DecidableRel G.Adj]

def Wide (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) :=
  (∀ i ∈ D, degIn G D i = 2) ∧
    ∀ X : Finset V, (∀ i ∈ D, ∃ x ∈ X, G.Adj i x ∧ x ∈ H) → 3 ≤ X.card

structure Plan (G : SimpleGraph V) (H U : Finset V)
    (ok : (V → ℕ) → Prop) (F : Bool → Finset V) : Prop where
  cover : ∀ x, x ∈ U ↔ ∃ i, x ∈ F i
  apart : Disjoint (F false) (F true)
  both : ∀ x ∈ F false, ∀ y ∈ F true, Can H x y ok
  one : ∀ Y ⊆ H, ∀ c : V → ℕ, ∀ i, ¬ Live (F (!i)) Y →
    ∀ x ∈ F i, Single G H Y c x ok

theorem cycle_plan (m : Core G S) (ls : L ⊆ lo G S) (d : Component G L D)
    (wide : Wide G (S \ L) D) :
    ∃ F, Plan G (S \ L) (ports G (S \ L) D)
      (fun c => ListCol G D (residual G S L c)) F := by
  let H := S \ L
  let R := anchors G H
  let U := ports G H D
  let ok := fun c => ListCol G D (residual G S L c)
  have eq (x) : x ∈ U ↔ ∃ i ∈ D, x ∈ R i := by
    constructor
    · intro a
      obtain ⟨l,r⟩ := mem_filter.mp a
      obtain ⟨i,h,e⟩ := degIn_pos_iff.mp r
      exact ⟨i,h,mem_anchors.mpr ⟨l,e.symm⟩⟩
    rintro ⟨i,h,p⟩
    obtain ⟨l,r⟩ := mem_anchors.mp p
    exact mem_filter.mpr ⟨l,degIn_pos_iff.mpr ⟨i,h,r.symm⟩⟩
  have conn := two_regular d.conn wide.1
  have h : D ⊆ inside G D D := fun i a => mem_filter.mpr ⟨a,by simp [anchors]⟩
  have two (i) (a : i ∈ D) : (R i).card = 2 := by
    change degIn G (S \ L) i = 2
    have t := degrees ls i
    rw [← d.degree a,wide.1 i a,(mem_filter.mp (ls (d.sub a))).2] at t
    omega
  have blocked (c : V → ℕ) (k : ∀ x ∈ H, c x < 4) (bad : ¬ok c) :
      ∃ M : Finset ℕ, M.card = 2 ∧ (∀ z ∈ U, c z ∈ M) ∧
        ∀ i ∈ D, Set.InjOn c ↑(R i) := by
    obtain ⟨M,q⟩ := common_nat ls d Subset.rfl conn d.nonempty k bad
    obtain ⟨j,p⟩ := d.nonempty
    refine ⟨M,?_,?_,fun i a => (q i (h a)).2⟩
    · rw [← (q j (h p)).1,card_image_of_injOn (q j (h p)).2]
      exact two j p
    intro z a
    obtain ⟨i,b,t⟩ := (eq z).mp a
    rw [← (q i (h b)).1]
    exact mem_image_of_mem c t
  obtain ⟨v,a⟩ := d.nonempty
  obtain ⟨c,k,p⟩ := m.crit.crit.2 v (low_sub (ls (d.sub a)))
  have ext (x) (u : x ∈ S \ D) : x ∈ S.erase v :=
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp u).2 (e.symm ▸ a),(mem_sdiff.mp u).1⟩
  have col : FourOn G (S \ D) c :=
    ⟨fun x s => k x (ext _ s),fun x s y t => p x (ext _ s) y (ext _ t)⟩
  obtain ⟨M,size,pal⟩ := m.crit.cycle_contacts (d.sub.trans ls) conn d.nonempty wide.1 col
  have same (i) (b : i ∈ D) : R i = anchors G (S \ D) i := by
    ext x
    rw [show R i = anchors G (S \ L) i from rfl,mem_anchors,mem_anchors,mem_sdiff,mem_sdiff]
    exact ⟨fun u => ⟨⟨u.1.1,fun t => u.1.2 (d.sub t)⟩,u.2⟩,
      fun u => ⟨⟨u.1.1,fun t => u.1.2 (d.closed _ b _ t u.2)⟩,u.2⟩⟩
  obtain ⟨r,s,n,l⟩ := card_eq_two.mp size
  let colour := fun i : Bool => if i then s else r
  let F := fun i => U.filter fun x => c x = colour i
  have seen (i) (b : i ∈ D) : (R i).image c = {r,s} := by rw [same i b,pal i b,l]
  have each (i) (b : i ∈ D) (j) : ∃ x ∈ F j, x ∈ R i := by
    have e : colour j ∈ (R i).image c := by rw [seen i b];cases j <;> simp [colour]
    obtain ⟨x,t,u⟩ := mem_image.mp e
    exact ⟨x,mem_filter.mpr ⟨(eq _).mpr ⟨i,b,t⟩,u⟩,t⟩
  have sub (j) : F j ⊆ U := filter_subset ..
  have inc (j) : F j ⊆ H := (sub j).trans (filter_subset ..)
  have sep : Disjoint (F false) (F true) :=
    Finset.disjoint_left.mpr fun _ i j => n ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2)
  refine ⟨F,?_,sep,?_,?_⟩
  · intro x
    refine ⟨fun u => ?_,fun ⟨j,t⟩ => sub j t⟩
    obtain ⟨i,b,t⟩ := (eq x).mp u
    have q := mem_image_of_mem c t
    rw [seen i b] at q
    rcases mem_insert.mp q with q|q
    · exact ⟨false,mem_filter.mpr ⟨u,q⟩⟩
    exact ⟨true,mem_filter.mpr ⟨u,mem_singleton.mp q⟩⟩
  · intro x hx y hy
    have ne : x ≠ y := fun e => Finset.disjoint_left.mp sep hx (e.symm ▸ hy)
    apply row_can ls d Subset.rfl conn d.nonempty h two x y
      (mem_biUnion.mpr ((eq _).mp (sub _ hx))) (mem_biUnion.mpr ((eq _).mp (sub _ hy))) ne
    intro _ _ _ _
    by_contra! all
    have u := wide.2 {x,y} (by
      intro i b
      rcases em (x ∈ R i) with t|t
      · exact ⟨_,mem_insert_self ..,(mem_anchors.mp t).2,(mem_anchors.mp t).1⟩
      have z := all i b t
      exact ⟨_,mem_insert_of_mem (mem_singleton_self _),(mem_anchors.mp z).2,(mem_anchors.mp z).1⟩)
    rw [card_pair ne] at u
    omega
  intro Y _ c₀ j off x hx
  have dis : Disjoint (F j) (F (!j)) := by cases j;exact sep;exact sep.symm
  have big : 3 ≤ (F j).card := by
    apply wide.2
    intro i b
    obtain ⟨z,t,u⟩ := each i b j
    exact ⟨z,t,(mem_anchors.mp u).2,(mem_anchors.mp u).1⟩
  apply one_side (inc j) (inc (!j)) dis big off _ _ c₀ x hx
  · intro g b no
    obtain ⟨N,sz,u,_⟩ := blocked g b no
    exact ⟨N,sz,fun _ t => u _ (sub _ t),fun _ t => u _ (sub _ t)⟩
  intro w t
  obtain ⟨i,b,rw⟩ := (eq w).mp (sub j t)
  obtain ⟨z,u,rz⟩ := each i b (!j)
  refine ⟨z,u,fun g k' no e => ?_⟩
  obtain ⟨_,_,_,uniq⟩ := blocked g k' no
  exact Finset.disjoint_left.mp dis t ((uniq i b rw rz e).symm ▸ u)

end ThreeEdges.Slots
