import DirectSame

/-! # XIV §4. Ambient and witness contacts of two contracted displays. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips LowTriangle HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J K : SimpleGraph V}
    [DecidableRel J.Adj] {A B S R L : Finset V} {q y p z a b : V}
    {f : Frame G A q y} {g : Frame G B p z}

structure Wing (f : Frame G A q y) (p : V) : Prop where
  twin : f.Twin
  ext : p ∈ f.E q
  hit : ∀ v ∈ f.B, G.Adj p v

structure Link (J : SimpleGraph V) [DecidableRel J.Adj] (S L : Finset V)
    (f : Frame G A q y) (g : Frame G B p z) : Prop where
  sub : J ≤ G
  fp : Positioned J S f
  gp : Positioned J S g
  fterm : LowTriangle J S A q y
  gterm : LowTriangle J S B p z
  inside : ∀ x ∈ L, x ∈ LowTriangle.rest S A q y ∧ x ∈ LowTriangle.rest S B p z
  clique : CliqueOn J L
  meet : ∀ x ∈ L, (J.Adj q x ∨ J.Adj y x) ∧ (J.Adj p x ∨ J.Adj z x)
  pay : ∀ x ∈ L, 2 ≤ degIn J (tips4 q y p z) x
  left : ∀ x ∈ f.E q, x ∈ lowPart J 4 S → x ∈ L
  right : ∀ x ∈ g.E p, x ∈ lowPart J 4 S → x ∈ L
  apart : Disjoint (display A q y) (display B p z)
  rows : display A q y ⊆ g.base ∧ display B p z ⊆ f.base
  single : ∀ x ∈ L, (J.Adj q x → ¬ J.Adj y x) ∧ (J.Adj p x → ¬ J.Adj z x)
  size : S.card = 13 → L.card = 3

namespace Link
variable (l : Link J S L f g)
include l

theorem flip : Link J S L g f := by
  refine ⟨l.sub,l.gp,l.fp,l.gterm,l.fterm,fun _ i => (l.inside _ i).symm,l.clique,
    fun _ i => (l.meet _ i).symm,?_,l.right,l.left,l.apart.symm,l.rows.symm,
    fun _ i => (l.single _ i).symm,l.size⟩
  intro x i
  rw [show tips4 p z q y = tips4 q y p z from union_comm ..]
  exact l.pay _ i

theorem out (i : a ∈ L) : a ∈ outer f g :=
  mem_inter.mpr ⟨l.fp.away (l.inside _ i).1,l.gp.away (l.inside _ i).2⟩

theorem contact (i : a ∈ L) (h : J.Adj q a) : a ∈ f.E q := by
  rw [l.fp.exterior]
  exact mem_anchors.mpr ⟨(l.inside _ i).1,h⟩

theorem edge (i : a ∈ f.E q) : J.Adj q a := by
  rw [l.fp.exterior] at i
  exact (mem_anchors.mp i).2

theorem other : q ∈ LowTriangle.rest S B p z :=
  mem_sdiff.mpr ⟨l.fterm.hx,disjoint_left.mp l.apart (mem_insert_self ..)⟩

theorem lit (i : a ∈ f.E q) (h : a ≠ p) (k : a ≠ z) : a ∈ outer f g := by
  rw [l.fp.exterior] at i
  obtain ⟨r,e⟩ := mem_anchors.mp i
  have ao : a ∉ B := fun u => l.gp.clean q l.other a u (l.sub e.symm)
  exact mem_inter.mpr ⟨l.fp.away r,l.gp.away
    (mem_sdiff.mpr ⟨(mem_sdiff.mp r).1,by simp [h,k,ao]⟩)⟩

theorem known (h : J.Adj q p) : p ∈ f.E q := by
  rw [l.fp.exterior]
  exact mem_anchors.mpr ⟨l.flip.other,h⟩

theorem moving (h : J.Adj q z) : z ∈ f.E q := by
  rw [l.fp.exterior]
  exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨l.gterm.hy,disjoint_right.mp l.apart
    (mem_insert_of_mem (mem_insert_self ..))⟩,h⟩

theorem demand (d : f.E q ≠ f.E f.w) (i : a ∈ f.E q) (u : a ∈ L)
    (away : ∀ x ∈ f.E f.w, x ∈ g.block → x ∈ B)
    (extra : f.E q ⊆ outer f g ∨ p ∈ f.E q ∨ z ∈ f.E q)
    [DecidableRel G.Adj] (m : Minimum G) : Demand f g a := by
  have le : degIn J (tips4 q y p z) a ≤ degIn G (tips4 q y p z) a :=
    card_le_card fun _ j => mem_anchors.mpr ⟨(mem_anchors.mp j).1,l.sub (mem_anchors.mp j).2⟩
  refine ⟨d,l.fp.left,i,l.out u,(l.pay _ u).trans le,l.fp.clean a (l.inside _ u).1,?_⟩
  by_cases k : f.E f.w ⊆ outer f g
  · exact .inl k
  obtain ⟨x,xw,xo⟩ := not_subset.mp k
  have b : x ∈ B := away x xw (by_contra fun j =>
    xo (mem_inter.mpr ⟨f.ext_base f.other xw,mem_sdiff.mpr ⟨mem_univ _,j⟩⟩))
  have no := (f.exterior m d).2
  refine .inr ⟨extra.resolve_right ?_,x,b,xw⟩
  exact fun h => h.elim (fun t => no _ t _ xw (l.sub (l.gterm.first _ b)))
    (fun t => no _ t _ xw (g.touch _ b))

theorem all_old (n : ¬ J.Adj q p) (k : ¬ J.Adj q z) : f.E q ⊆ outer f g :=
  fun _ i => l.lit i (fun e => n (e ▸ l.edge i)) (fun e => k (e ▸ l.edge i))

theorem some_old (d : f.E q ≠ f.E f.w)
    (i : a ∈ f.E q) (u : a ∈ L)
    (away : ∀ x ∈ f.E f.w, x ∈ g.block → x ∈ B) [DecidableRel G.Adj] (m : Minimum G) :
    Demand f g a := by
  apply l.demand d i u away _ m
  by_cases h : J.Adj q p
  · exact .inr (.inl (l.known h))
  by_cases k : J.Adj q z
  · exact .inr (.inr (l.moving k))
  exact .inl (l.all_old h k)

end Link

variable {Z : Finset V} {t : V → Finset V} {m : V → V}

theorem Joint.link (h : Joint J S Z t m L) (two : Z.card = 2) (sub : J ≤ G)
    (i : q ∈ Z) (j : p ∈ Z) (ne : q ≠ p)
    {f : Frame G (t q) q (m q)} {g : Frame G (t p) p (m p)}
    (fp : Positioned J S f) (gp : Positioned J S g) : Link J S L f g := by
  refine ⟨sub,fp,gp,h.family.terminal _ i,h.family.terminal _ j,
    fun _ k => ⟨h.rest _ i k,h.rest _ j k⟩,h.clique,
    fun _ k => ⟨h.hits _ i _ k,h.hits _ j _ k⟩,fun _ k => h.other i j ne k,?_,?_,
    h.family.disjoint _ i _ j ne,⟨(h.family.apart j i ne).trans gp.away,
      (h.family.apart i j ne.symm).trans fp.away⟩,
    fun _ k => ⟨h.one _ i _ k,h.one _ j _ k⟩,fun n => h.last n two⟩
  · intro x k
    rw [fp.exterior] at k
    exact h.includes _ i _ (mem_anchors.mp k).1 (mem_anchors.mp k).2
  · intro x k
    rw [gp.exterior] at k
    exact h.includes _ j _ (mem_anchors.mp k).1 (mem_anchors.mp k).2

end BK9.V3.Direct
