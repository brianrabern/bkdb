import SinkRelay

/-! # A common reference for all witnesses without any supply assumption -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c : V → ℕ}

/-- The number of blanks is minimized over all positions, subject only
to keeping every release coloured. -/
structure FewBlanks (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (B : Finset V) (c : V → ℕ) : Prop where
  sub : B ⊆ fixed G s b
  paint : FourOn G (s b \ B) c
  least : ∀ t, ReflTransGen (P.Move G r K b) s t → ∀ A ⊆ fixed G t b,
    ColOn G (t b \ A) 4 → B.card ≤ A.card

def AllFixed (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (D : Finset V) :=
  P.Trim G r K s b D ∧ ∀ t, ReflTransGen (P.Move G r K b) s t →
    ∀ J W, Witness G (t b) J W → W ∩ fixed G t b ⊆ D

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (cur : (P.chosen G r).current K s)

include m sel sink in
theorem trim_all : ∃ D, P.AllFixed G r K s b D := by
  let D := (fixed G s b).filter fun z => ∃ t, ReflTransGen (P.Move G r K b) s t ∧ Seen G (t b) z
  have inc (t) (p : ReflTransGen (P.Move G r K b) s t) (J W) (j : Witness G (t b) J W) :
      W ∩ fixed G t b ⊆ D := fun z k => mem_filter.mpr
    ⟨(fixed_eq m sel sink p).le (mem_inter.mp k).2,t,p,J,W,j,(mem_inter.mp k).1⟩
  refine ⟨D,⟨filter_subset ..,fun z k => ?_⟩,inc⟩
  obtain ⟨_,t,p,J,W,j,w⟩ := mem_filter.mp k
  exact ⟨t,p,J,W,j,inc t p J W j,w⟩

include m sel cur in
theorem few_blanks : ∃ t B c, ReflTransGen (P.Move G r K b) s t ∧ P.FewBlanks G r K t b B c := by
  have start : ColOn G (s b \ fixed G s b) 4 := by
    by_contra bad
    obtain ⟨W,k,J,l,q,_⟩ := exists_criticalOn bad
    have j : Witness G (s b) J W := ⟨k.trans sdiff_subset,l,q⟩
    obtain ⟨v,h⟩ := q.crit.nonempty
    have r : Release G (s b) v := by_contra fun a =>
      (mem_sdiff.mp (k h)).2 (mem_filter.mpr ⟨j.sub h,a⟩)
    obtain ⟨y,g,_⟩ := touches_fixed m sel cur j h r
    exact (mem_sdiff.mp (k (mem_inter.mp g).1)).2 (mem_inter.mp g).2
  let L := (univ : Finset (Sides V × Finset V)).filter fun q =>
    ReflTransGen (P.Move G r K b) s q.1 ∧ q.2 ⊆ fixed G q.1 b ∧ ColOn G (q.1 b \ q.2) 4
  obtain ⟨⟨t,B⟩,k,minimal⟩ := exists_min_image L (fun q => q.2.card)
    ⟨(s,fixed G s b),mem_filter.mpr ⟨mem_univ _,.refl,Subset.rfl,start⟩⟩
  obtain ⟨_,p,h,c,bd,e⟩ := mem_filter.mp k
  exact ⟨t,B,c,p,h,⟨bd,e⟩,fun u l A g col => minimal (u,A)
    (mem_filter.mpr ⟨mem_univ _,p.trans l,g,col⟩)⟩

omit [DecidableRel G.Adj] in
/-- One vertex per component suffices to hit the entire family. -/
theorem component_cover {L : Finset (Finset V)}
    (sub : ∀ C ∈ L, Component G D C)
    (hit : ∀ J W, Witness G (t b) J W → ∃ C ∈ L, C ⊆ W) :
    ∃ A ⊆ D, ColOn G (t b \ A) 4 ∧ A.card ≤ L.card := by
  by_cases hv : Nonempty V
  swap
  · refine ⟨∅,empty_subset _,⟨fun _ => 0,?_,?_⟩,by simp⟩ <;> intro v <;> exact (hv ⟨v⟩).elim
  choose! f hf using fun C k => (sub C k).nonempty
  refine ⟨L.image f,image_subset_iff.mpr (fun C k => (sub C k).sub (hf _ k)),?_,card_image_le⟩
  by_contra bad
  obtain ⟨W,k,J,l,q,_⟩ := exists_criticalOn bad
  obtain ⟨C,g,w⟩ := hit J W ⟨k.trans sdiff_subset,l,q⟩
  exact (mem_sdiff.mp (k (w (hf _ g)))).2 (mem_image_of_mem f g)

/-- One whole fixed component accounts for one blank. -/
def Charged (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s t : Sides V) (b : Bool) (D B : Finset V)
    (c d : V → ℕ) (p : V → V) (C : Finset V) : Prop :=
  Refuses G (releaseSetAt G t b) D d C ∧
  (∀ v ∈ C, v ∉ P.holes G r K t b ∧ Set.InjOn d ↑(anchors G (releaseSetAt G t b) v) ∧
    degIn G C v = (leftAt G (releaseSetAt G t b) d v).card) ∧
  (¬ Disjoint C B ∨ ∃ v ∈ C, v ∈ P.holes G r K s b ∧
    ∃ x ∈ releaseSetAt G s b, x ∉ t b ∧ p x ∉ s b ∧
      ¬ G.Adj v x ∧ G.Adj v (p x) ∧ c v = c x)

include m sel sink cur
/-- Choose B and c once by few_blanks and D by trim_all. Every
position then has at least |B| distinct, disjoint components, each
meeting an old blank or containing a new monochromatic edge. The same
family hits every critical witness at the target. -/
theorem all_witnesses (h : P.AllFixed G r K s b D) (opt : P.FewBlanks G r K s b B c)
    (path : ReflTransGen (P.Move G r K b) s t) :
    ∃ p d, Carried G s t b c d p ∧ ∃ L : Finset (Finset V), B.card ≤ L.card ∧
      (∀ J W, Witness G (t b) J W → ∃ C ∈ L, C ⊆ W) ∧
      ∀ C ∈ L, P.Charged G r K s t b D B c d p C := by
  have inc : slice G s b (D \ B) ⊆ s b \ B := by
    intro v k
    rcases mem_union.mp k with a|a
    · exact mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,fun l => (mem_sdiff.mp a).2 (opt.sub l)⟩
    exact mem_sdiff.mpr ⟨(mem_filter.mp (h.1.sub (mem_sdiff.mp a).1)).1,(mem_sdiff.mp a).2⟩
  obtain ⟨p,d,car,check⟩ := common_paint m sel sink cur h.1 (c := c) (B := B)
    ⟨fun _ k => opt.paint.bound _ (inc k),fun _ l _ k => opt.paint.valid _ (inc l) _ (inc k)⟩ path
  refine ⟨p,d,car,?_⟩
  let L := D.powerset.filter (P.Charged G r K s t b D B c d p)
  have data (C) (k : C ∈ L) : P.Charged G r K s t b D B c d p C := (mem_filter.mp k).2
  have hit (J W) (j : Witness G (t b) J W) : ∃ C ∈ L, C ⊆ W := by
    obtain ⟨C,l,w⟩ := check J W j (h.2 t path J W j)
    exact ⟨C,mem_filter.mpr ⟨mem_powerset.mpr w.1.comp.sub,w⟩,l⟩
  obtain ⟨A,k,g,l⟩ := component_cover (fun C e => (data C e).1.comp) hit
  exact ⟨L,(opt.least t path A (k.trans (h.1.sub.trans (fixed_eq m sel sink path).ge)) g).trans l,
    hit,data⟩

#print axioms trim_all
#print axioms few_blanks
#print axioms all_witnesses
end ThreeEdges.Support.Policy
