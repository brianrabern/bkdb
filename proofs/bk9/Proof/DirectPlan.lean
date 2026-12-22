import DirectPayment

/-! # XIV §4. Pay the star(s) from the four deleted tips and two centres. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {A B R : Finset V} {q y p z : V} {f : Frame G A q y} {g : Frame G B p z}

namespace Frame
def body (f : Frame G A q y) := (A ∪ f.B) ∪ f.T
theorem split (f : Frame G A q y) : f.block = insert y f.body := by
  unfold block body; rw [union_comm]
theorem tips (f : Frame G A q y) : ({q,y} : Finset V) ⊆ f.block :=
  insert_subset (mem_insert_of_mem (mem_union_left _ f.tip)) (singleton_subset_iff.mpr (mem_insert_self ..))
theorem middle (f : Frame G A q y) : f.T ⊆ f.block :=
  subset_union_left.trans (subset_insert ..)
theorem wings_sub (f : Frame G A q y) : A ∪ f.B ⊆ f.block :=
  subset_union_right.trans (subset_insert ..)
theorem tri (f : Frame G A q y) : A ⊆ f.block := subset_union_left.trans f.wings_sub
theorem wing (f : Frame G A q y) : f.B ⊆ f.block := subset_union_right.trans f.wings_sub
theorem tip_y (f : Frame G A q y) : y ∈ f.block := mem_insert_self ..
theorem wout (f : Frame G A q y) : f.w ∉ ({q,y} : Finset V) := by
  simp [f.ne.symm,show f.w ≠ y from fun e => f.yT (Eq.mp (congrArg (fun t => t ∈ f.T) e) f.other)]

structure Basic (f : Frame G A q y) where
  s : V
  v : V
  hs : s ∈ A
  hv : v ∈ f.B
  miss : ¬ G.Adj s v

def Basic.pair (a : f.Basic) : Finset V := {a.s,a.v}
theorem Basic.ne (a : f.Basic) : a.s ≠ a.v :=
  fun e => disjoint_left.mp f.separate a.hs (e.symm ▸ a.hv)
theorem Basic.wings (a : f.Basic) : a.pair ⊆ A ∪ f.B :=
  insert_subset (mem_union_left _ a.hs) (singleton_subset_iff.mpr (mem_union_right _ a.hv))
theorem Basic.sub (a : f.Basic) : a.pair ⊆ f.block := a.wings.trans f.wings_sub
theorem Basic.smem (a : f.Basic) : a.s ∈ a.pair := mem_insert_self ..
theorem Basic.vmem (a : f.Basic) : a.v ∈ a.pair := by simp [pair]
theorem Basic.single (a : f.Basic) (x) (i : x ∈ A) (j : x ∈ a.pair) : x = a.s :=
  (mem_insert.mp j).resolve_right fun h => disjoint_left.mp f.separate i (mem_singleton.mp h ▸ a.hv)
theorem Basic.noT (a : f.Basic) : Disjoint f.T a.pair := f.apart.mono_right a.wings
theorem Basic.noy (a : f.Basic) : y ∉ a.pair := fun i => f.yout (mem_union_right _ (a.wings i))
end Frame

variable [Fintype V] [DecidableRel G.Adj] {d e : V} {X Y : Finset V}

abbrev outer (f : Frame G A q y) (g : Frame G B p z) := f.base ∩ g.base
abbrev tips4 (q y p z : V) : Finset V := {q,y} ∪ {p,z}

structure Bill (f : Frame G A q y) (g : Frame G B p z) (a : f.Basic)
    (d : V) (X : Finset V) : Prop where
  sub : X ⊆ f.E f.w
  paid : X.card ≤ degIn G (tips4 q y p z) d
  skip : X.Nonempty → d ∉ nb G (outer f g) a.pair
  size : X.card ≤ 2

theorem begin_pair (m : Minimum G) (dis : Disjoint f.block g.block) (a : f.Basic) (b : g.Basic)
    (one : Bill f g a d X) (two : Bill g f b e Y)
    (cl : d = e ∨ G.Adj d e) (ne : d = e → X = ∅ ∨ Y = ∅) :
    ∃ c, Good G c (outer f g ∪ a.pair ∪ b.pair) ∧ Good (addStars G d e X Y) c (outer f g) ∧
      c a.s = c a.v ∧ c b.s = c b.v := by
  classical
  let H := addStars G d e X Y
  let D : Finset V := (if X.Nonempty then {d} else ∅) ∪ (if Y.Nonempty then {e} else ∅)
  have shape : Stars G H D := by
    have k := star_shape (G := G) cl ne one.size two.size
    have sub : D ⊆ ({d,e} : Finset V) := by
      unfold D; split <;> split <;> simp
    have l (x : V) (h : x ∉ D) : (x = d → X = ∅) ∧ (x = e → Y = ∅) := by
      constructor
      · rintro rfl
        by_contra t
        exact h (mem_union_left _ (by rw [ite_eq_left (ne_empty_iff_nonempty.mp t)]; simp))
      · rintro rfl
        by_contra t
        exact h (mem_union_right _ (by rw [ite_eq_left (ne_empty_iff_nonempty.mp t)]; simp))
    refine ⟨(card_le_card sub).trans k.number,fun _ i _ j => k.clique _ (sub i) _ (sub j),?_,?_⟩
    · intro x y h j e'
      obtain ⟨dx,ex⟩ := l _ h
      obtain ⟨dy,ey⟩ := l _ j
      rcases e' with u|⟨_,(⟨r,i⟩|⟨r,i⟩)|(⟨r,i⟩|⟨r,i⟩)⟩
      · exact u
      · simp [dx r] at i
      · simp [dy r] at i
      · simp [ex r] at i
      · simp [ey r] at i
    intro x i
    obtain ⟨A,sz,h⟩ := k.add _ (sub i)
    refine ⟨A,sz,?_⟩
    intro t _ e' o
    by_cases j : t ∈ ({d,e} : Finset V)
    · exact k.clique x (sub i) t j (SimpleGraph.Adj.ne e')
    exact h _ j e' o
  have fa : Disjoint (outer f g) f.block := (disjoint_sdiff.symm).mono_left inter_subset_left
  have gb : Disjoint (outer f g) g.block := (disjoint_sdiff.symm).mono_left inter_subset_right
  have ra : outer f g ∪ b.pair ⊆ f.base :=
    union_subset inter_subset_left (fun _ i => mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp dis (b.sub i)⟩)
  have rb : outer f g ∪ a.pair ⊆ g.base :=
    union_subset inter_subset_right (fun _ i => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp dis (a.sub i)⟩)
  apply shape.double m (fun _ _ h => .inl h) a.ne b.ne a.miss b.miss (dis.mono a.sub b.sub)
    (fa.mono_right a.sub) (gb.mono_right b.sub) (f.left_cost m a.hs ra) (f.right_cost m a.hv ra)
    (g.left_cost m b.hs rb) (g.right_cost m b.hv rb)
  · have ft := f.middle f.other
    have gt := g.middle g.other
    have fw : f.w ∉ tips4 q y p z := fun h => f.wout ((mem_union.mp h).resolve_right
      (fun i => disjoint_left.mp dis ft (g.tips i)))
    have gw : g.w ∉ tips4 q y p z := fun h => g.wout ((mem_union.mp h).resolve_left
      (fun i => disjoint_right.mp dis gt (f.tips i)))
    have eq : tips4 p z q y = tips4 q y p z := union_comm ..
    have le := two.paid
    rw [eq] at le
    have out : Disjoint (outer f g ∪ (a.pair ∪ b.pair))
        (tips4 q y p z ∪ ({f.w} ∪ {g.w})) := by
      have df : Disjoint (outer f g ∪ (a.pair ∪ b.pair)) (insert y f.T) := by
        have i : insert y f.T ⊆ f.block := insert_subset f.tip_y f.middle
        exact disjoint_union_left.mpr ⟨fa.mono_right i,disjoint_union_left.mpr
          ⟨disjoint_insert_right.mpr ⟨a.noy,a.noT.symm⟩,dis.symm.mono b.sub i⟩⟩
      have dg : Disjoint (outer f g ∪ (a.pair ∪ b.pair)) (insert z g.T) := by
        have i : insert z g.T ⊆ g.block := insert_subset g.tip_y g.middle
        exact disjoint_union_left.mpr ⟨gb.mono_right i,disjoint_union_left.mpr
          ⟨dis.mono a.sub i,disjoint_insert_right.mpr ⟨b.noy,b.noT.symm⟩⟩⟩
      exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨df.mono_right (insert_subset (mem_insert_of_mem f.tip) (singleton_subset_iff.mpr (mem_insert_self ..))),dg.mono_right (insert_subset (mem_insert_of_mem g.tip) (singleton_subset_iff.mpr (mem_insert_self ..)))⟩,
        disjoint_union_right.mpr ⟨df.mono_right (by simp [f.other]),dg.mono_right (by simp [g.other])⟩⟩
    exact fun x _ => payment m (fun _ i => (f.ext _ f.other _ (one.sub i)).1)
      (fun _ i => (g.ext _ g.other _ (two.sub i)).1) ne one.paid le
      (fun h => disjoint_left.mp dis ft (h.symm ▸ gt)) fw gw
      (disjoint_union_right.mpr ⟨fa.mono_right a.sub,gb.mono_right b.sub⟩) out x
  · have skip (i : Y.Nonempty) : e ∉ nb G (outer f g) b.pair := by
      rw [show outer f g = outer g f from inter_comm ..]; exact two.skip i
    have split (x) (i : x ∈ D) : (x = d ∧ X.Nonempty) ∨ (x = e ∧ Y.Nonempty) := by
      unfold D at i; split at i <;> split at i <;> simp_all only [mem_union,mem_singleton,
        notMem_empty,or_false,false_or] <;> tauto
    have left (x) (i : x ∈ D) (h : x ∈ nb G (outer f g) a.pair) : x = e ∧ Y.Nonempty :=
      (split x i).resolve_left fun p => one.skip p.2 (p.1 ▸ h)
    have right (x) (i : x ∈ D) (h : x ∈ nb G (outer f g) b.pair) : x = d :=
      ((split x i).resolve_right fun p => skip p.2 (p.1 ▸ h)).1
    exact ⟨(card_le_card (t := {e}) (fun _ i => mem_singleton.mpr
      (left _ (mem_inter.mp i).2 (mem_inter.mp i).1).1)).trans (card_singleton _).le,
      (card_le_card (t := {d}) (fun _ i => mem_singleton.mpr
      (right _ (mem_inter.mp i).2 (mem_inter.mp i).1))).trans (card_singleton _).le,
      fun x i k h => skip (left _ i k).2 ((left _ i k).1 ▸ h)⟩

end BK9.V3.Direct
