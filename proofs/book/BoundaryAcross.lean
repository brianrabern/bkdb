import BoundaryTwoPairs

/-! # Change just one of the two arrivals at the end -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection ThreeEdges.Cut
variable {I J W : Finset V}

variable {M : V → Finset V} {X : Finset V}

theorem across (t : TrialsAt G H P T X M c)
    (mates : ∀ i ∈ T, ∃ k ∈ T, G.Adj i k)
    (dis : Disjoint I J) (cover : T = I ∪ J) (left : I.card = 2) (right : J.card = 2) :
    ∃ y ∈ I, ∃ d, c y ≠ d y ∧ (∀ z ∈ I, z ≠ y → d z = c z) ∧
      (∀ z ∉ T, d z = c z) ∧ ListCol G P (palette G H d) ∧
      ∀ x ∈ X, FourOn G (M x) d := by
  obtain ⟨a,k,g,o⟩ := t.common mates
  subst T
  by_cases edge : ∃ y ∈ I, ∃ z ∈ J, G.Adj y z
  · obtain ⟨y,i,z,j,e⟩ := edge
    have l := mem_union_left J i
    have r := mem_union_right I j
    have n := t.col.valid _ (t.sub l) _ (t.sub r) e
    have fix (u) (b : u ≠ y) (h : u ≠ z) : (c ∘ Equiv.swap y z) u = c u := by
      rw [comp_apply,Equiv.swap_apply_of_ne_of_ne b h]
    refine ⟨y,i,c ∘ Equiv.swap y z,by simpa using n,
      fun u m h => fix _ h (fun eq => disjoint_left.mp dis m (eq ▸ j)),
      fun u m => fix _ (by rintro rfl; contradiction) (by rintro rfl; contradiction),?_,
      fun x h => t.swap_ok h l r e⟩
    apply g
    · intro u m
      by_cases a : u = y
      · subst u; simpa using t.col.bound _ (t.sub r)
      by_cases b : u = z
      · subst u; simpa using t.col.bound _ (t.sub l)
      rw [fix u a b]; exact t.col.bound _ m
    intro u _
    by_cases b : u = y
    · subst u; simp [(o _ l).1,(o _ r).1]
    by_cases h : u = z
    · subst u; simp [(o _ l).1,(o _ r).1]
    rw [fix u b h]
  push Not at edge
  have injI : Set.InjOn c ↑I := by
    intro u m v n h
    by_contra ne
    have eq : I = {u,v} := eq_of_subset_of_card_le
      (insert_subset m (singleton_subset_iff.mpr n)) (by rw [left,card_pair ne])
      |>.symm
    obtain ⟨w,r,e⟩ := mates u (mem_union_left _ m)
    have a := (mem_union.mp r).resolve_right (fun p => edge u m _ p e)
    rw [eq,mem_insert,mem_singleton] at a
    exact t.col.valid _ (t.sub (mem_union_left _ m)) _ (t.sub r) e (by rcases a with rfl|rfl <;> trivial)
  have injJ : Set.InjOn c ↑J := by
    intro u m v n h
    by_contra ne
    have eq : J = {u,v} := (eq_of_subset_of_card_le
      (insert_subset m (singleton_subset_iff.mpr n)) (by rw [right,card_pair ne])).symm
    obtain ⟨w,r,e⟩ := mates u (mem_union_right _ m)
    have p := (mem_union.mp r).resolve_left (fun p => edge _ p u m e.symm)
    rw [eq,mem_insert,mem_singleton] at p
    exact t.col.valid _ (t.sub (mem_union_right _ m)) _ (t.sub r) e (by rcases p with rfl|rfl <;> trivial)
  have hit : ¬Disjoint (I.image c) (J.image c) := by
    intro b
    have sub : I.image c ∪ J.image c ⊆ (range 4).erase a := by
      rw [← image_union]
      exact image_subset_iff.mpr fun _ m => mem_erase.mpr ⟨(o _ m).1,mem_range.mpr (t.col.bound _ (t.sub m))⟩
    have h := card_le_card sub
    rw [card_union_of_disjoint b,card_image_iff.mpr injI,card_image_iff.mpr injJ,
      left,right,card_erase_of_mem (mem_range.mpr k),card_range] at h
    contradiction
  obtain ⟨_,l,r⟩ := not_disjoint_iff.mp hit
  obtain ⟨y,i,rfl⟩ := mem_image.mp l
  obtain ⟨z,j,n⟩ := mem_image.mp r
  have ne : y ≠ z := fun eq => disjoint_left.mp dis i (eq ▸ j)
  have u := mem_union_left J i
  have v := mem_union_right I j
  have sub : ({y,z} : Finset V) ⊆ I ∪ J := insert_subset u (singleton_subset_iff.mpr v)
  refine ⟨y,i,together {y,z} c (fun _ => a),by simpa [together] using (o _ u).1,?_,
    fun w m => ite_eq_right (fun h => m (sub h)),
    same_swap t.piece t.col.bound t.sol (t.sub u) ne n.symm k (o _ u).2.1 (o _ v).2.1,?_⟩
  · intro w m b
    exact ite_eq_right (fun h => disjoint_left.mp dis m (((mem_insert.mp h).resolve_left b |> mem_singleton.mp) ▸ j))
  intro x m
  apply independent_moves (sub.trans (t.keep _ m)) _ (t.proper _ m) (fun w l => (o w (sub l)).2.2 x m)
  simp only [mem_insert,mem_singleton]
  intro p h q s
  have e := edge y i z j
  rcases h with rfl|rfl <;> rcases s with rfl|rfl <;>
    first | exact fun a => a.ne rfl | exact e | exact fun a => e a.symm

#print axioms across
end ReturnTree
end ThreeEdges.Boundary
