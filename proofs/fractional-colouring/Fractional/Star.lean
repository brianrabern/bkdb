import Fractional.Classes

/-!
# A dominated constellation from a missing independent transversal

Maintain independent centres X and the set Y of their neighbours in a
partial transversal missing the root class. Require Y to be minimal by
inclusion over all such transversals. Given an undominated vertex x of
the root or a class meeting Y, minimize the number of blockers after
inserting x while keeping Y fixed on the old centres. The new blockers
are nonempty by an exchange, and remain inclusion-minimal even when
the old centres are allowed to change their sets of neighbours.
-/

open Finset

namespace FractionalNine.IT
namespace Constellation

variable {ι V : Type} [Fintype V] [DecidableEq ι] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {J : Finset ι} {C : ι → Finset V}
    {i j : ι} {X Y Z T : Finset V} {x y : V}

def Separate (I : Finset ι) (C : ι → Finset V) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j)

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq ι] in
lemma ind_extend (hi : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b)
    (hn : ∀ a ∈ T, ¬ G.Adj x a) :
    ∀ a ∈ insert x T, ∀ b ∈ insert x T, ¬ G.Adj a b := by
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl|h <;> rcases mem_insert.mp hb with rfl|h'
  · exact e.ne rfl
  · exact hn _ h' e
  · exact hn _ h e.symm
  · exact hi _ h _ h' e

omit [Fintype V] in
lemma root_disjoint (hd : Separate (insert i J) C) (hi : i ∉ J)
    (hs : Y ⊆ J.biUnion C) : Disjoint Y (C i) := by
  refine Disjoint.mono_left hs ((disjoint_biUnion_left J C (C i)).mpr ?_)
  intro j hj
  exact hd j (mem_insert_of_mem hj) i (mem_insert_self ..) (fun h => hi (h ▸ hj))

omit [Fintype V] [DecidableRel G.Adj] in
lemma root_extend (hd : Separate (insert i J) C) (hi : i ∉ J) (ht : IsIT G J C T)
    (hx : x ∈ C i) (hn : ∀ a ∈ T, ¬ G.Adj x a) :
    IsIT G (insert i J) C (insert x T) := by
  refine ⟨?_,ind_extend ht.2.1 hn,?_⟩
  · rw [biUnion_insert]
    exact insert_subset (mem_union_left _ hx) (ht.1.trans subset_union_right)
  intro j hj
  rcases mem_insert.mp hj with rfl|h
  · rw [insert_inter_of_mem hx,disjoint_iff_inter_eq_empty.mp (root_disjoint hd hi ht.1)]
    simp
  · have hxj := disjoint_left.mp (hd i (mem_insert_self ..) j hj (fun he => hi (he ▸ h))) hx
    rw [insert_inter_of_notMem hxj,ht.2.2 j h]

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq ι] in
lemma replace (hd : Separate J C) (hj : j ∈ J) (ht : IsIT G J C T)
    (hx : x ∈ C j) (hy : y ∈ T ∩ C j) (hn : ∀ a ∈ T, ¬ G.Adj x a) :
    IsIT G J C (insert x (T.erase y)) := by
  refine ⟨insert_subset (mem_biUnion.mpr ⟨j,hj,hx⟩) ((erase_subset ..).trans ht.1),
    ind_extend (fun a ha b hb => ht.2.1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      (fun a ha => hn a (mem_of_mem_erase ha)),?_⟩
  intro l hl
  by_cases he : j = l
  · subst l
    have heq : T ∩ C j = {y} :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hy)
        (by rw [ht.2.2 j hj,card_singleton]) |>.symm
    rw [insert_inter_of_mem hx,erase_inter,heq]
    simp
  have hdis := disjoint_left.mp (hd j hj l hl he)
  rw [insert_inter_of_notMem (hdis hx),erase_inter,erase_eq_of_notMem,ht.2.2 l hl]
  exact fun h => hdis (mem_inter.mp hy).2 (mem_inter.mp h).2

def blockers (G : SimpleGraph V) [DecidableRel G.Adj] (X T : Finset V) :=
  T.filter (fun y => ∃ x ∈ X, G.Adj x y)

def represented (J : Finset ι) (C : ι → Finset V) (Y : Finset V) :=
  J.filter (fun j => (Y ∩ C j).Nonempty)

def region (J : Finset ι) (C : ι → Finset V) (i : ι) (Y : Finset V) :=
  (insert i (represented J C Y)).biUnion C

omit [Fintype V] [DecidableEq ι] [DecidableEq V] in
@[simp] theorem mem_blockers {v : V} : v ∈ blockers G X T ↔ v ∈ T ∧ ∃ x ∈ X, G.Adj x v :=
  mem_filter

omit [Fintype V] in
theorem region_mono (h : Y ⊆ Z) : region J C i Y ⊆ region J C i Z := by
  apply biUnion_subset_biUnion_of_subset_left
  apply insert_subset_insert
  intro j hj
  obtain ⟨hj',u,hu⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj',u,inter_subset_inter h Subset.rfl hu⟩

structure Trap (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset ι)
    (C : ι → Finset V) (i : ι) (X Y : Finset V) : Prop where
  sub : X ⊆ region J C i Y
  size : X.card ≤ Y.card
  single : ∀ y ∈ Y, ∀ a ∈ X, ∀ b ∈ X, G.Adj a y → G.Adj b y → a = b
  witness : ∃ T, IsIT G J C T ∧ blockers G X T = Y
  least : ∀ T, IsIT G J C T → blockers G X T ⊆ Y → Y ⊆ blockers G X T

omit [Fintype V] [DecidableEq ι] in
theorem old_sub (x : V) : blockers G X T ⊆ blockers G (insert x X) T := by
  intro v hv
  obtain ⟨h,a,ha,he⟩ := mem_blockers.mp hv
  exact mem_blockers.mpr ⟨h,a,mem_insert_of_mem ha,he⟩

omit [Fintype V] in
theorem Trap.forced (h : Trap G J C i X Y) (hi : i ∉ J)
    (hd : Separate (insert i J) C) (hno : ¬ ∃ R, IsIT G (insert i J) C R)
    (hx : x ∈ region J C i Y) (hn : ∀ a ∈ X ∪ Y, ¬ G.Adj x a)
    (ht : IsIT G J C T) (he : blockers G X T = Y) :
    ∃ a ∈ T, G.Adj x a := by
  by_contra! free
  obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
  rcases mem_insert.mp hj with rfl|hm
  · exact hno ⟨_,root_extend hd hi ht hxj free⟩
  obtain ⟨hj',y,hy⟩ := mem_filter.mp hm
  obtain ⟨hyY,hyj⟩ := mem_inter.mp hy
  obtain ⟨hyT,z,hz,ez⟩ := mem_blockers.mp (show y ∈ blockers G X T by rwa [he])
  have hd' : Separate J C := fun a ha b hb => hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
  have ht' := replace hd' hj' ht hxj (mem_inter.mpr ⟨hyT,hyj⟩) free
  have hs : blockers G X (insert x (T.erase y)) ⊆ Y := by
    intro a ha
    obtain ⟨h₁,b,hb,e⟩ := mem_blockers.mp ha
    rcases mem_insert.mp h₁ with rfl|h'
    · exact (hn b (mem_union_left _ hb) e.symm).elim
    rw [← he]
    exact mem_blockers.mpr ⟨mem_of_mem_erase h',b,hb,e⟩
  have hh := (mem_blockers.mp (h.least _ ht' hs hyY)).1
  rcases mem_insert.mp hh with rfl|h'
  · exact hn z (mem_union_left _ hz) ez.symm
  · exact notMem_erase _ _ h'

theorem Trap.augment (h : Trap G J C i X Y) (hi : i ∉ J)
    (hd : Separate (insert i J) C) (hno : ¬ ∃ R, IsIT G (insert i J) C R)
    (hx : x ∈ region J C i Y) (hn : ∀ a ∈ X ∪ Y, ¬ G.Adj x a) :
    ∃ Z, Trap G J C i (insert x X) Z ∧ Y.card < Z.card := by
  classical
  let F := univ.filter (fun T => IsIT G J C T ∧ blockers G X T = Y)
  have hF : F.Nonempty := by
    obtain ⟨T,ht⟩ := h.witness
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  obtain ⟨T,ht,hmin⟩ := F.exists_min_image (fun R => (blockers G (insert x X) R).card) hF
  obtain ⟨hT,he⟩ := (mem_filter.mp ht).2
  let Z := blockers G (insert x X) T
  have hs : Y ⊆ Z := by rw [← he]; exact old_sub x
  have old (y) (hy : y ∈ Z) : y ∈ Y ↔ ∃ a ∈ X, G.Adj a y := by
    rw [← he,mem_blockers]
    exact and_iff_right (mem_blockers.mp hy).1
  have grow : Y.card < Z.card := by
    obtain ⟨a,ha,e⟩ := h.forced hi hd hno hx hn hT he
    have haz : a ∈ Z := mem_blockers.mpr ⟨ha,x,mem_insert_self ..,e⟩
    apply card_lt_card
    exact ⟨hs,fun hz => hn a (mem_union_right _ (hz haz)) e⟩
  refine ⟨Z,⟨(insert_subset hx h.sub).trans (region_mono hs),
    (card_insert_le ..).trans ((Nat.succ_le_succ h.size).trans grow),
    ?_,⟨T,hT,rfl⟩,?_⟩,grow⟩
  · intro y hy a ha b hb ea eb
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · rfl
    · exact (hn y (mem_union_right _ ((old y hy).mpr ⟨b,hb',eb⟩)) ea).elim
    · exact (hn y (mem_union_right _ ((old y hy).mpr ⟨a,ha',ea⟩)) eb).elim
    · exact h.single y ((old y hy).mpr ⟨a,ha',ea⟩) a ha' b hb' ea eb
  intro R hR hsub
  have hprev : blockers G X R ⊆ Y := by
    intro y hy
    exact (old y (hsub (old_sub x hy))).mpr (mem_blockers.mp hy).2
  have heq := Subset.antisymm hprev (h.least R hR hprev)
  exact (eq_of_subset_of_card_le hsub (hmin R (mem_filter.mpr ⟨mem_univ _,hR,heq⟩))).symm.subset

/-- Every undominated vertex would increase the number of leaves. -/
theorem maximal (hi : i ∉ J) (hd : Separate (insert i J) C)
    (hno : ¬ ∃ R, IsIT G (insert i J) C R) (hyes : ∃ R, IsIT G J C R) :
    ∃ X Y, Trap G J C i X Y ∧ ∀ x ∈ region J C i Y, ∃ a ∈ X ∪ Y, G.Adj x a := by
  classical
  let F := univ.filter (fun t : Finset V × Finset V => Trap G J C i t.1 t.2)
  obtain ⟨T,hT⟩ := hyes
  have h0 : Trap G J C i ∅ ∅ :=
    ⟨empty_subset _,le_rfl,by simp,⟨T,hT,by ext; simp⟩,fun _ _ _ => empty_subset _⟩
  obtain ⟨⟨X,Y⟩,ht,hm⟩ := F.exists_max_image (fun t => t.2.card)
    ⟨(∅,∅),mem_filter.mpr ⟨mem_univ _,h0⟩⟩
  have h : Trap G J C i X Y := (mem_filter.mp ht).2
  refine ⟨X,Y,h,fun x hx => ?_⟩
  by_contra! hn
  obtain ⟨Z,hz,hg⟩ := h.augment hi hd hno hx hn
  exact hg.not_ge (hm (insert x X,Z) (mem_filter.mpr ⟨mem_univ _,hz⟩))

theorem obstruction (hi : i ∉ J) (hd : Separate (insert i J) C)
    (hno : ¬ ∃ R, IsIT G (insert i J) C R) (hyes : ∃ R, IsIT G J C R) :
    Stars G (insert i J) C := by
  obtain ⟨X,Y,h,hdm⟩ := maximal hi hd hno hyes
  obtain ⟨T,ht,he⟩ := h.witness
  have hyT : Y ⊆ T := by rw [← he]; exact filter_subset _ _
  have hyJ := hyT.trans ht.1
  have thin : ∀ j ∈ J, (Y ∩ C j).card ≤ 1 := fun j hj =>
    (card_le_card (inter_subset_inter hyT Subset.rfl)).trans_eq (ht.2.2 j hj)
  have hs : represented J C Y ⊆ J := filter_subset _ _
  have ins : Y ⊆ (represented J C Y).biUnion (fun j => Y ∩ C j) := by
    intro y hy
    obtain ⟨j,hj,hyj⟩ := mem_biUnion.mp (hyJ hy)
    have hm := mem_inter.mpr ⟨hy,hyj⟩
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,y,hm⟩,hm⟩
  have hy : Y ⊆ region J C i Y := by
    intro y h
    obtain ⟨j,hj,hyj⟩ := mem_biUnion.mp (ins h)
    exact mem_biUnion.mpr ⟨j,mem_insert_of_mem hj,(mem_inter.mp hyj).2⟩
  have hind : ∀ y ∈ Y, ∀ z ∈ Y, ¬ G.Adj y z := fun y a z b => ht.2.1 y (hyT a) z (hyT b)
  refine ⟨insert i (represented J C Y),X ∪ Y,Y,insert_subset_insert i hs,
    union_subset h.sub hy,subset_union_right,?_,?_,hdm,?_,hind,?_⟩
  · exact (card_union_le _ _).trans (by have := h.size; omega)
  · have hle := (card_le_card ins).trans (card_biUnion_le_card_mul _ _ 1
      (fun j hj => thin j (hs hj)))
    rw [card_insert_of_notMem (fun h => hi (hs h))]
    omega
  · intro y hy
    obtain ⟨_,a,ha,ea⟩ := mem_blockers.mp (show y ∈ blockers G X T by rwa [he])
    refine card_eq_one.mpr ⟨a,?_⟩
    ext b
    rw [mem_inter,G.mem_neighborFinset,mem_union,mem_singleton]
    constructor
    · rintro ⟨e,hb|hb⟩
      · exact h.single y hy b hb a ha e.symm ea
      · exact (hind y hy b hb e).elim
    · rintro rfl
      exact ⟨ea.symm,.inl ha⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · rw [disjoint_iff_inter_eq_empty.mp (root_disjoint hd hi hyJ)]
      simp
    · exact thin j h'

theorem solve (I : Finset ι) (hd : Separate I C) :
    (∃ T, IsIT G I C T) ∨ Stars G I C := by
  induction I using Finset.induction_on with
  | empty => exact .inl ⟨∅,by simp [IsIT]⟩
  | @insert i J hi ih =>
    by_cases h : ∃ T, IsIT G (insert i J) C T
    · exact .inl h
    right
    rcases ih (fun j hj l hl => hd j (mem_insert_of_mem hj) l (mem_insert_of_mem hl)) with ht|ho
    · exact obstruction hi hd h ht
    obtain ⟨B,D,Y,hB,hD,hY,hs,hn,hdom,hleaf,hind,hthin⟩ := ho
    refine ⟨B,D,Y,hB.trans (subset_insert ..),hD,hY,hs,hn,hdom,hleaf,hind,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj'
    · have hsub := hY.trans (hD.trans (biUnion_subset_biUnion_of_subset_left C hB))
      rw [disjoint_iff_inter_eq_empty.mp (root_disjoint hd hi hsub)]
      simp
    · exact hthin j hj'

end Constellation

/-- Haxell's constellation alternative. The proof also works when classes
can be empty or contain internal edges. -/
theorem starLemma {ι V : Type} [Fintype V] [DecidableEq ι] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset ι) : StarLemma G I :=
  fun _ _ hd _ => Constellation.solve I hd

end FractionalNine.IT
