import Thirds

/-! # Mark one end of each overloaded high edge

Mark x for three incidences on even splits untouched by the old marks.
Recolour in the order of marking. At the instant x changes, all these
requests become safe and at most one other request needs attention.
A later change may affect them, but it obeys the very same rule.
-/
namespace ThreeEdges.Forest
open Finset ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {A : Finset T} {P : Finset (Finset V)}
  {U : T → Bag V} {b : V → Bool} {Q M : Finset V} {x : V}

noncomputable def pending (U : T → Bag V) (A : Finset T) (b : V → Bool) (M : Finset V) :=
  (even U A b).filter fun t => Disjoint (U t).s M

structure Marked (U : T → Bag V) (A : Finset T) (P : Finset (Finset V))
    (b : V → Bool) (M : Finset V) : Prop where
  alone : ∀ Q ∈ P, ∀ x ∈ Q, x ∈ M → ∀ y ∈ Q, x ≠ y → y ∉ M ∧ b x = b y
  restore : ∀ f : V → Bool, ∃ c : V → Colour,
    (∀ x ∉ M, c x = (b x,f x)) ∧ (∀ x ∈ M, (c x).1 = !b x) ∧
    ∀ t ∈ A, ¬Disjoint (U t).s M → Safe (U t) c

theorem Marked.add (m : Marked U A P b M) (g : Data U A P) (q : Q ∈ P)
    (two : Q.card = 2) (free : Disjoint Q M) (same : ¬Split Q b)
    (a : x ∈ Q) (heavy : 3 ≤ load U (pending U A b M) x) :
    Marked U A P b (insert x M) := by
  classical
  have out : x ∉ M := Finset.disjoint_left.mp free a
  have where_x (W) (w : W ∈ P) (u : x ∈ W) : W = Q := by
    by_contra n
    exact Finset.disjoint_left.mp (g.dis w q n) u a
  constructor
  · intro W w y i k z h ne
    rcases mem_insert.mp k with rfl|r
    · have t := where_x W w i
      exact ⟨fun l => Finset.disjoint_left.mp free (t ▸ h) ((mem_insert.mp l).resolve_left ne.symm),
        of_not_not fun n => same ⟨_,a,z,t ▸ h,n⟩⟩
    obtain ⟨o,e⟩ := m.alone W w y i r z h ne
    refine ⟨fun l => ?_,e⟩
    have v := (mem_insert.mp l).resolve_right o
    exact Finset.disjoint_left.mp free ((where_x W w (v ▸ h)) ▸ i) r
  intro f
  obtain ⟨c,old,k,done⟩ := m.restore f
  let B := A.filter fun t => x ∈ (U t).s
  let C := (pending U A b M).filter fun t => x ∈ (U t).s
  have sub : C ⊆ B := filter_subset_filter _ ((filter_subset ..).trans (filter_subset ..))
  have small : (B \ C).card ≤ 1 := by
    have l := g.edge Q q two x a
    have bound : (B \ C).card ≤ ∑ t ∈ B \ C, (U t).w x := by
      simpa using sum_le_sum (s := B \ C) (fun t h =>
        show 1 ≤ (U t).w x from ((U t).pos x).mp (mem_filter.mp (mem_sdiff.mp h).1).2)
    have sum := sum_sdiff sub (f := fun t => (U t).w x)
    have eq (D : Finset T) :
        ∑ t ∈ D.filter (fun t => x ∈ (U t).s), (U t).w x = load U D x := by
      exact sum_subset (filter_subset ..) fun t a n => Nat.eq_zero_of_le_zero
        (not_lt.mp fun m => n (mem_filter.mpr ⟨a,((U t).pos x).mpr m⟩))
    have pc : (∑ t ∈ C, (U t).w x) = load U (pending U A b M) x := eq _
    have pb : (∑ t ∈ B, (U t).w x) = load U A x := eq _
    omega
  have pick : ∃ j, ∀ t ∈ B \ C, Safe (U t) (Function.update c x (!b x,j)) := by
    rcases (B \ C).eq_empty_or_nonempty with e|⟨t,v⟩
    · exact ⟨false,by simp [e]⟩
    obtain ⟨j,h⟩ := last (mem_filter.mp (mem_sdiff.mp v).1).2 c (!b x)
    exact ⟨j,fun u i => (card_le_one.mp small _ v _ i) ▸ h⟩
  obtain ⟨j,win⟩ := pick
  refine ⟨Function.update c x (!b x,j),fun y h => ?_,fun y h => ?_,fun t r live => ?_⟩
  · simp only [mem_insert,not_or] at h
    rw [Function.update_of_ne h.1,old y h.2]
  · by_cases e : y = x
    · subst y;simp
    rw [Function.update_of_ne e,k y ((mem_insert.mp h).resolve_left e)]
  by_cases h : x ∈ (U t).s
  · by_cases e : t ∈ C
    · obtain ⟨v,s⟩ := mem_filter.mp (mem_filter.mp e).1
      exact safe_turn h (mem_filter.mp v).2 c (fun y l => by
        rw [old y (Finset.disjoint_left.mp s l)]) j
    exact win t (mem_sdiff.mpr ⟨mem_filter.mpr ⟨r,h⟩,e⟩)
  have v : ¬Disjoint (U t).s M := by
    intro e
    exact live (Finset.disjoint_left.mpr fun y i l =>
      Finset.disjoint_left.mp e i ((mem_insert.mp l).resolve_left (by rintro rfl;contradiction)))
  exact (done t r v).congr fun y l =>
    Function.update_of_ne (show y ≠ x by rintro rfl;contradiction) _ _

variable [Fintype V] [Nonempty V]

theorem Data.colour (g : Data U A P) :
    ∃ c : V → Colour, (∀ Q ∈ P, Set.InjOn c ↑Q) ∧ ∀ t ∈ A, Safe (U t) c := by
  classical
  obtain ⟨d,l⟩ := g.start
  obtain ⟨b,a,best⟩ := exists_min_image (univ.filter (Start U A P)) (fun b => (even U A b).card)
    ⟨d,mem_filter.mpr ⟨mem_univ _,l⟩⟩
  have h : Best U A P b := ⟨(mem_filter.mp a).2,fun y k => best y (mem_filter.mpr ⟨mem_univ _,k⟩)⟩
  have start : Marked U A P b ∅ :=
    ⟨by simp,fun f => ⟨fun x => (b x,f x),by simp,by simp,by simp⟩⟩
  obtain ⟨M,i,top⟩ := exists_max_image (univ.filter (Marked U A P b)) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  have m := (mem_filter.mp i).2
  let F := P.filter fun Q => Disjoint Q M ∧ (Q.card = 2 → ¬Split Q b)
  have cap (Q) (q : Q ∈ F) (two : Q.card = 2) (x) (u : x ∈ Q) :
      load U (pending U A b M) x ≤ 2 := by
    obtain ⟨r,o,s⟩ := mem_filter.mp q
    by_contra! heavy
    have more := m.add g r two o (s two) u heavy
    have k := top _ (mem_filter.mpr ⟨mem_univ _,more⟩)
    rw [card_insert_of_notMem (Finset.disjoint_left.mp o u)] at k
    omega
  obtain ⟨f,p,k⟩ := h.second g (filter_subset ..) (filter_subset ..) cap
  obtain ⟨c,old,new,done⟩ := m.restore f
  refine ⟨c,?_,fun t r => ?_⟩
  · intro Q q x i y j eq
    by_contra n
    change x ≠ y at n
    change x ∈ Q at i
    change y ∈ Q at j
    have away (z) (u : z ∈ Q) (w : z ∈ M) (v) (l : v ∈ Q) (ne : z ≠ v) : c z ≠ c v := by
      obtain ⟨o,e⟩ := m.alone Q q z u w v l ne
      intro a
      have t : (c z).1 = (c v).1 := congrArg Prod.fst a
      rw [new z w,old v o,e] at t
      simp at t
    have ox : x ∉ M := fun u => away _ i u _ j n eq
    have oy : y ∉ M := fun u => away _ j u _ i n.symm eq.symm
    rw [old x ox,old y oy] at eq
    obtain ⟨e,r⟩ := Prod.mk.inj eq
    have free : Disjoint Q M := by
      apply Finset.disjoint_left.mpr
      intro z u w
      have ne : z ≠ x := by rintro rfl;contradiction
      have s := m.alone _ q z u w x i ne
      have inc : {x,y,z} ⊆ group Q b (b x) :=
        insert_subset (mem_filter.mpr ⟨i,rfl⟩) (insert_subset (mem_filter.mpr ⟨j,e.symm⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨u,s.2⟩)))
      have t := (card_le_card inc).trans (h.1.small Q q (b x))
      have zy : z ≠ y := by rintro rfl;contradiction
      rw [card_insert_of_notMem (by simp [n,ne.symm]),card_pair zy.symm] at t
      omega
    have same (two : Q.card = 2) : ¬Split Q b := by
      have t := eq_of_subset_of_card_le (insert_subset i (singleton_subset_iff.mpr j))
        (two.le.trans (card_pair n).ge)
      rintro ⟨z,l,w,u,k⟩
      rw [← t] at l u
      simp only [mem_insert,mem_singleton] at l u
      apply k
      rcases l with rfl|rfl <;> rcases u with rfl|rfl <;> first | rfl | exact e | exact e.symm
    exact p _ (mem_filter.mpr ⟨q,free,same⟩) x i y j n e r
  by_cases live : Disjoint (U t).s M
  · have win := safe (g.six t r) (h.1.split t r) (f := f)
      (fun e => k _ (mem_filter.mpr ⟨mem_filter.mpr ⟨r,e⟩,live⟩))
    exact win.congr fun x s => old _ (Finset.disjoint_left.mp live s)
  exact done t r live

end ThreeEdges.Forest
