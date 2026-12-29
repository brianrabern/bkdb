import TwoSlots

/-! # Move a five-clique forward

Replace y → x → z by x → y → w. No hypothesis on w is needed.
The old clique has at most one way out, so no new clique can
straddle it. A chain of such repairs can never turn back.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical

variable {V : Type} [DecidableEq V] {H W A : Finset V} {s t : V × Bool}
    {f g : Head V}

structure Swing (f g : Head V) (s t : V × Bool) : Prop where
  edge : f t = s.1
  rev : g s = t.1
  fix : ∀ u, u ≠ s → u ≠ t → g u = f u

def Mobile (P : Head V → Prop) (H : Finset V) :=
  ∀ f, P f → ∀ W ⊆ H, Five f W → ∀ q : V × Bool, ∃ s t g, s.1 ∈ W ∧ t ≠ q ∧
    P g ∧ Swing f g s t

theorem Swing.broken (d : Swing f g s t) (h : Five f W) (a : s.1 ∈ W) : ¬Five g W := by
  intro k
  have b : t.1 ∈ W := d.rev ▸ (k.inside a).1
  have ne : s.1 ≠ t.1 := d.rev ▸ (k.inside a).2
  have nz : f s ≠ t.1 := by
    intro e
    have same : link f s = link f t := by simp [link,e,d.edge,pair_comm]
    exact ne (congrArg Prod.fst (h.full.2 (used.mpr a) (used.mpr b) same))
  have mem : link f s ∈ (places W).image (link g) := by
    rw [k.full.1,← h.full.1]
    exact mem_image_of_mem _ (used.mpr a)
  obtain ⟨u,l,e⟩ := mem_image.mp mem
  have miss : t.1 ∉ link f s := by simp [link,ne.symm,nz.symm]
  have us : u ≠ s := by
    rintro rfl
    exact miss (e ▸ (show t.1 ∈ link g u by simp [link,d.rev]))
  have ut : u ≠ t := by
    rintro rfl
    exact miss (e ▸ (show u.1 ∈ link g u by simp [link]))
  have same : link f u = link f s := by
    rw [← e,link,link,d.fix u us ut]
  exact us (h.full.2 l (used.mpr a) same)

theorem Swing.avoids (d : Swing f g s t) (h : Five f W) (a : s.1 ∈ W)
    {B : Finset V} (k : Five g B) : Disjoint B W := by
  have one : ∃ u, Narrow g W u := by
    by_cases b : t.1 ∈ W
    · refine ⟨t,fun v m n => ?_⟩
      by_cases e : v = s
      · rwa [e,d.rev]
      rw [d.fix v e n]
      exact (h.inside m).1
    refine ⟨s,fun v m n => ?_⟩
    have ne : v ≠ t := by rintro rfl; contradiction
    rw [d.fix v n ne]
    exact (h.inside m).1
  obtain ⟨u,out⟩ := one
  apply Finset.disjoint_left.mpr
  intro x l r
  have inc := k.trapped out ⟨x,mem_inter.mpr ⟨l,r⟩⟩
  exact d.broken h a ((eq_of_subset_of_card_le inc (h.1.trans k.1.symm).le) ▸ k)

noncomputable def fives (H : Finset V) (f : Head V) := H.powerset.filter (Five f)

omit [DecidableEq V] in
theorem in_fives {B : Finset V} : B ∈ fives H f ↔ B ⊆ H ∧ Five f B := by
  simp [fives]

omit [DecidableEq V] in
theorem unchanged {B : Finset V} (h : Five g B) (same : ∀ u, u.1 ∈ B → g u = f u) :
    Five f B := by
  refine ⟨h.1,fun x a y b n => ⟨n,?_⟩⟩
  rcases (h.2 _ a _ b n).2 with ⟨i,e⟩|⟨i,e⟩
  · exact Or.inl ⟨i,(same (x,i) a).symm.trans e⟩
  exact Or.inr ⟨i,(same (y,i) b).symm.trans e⟩

theorem Swing.successor (d : Swing f g s t) (h : W ∈ fives H f) (a : s.1 ∈ W)
    (best : (fives H f).card ≤ (fives H g).card) :
    ∃ B ∈ fives H g, t.1 ∈ B ∧ Disjoint B W := by
  have fw := (in_fives.mp h).2
  have ex : ∃ B ∈ fives H g, B ∉ fives H f := by
    by_contra! inc
    have eq := eq_of_subset_of_card_le (show fives H g ⊆ fives H f from inc) best
    exact d.broken fw a (in_fives.mp (eq.ge h)).2
  obtain ⟨B,m,n⟩ := ex
  obtain ⟨sub,k⟩ := in_fives.mp m
  have dis := d.avoids fw a k
  refine ⟨B,m,?_,dis⟩
  by_contra no
  apply n
  refine in_fives.mpr ⟨sub,unchanged k (fun v l => d.fix v ?_ ?_)⟩
  · rintro rfl
    exact Finset.disjoint_left.mp dis l a
  · rintro rfl
    contradiction


theorem Swing.count (d : Swing f g s t) (h : W ∈ fives H f) (a : s.1 ∈ W)
    {B : Finset V} (m : B ∈ fives H g) (b : t.1 ∈ B) :
    (fives H g).card ≤ (fives H f).card := by
  have inc : (fives H g).erase B ⊆ (fives H f).erase W := by
    intro X l
    obtain ⟨ne,k⟩ := mem_erase.mp l
    obtain ⟨sub,j⟩ := in_fives.mp k
    have bw := d.avoids (in_fives.mp h).2 a j
    have bb := j.disjoint (in_fives.mp m).2 ne
    refine mem_erase.mpr ⟨?_,in_fives.mpr ⟨sub,unchanged j (fun v u => d.fix v ?_ ?_)⟩⟩
    · rintro rfl
      exact Finset.disjoint_left.mp bw a a
    · rintro rfl
      exact Finset.disjoint_left.mp bw u a
    · rintro rfl
      exact Finset.disjoint_left.mp bb u b
  have := card_le_card inc
  have := card_erase_add_one m
  have := card_erase_add_one h
  omega

/-- A set already left behind has at most one arc out, pointing
into the current five. The empty set can start at any five. -/
def Behind (H : Finset V) (f : Head V) (A : Finset V) :=
  ∃ W ∈ fives H f, Disjoint A W ∧ ∃ e, Narrow f A e ∧ (e.1 ∈ A → f e ∈ W)

variable {P : Head V → Prop}

theorem advance (mobile : Mobile P H) (p : P f)
    (minim : ∀ g, P g → (fives H f).card ≤ (fives H g).card)
    (trail : Behind H f A) :
    ∃ g D, P g ∧ (fives H g).card ≤ (fives H f).card ∧ Behind H g D ∧ A ⊂ D := by
  obtain ⟨W,m,dis,e,out,endpt⟩ := trail
  obtain ⟨sub,k⟩ := in_fives.mp m
  obtain ⟨s,t,g,a,n,valid,d⟩ := mobile f p W sub k e
  have sx : s.1 ∉ A := fun l => Finset.disjoint_left.mp dis l a
  have ty : t.1 ∉ A := by
    intro l
    exact sx (d.edge ▸ out t l n)
  obtain ⟨B,mem,b,bw⟩ := d.successor m a (minim g valid)
  have tw : t.1 ∉ W := fun z => Finset.disjoint_left.mp bw b z
  have first (v) (i : v.1 ∈ A) : g v = f v :=
    d.fix v (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  have ba : Disjoint B A := by
    apply Finset.disjoint_left.mpr
    intro x l r
    have old : Narrow g A e := fun u h ne => by rw [first u h]; exact out u h ne
    exact ty (((in_fives.mp mem).2.trapped old ⟨x,mem_inter.mpr ⟨l,r⟩⟩) b)
  refine ⟨g,A ∪ W,valid,d.count m a mem b,
    ⟨B,mem,(disjoint_union_right.mpr ⟨ba,bw⟩).symm,s,?_,fun _ => d.rev.symm ▸ b⟩,
    ⟨subset_union_left,fun l => sx (l (mem_union_right _ a))⟩⟩
  intro v l ne
  rcases mem_union.mp l with i|i
  · rw [first v i]
    by_cases r : v = e
    · subst v
      exact mem_union_right _ (endpt i)
    exact mem_union_left _ (out _ i r)
  rw [d.fix v ne (by rintro rfl; contradiction)]
  exact mem_union_right _ (k.inside i).1

theorem colour [Fintype V] (start : ∃ f, P f) (mobile : Mobile P H) :
    ∃ f, P f ∧ ColOn (graph f) H 4 := by
  classical
  obtain ⟨f,p⟩ := start
  obtain ⟨g,u,best⟩ := exists_min_image (univ.filter P) (fun l => (fives H l).card)
    ⟨f,mem_filter.mpr ⟨mem_univ _,p⟩⟩
  refine ⟨g,(mem_filter.mp u).2,brooks (fun W sub k => ?_)⟩
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < W.card by rw [k.1]; decide)
  let trail (A : Finset V) := ∃ r, P r ∧ (fives H r).card ≤ (fives H g).card ∧ Behind H r A
  have base : trail ∅ :=
    ⟨g,(mem_filter.mp u).2,le_rfl,W,in_fives.mpr ⟨sub,k⟩,by simp,
      (x,false),by simp [Narrow],by simp⟩
  obtain ⟨A,m,maxim⟩ := exists_max_image (univ.filter trail) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,base⟩⟩
  obtain ⟨r,pr,size,t⟩ := (mem_filter.mp m).2
  obtain ⟨l,D,v,c,h,j⟩ := advance mobile pr
    (fun l pl => size.trans (best l (mem_filter.mpr ⟨mem_univ _,pl⟩))) t
  exact (card_lt_card j).not_ge (maxim D (mem_filter.mpr ⟨mem_univ _,l,v,c.trans size,h⟩))

end ThreeEdges.Slots
