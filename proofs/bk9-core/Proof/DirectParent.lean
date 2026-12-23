import DirectNine

/-! # XIV §3, application to the original protected witness. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    {A S R : Finset V} {q y : V} {P : Finset (Finset V)} {t : V → Finset V} {m : V → V}

/-- The contacts are in the original witness. The last two properties use
saturation at the triangle rows and the two unique completions or separated wings. -/
structure Positioned (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V)
    (f : Frame G A q y) : Prop where
  away : LowTriangle.rest S A q y ⊆ f.base
  exterior : f.E q = anchors J (LowTriangle.rest S A q y) q
  clean : ∀ x ∈ LowTriangle.rest S A q y, ∀ s ∈ A, ¬ G.Adj s x
  left : ∀ a ∈ A, ∃ b ∈ f.B, ¬ G.Adj a b

variable {f : Frame G A q y}

omit [DecidableRel G.Adj] [Fintype V] in
theorem Frame.three_centre (f : Frame G A q y)
    (left : ∀ a ∈ A, ∃ b ∈ f.B, ¬ G.Adj a b) (n : f.T.card = 3) :
    G.IsNClique 6 (f.T ∪ A) ∧ (f.T ∪ f.B) ∩ (f.T ∪ A) = f.T ∧
    ¬ HasSeven G ((f.T ∪ f.B) ∪ (f.T ∪ A)) := by
  let X := f.T ∪ f.B
  let Y := f.T ∪ A
  have six : G.IsNClique 6 Y := by
    refine ⟨?_,by unfold Y; rw [card_union_of_disjoint (f.apart.mono_right subset_union_left),
      n,f.triangle.card_eq]⟩
    intro x hx z hz h
    rcases mem_union.mp hx with i | i <;> rcases mem_union.mp hz with j | j
    · exact f.five.isClique (mem_union_left _ i) (mem_union_left _ j) h
    · exact f.centre.full _ i _ (mem_union_left _ j)
    · exact (f.centre.full _ j _ (mem_union_left _ i)).symm
    exact f.triangle.isClique i j h
  have inter : X ∩ Y = f.T := by
    ext x
    simp only [X,Y,mem_inter,mem_union]
    have h : x ∈ A → x ∉ f.B := fun i => disjoint_left.mp f.separate i
    tauto
  have no : ¬ HasSeven G (X ∪ Y) := by
    rintro ⟨Q,sub,h⟩
    have sum := card_union_add_card_inter X Y
    rw [inter,n,show X.card = 5 from f.five.card_eq,six.card_eq] at sum
    have small : ((X ∪ Y) \ Q).card ≤ 1 := by
      rw [card_sdiff_of_subset sub,h.card_eq]; omega
    have cross (a) (i : a ∈ A) (b) (j : b ∈ f.B) (miss : ¬ G.Adj a b) : a ∉ Q ∨ b ∉ Q :=
      or_iff_not_imp_left.mpr fun k l => miss (h.isClique (by_contra k) l
        (fun e => disjoint_left.mp f.separate i (e.symm ▸ j)))
    have sa : A ⊆ X ∪ Y := subset_union_right.trans subset_union_right
    have sb : f.B ⊆ X ∪ Y := subset_union_right.trans subset_union_left
    have aa : A ⊆ Q := by
      intro a i
      by_contra k
      obtain ⟨x,j⟩ := card_pos.mp (show 0 < (A.erase a).card by
        rw [card_erase_of_mem i,f.triangle.card_eq]; decide)
      obtain ⟨xa,xi⟩ := mem_erase.mp j
      obtain ⟨b,bi,miss⟩ := left x xi
      have uniq (z) (r : z ∈ X ∪ Y) (l : z ∉ Q) := card_le_one.mp small z
        (mem_sdiff.mpr ⟨r,l⟩) a (mem_sdiff.mpr ⟨sa i,k⟩)
      exact (cross _ xi _ bi miss).elim (fun l => xa (uniq _ (sa xi) l))
        (fun l => disjoint_left.mp f.separate i (uniq _ (sb bi) l ▸ bi))
    have pos : f.B.card = 2 := by
      have e := f.five.card_eq
      rw [card_union_of_disjoint (f.apart.mono_right subset_union_right),n] at e
      omega
    have out : f.B ⊆ (X ∪ Y) \ Q := by
      intro b bi
      obtain ⟨a,ai,k⟩ := f.cross b bi
      exact mem_sdiff.mpr ⟨sb bi,(cross _ ai _ bi k).resolve_left (fun h => h (aa ai))⟩
    have := card_le_card out
    omega
  exact ⟨six,inter,no⟩

theorem Frame.equal_twin (f : Frame G A q y) (g : Minimum G)
    (left : ∀ a ∈ A, ∃ b ∈ f.B, ¬ G.Adj a b) (eq : f.E q = f.E f.w) : f.Twin := by
  refine ⟨?_,eq⟩
  by_contra ne
  have n : f.T.card = 3 := by have := f.centre.size; have := f.upper; omega
  let X := f.T ∪ f.B
  let Y := f.T ∪ A
  obtain ⟨six,inter,no⟩ := f.three_centre left n
  have sep := (triangle_wings g f.five six (by rw [inter,n]) no).2.2.2
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (f.E q).card by rw [f.pair _ f.tip]; decide)
  have j : a ∈ f.E f.w := eq ▸ i
  have out : a ∈ off X Y := by
    have k := (f.ext _ f.tip _ i).2
    simp only [mem_insert,mem_union,not_or] at k
    simp [off,X,Y,k.2.1,k.2.2.1,k.2.2.2]
  exact (sep q (by rw [inter]; exact f.tip) f.w (by rw [inter]; exact f.other) f.ne
    a (mem_anchors.mpr ⟨out,(f.ext _ f.tip _ i).1⟩)
    a (mem_anchors.mpr ⟨out,(f.ext _ f.other _ j).1⟩)).1 rfl

theorem Positioned.nine (p : Positioned J S f) (g : Minimum G) (sub : J ≤ G)
    (d : LowTriangle J S A q y) (h : CriticalOn J S) (n : S.card = 9) : False := by
  obtain ⟨size,cl,contact⟩ := d.low_four h n
  have ambient : CliqueOn G (LowTriangle.rest S A q y) := fun _ i _ j e => sub (cl _ i _ j e)
  have le : f.E q ⊆ LowTriangle.rest S A q y := by rw [p.exterior]; exact filter_subset _ _
  by_cases eq : f.E q = f.E f.w
  · apply (f.equal_twin g p.left eq).nine g p.away size ambient le _ p.clean
    intro x i k
    rw [p.exterior] at k
    exact sub ((contact x i).resolve_left (fun e => k (mem_anchors.mpr ⟨i,e.1⟩))).1
  exact f.unequal_nine g eq size ambient p.away le (fun x i =>
    (contact x i).imp (fun e => sub e.1) (fun e => sub e.1))

theorem no_nine [DecidableRel K.Adj] (g : Minimum G) (sub : J ≤ G)
    (p : ProtectedReduction J S P t m K R)
    (frames : ∀ i ∈ protectedSet J S P, ∃ f : Frame G (t i) i (m i), Positioned J S f)
    (n : S.card = 9) (one : P.card = 1) : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (protectedSet J S P).card by
    rw [← p.label_count,one]; decide)
  obtain ⟨f,h⟩ := frames i hi
  exact h.nine g sub (p.family.terminal _ hi) p.original n

end BK9.V3.Direct
