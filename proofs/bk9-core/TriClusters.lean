import TriEnds

/-! Align selected contacts by permuting whole triangles. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}


variable {D E : Finset V} {P : Finset (V × V)}

/-- Read the pairs as edges between high triangles. Each nonempty
subfamily must have a leaf. Pairs may be written in either order. -/
def Forest (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (V × V)) :=
  ∀ R ⊆ P, R.Nonempty → ∃ Q, Triple G Q ∧ ∃ e ∈ R,
    ((e.1 ∈ Q ∧ e.2 ∉ Q) ∨ (e.2 ∈ Q ∧ e.1 ∉ Q)) ∧
    ∀ j ∈ R.erase e, j.1 ∉ Q ∧ j.2 ∉ Q

theorem align (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (tree : Forest G P) :
    ∃ f : V → ℕ, (∀ x, f x < 3) ∧ Paint G f ∧ ∀ e ∈ P, f e.1 = f e.2 := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with e|n
    · obtain ⟨f,F⟩ := (fullMenu cov).start
      let g := fun x => if x ∈ highs G then f x else 0
      have h (x) : g x < 3 := by
        unfold g
        split
        next a =>
          obtain ⟨Q,b,t⟩ := cov _ (mem_filter.mp a).2
          obtain ⟨r,m,k⟩ := F _ t
          rw [k _ b]
          exact (shape t.size m).1 _ b
        decide
      refine ⟨g,h,⟨fun x _ => (h x).trans (by decide),?_⟩,by simp [e]⟩
      intro x m y l a
      simpa [g,m,l] using ((fullMenu cov).paint F).2 _ m _ l a
    obtain ⟨Q,t,e,m,b,off⟩ := tree _ (Subset.refl _) n
    obtain ⟨f,h,c,r⟩ := ih _ (erase_ssubset m)
      (fun R sub => tree R (sub.trans (erase_subset ..)))
    let s := Equiv.swap (f e.1) (f e.2)
    let g := switch Q f (s ∘ f)
    have bound (x) : g x < 3 := by
      simp only [g,switch,s,comp_apply,Equiv.swap_apply_def]
      split_ifs <;> apply h
    refine ⟨g,bound,⟨fun x _ => (bound x).trans (by decide),?_⟩,?_⟩
    · intro x i y j a
      have iff : x ∈ Q ↔ y ∈ Q :=
        ⟨fun d => t.closed _ d _ (mem_filter.mp j).2 a,
         fun d => t.closed _ d _ (mem_filter.mp i).2 a.symm⟩
      have ne := c.2 x i y j a
      by_cases d : x ∈ Q
      · simpa only [g,switch,ite_eq_left d,ite_eq_left (iff.mp d),comp_apply] using s.injective.ne ne
      simpa only [g,switch,ite_eq_right d,ite_eq_right (mt iff.mpr d)] using ne
    intro j l
    by_cases d : j = e
    · subst j
      rcases b with b|b <;> simp [g,switch,b.1,b.2,s]
    have a := mem_erase.mpr ⟨d,l⟩
    simpa [g,switch,(off j a).1,(off j a).2] using r j a


def PairAt (G : SimpleGraph V) (E : Finset V) (P : Finset (V × V)) (x : V) :=
  ∃ e ∈ P, e.1 ∈ E ∧ e.2 ∈ E ∧ e.1 ≠ e.2 ∧ G.Adj x e.1 ∧ G.Adj x e.2

omit [Fintype V] [DecidableEq V] in
theorem breaksPair (a : PairAt G E P x) {f : V → ℕ} (ok : ∀ e ∈ P, f e.1 = f e.2) :
    ¬Set.InjOn f ↑(anchors G E x) := by
  obtain ⟨e,m,l,r,d,i,j⟩ := a
  exact fun h => d (h (mem_anchors.mpr ⟨l,i⟩) (mem_anchors.mpr ⟨r,j⟩) (ok e m))

/-- Use the same forest to protect low pieces directly and to satisfy
the two-leaf test after the selected high triangles have been colored. -/
theorem forestRoots (cap : Cap G) (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (X : Finset V) (sub : D ⊆ highs G ∪ X) (eq : (highs G ∪ X) \ D = E)
    (hi : E ⊆ highs G) (tree : Forest G P)
    (hit : ∀ C ∈ pieces G, Tiled G C →
      (∃ x ∈ C, x ∈ X ∧ degIn G (highs G) x = 3) ∨ (∃ x ∈ C, PairAt G E P x))
    (bound : ∀ x ∈ D, degIn G (highs G ∪ X) x ≤ 3)
    (free : ∀ S ⊆ D, CliqueOn G S → #S ≤ 3)
    (ind : ∀ x ∈ D, 0 < degIn G E x → ∀ y ∈ D, 0 < degIn G E y → ¬G.Adj x y)
    (three : ∀ x ∈ D, 3 ≤ degIn G E x → PairAt G E P x)
    (pair : ∀ C ∈ D.image (region G D),
      (∃ x ∈ C, 2 ≤ degIn G E x ∧ ∃ y ∈ C, 2 ≤ degIn G E y ∧ x ≠ y) →
        ∃ z ∈ C, PairAt G E P z) : G.Colorable 4 := by
  obtain ⟨f,b,c,ok⟩ := align cov tree
  subst E
  have few (x) (m : x ∈ D) : #((anchors G ((highs G ∪ X) \ D) x).image f) ≤ 2 := by
    let S := anchors G ((highs G ∪ X) \ D) x
    have a : #S ≤ 3 := (degIn_mono sdiff_subset x).trans (bound _ m)
    have l : #(S.image f) ≤ #S := card_image_le
    change #(S.image f) ≤ 2
    by_contra! n
    exact breaksPair (three x m (show 3 ≤ #S by omega)) ok (card_image_iff.mp (show #(S.image f) = #S by omega))
  have pay : Paid G D ((highs G ∪ X) \ D) f := by
    intro C m h
    obtain ⟨z,l,r⟩ := pair C m h
    exact ⟨z,l,breaksPair r ok⟩
  obtain ⟨g,l,h,ag⟩ := extendBoundary sub (fun _ _ => b _)
    (fun x m y n => c.2 x (hi m) y (hi n)) bound free ind few pay
  refine mixedRoots cap X ?_ l h
  intro C m t
  refine (hit C m t).imp_right ?_
  rintro ⟨x,i,e,j,r,s,d,u,v⟩
  refine ⟨x,i,fun inj => d (inj (mem_anchors.mpr ⟨hi r,u⟩) (mem_anchors.mpr ⟨hi s,v⟩) ?_)⟩
  rw [ag _ r,ag _ s,ok _ j]

end Reopen.Door.Clear.Tri.Signed
