import AgreementMerge

/-! Simultaneous repetitions for a system of triples with distinct
representatives among the cliques. -/
namespace BK9.V3.Agreement.Triples
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {q : V → I} {r : I → Finset V} {A : Finset I} {i j k : I}
  {W B C : Finset V} {x y u v : V} {c : V → ℕ}

omit [DecidableEq V] in
theorem System.drop (p : System q W A r) (ih : SmallerRows q W A.card)
    (l : i ∈ A) (a : x ∈ r i)
    (only : ∀ k ∈ A, ∀ z ∈ r k, q z = q x → k = i) :
    Served q W A r := by
  obtain ⟨f,hf,t⟩ := ih _ (card_erase_lt_of_mem l) _ (p.restrict (erase_subset ..))
  obtain ⟨y,b,d⟩ : ∃ y ∈ r i, q y ≠ q x := by
    obtain ⟨u,h,v,k,g⟩ := p.mix _ l
    by_cases e : q u = q x
    · exact ⟨v,k,fun z => g (e.trans z.symm)⟩
    exact ⟨u,h,e⟩
  refine ⟨_,move hf (p.sub _ l a) (hf.1 _ (p.sub _ l b)),?_⟩
  intro k m
  by_cases eq : k = i
  · subst k
    intro inj
    exact d (congrArg q (inj b a (by simp [shiftAt,d])))
  exact serveMove (t _ (mem_erase.mpr ⟨eq,m⟩)) (fun z n g => eq (only _ m _ n g))

theorem System.two (p : System q W A r) (ih : SmallerRows q W A.card)
    (l : i ∈ A) (n : j ∈ A) (ne : i ≠ j)
    (a : x ∈ r i) (b : y ∈ r j) (same : q y = q x) (diff : y ≠ x)
    (only : ∀ k ∈ A, ∀ z ∈ r k, q z = q x → (k = i ∧ z = x) ∨ (k = j ∧ z = y)) :
    Served q W A r := by
  obtain ⟨f,hf,t⟩ := ih _ ((card_le_card (erase_subset j _)).trans_lt
    (card_erase_lt_of_mem l)) _ (p.restrict ((erase_subset ..).trans (erase_subset ..)))
  obtain ⟨u,m,d⟩ := exists_mem_ne (show 1 < (r i).card by rw [p.size _ l]; decide) x
  have out : q u ≠ q x := fun g => (only i l u m g).elim (fun z => d z.2) (fun z => ne z.1)
  let g := shiftAt q f x (f u)
  have hg : Proper q W g := move hf (p.sub _ l a) (hf.1 _ (p.sub _ l m))
  have ig : ¬ Set.InjOn g ↑(r i) := fun inj => d (inj m a (by simp [g,shiftAt,out]))
  by_cases ok : Set.InjOn g ↑(r j)
  · obtain ⟨v,o,h⟩ := exists_mem_ne (show 1 < #((r j).erase y) by
      rw [card_erase_of_mem b,p.size _ n]; decide)
      (if e : ∃ z ∈ (r j).erase y, g z = g x then e.choose else y)
    have away : g v ≠ g x := by
      intro e
      have ex : ∃ z ∈ (r j).erase y, g z = g x := ⟨v,o,e⟩
      rw [dite_eq_left ex] at h
      exact h (ok (mem_erase.mp o).2 (mem_erase.mp ex.choose_spec.1).2
        (e.trans ex.choose_spec.2.symm))
    have miss : q v ≠ q y := fun e => (only _ n _ (mem_erase.mp o).2 (e.trans same)).elim
      (fun z => ne z.1.symm) (fun z => (mem_erase.mp o).1 z.2)
    refine ⟨_,move hg (p.sub _ n b) (hg.1 _ (p.sub _ n (mem_erase.mp o).2)),?_⟩
    intro k r'
    by_cases ki : k = i
    · subst k
      apply serveFixed ig
      intro w s
      by_cases eq : q w = q y
      · have wx := ((only i l w s (eq.trans same)).resolve_right (fun z => ne z.1)).2
        subst w
        exact moveFix hg (p.sub _ n b) (p.sub _ l a) diff.symm away.symm
      exact ite_eq_right eq
    by_cases kj : k = j
    · subst k
      intro inj
      exact (mem_erase.mp o).1 (inj (mem_erase.mp o).2 b (by simp [shiftAt,miss]))
    have uo : ∀ w ∈ r k, q w ≠ q x := fun w s e => (only _ r' _ s e).elim
      (fun z => ki z.1) (fun z => kj z.1)
    exact serveMove (serveMove (t _ (mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,r'⟩⟩)) uo)
      (fun _ s e => uo _ s (e.trans same))
  refine ⟨g,hg,?_⟩
  intro k h
  by_cases ki : k = i
  · subst k; exact ig
  by_cases kj : k = j
  · subst k; exact ok
  exact serveMove (t _ (mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,h⟩⟩))
    (fun w s e => (only _ h _ s e).elim (fun z => ki z.1) (fun z => kj z.1))

theorem System.solve (p : System q W A r) (base : Proper q W c) : Served q W A r := by
  suffices all : ∀ n, SmallerRows q W n from all _ _ (Nat.lt_succ_self _) _ p
  intro n
  induction n with
  | zero => intro J h; omega
  | succ n ih =>
    intro J size f s
    have step : SmallerRows q W J.card := fun _ lt => ih _ (lt.trans_le (by omega))
    by_cases dense : ∀ k ∈ used q J f, 3 ≤ (bucket q J f k).card
    · exact s.cubic base dense
    push Not at dense
    obtain ⟨k,m,small⟩ := dense
    obtain ⟨x,t,rfl⟩ := mem_image.mp m
    obtain ⟨i,l,a⟩ := mem_biUnion.mp t
    by_cases first : ∀ j ∈ J, ∀ y ∈ f j, q y = q x → j = i
    · exact s.drop step l a first
    push Not at first
    obtain ⟨j,h,y,b,same,ne⟩ := first
    let F := bucket q J f (q x)
    have one : (⟨i,x⟩ : Σ _ : I, V) ∈ F := mem_bucket.mpr ⟨l,a,rfl⟩
    have second : (⟨j,y⟩ : Σ _ : I, V) ∈ F := mem_bucket.mpr ⟨h,b,same⟩
    have neq : (⟨i,x⟩ : Σ _ : I, V) ≠ ⟨j,y⟩ := fun e => ne (congrArg Sigma.fst e.symm)
    have pair : F = {⟨i,x⟩,⟨j,y⟩} := (eq_of_subset_of_card_le
      (insert_subset one (singleton_subset_iff.mpr second))
      (by rw [card_pair neq]; unfold F; omega)).symm
    have only (u) (o : u ∈ J) (w) (d : w ∈ f u) (e : q w = q x) :
        (u = i ∧ w = x) ∨ (u = j ∧ w = y) := by
      have z : (⟨u,w⟩ : Σ _ : I, V) ∈ F := mem_bucket.mpr ⟨o,d,e⟩
      rw [pair,mem_insert,mem_singleton] at z
      exact z.imp (fun v => ⟨congrArg Sigma.fst v,eq_of_heq (Sigma.mk.inj v).2⟩)
        (fun v => ⟨congrArg Sigma.fst v,eq_of_heq (Sigma.mk.inj v).2⟩)
    by_cases d : y = x
    · subst y
      by_cases e : q x = j
      · exact s.merge base step h l ne b a (e ▸ ne) (by
          intro u m v n g; have := only u m v n g; tauto)
      exact s.merge base step l h ne.symm a b e (by
        intro u m v n g; have := only u m v n g; tauto)
    exact s.two step l h ne.symm a b same d only

end BK9.V3.Agreement.Triples
