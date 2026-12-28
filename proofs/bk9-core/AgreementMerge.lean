import AgreementCubic

/-! Two triples using only the same one position of a clique can
be served together by asking for one repetition among the four
remaining entries. -/
namespace BK9.V3.Agreement.Triples
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {q : V → I} {r : I → Finset V} {A : Finset I} {i j k : I}
  {W B C : Finset V} {x y u v : V} {c : V → ℕ}

def Served (q : V → I) (W : Finset V) (A : Finset I) (r : I → Finset V) :=
  ∃ f, Proper q W f ∧ ∀ i ∈ A, ¬ Set.InjOn f ↑(r i)

def SmallerRows (q : V → I) (W : Finset V) (n : ℕ) :=
  ∀ (J : Finset I), J.card < n → ∀ t, System q W J t → Served q W J t

omit [DecidableEq V] in
theorem serveFixed {f g : V → ℕ} (bad : ¬Set.InjOn f ↑B) (same : ∀ y ∈ B, g y = f y) :
    ¬Set.InjOn g ↑B :=
  fun inj => bad fun _ l _ n e => inj l n ((same _ l).trans (e.trans (same _ n).symm))

omit [DecidableEq V] in
theorem serveMove {a : ℕ} (bad : ¬Set.InjOn c ↑B) (out : ∀ v ∈ B, q v ≠ q x) :
    ¬Set.InjOn (shiftAt q c x a) ↑B :=
  serveFixed bad (fun _ n => ite_eq_right (out _ n))

omit [DecidableEq V] in
theorem System.replace (p : System q W A r) (sub : B ⊆ W) (sz : B.card = 3)
    (m : x ∈ B) (e : q x = j) (mixed : Mixed q B)
    (safe : ∀ i ∈ A, i ≠ j → ¬ Clash q B (r i)) :
    System q W A (Function.update r j B) := by
  constructor
  · intro i n
    by_cases d : i = j
    · simpa [d] using sub
    simpa [d] using p.sub _ n
  · intro i n
    by_cases d : i = j
    · simpa [d] using sz
    simpa [d] using p.size _ n
  · intro i n
    by_cases d : i = j
    · subst i; exact ⟨x,by simpa using m,e⟩
    simpa [d] using p.own _ n
  · intro i n
    by_cases d : i = j
    · simpa [d] using mixed
    simpa [d] using p.mix _ n
  intro u l v n ne
  by_cases a : u = j
  · subst u
    simpa [ne.symm] using safe _ n ne.symm
  by_cases b : v = j
  · subst v
    rw [Function.update_self,Function.update_of_ne a]
    exact fun h => safe _ l a h.rev
  simpa [a,b] using p.safe _ l _ n ne

theorem System.askFour (p : System q W A r) (base : Proper q W c)
    (ih : SmallerRows q W A.card) (l : i ∈ A) (n : j ∈ A) (ne : i ≠ j)
    (s : B ⊆ W) (sz : B.card = 4) (m : x ∈ B) (e : q x = j) (mixed : Mixed q B) :
    ∃ f, Proper q W f ∧ (∀ k ∈ A, k ≠ i → k ≠ j → ¬Set.InjOn f ↑(r k)) ∧
      ¬Set.InjOn f ↑B := by
  obtain ⟨y,b,d⟩ : ∃ y ∈ B, q x ≠ q y := by
    obtain ⟨u,h,v,k,t⟩ := mixed
    by_cases a : q x = q u
    · exact ⟨v,k,a.symm ▸ t⟩
    exact ⟨u,h,a⟩
  obtain ⟨z,o,zx,zy,ok⟩ := trim p base s sz m b d
  let C : Finset V := {x,y,z}
  have inc : C ⊆ B := insert_subset m (insert_subset b (singleton_subset_iff.mpr o))
  have size : C.card = 3 := by
    have xy : x ≠ y := fun a => d (congrArg q a)
    simp [C,xy,zx.symm,zy.symm]
  have t := p.replace (inc.trans s) size (show x ∈ C by simp [C]) e
    ⟨x,by simp [C],y,by simp [C],d⟩ (by rwa [← e])
  obtain ⟨f,hf,k⟩ := ih _ (card_erase_lt_of_mem l) _ (t.restrict (erase_subset ..))
  refine ⟨f,hf,fun u a g h => ?_,fun inj => ?_⟩
  · simpa [h] using k _ (mem_erase.mpr ⟨g,a⟩)
  have hit := k _ (mem_erase.mpr ⟨ne.symm,n⟩)
  rw [Function.update_self] at hit
  exact hit (fun _ a _ b => inj (inc a) (inc b))

theorem System.merge (p : System q W A r) (base : Proper q W c)
    (ih : SmallerRows q W A.card) (l : i ∈ A) (n : j ∈ A) (ne : i ≠ j)
    (a : x ∈ r i) (b : x ∈ r j) (other : q x ≠ j)
    (only : ∀ k ∈ A, ∀ y ∈ r k, q y = q x → y = x ∧ (k = i ∨ k = j)) :
    Served q W A r := by
  let B := (r i).erase x
  let C := (r j).erase x
  have bs : B ⊆ W := (erase_subset ..).trans (p.sub _ l)
  have cs : C ⊆ W := (erase_subset ..).trans (p.sub _ n)
  have two : B.card = 2 := by rw [show B = _ from rfl,card_erase_of_mem a,p.size _ l]
  have pair : C.card = 2 := by rw [show C = _ from rfl,card_erase_of_mem b,p.size _ n]
  have get : ∃ f, Proper q W f ∧ (∀ k ∈ A, k ≠ i → k ≠ j → ¬Set.InjOn f ↑(r k)) ∧
      (Set.InjOn f ↑B → Set.InjOn f ↑C → ∃ u ∈ B, ∃ v ∈ C, f u = f v) := by
    by_cases dis : Disjoint B C
    · have sz : (B ∪ C).card = 4 := by rw [card_union_of_disjoint dis,two,pair]
      obtain ⟨w,t,e⟩ := p.own j n
      have wm : w ∈ B ∪ C := mem_union_right _ (mem_erase.mpr
        ⟨fun k => other (k ▸ e),t⟩)
      have mix : Mixed q (B ∪ C) := by
        by_contra bad
        have same (z) (v : z ∈ B ∪ C) : q z = q w :=
          Classical.byContradiction fun g => bad ⟨z,v,w,wm,g⟩
        apply p.safe _ l _ n ne
        refine ⟨x,a,b,q w,fun g => other (g.trans e),?_,?_,?_⟩
        · exact fun _ m d => same _ (mem_union_left _ (mem_erase.mpr ⟨d,m⟩))
        · exact fun _ m d => same _ (mem_union_right _ (mem_erase.mpr ⟨d,m⟩))
        exact fun _ h k => Classical.byContradiction fun d =>
          disjoint_left.mp dis (mem_erase.mpr ⟨d,h⟩) (mem_erase.mpr ⟨d,k⟩)
      obtain ⟨f,hf,k,no⟩ := p.askFour base ih l n ne (union_subset bs cs) sz wm e mix
      refine ⟨f,hf,k,?_⟩
      intro il ir
      by_contra! fail
      apply no
      intro u m v s eq
      rcases mem_union.mp m with o|o <;> rcases mem_union.mp s with h|h
      · exact il o h eq
      · exact (fail _ o _ h eq).elim
      · exact (fail _ h _ o eq.symm).elim
      exact ir o h eq
    obtain ⟨w,t,e⟩ := not_disjoint_iff.mp dis
    obtain ⟨f,hf,k⟩ := ih _ ((card_le_card (erase_subset j _)).trans_lt
      (card_erase_lt_of_mem l)) _ (p.restrict ((erase_subset ..).trans (erase_subset ..)))
    exact ⟨f,hf,fun _ m u v => k _ (mem_erase.mpr ⟨v,mem_erase.mpr ⟨u,m⟩⟩),
      fun _ _ => ⟨w,t,w,e,rfl⟩⟩
  obtain ⟨f,hf,k,joint⟩ := get
  have pick : ∃ t < 4, (Set.InjOn f ↑B → ∃ u ∈ B, f u = t) ∧
      (Set.InjOn f ↑C → ∃ u ∈ C, f u = t) := by
    obtain ⟨u,m⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨v,h⟩ := card_pos.mp (show 0 < C.card by omega)
    by_cases il : Set.InjOn f ↑B
    · by_cases ir : Set.InjOn f ↑C
      · obtain ⟨s,g,t,o,r'⟩ := joint il ir
        exact ⟨_,hf.1 _ (bs g),fun _ => ⟨s,g,rfl⟩,fun _ => ⟨t,o,r'.symm⟩⟩
      exact ⟨_,hf.1 _ (bs m),fun _ => ⟨u,m,rfl⟩,fun h => (ir h).elim⟩
    exact ⟨_,hf.1 _ (cs h),fun h => (il h).elim,fun _ => ⟨v,h,rfl⟩⟩
  obtain ⟨t,bt,hb,hc⟩ := pick
  have back {s} (o : s ∈ A) (z : x ∈ r s)
      (h : Set.InjOn f ↑((r s).erase x) → ∃ u ∈ (r s).erase x, f u = t) :
      ¬Set.InjOn (shiftAt q f x t) ↑(r s) := by
    intro inj
    have same {u} (m : u ∈ (r s).erase x) : shiftAt q f x t u = f u :=
      ite_eq_right (fun g => (mem_erase.mp m).1 (only _ o _ (mem_erase.mp m).2 g).1)
    obtain ⟨w,m,g⟩ := h (fun _ l _ n eq => inj (mem_erase.mp l).2 (mem_erase.mp n).2
      ((same l).trans (eq.trans (same n).symm)))
    exact (mem_erase.mp m).1 (inj (mem_erase.mp m).2 z ((same m).trans (g.trans moveSelf.symm)))
  refine ⟨_,move hf (p.sub _ l a) bt,?_⟩
  intro s m
  by_cases u : s = i
  · subst s; exact back l a hb
  by_cases v : s = j
  · subst s; exact back n b hc
  exact serveMove (k s m u v) (fun w h g => (only _ m _ h g).2.elim u v)

end BK9.V3.Agreement.Triples
