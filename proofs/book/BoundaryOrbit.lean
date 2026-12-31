import BoundaryTerminalCut

/-! # In three rounds a private colour must be gained -/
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

def Gain (T : Finset V) (c d : V → ℕ) :=
  ∃ x ∈ T, ∀ y ∈ T, y ≠ x → c y ≠ d x ∧ d y ≠ d x

def Round (T : Finset V) (a : ℕ) (c d : V → ℕ) :=
  (∀ x ∈ T, (c x = a ↔ d x ≠ a)) ∧ ¬ Gain T c d ∧
  ∃ b, ∃ x ∈ T, Uses c d x b ∧ ∀ y ∈ T, y ≠ x → ¬Uses c d y b

omit [DecidableEq V] in
theorem loss (s : T.card = 3) (h : Round T a c d) :
    ∃ x ∈ T, c x ≠ a ∧ ∀ y ∈ T, y ≠ x → c y ≠ c x ∧ d y ≠ c x := by
  obtain ⟨steps,n,b,x,i,m,t⟩ := h
  have u (y) (j : y ∈ T) (p : y ≠ x) : c y ≠ b ∧ d y ≠ b := not_or.mp (t y j p)
  rcases m with e|e
  · refine ⟨x,i,?_,by rw [e]; exact u⟩
    intro q
    obtain ⟨y,j,f⟩ := exists_mem_ne (show 1 < T.card by omega) x
    have k := u y j f
    have l := steps y j
    grind
  exact (n ⟨x,i,by rw [e]; exact u⟩).elim

theorem scarce (s : T.card = 3) (h : Round T a c d) (k : Round T a d f) :
    (T.filter fun x => c x = a).card ≤ 1 := by
  by_contra! many
  obtain ⟨i,hi,j,hj,n⟩ := one_lt_card.mp many
  obtain ⟨m,e⟩ := mem_filter.mp hi
  obtain ⟨l,g⟩ := mem_filter.mp hj
  obtain ⟨x,p,v,t⟩ := loss s h
  have u : x ≠ i := fun r => v (r.symm ▸ e)
  have w : x ≠ j := fun r => v (r.symm ▸ g)
  have eq : {x,i,j} = T := eq_of_subset_of_card_le
    (insert_subset p (insert_subset m (singleton_subset_iff.mpr l)))
    (by simp [u,w,n,s])
  have va := (h.1 i m).mp e
  have vb := (h.1 j l).mp g
  have same : d i = d j := by
    by_contra no
    apply h.2.1
    refine ⟨i,m,fun y q b => ?_⟩
    rw [← eq] at q
    simp only [mem_insert,mem_singleton] at q
    have r := (t i m u.symm).2
    have o : d x = a := by by_contra z; exact v ((h.1 x p).mpr z)
    grind
  obtain ⟨y,q,b,r⟩ := loss s k
  have o : d x = a := by by_contra z; exact v ((h.1 x p).mpr z)
  rw [← eq] at q
  simp only [mem_insert,mem_singleton] at q
  by_cases a' : i = y
  · exact (r _ l (by grind)).1 (by grind)
  have := (r _ m a').1
  grind

theorem three_rounds {g : V → ℕ} (s : T.card = 3)
    (h : Round T a c d) (k : Round T a d f) (l : Round T a f g) : False := by
  have m := scarce s h k
  have n := scarce s k l
  have u := card_filter_add_card_filter_not (s := T) (fun x => d x = a)
  rw [filter_congr (show ∀ x ∈ T, (¬d x = a) ↔ c x = a from fun x i => (h.1 x i).symm)] at u
  omega

open Score

/-- If each single move spoils the piece, we cannot keep making
simultaneous moves with no private gain. -/
theorem no_orbit (p : Piece G R P) (s : T.card = 3) (inc : T ⊆ R)
    (col : FourOn G R c) (sol : ListCol G P (palette G R c))
    (next : ∀ f, FourOn G R f → ListCol G P (palette G R f) →
      ∃ d, FourOn G R d ∧ (∀ x ∉ T, d x = f x) ∧ ¬Gain T f d ∧
        ∀ x ∈ T, f x ≠ d x ∧ ¬ListCol G P (palette G R (update f x (d x)))) : False := by
  obtain ⟨F,a,k,n,lock⟩ := single_colour p col.bound sol
  have step (f) (u : FourOn G R f) (q : ¬Bit (read R F f a)) :
      ∃ d, FourOn G R d ∧ ¬Bit (read R F d a) ∧ Round T a f d := by
    have ok : ListCol G P (palette G R f) := by_contra fun b => q (lock f u.bound b)
    obtain ⟨d,j,o,g,t⟩ := next f u ok
    have bad (x) (i : x ∈ T) : Bit (read R F (update f x (d x)) a) := by
      refine lock _ (fun y m => ?_) (t x i).2
      by_cases l : y = x
      · subst y; simpa using j.bound _ m
      rw [update_of_ne l]; exact u.bound _ m
    have b := (private_colour p u.bound ok s inc (fun _ i => j.bound _ (inc i))
      (fun _ i => (t _ i).1) (fun _ i => (t _ i).2)).2
    refine ⟨d,j,?_,?_,g,?_⟩
    · have z := overshoot s (fun x => read R F (update f x (d x)) a) _ q bad
      have e := add_moves R T F f d a
      have eq : together T f d = d := by
        funext v
        unfold together
        split
        · rfl
        next r => exact (o v r).symm
      rw [eq] at e
      rw [← e,add_sub_cancel] at z
      exact z
    · intro x i
      refine ⟨fun h r => (t x i).1 (h.trans r.symm),fun z => ?_⟩
      by_contra m
      apply q
      have eq : read R F f a = read R F (update f x (d x)) a := by
        unfold Score.read
        congr 1
        apply sum_congr rfl
        intro y _
        by_cases r : y = x
        · subst y; simp [m,z]
        rw [update_of_ne r]
      exact eq.symm ▸ bad x i
    obtain ⟨r,_,rest⟩ := b
    exact ⟨r,rest⟩
  obtain ⟨d,j,l,h⟩ := step _ col n
  obtain ⟨f,v,r,u⟩ := step _ j l
  obtain ⟨_,_,_,w⟩ := step _ v r
  exact three_rounds s h u w

#print axioms no_orbit
end ReturnTree
end ThreeEdges.Boundary
