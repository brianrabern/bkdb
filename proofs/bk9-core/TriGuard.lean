import TriSplit

/-! Forbid just one color when leaving the exceptional position
on a swappable port. This locks out both repeated positions. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}


inductive Slides (G : SimpleGraph V) (f : V → C) (r : V) : (V → C) → V → Prop
  | start : Slides G f r f r
  | step {g : V → C} {x y : V} : Slides G f r g x → Once G g x y →
      Slides G f r (update g x (g y)) y

omit [Fintype V] [DecidableRel G.Adj] in
theorem Slides.valid (p : Slides G f r g x) (h : Hole G f r) : Hole G g x := by
  induction p with
  | start => exact h
  | step _ s ih => exact s.slide ih

omit [Fintype V] [DecidableRel G.Adj] in
theorem Route.slides (p : Route G j k f r g x) : Slides G f r g x := by
  induction p with
  | start => exact .start
  | step _ _ _ s ih => exact ih.step s

structure Search (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C) (r : V) : Prop where
  bad : ¬G.Colorable 4
  cap : Cap G
  cov : ∀ i, G.degree i = 5 → ∃ Q, i ∈ Q ∧ Triple G Q
  single : ∀ Q, Triple G Q → ∀ {g x}, Slides G f r g x → x ∉ Q → Single G Q x
  hole : Hole G f r
  low : G.degree r ≤ 4

/-- Only triangles whose reachable entries are all thin need guards. -/
def Quiet (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C) (r : V) (Q : Finset V) :=
  ∀ i ∈ Q, ∀ {g x}, Slides G f r g x → x ∉ Q → G.Adj x i → Thin G Q (update g x (g i)) i

def Mark (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C) (r : V) (Q : Finset V)
    (j y : V) (b : C) :=
  j ∈ Q ∧ (∃ k ∈ Q, j ≠ k ∧ Twins G f r j k) ∧
    y ∈ Rest G Q j ∧ f y ≠ b ∧ ∀ z ∈ Rest G Q j, z ≠ y → f z = b

def Allow (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C) (r x : V) (a : C) :=
  ∀ Q, Triple G Q → Quiet G f r Q → ∀ j, ¬Mark G f r Q j x a

inductive Trace (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → C) (r : V) :
    ℕ → (V → C) → V → Prop
  | start : Trace G f r 0 f r
  | step {n : ℕ} {g : V → C} {x y : V} : Trace G f r n g x → Once G g x y → Allow G f r x (g y) →
      Trace G f r (n+1) (update g x (g y)) y

theorem Trace.slides (p : Trace G f r n g x) : Slides G f r g x := by
  induction p with
  | start => exact .start
  | step _ s _ ih => exact ih.step s

theorem Trace.hole (p : Trace G f r n g x) (H : Search G f r) : Hole G g x := by
  induction p with
  | start => exact H.hole
  | step _ s _ ih => exact s.slide ih

omit [DecidableEq V] in
theorem Triple.off (T : Triple G Q) (l : G.degree x ≤ 4) : x ∉ Q := by
  intro m
  rw [T.high _ m] at l
  omega

theorem Triple.same (T : Triple G Q) (A : Triple G R) (m : i ∈ Q) (l : i ∈ R) : Q = R := by
  apply eq_of_subset_of_card_le _ (by rw [A.size,T.size])
  intro a h
  by_cases e : i = a
  · exact e ▸ l
  exact A.closed _ l a (T.high _ h) (T.clique m h e)

theorem allowHigh (_H : Search G f r) (hi : G.degree x = 5) (a : C) : Allow G f r x a := by
  rintro Q T _ j ⟨m,_,s,_⟩
  obtain ⟨e,n⟩ := mem_sdiff.mp s
  exact n (T.closed j m x hi ((mem_neighborFinset ..).mp e))

theorem sameMates (H : Search G f r) (quiet : Quiet G f r Q) (T : Triple G Q) (path : Slides G f r g x)
    (m : j ∈ Q) (a : x ∈ Rest G Q j) (b : y ∈ Rest G Q j) (c : z ∈ Rest G Q j)
    (yx : y ≠ x) (zx : z ≠ x) : g y = g z := by
  obtain ⟨e,out⟩ := mem_sdiff.mp a
  rw [mem_neighborFinset] at e
  have h := path.valid H.hole
  have step := lowSlide H.bad h (T.low H.cap ⟨out,j,m,e⟩) e.symm
  let w := update g x (g j)
  have thin : Thin G Q w j := quiet j m path out e.symm
  have sz := spare_size T m (step.slide h)
  have sub : ({w x,w y,w z} : Finset C) ⊆ sparePair Q w j := by
    rw [← thin j m]
    exact insert_subset (mem_image_of_mem _ a) (insert_subset (mem_image_of_mem _ b)
      (singleton_subset_iff.mpr (mem_image_of_mem _ c)))
  have ne (u) (l : u ∈ Rest G Q j) (d : u ≠ x) : w x ≠ w u := by
    obtain ⟨p,n⟩ := mem_sdiff.mp l
    unfold w
    rw [update_self,update_of_ne d]
    exact h _ e.ne _ d ((mem_neighborFinset ..).mp p)
  by_contra diff
  have yz : w y ≠ w z := by unfold w; rw [update_of_ne yx,update_of_ne zx]; exact diff
  have big := card_le_card sub
  rw [card_eq_three.mpr ⟨_,_,_,ne y b yx,ne z c zx,yz,rfl⟩] at big
  change #(sparePair Q w j) = 2 at sz
  omega

theorem Mark.protect {b : C} (a : Mark G f r Q j y b) (H : Search G f r) (quiet : Quiet G f r Q)
    (T : Triple G Q) (p : Trace G f r n g x) :
    g y ≠ b ∧ (∀ z ∈ Rest G Q j, z ≠ y → g z = b) ∧ (x ∈ Rest G Q j → x = y) := by
  have m := a.1
  have l := a.2.2.1
  have hit {x g} (h : Slides G f r g x) (d : g y ≠ b)
      (all : ∀ z ∈ Rest G Q j, z ≠ y → g z = b) (mx : x ∈ Rest G Q j) : x = y := by
    by_contra ne
    obtain ⟨z,mz,k⟩ := exists_mem_notMem_of_card_lt_card
      (show #({x,y} : Finset V) < #(Rest G Q j) by rw [card_pair ne,Rest,T.outside m]; decide)
    simp only [mem_insert,mem_singleton,not_or] at k
    exact d ((sameMates H quiet T h m mx l mz (Ne.symm ne) k.1).trans (all _ mz k.2))
  have hold : g y ≠ b ∧ (∀ z ∈ Rest G Q j, z ≠ y → g z = b) := by
    induction p with
    | start => exact a.2.2.2
    | @step n g x w prev s pass ih =>
      constructor
      · by_cases eq : y = x
        · subst x; rw [update_self]
          exact fun e => pass Q T quiet j (e.symm ▸ a)
        rw [update_of_ne eq]; exact ih.1
      intro z mz ne
      rw [update_of_ne (show z ≠ x by rintro rfl; exact ne (hit prev.slides ih.1 ih.2 mz))]
      exact ih.2 _ mz ne
  exact ⟨hold.1,hold.2,hit p.slides hold.1 hold.2⟩

end Reopen.Door.Clear.Tri
