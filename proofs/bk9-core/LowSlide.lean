import ClearGraph

/-! A blank can be moved across an ordinary edge at no expense. -/
namespace Reopen.Door.Clear.LowEdge
open Finset Function Joint SimpleGraph
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g h : State W} {q r : Q}
  {x y z : W} {s t u : Slot} {a b i : C} {n : ℕ} {L : SimpleGraph W}

def Proper (L : SimpleGraph W) (g : State W) :=
  ∀ ⦃x y⦄, L.Adj x y → ∀ a, g x = some a → g y ≠ some a

structure Ready (B : Net W Q) (L : SimpleGraph W) (g : State W) : Prop extends Valid B g where
  proper : Proper L g

noncomputable def slide (g : State W) (x y : W) (a : C) := cut (put g x a) y

variable [Fintype W] [Fintype Q] [DecidableRel L.Adj]

structure Trap (B : Net W Q) (L : SimpleGraph W) [DecidableRel L.Adj] (f : State W) : Prop where
  simple : Simple B
  cap : ∀ x, deg B x + L.degree x ≤ 4
  good : Ready B L f
  least : ∀ g, Ready B L g → #(holes f) ≤ #(holes g)

structure AtHole (B : Net W Q) (L : SimpleGraph W) (f g : State W) (x : W) : Prop where
  good : Ready B L g
  count : #(holes g) = #(holes f)
  blank : g x = none

omit [Fintype Q] [DecidableRel L.Adj] in
theorem AtHole.shift (p : AtHole B L f g x) (val : g y = some a) (ok : Ready B L (slide g x y a)) :
    AtHole B L f (slide g x y a) y := by
  have xy : x ≠ y := by rintro rfl; rw [p.blank] at val; contradiction
  refine ⟨ok,?_,cutAt ..⟩
  have eq : holes (slide g x y a) = insert y ((holes g).erase x) := by
    ext v
    by_cases e : v = y
    · unfold holes; rw [mem_filter]; simp [e,slide]
    by_cases d : v = x
    · simp [d,holes,slide,cut,xy]
    simp [holes,e,d,slide,cut,put]
  have off : y ∉ (holes g).erase x := by simp [holes,val]
  have atX : x ∈ holes g := by simp [holes,p.blank]
  rw [eq,card_insert_of_notMem off,card_erase_add_one atX,p.count]

omit [Fintype W] [Fintype Q] [DecidableRel L.Adj] in
theorem properPut (P : Proper L g) (ok : ∀ y, L.Adj x y → g y ≠ some a) :
    Proper L (put g x a) := by
  intro v w e c l m
  by_cases h : v = x
  · subst v; rw [placed] at l; rw [putting _ _ _ _ e.ne.symm,← l] at m; exact ok _ e m
  rw [putting _ _ _ _ h] at l
  by_cases j : w = x
  · subst w; rw [placed] at m; rw [← m] at l; exact ok _ e.symm l
  rw [putting _ _ _ _ j] at m
  exact P e c l m

omit [Fintype W] [Fintype Q] [DecidableRel L.Adj] in
theorem properCut (P : Proper L g) (x : W) : Proper L (cut g x) := by
  intro v w e c l m
  simp only [cut] at l m
  split at l <;> split at m <;> first | contradiction | exact P e c l m

structure Bans (B : Net W Q) (L : SimpleGraph W) [DecidableRel L.Adj] (g : State W) (x : W) : Prop where
  full : deg B x + L.degree x = 4
  veto : ∀ q, Meets B q x → ¬Free B g q x
  cross : ∀ q a, ¬Accept B g q x a → ∀ r, r ≠ q → Accept B g r x a
  pass : ∀ y, L.Adj x y → ∀ a, g y = some a → ∀ q, Accept B g q x a
  color : ∀ y, L.Adj x y → ∃ a, g y = some a
  diff : ∀ y, L.Adj x y → ∀ z, L.Adj x z → g y = g z → y = z

theorem distinct (H : Trap B L f) (p : AtHole B L f g x) : Bans B L g x := by
  let T := (univ.filter fun q => Meets B q x).disjSum (L.neighborFinset x)
  have le : #T ≤ 4 := by
    unfold T
    rw [card_disjSum,card_neighborFinset_eq_degree]; exact H.cap x
  choose b hb using fun q => singleBan H.simple p.good.live q x
  let d : Q ⊕ W → C := Sum.elim b (fun y => (g y).getD 0)
  let bad : Q ⊕ W → C → Prop := Sum.elim (fun q c => ¬Accept B g q x c) (fun y c => g y = some c)
  have mark (i) (a) (m : bad i a) : d i = a := by
    cases i with
    | inl q => exact Classical.byContradiction fun ne => m (hb q a (Ne.symm ne))
    | inr y => change g y = some a at m; simp [d,m]
  have hit (q a) (v : ¬Accept B g q x a) : Sum.inl q ∈ T := by
    have u : Meets B q x := Classical.byContradiction fun e => v (away p.good.live e a)
    simp [T,u]
  have low (y) (e : L.Adj x y) : Sum.inr y ∈ T := by simp [T,e]
  have req (a) : ∃ i ∈ T, bad i a := by
    by_contra! none
    have yes (q) : Accept B g q x a :=
      Classical.byContradiction fun no => none _ (hit q a no) no
    have loc (q) := yes q _ (putting g x a) (placed ..)
    have r : Ready B L (put g x a) :=
      ⟨⟨fun q => (loc q).1,fun q w => p.good.dry q ((loc q).2 w)⟩,
        properPut p.good.proper (fun y e => none _ (low y e))⟩
    have eq : holes (put g x a) = (holes g).erase x := by
      ext v
      unfold holes
      rw [mem_filter,mem_erase,mem_filter]
      by_cases d : v = x <;> simp [put,d]
    have bound := H.least _ r
    rw [eq,← p.count] at bound
    exact (card_erase_lt_of_mem (show x ∈ holes g by simp [holes,p.blank])).not_ge bound
  have cover : univ ⊆ T.image d := by
    intro a _
    obtain ⟨i,m,v⟩ := req a
    exact mem_image.mpr ⟨i,m,mark _ _ v⟩
  have size := card_le_card cover
  rw [card_univ,Fintype.card_fin] at size
  have inj : Set.InjOn d T := injOn_of_card_image_eq (le_antisymm card_image_le (le.trans size))
  have used (i) (m : i ∈ T) : bad i (d i) := by
    obtain ⟨j,k,h⟩ := req (d i)
    exact inj k m (mark _ _ h) ▸ h
  refine ⟨?_,fun q h free => used (.inl q) (by simp [T,h]) (free _),?_,?_,?_,?_⟩
  · have eq := le_antisymm le (size.trans card_image_le)
    simp only [T,card_disjSum,card_neighborFinset_eq_degree] at eq; exact eq
  · intro q a v r ne
    by_contra no
    exact ne (Sum.inl.inj (inj (hit r a no) (hit q a v) ((mark (.inl r) a no).trans (mark (.inl q) a v).symm)))
  · intro y e a val q
    by_contra no
    cases (inj (low y e) (hit q a no) ((mark (.inr y) a val).trans (mark (.inl q) a no).symm))
  · exact fun y e => ⟨_,used _ (low y e)⟩
  · intro y e z k eq
    exact Sum.inr.inj (inj (low y e) (low z k) (by simp [d,eq]))

theorem walk (H : Trap B L f) (p : AtHole B L f g x) (e : L.Adj x y) (v : g y = some a) :
    AtHole B L f (slide g x y a) y := by
  have D := distinct H p
  have k (q) := D.pass y e a v q _ (putting g x a) (placed ..)
  have r : Valid B (put g x a) :=
    ⟨fun q => (k q).1,fun q w => p.good.dry q ((k q).2 w)⟩
  apply p.shift v
  refine ⟨(safeCut r.live y).valid r,?_⟩
  have ok : Proper L (put (cut g y) x a) := by
    apply properPut (properCut p.good.proper y)
    intro z j h
    by_cases d : z = y
    · simp [d] at h
    exact d (D.diff z j y e (((cutting _ _ _ d).symm.trans h).trans v.symm))
  have eq : slide g x y a = put (cut g y) x a := by
    ext w
    by_cases d : w = x
    · simp [slide,cut,d,e.ne]
    simp [slide,cut,put,d]
  exact eq.symm ▸ ok

/-- Only a jump through the named clique can disturb its marked ports. -/
inductive Run (B : Net W Q) (L : SimpleGraph W) (f : State W) : ℕ → State W → W → Prop where
  | start (x : W) (b : f x = none) : Run B L f 0 f x
  | step {n : ℕ} {g : State W} {x : W} (path : Run B L f n g x) (y : W) (a : C)
      (ok : AtHole B L f (slide g x y a) y) (copy : g y = some a)
      (rule : ∀ q, ¬Accept B g q x a → ∀ t, B q t = y → ¬Twin (view B f q) t.1) :
      Run B L f (n+1) (slide g x y a) y

theorem Run.atHole (H : Trap B L f) (p : Run B L f n g x) : AtHole B L f g x := by
  cases p with
  | start _ e => exact ⟨H.good,rfl,e⟩
  | step => assumption

omit [Fintype Q] [DecidableRel L.Adj] in
theorem Run.blank (p : Run B L f n g x) : g x = none := by
  cases p with
  | start _ e => exact e
  | step => exact cutAt ..

omit [Fintype Q] [DecidableRel L.Adj] in
theorem Run.untouched (p : Run B L f n g x) (ne : y ≠ x)
    (early : ∀ k h, Run B L f k h y → n ≤ k) : g y = f y := by
  induction p with
  | start => rfl
  | @step n g x path z a _ _ _ ih =>
    have diff : y ≠ x := by
      rintro rfl
      have := early _ _ path
      omega
    rw [show slide g x z a y = g y from (cutting _ _ _ ne).trans (putting _ _ _ _ diff)]
    exact ih diff (fun k l u => Nat.le_of_succ_le (early k l u))

end Reopen.Door.Clear.LowEdge
