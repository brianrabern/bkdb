import ThreeEdges
import CriticalCut

/-!
# Separation by exchanging one high

One prescribed spare permanently disables the other end of a conflict.
We count disabled vertices directly. No edge records or paths are needed.
-/

namespace ThreeEdges
open Finset SimpleGraph
variable {A I S J V : Type} [Fintype A] [DecidableEq I] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

structure Board (A I S J V : Type) where
  group : A → I
  member : S → I → Finset V
  spare : S → A → V
  fixed : Finset V
  qualifies : I → V → Prop
  occurs : S → J → Prop
  vertices : J → Finset V
  active : J → I → V → Prop

namespace Board
variable (B : Board A I S J V)

def places (i : I) := univ.filter (fun a => B.group a = i)

def Full (G : SimpleGraph V) (j : J) (x : V) :=
  ∀ w ∈ B.fixed, G.Adj x w → w ∈ B.vertices j

def Pick (G : SimpleGraph V) (i : I) (x z : V) :=
  z ∈ B.fixed ∧ B.qualifies i z ∧ G.Adj x z

/-- Local hypotheses at a position after the domains have been fixed.
An active high can move and has a high mate. -/
structure Rules (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  outside : ∀ s a, B.spare s a ∉ B.member s (B.group a)
  few : ∀ s a z, B.qualifies (B.group a) z →
    ((insert (B.spare s a) (B.member s (B.group a))).filter (G.Adj z)).card ≤
      (B.member s (B.group a)).card
  trial : ∀ {s j a z}, B.occurs s j → z ∈ B.fixed → z ∈ B.vertices j →
    G.Adj (B.spare s a) z → ∀ u ∈ B.member s (B.group a), G.Adj u z
  high : ∀ {s j i x}, B.occurs s j → B.active j i x →
    x ∈ B.member s i ∧ B.Full G j x
  mate : ∀ {s j i x}, B.occurs s j → B.active j i x →
    ∃ y ∈ B.member s i, y ≠ x ∧ B.Full G j y
  size : ∀ {s j i x}, B.occurs s j → B.active j i x →
    (B.member s i).card = (B.places i).card + 1
  move : ∀ {s j i x}, B.occurs s j → B.active j i x → ∀ a, B.group a = i →
    ∃ t, B.spare t a = x ∧ (∀ c, c ≠ a → B.spare t c = B.spare s c) ∧
      ∀ k u, u ∈ B.member s k → u ≠ x → u ∈ B.member t k

variable {B} (r : B.Rules G)
include r in
theorem missing {s a z} (hz : B.Pick G (B.group a) (B.spare s a) z) :
    ∃ u ∈ B.member s (B.group a), ¬ G.Adj u z := by
  by_contra! all
  have many := r.few s a z hz.2.1
  rw [filter_true_of_mem,card_insert_of_notMem (r.outside s a)] at many
  · omega
  intro u hu
  rcases mem_insert.mp hu with rfl | hu
  · exact hz.2.2.symm
  · exact (all u hu).symm

include r in
theorem excluded {s j a z} (h : B.occurs s j) (hz : B.Pick G (B.group a) (B.spare s a) z) :
    z ∉ B.vertices j := by
  obtain ⟨u,hu,no⟩ := missing r hz
  exact fun inside => no (r.trial h hz.1 inside hz.2.2 u hu)

/-- Two contacts are interchangeable for exclusion if every witness
contains both or neither. This includes equality and fixed triangles. -/
def Together (B : Board A I S J V) (z w : V) :=
  ∀ ⦃s j⦄, B.occurs s j → (z ∈ B.vertices j ↔ w ∈ B.vertices j)

def Separated (B : Board A I S J V) (G : SimpleGraph V) (s : S) :=
  ∀ ⦃j i k x u z w⦄, B.occurs s j → B.active j i x → B.active j k u → x ≠ u →
    B.Pick G i x z → B.Pick G k u w → ¬ B.Together z w

/-- A position and the set of spare places we promise to leave alone. -/
def Keeps (B : Board A I S J V) (p : S × Finset A) (s : S) :=
  ∀ a ∈ p.2, B.spare s a = B.spare p.1 a

open scoped Classical in
noncomputable def blocked (B : Board A I S J V) (G : SimpleGraph V)
    (p : S × Finset A) (i : I) :=
  (B.member p.1 i).filter fun x =>
    ∀ t, B.Keeps p t → ∀ j, B.occurs t j → ¬ B.Full G j x

def Respects (B : Board A I S J V) (G : SimpleGraph V) (p : S × Finset A) (s : S) :=
  B.Keeps p s ∧ ∀ i, B.blocked G p i ⊆ B.member s i

def conflict (B : Board A I S J V) (G : SimpleGraph V) (p : S × Finset A) (i k : I) :=
  ∃ s j x u z w, B.Respects G p s ∧ B.occurs s j ∧ B.active j i x ∧ B.active j k u ∧
    x ≠ u ∧ B.Pick G i x z ∧ B.Pick G k u w ∧ B.Together z w

noncomputable def debt (B : Board A I S J V) (G : SimpleGraph V) (p : S × Finset A) (i : I) : ℤ :=
  ((p.2.filter fun a => B.group a = i).card : ℤ) - (B.blocked G p i).card

omit [Fintype A] [DecidableEq I] [DecidableEq V] [DecidableRel G.Adj] in
private theorem flip {p i k} (e : B.conflict G p i k) : B.conflict G p k i := by
  obtain ⟨s,j,x,u,z,w,h,f,a,b,d,c,g,t⟩ := e
  exact ⟨s,j,u,x,w,z,h,f,b,a,d.symm,g,c,fun _ _ v => (t v).symm⟩

include r in
private theorem settle {p i k} (e : B.conflict G p i k) (paid : B.debt G p i ≤ 0) :
    ∃ q, (∀ a b, B.conflict G q a b → B.conflict G p a b) ∧
      Fintype.card A - q.2.card < Fintype.card A - p.2.card ∧ ∀ c,
      B.debt G q c ≤ B.debt G p c + (if c = i then 1 else 0) - (if c = k then 1 else 0) := by
  classical
  obtain ⟨s,j,x,u,z,w,⟨holds,inside⟩,h,hx,hu,ne,hz,hw,close⟩ := e
  have free (c v) (full : B.Full G j v) : v ∉ B.blocked G p c :=
    fun mem => (mem_filter.mp mem).2 s holds j h full
  obtain ⟨mx,fx⟩ := r.high h hx
  obtain ⟨mu,fu⟩ := r.high h hu
  obtain ⟨y,my,d,fy⟩ := r.mate h hx
  have small := card_le_card (show insert x (insert y (B.blocked G p i)) ⊆ B.member s i
    from insert_subset mx (insert_subset my (inside i)))
  rw [card_insert_of_notMem (by simp [d.symm,free i x fx]),
    card_insert_of_notMem (free i y fy),r.size h hx] at small
  unfold debt at paid
  obtain ⟨a,ha,unused⟩ := exists_mem_notMem_of_card_lt_card
    (show (p.2.filter fun a => B.group a = i).card < (B.places i).card by omega)
  have ai := (mem_filter.mp ha).2
  have out : a ∉ p.2 := fun m => unused (mem_filter.mpr ⟨m,ai⟩)
  obtain ⟨t,new,still,stay⟩ := r.move h hx a ai
  let q := (t,insert a p.2)
  have back (v) (hv : B.Keeps q v) : B.Keeps p v := fun b hb =>
    (hv b (mem_insert_of_mem hb)).trans
      ((still b (fun eq => out (eq ▸ hb))).trans (holds b hb))
  have sub (c) : B.blocked G p c ⊆ B.blocked G q c := by
    intro v m
    exact mem_filter.mpr ⟨stay _ _ (inside c m) (fun eq => free c x fx (eq ▸ m)),
      fun l hl => (mem_filter.mp m).2 l (back l hl)⟩
  have gain : u ∈ B.blocked G q k := by
    refine mem_filter.mpr ⟨stay _ _ mu ne.symm,?_⟩
    intro v hv l hl full
    have eq := (hv a (mem_insert_self ..)).trans new
    have deny := excluded r hl (show B.Pick G (B.group a) (B.spare v a) z by rwa [ai,eq])
    have seen := full w hw.1 hw.2.2
    exact deny ((close hl).mpr seen)
  refine ⟨q,?_,?_,?_⟩
  · rintro c b ⟨v,l,m,n,o,f,⟨keep,mem⟩,tail⟩
    exact ⟨v,l,m,n,o,f,⟨back _ keep,fun g => (sub g).trans (mem g)⟩,tail⟩
  · have lim := card_le_univ q.2
    change _ - #(insert a p.2) < _
    change #(insert a p.2) ≤ _ at lim
    rw [card_insert_of_notMem out] at lim ⊢
    omega
  intro c
  have inc : #(B.blocked G p c) + (if c = k then 1 else 0) ≤ #(B.blocked G q c) := by
    split
    · subst c
      exact card_lt_card ⟨sub k,fun e => free k u fu (e gain)⟩
    · simpa using card_le_card (sub c)
  unfold debt
  change (({b ∈ insert a p.2 | B.group b = c} : Finset A).card : ℤ) - _ ≤ _
  rw [filter_insert,ai]
  have fresh : a ∉ p.2.filter (fun b => B.group b = c) := fun v => out (mem_filter.mp v).1
  by_cases e : i = c
  · rw [ite_eq_left e,card_insert_of_notMem fresh,ite_eq_left e.symm]
    split_ifs at inc ⊢ <;> omega
  rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
  split_ifs at inc ⊢ <;> omega

include r in
theorem separate [Nonempty S] : ∃ s, B.Separated G s := by
  classical
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨p,no⟩ := separation (B.conflict G) (fun p => Fintype.card A - p.2.card)
    (B.debt G) flip (settle r) (s,∅) (by simp [debt])
  refine ⟨p.1,?_⟩
  intro j i k x u z w h a b d c f
  have ok : B.Respects G p p.1 := ⟨fun _ _ => rfl,fun _ => filter_subset ..⟩
  exact fun e => no i k ⟨p.1,j,x,u,z,w,ok,h,a,b,d,c,f,e⟩

#print axioms separate
end Board
end ThreeEdges
