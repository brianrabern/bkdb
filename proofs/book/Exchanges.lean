import ThreeEdges
import CriticalCut

/-! # Separate witnesses with local choices
Only the departures and their excluded contacts are prescribed.
At a position any set of replacements certifying those exclusions works.
-/

namespace ThreeEdges
open Finset SimpleGraph
variable {I S J V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

structure Board (I S J V : Type) where
  member : S → I → Finset V
  pool : S → I → Finset V → Prop
  fixed : Finset V
  qualifies : S → I → Finset V → V → Prop
  occurs : S → J → Prop
  vertices : J → Finset V
  active : J → I → V → Prop

namespace Board
variable (B : Board I S J V)

def Full (G : SimpleGraph V) (j : J) (x : V) :=
  ∀ w ∈ B.fixed, G.Adj x w → w ∈ B.vertices j

structure Rules (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  high : ∀ {s j i x}, B.occurs s j → B.active j i x →
    x ∈ B.member s i ∧ B.Full G j x ∧ ∃ y ∈ B.member s i, y ≠ x ∧ B.Full G j y
  size : ∀ {s i T}, B.pool s i T → (B.member s i).card = T.card + 1
  outside : ∀ {s i T x}, B.pool s i T → x ∈ B.member s i → x ∉ T
  denied : ∀ {s j i T x z}, B.occurs s j → B.pool s i T → x ∈ T →
    B.qualifies s i T z → G.Adj x z → z ∉ B.vertices j
  move : ∀ {s j i T x a}, B.occurs s j → B.active j i x → B.pool s i T → a ∈ T →
    ∃ t, (∀ k u, u ∈ B.member s k → u ≠ x → u ∈ B.member t k) ∧
      (∀ k U, k ≠ i → B.pool s k U → B.pool t k U ∧
        ∀ z, B.qualifies s k U z → B.qualifies t k U z) ∧
      B.pool t i (insert x (T.erase a)) ∧
      ∀ z, B.qualifies s i T z → B.qualifies t i (insert x (T.erase a)) z

/-- Each prescription names a departing vertex and a contact to exclude. -/
abbrev Bans (I V : Type) := Finset (I × V × V)

def used (p : Bans I V) (i : I) :=
  (p.filter (fun a => a.1 = i)).image (fun a => a.2.1)

def Allows (p : Bans I V) (s : S) (i : I) (T : Finset V) :=
  B.pool s i T ∧ ∀ x z, (i,x,z) ∈ p → x ∈ T ∧ B.qualifies s i T z

def Keeps (p : Bans I V) (s : S) :=
  ∀ i x z, (i,x,z) ∈ p → ∃ T, B.Allows p s i T

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem extend {p s i T} (ok : B.Keeps p s) (pool : B.pool s i T) :
    ∃ U, B.Allows p s i U := by
  by_cases any : ∃ x z, (i,x,z) ∈ p
  · obtain ⟨x,z,h⟩ := any
    exact ok i x z h
  exact ⟨T,pool,fun x z h => (any ⟨x,z,h⟩).elim⟩

def Pick (G : SimpleGraph V) (p : Bans I V) (s : S) (i : I) (x z : V) :=
  z ∈ B.fixed ∧ G.Adj x z ∧ ∃ T, B.Allows p s i T ∧ B.qualifies s i T z

def Separated (G : SimpleGraph V) (p : Bans I V) (s : S) :=
  ∀ ⦃j i k x u z⦄, B.occurs s j → B.active j i x → B.active j k u → x ≠ u →
    B.Pick G p s i x z → ¬ B.Pick G p s k u z

abbrev State (S I V : Type) (keeps : Bans I V → S → Prop) :=
  {p : S × Bans I V // keeps p.2 p.1}

open scoped Classical in
noncomputable def blocked (G : SimpleGraph V) (p : State S I V B.Keeps) (i : I) :=
  (B.member p.val.1 i).filter fun x =>
    ∀ t, B.Keeps p.val.2 t → ∀ j, B.occurs t j → ¬ B.Full G j x

def conflict (G : SimpleGraph V) (p : State S I V B.Keeps) (i k : I) :=
  ∃ s j x u z, B.Keeps p.val.2 s ∧ (∀ i, B.blocked G p i ⊆ B.member s i) ∧
    B.occurs s j ∧ B.active j i x ∧ B.active j k u ∧
    x ≠ u ∧ B.Pick G p.val.2 s i x z ∧ B.Pick G p.val.2 s k u z

noncomputable def debt (G : SimpleGraph V) (p : State S I V B.Keeps) (i : I) : ℤ :=
  (used p.val.2 i).card - (B.blocked G p i).card

variable {B} {p q : Bans I V}

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem Allows.fewer {s i T} (a : B.Allows q s i T) (sub : p ⊆ q) :
    B.Allows p s i T := ⟨a.1,fun x z h => a.2 x z (sub h)⟩

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem Keeps.fewer {s} (a : B.Keeps q s) (sub : p ⊆ q) : B.Keeps p s := by
  intro i x z h
  obtain ⟨T,d⟩ := a i x z (sub h)
  exact ⟨T,d.fewer sub⟩

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [DecidableRel G.Adj] in
theorem Pick.fewer {s i x z} (a : B.Pick G q s i x z) (sub : p ⊆ q) : B.Pick G p s i x z := by
  obtain ⟨f,e,T,d,h⟩ := a
  exact ⟨f,e,T,d.fewer sub,h⟩

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [DecidableRel G.Adj] in
private theorem flip {p i k} (e : B.conflict G p i k) : B.conflict G p k i := by
  obtain ⟨s,j,x,u,z,h,f,a,b,d,c,g,v⟩ := e
  exact ⟨s,j,u,x,z,h,f,a,d,b,c.symm,v,g⟩

omit [Fintype I] [Fintype V] in
private theorem Allows.sub {s i T} (a : B.Allows p s i T) : used p i ⊆ T := by
  intro v hv
  obtain ⟨⟨k,x,z⟩,h,rfl⟩ := mem_image.mp hv
  obtain ⟨m,eq⟩ := mem_filter.mp h
  change k = i at eq
  subst k
  exact (a.2 x z m).1

variable (r : B.Rules G)
include r in
private theorem settle {p i k} (e : B.conflict G p i k) (paid : B.debt G p i ≤ 0) :
    ∃ q, (∀ a b, B.conflict G q a b → B.conflict G p a b) ∧
      Fintype.card (I × V × V) - q.val.2.card < Fintype.card (I × V × V) - p.val.2.card ∧ ∀ c,
      B.debt G q c ≤ B.debt G p c + (if c = i then 1 else 0) - (if c = k then 1 else 0) := by
  classical
  obtain ⟨s,j,x,u,z,holds,inside,h,hx,hu,ne,⟨_,xz,T,d,test⟩,hw⟩ := e
  have free (c v) (full : B.Full G j v) : v ∉ B.blocked G p c :=
    fun mem => (mem_filter.mp mem).2 s holds j h full
  obtain ⟨mx,fx,y,my,diff,fy⟩ := r.high h hx
  obtain ⟨mu,fu,_⟩ := r.high h hu
  have small := card_le_card (show insert x (insert y (B.blocked G p i)) ⊆ B.member s i
    from insert_subset mx (insert_subset my (inside i)))
  rw [card_insert_of_notMem (by simp [diff.symm,free i x fx]),
    card_insert_of_notMem (free i y fy),r.size d.1] at small
  unfold debt at paid
  obtain ⟨a,ha,unused⟩ := exists_mem_notMem_of_card_lt_card
    (show (used p.val.2 i).card < T.card by omega)
  obtain ⟨t,stay,other,new,keep⟩ := r.move h hx d.1 ha
  let Q := insert (i,x,z) p.val.2
  have more : p.val.2 ⊆ Q := subset_insert ..
  have here : B.Allows Q t i (insert x (T.erase a)) := by
    refine ⟨new,?_⟩
    intro v l m
    rcases mem_insert.mp m with eq|old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj eq).2
      exact ⟨mem_insert_self ..,keep _ test⟩
    have no : v ≠ a := fun eq => unused (mem_image.mpr ⟨(i,v,l),mem_filter.mpr ⟨old,rfl⟩,eq⟩)
    exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨no,(d.2 _ _ old).1⟩),keep _ (d.2 _ _ old).2⟩
  have ok : B.Keeps Q t := by
    intro c v l m
    by_cases eq : c = i
    · subst c; exact ⟨_,here⟩
    have old := (mem_insert.mp m).resolve_left (fun e => eq (Prod.mk.inj e).1)
    obtain ⟨U,f⟩ := holds _ _ _ old
    obtain ⟨g,all⟩ := other c U eq f.1
    refine ⟨U,g,?_⟩
    intro y b v
    have o := f.2 y b ((mem_insert.mp v).resolve_left (fun e => eq (Prod.mk.inj e).1))
    exact ⟨o.1,all _ o.2⟩
  let q : State S I V B.Keeps := ⟨(t,Q),ok⟩
  have sub (c) : B.blocked G p c ⊆ B.blocked G q c := by
    intro v m
    exact mem_filter.mpr ⟨stay _ _ (inside c m) (fun eq => free c x fx (eq ▸ m)),
      fun l hl => (mem_filter.mp m).2 l (hl.fewer more)⟩
  have gain : u ∈ B.blocked G q k := by
    refine mem_filter.mpr ⟨stay _ _ mu ne.symm,?_⟩
    intro v hv l hl full
    obtain ⟨U,g⟩ := hv i x z (mem_insert_self ..)
    obtain ⟨m,f⟩ := g.2 x z (mem_insert_self ..)
    exact r.denied hl g.1 m f xz (full z hw.1 hw.2.1)
  refine ⟨q,?_,?_,?_⟩
  · rintro c b ⟨v,l,m,n,o,allow,mem,rj,am,an,diff,a1,a2⟩
    exact ⟨v,l,m,n,o,allow.fewer more,fun g => (sub g).trans (mem g),
      rj,am,an,diff,a1.fewer more,a2.fewer more⟩
  · have lim := card_le_univ Q
    have fresh : (i,x,z) ∉ p.val.2 := fun m => r.outside d.1 mx (d.2 _ _ m).1
    change _ - #Q < _
    unfold Q at *
    rw [card_insert_of_notMem fresh] at lim ⊢
    omega
  intro c
  have inc : #(B.blocked G p c) + (if c = k then 1 else 0) ≤ #(B.blocked G q c) := by
    split
    · subst c
      exact card_lt_card ⟨sub k,fun e => free k u fu (e gain)⟩
    · simpa using card_le_card (sub c)
  have bound : #(used Q c) ≤ #(used p.val.2 c) + (if c = i then 1 else 0) := by
    unfold Q used
    rw [filter_insert]
    by_cases eq : c = i
    · subst c; simp only [ite_true,image_insert]
      exact card_insert_le ..
    simp [Ne.symm eq,eq]
  unfold debt
  change (#(used Q c) : ℤ) - _ ≤ _
  split_ifs at * <;> omega

include r in
theorem separate [Nonempty S] : ∃ p s, B.Keeps p s ∧ B.Separated G p s := by
  classical
  obtain ⟨s⟩ := ‹Nonempty S›
  let start : State S I V B.Keeps := ⟨(s,∅),by simp [Keeps]⟩
  obtain ⟨p,no⟩ := separation (B.conflict G)
    (fun p => Fintype.card (I × V × V) - p.val.2.card)
    (B.debt G) flip (settle r) start (by simp [debt,start,used])
  refine ⟨p.val.2,p.val.1,p.property,?_⟩
  intro j i k x u z h a b d c f
  exact no i k ⟨p.val.1,j,x,u,z,p.property,fun _ => filter_subset ..,h,a,b,d,c,f⟩

#print axioms separate
end Board
end ThreeEdges
