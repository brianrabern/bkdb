import Support

/-!
# A support separation theorem for actual primary states

First fix the family of full states and the supply of direct swaps.
Only then choose holds. A change of holds uses just one full-to-full
exchange. In particular it never requires filling under restrictions.
-/

namespace ThreeEdges.Support
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj]

structure System (V I : Type) where
  index : V → I
  allowed : Sides V → Prop
  free : Sides V → Bool → V → Prop

namespace System
variable (F : System V I)

def current (K : Holds V) (s : Sides V) := F.allowed s ∧ Respects s K

def Realized (G : SimpleGraph V) (H : Holds V) :=
  Protected G H ∧ ∃ s, F.current H s

def Potential (G : SimpleGraph V) [DecidableRel G.Adj] (H : Holds V) (b : Bool) (x : V) :=
  ∃ s, F.current H s ∧ F.free s b x ∧ Release G (s b) x

/-- Simultaneous releases, or free ones in possibly different states. -/
def Conflict (G : SimpleGraph V) [DecidableRel G.Adj] (K : Holds V) (x y : V) :=
  Bare G x y ∧ ∃ b, (∃ s, F.current K s ∧ Release G (s b) x ∧ Release G (s b) y) ∨
    (F.Potential G K b x ∧ F.Potential G K b y)

/-- All hypotheses precede the choice of holds. A free vertex can
be tested alone, a nonfree one with its conflicting neighbour. -/
structure Local (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  seed : ∃ s, F.allowed s
  primary : ∀ s, F.allowed s → ∀ b, Primary G (s b) (s (!b)) ∧ Filled (s b) (s (!b))
  options : ∀ s, F.allowed s → ∀ b x y, Bare G x y → Release G (s b) x →
    (F.free s b x ∨ Release G (s b) y) →
    ∃ R D, R ⊆ anchors G (s (!b)) x ∧ Room F.index s b x R D ∧
      ∀ w ∈ R, F.allowed (exchange s b x w)

theorem Local.state {F : System V I} (h : F.Local G) {K s} (c : F.current K s) :
    Respects s K ∧ ∀ b, Primary G (s b) (s (!b)) ∧ Filled (s b) (s (!b)) :=
  ⟨c.2,h.primary s c.1⟩

variable {F} {x y : V} {K H : Holds V}

omit [Fintype V] [DecidableEq I] in
theorem Conflict.swap (e : F.Conflict G K x y) : F.Conflict G K y x := by
  obtain ⟨edge,b,⟨s,c,u,v⟩ | p⟩ := e
  · exact ⟨edge.symm,b,.inl ⟨s,c,v,u⟩⟩
  · exact ⟨edge.symm,b,.inr p.symm⟩

omit [Fintype V] [DecidableEq I] in
theorem Conflict.mono (sub : H ⊆ K) (e : F.Conflict G K x y) : F.Conflict G H x y := by
  have keep {s} (c : F.current K s) : F.current H s := ⟨c.1,fun v b m => c.2 v b (sub m)⟩
  obtain ⟨edge,b,⟨s,c,u,v⟩ | ⟨⟨s,c,f,u⟩,⟨t,d,g,v⟩⟩⟩ := e
  · exact ⟨edge,b,.inl ⟨s,keep c,u,v⟩⟩
  · exact ⟨edge,b,.inr ⟨⟨s,keep c,f,u⟩,⟨t,keep d,g,v⟩⟩⟩

omit [Fintype V] [DecidableEq I] in
theorem Conflict.source (e : F.Conflict G K x y) :
    ∃ b s, F.current K s ∧ Release G (s b) x := by
  obtain ⟨_,b,⟨s,c,u,_⟩ | ⟨⟨s,c,_,u⟩,_⟩⟩ := e <;> exact ⟨b,s,c,u⟩

variable (h : F.Local G) (degree : ∀ v, G.degree v ≤ 9)
include h degree

theorem fresh (e : F.Conflict G K x y) (k : F.Realized G K) (c : Bool) :
    (x,c) ∉ K := by
  obtain ⟨b,s,cur,rel⟩ := e.source
  obtain ⟨res,prim⟩ := h.state cur
  intro m
  obtain ⟨z,hz,edge⟩ := k.1 x c m
  have eq : c = b := by
    by_contra ne
    have diff : c = !b := by cases c <;> cases b <;> simp_all
    exact Finset.disjoint_left.mp (prim b).1.disj rel.1 (diff ▸ res x c m)
  subst c
  exact same_side degree (prim b).1 rel edge (res z _ hz)

/-- Either end can be sent to the opposite side. All old
holds remain in force. -/
theorem send (k : F.Realized G K)
    (e : F.Conflict G K x y)
    {b : Bool} {s : Sides V} (cur : F.current K s) (rel : Release G (s b) x)
    (test : F.free s b x ∨ Release G (s b) y)
    (bal : Holds.Balanced F.index (insert (x,!b) (insert (y,b) K))) :
    F.Realized G (insert (x,!b) (insert (y,b) K)) := by
  obtain ⟨res,prim⟩ := h.state cur
  obtain ⟨p,fill⟩ := prim b
  obtain ⟨R,D,support,room,allow⟩ := h.options s cur.1 b x y e.1 rel test
  have yn := (fill y).resolve_right (same_side degree p rel e.1)
  have xout : x ∉ R := fun m => (mem_anchors.mp (support m)).2.ne rfl
  have ne : (!b) ≠ b := by cases b <;> decide
  have here : ∀ v, (v,b) ∈ insert (x,!b) (insert (y,b) K) → v ∈ s b ∧ v ≠ x := by
    intro v m
    rcases mem_insert.mp m with a | m
    · exact (ne (Prod.mk.inj a).2.symm).elim
    rcases mem_insert.mp m with a | m
    · rw [(Prod.mk.inj a).1]
      exact ⟨yn,e.1.1.ne.symm⟩
    · exact ⟨res _ _ m,fun eq => fresh h degree e k b (eq ▸ m)⟩
  obtain ⟨w,hw,unused⟩ := spare room rel.1 xout (mem_insert_self ..) here bal
  refine ⟨?_,exchange s b x w,allow w hw,?_⟩
  · intro v c m
    rcases mem_insert.mp m with a | m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact ⟨y,by simp,e.1⟩
    rcases mem_insert.mp m with a | m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact ⟨x,mem_insert_self ..,e.1.symm⟩
    obtain ⟨z,mz,edge⟩ := k.1 v c m
    exact ⟨z,mem_insert_of_mem (mem_insert_of_mem mz),edge⟩
  · intro v c m
    by_cases eq : c = b
    · subst c
      simp only [exchange]
      exact mem_insert_of_mem (mem_erase.mpr (here v m).symm)
    have other : c = !b := by cases c <;> cases b <;> simp_all
    subst c
    simp only [exchange,ite_eq_right ne]
    rcases mem_insert.mp m with a | m
    · exact mem_insert.mpr (.inl (Prod.mk.inj a).1)
    rcases mem_insert.mp m with a | m
    · exact (ne (Prod.mk.inj a).2).elim
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun vw => unused (vw ▸ mem_insert_of_mem (mem_insert_of_mem m)),res _ _ m⟩)

theorem select :
    ∃ K, F.Realized G K ∧ Holds.Balanced F.index K ∧ ∀ x y, ¬ F.Conflict G K x y := by
  apply Holds.avoid
  constructor
  · obtain ⟨s,a⟩ := h.seed
    exact ⟨by simp [Protected],s,a,by simp [Respects]⟩
  · exact fun e => e.swap
  · exact fun k _ e => fresh h degree e k
  · exact fun sub e => e.mono sub
  · intro K x y k _ e bal
    obtain ⟨b,s,t,cs,ct,rx,ry,tx,ty⟩ : ∃ b s t, F.current K s ∧ F.current K t ∧
        Release G (s b) x ∧ Release G (t b) y ∧
        (F.free s b x ∨ Release G (s b) y) ∧ (F.free t b y ∨ Release G (t b) x) := by
      rcases e.2 with ⟨b,⟨s,c,u,v⟩ | ⟨⟨s,cs,fs,u⟩,⟨t,ct,ft,v⟩⟩⟩
      · exact ⟨b,s,s,c,c,u,v,.inr v,.inr u⟩
      · exact ⟨b,s,t,cs,ct,u,v,.inl fs,.inl ft⟩
    cases b with
    | false => exact send h degree k e cs rx tx bal
    | true =>
      rw [Holds.add,insert_comm] at bal ⊢
      exact send h degree k e.swap ct ry ty bal

/-- Separation holds simultaneously throughout the chosen family. -/
structure Separated (F : System V I) (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Holds V) : Prop where
  realized : F.Realized G K
  balanced : Holds.Balanced F.index K
  common : ∀ s, F.current K s → ∀ b x y, Release G (s b) x → Release G (s b) y →
    G.Adj x y → anchors G (s (!b)) x = anchors G (s (!b)) y
  potential : ∀ b x y, F.Potential G K b x → F.Potential G K b y → ¬ Bare G x y

theorem separate : ∃ K, F.Separated G K := by
  obtain ⟨K,k,bal,ok⟩ := select h degree
  refine ⟨K,k,bal,?_,?_⟩
  · intro s hs b x y rx ry adj
    by_contra ne
    obtain ⟨p,fill⟩ := (h.state hs).2 b
    exact ok x y ⟨bare_of_different degree p fill rx ry adj ne,b,.inl ⟨s,hs,rx,ry⟩⟩
  · exact fun b x y px py edge => ok x y ⟨edge,b,.inr ⟨px,py⟩⟩

/-- All releases are unheld. This applies even to a release that
does not participate in a conflict. -/
theorem unheld {s : Sides V} {b : Bool} (cur : F.current K s)
    (prot : Protected G K) (rel : Release G (s b) x) : (x,b) ∉ K := by
  intro m
  obtain ⟨z,hz,edge⟩ := prot x b m
  exact same_side degree ((h.state cur).2 b).1 rel edge (cur.2 z _ hz)

/-- After separation, a row of p releases sharing an eligible pool
retains at least p−1 choices of partner, plus the slack in Room.
Each works for every release in the row, one swap at a time. -/
theorem spares {s : Sides V} {b : Bool} {S R : Finset V} {D : Finset I}
    (cur : F.current K s) (sep : F.Separated G K)
    (space : Room F.index s b x R D)
    (row : ∀ v ∈ S, Release G (s b) v ∧ F.index v ∈ D)
    (allow : ∀ v ∈ S, ∀ w ∈ R, F.allowed (exchange s b v w)) :
    ∃ T ⊆ R, S.card ≤ T.card + 1 ∧
      R.card + S.card ≤ T.card + ((s b).filter fun v => F.index v ∈ D).card + D.card ∧
      ∀ v ∈ S, ∀ w ∈ T, F.current K (exchange s b v w) := by
  have free : ∀ v ∈ S, (v,b) ∉ K :=
    fun v hv => unheld h degree cur sep.realized.1 (row v hv).1
  have sub : S ⊆ ((s b).filter fun v => F.index v ∈ D) :=
    fun v hv => mem_filter.mpr ⟨(row v hv).1.1,(row v hv).2⟩
  have stay : ∀ v, (v,b) ∈ K → v ∈ s b ∧ v ∉ S :=
    fun v hv => ⟨cur.2 v b hv,fun z => free v z hv⟩
  have count := supply (s := s) (b := b) space.2.1 sub stay sep.balanced
  refine ⟨_,filter_subset (fun w => (w,!b) ∉ K) R,by have := space.2.2; omega,count,?_⟩
  intro v hv w hw
  obtain ⟨inR,out⟩ := mem_filter.mp hw
  refine ⟨allow v hv w inR,?_⟩
  intro u c hu
  by_cases e : c = b
  · subst c
    simp only [exchange]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => free v hv (eq ▸ hu),cur.2 u b hu⟩)
  have other : c = !b := by cases c <;> cases b <;> simp_all
  subst c
  simp only [exchange,ite_eq_right e]
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => out (eq ▸ hu),cur.2 u _ hu⟩)

#print axioms spares
#print axioms separate
end System
end ThreeEdges.Support
