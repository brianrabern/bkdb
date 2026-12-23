import ThreeEdges
import CriticalCut

/-!
# Separation by exchanging one high

A position records the membership of each group and the vertex in
each spare place. The indices of the places are permanent. The local
rules below concern one witness or one move at a time. There is no
assumption about the history of a recorded edge.
-/

namespace ThreeEdges
open Finset SimpleGraph
variable {A I S J V : Type} [Fintype A] [DecidableEq I] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype A] in
private theorem start {l slots : List A} {ps : List (List A)} {a : A}
    (cov : Covers slots l ps) (ha : a ∈ slots) (free : ∀ b, ¬ Arrows l ps b a) :
    ∃ p, a :: p ∈ ps := by
  rcases List.mem_append.mp (cov.mem_iff.mpr ha) with h | h
  · exact (free a (.inl ⟨rfl,h⟩)).elim
  obtain ⟨p,hp,m⟩ := List.mem_flatten.mp h
  obtain ⟨u,v,rfl⟩ := List.append_of_mem m
  rcases List.eq_nil_or_concat u with rfl | ⟨t,b,rfl⟩
  · exact ⟨v,hp⟩
  · exact (free b (.inr ⟨_,hp,t,v,by simp⟩)).elim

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
Active means a surviving high in a nonreserved nonsingleton component. -/
structure Rules (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  outside : ∀ s a, B.spare s a ∉ B.member s (B.group a)
  few : ∀ s a z, B.qualifies (B.group a) z →
    ((insert (B.spare s a) (B.member s (B.group a))).filter (G.Adj z)).card ≤
      (B.member s (B.group a)).card
  trial : ∀ {s j a z}, B.occurs s j → z ∈ B.fixed → z ∈ B.vertices j →
    G.Adj (B.spare s a) z → ∀ u ∈ B.member s (B.group a), G.Adj u z
  closed : ∀ {s j w}, B.occurs s j → w ∈ B.fixed → w ∈ B.vertices j → B.Full G j w
  high : ∀ {s j i x}, B.occurs s j → B.active j i x →
    x ∈ B.member s i ∧ B.Full G j x
  mate : ∀ {s j i x}, B.occurs s j → B.active j i x →
    ∃ y ∈ B.member s i, y ≠ x ∧ B.Full G j y
  size : ∀ {s j i x}, B.occurs s j → B.active j i x →
    (B.member s i).card = (B.places i).card + 1
  boundary : ∀ {s j i x}, B.occurs s j → B.active j i x → ∀ u ∈ B.member s i,
    ∀ w ∈ B.fixed, G.Adj u w → w ∉ B.vertices j →
    ∀ z ∈ B.fixed, G.Adj u z → z ∉ B.vertices j → w = z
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

def Record (B : Board A I S J V) (G : SimpleGraph V) (s : S) (a b : A) (e : V × V) :=
  e.1 ∈ B.member s (B.group b) ∧ e.2 ∈ B.fixed ∧ G.Adj e.1 e.2 ∧
  ∃ z, B.Pick G (B.group a) (B.spare s a) z ∧ (z = e.2 ∨ G.Adj z e.2)

include r in
theorem absent {s j a b e} (h : B.occurs s j) (rec : B.Record G s a b e) :
    e.2 ∉ B.vertices j := by
  obtain ⟨_,hw,_,z,hz,eq | adj⟩ := rec
  · exact eq ▸ excluded r h hz
  · exact fun hin => excluded r h hz (r.closed h hw hin z hz.1 adj.symm)

/-- We only need different targets to have different recorded edges. -/
structure Records (B : Board A I S J V) (G : SimpleGraph V) (s : S)
    (R : Rel A) (f : A → A → V × V) : Prop where
  ok : ∀ {a b}, R a b → B.Record G s a b (f a b)
  unique : ∀ {a b c d}, R a b → R c d → f a b = f c d → b = d

def Valid (B : Board A I S J V) (G : SimpleGraph V) (R : Rel A) :=
  ∃ s f, B.Records G s R f

variable {s : S} {j : J} {R : Rel A} {f : A → A → V × V} {i k : I} {x u z w : V}
include r

/-- An incoming arrow uses up one group member. Two full members
are unavailable, and there is just one fewer place than members. -/
theorem free_place (h : B.occurs s j) (hx : B.active j i x) (d : B.Records G s R f) :
    ∃ a, B.group a = i ∧ ∀ c, ¬ R c a := by
  classical
  obtain ⟨y,hy,ne,fy⟩ := r.mate h hx
  obtain ⟨mx,fx⟩ := r.high h hx
  have size := r.size h hx
  by_contra! all
  have incoming : ∀ a ∈ B.places i, ∃ c, R c a :=
    fun a ha => all a (mem_filter.mp ha).2
  choose! src hs using incoming
  let edge (a : A) := f (src a) a
  have info (a) (ha : a ∈ B.places i) :
      (edge a).1 ∈ B.member s i ∧ (edge a).2 ∈ B.fixed ∧
      G.Adj (edge a).1 (edge a).2 ∧ (edge a).2 ∉ B.vertices j := by
    have ticket := d.ok (hs a ha)
    exact ⟨(mem_filter.mp ha).2 ▸ ticket.1, ticket.2.1, ticket.2.2.1, absent r h ticket⟩
  have bound : (B.places i).card ≤ (((B.member s i).erase x).erase y).card := by
    apply card_le_card_of_injOn (fun a => (edge a).1)
    · intro a ha
      obtain ⟨mem,fix,adj,out⟩ := info a ha
      exact mem_erase.mpr ⟨fun e => out (fy _ fix (e ▸ adj)),
        mem_erase.mpr ⟨fun e => out (fx _ fix (e ▸ adj)),mem⟩⟩
    · intro a ha b hb eq
      change (edge a).1 = (edge b).1 at eq
      obtain ⟨ma,fa,ea,oa⟩ := info a ha
      obtain ⟨_,fb,eb,ob⟩ := info b hb
      have same := r.boundary h hx _ ma _ fa ea oa _ fb (eq.symm ▸ eb) ob
      exact d.unique (hs a ha) (hs b hb) (Prod.ext eq same)
  have my := mem_erase.mpr ⟨ne,hy⟩
  have pos := card_pos.mpr ⟨y,my⟩
  rw [card_erase_of_mem my,card_erase_of_mem mx] at bound
  rw [card_erase_of_mem mx] at pos
  omega

/-- Overwrite the arrow out of a. All retained records have their fixed
endpoint outside the witness. This protects their member and makes the
new recorded edge fresh, even when the two groups coincide. -/
theorem overwrite (h : B.occurs s j) (d : B.Records G s R f)
    (hx : B.active j i x) (hu : B.active j k u) (ne : x ≠ u)
    (hz : B.Pick G i x z) (hw : B.Pick G k u w) (close : z = w ∨ G.Adj z w)
    {a b : A} (ha : B.group a = i) (hb : B.group b = k) :
    Can (B.Valid G) R a b := by
  classical
  obtain ⟨t,new,still,keep⟩ := r.move h hx a ha
  obtain ⟨mem,full⟩ := r.high h hu
  have inside := full w hw.1 hw.2.2
  have fresh {c e} (old : R c e) : (f c e).2 ≠ w :=
    fun eq => absent r h (d.ok old) (eq.symm ▸ inside)
  intro R' sub
  let f' (c e : A) := if c = a then (u,w) else f c e
  refine ⟨t,f',?_,?_⟩
  · intro c e ce
    rcases sub c e ce with ⟨rfl,rfl⟩ | ⟨ca,old⟩
    · simp only [f',ite_eq_left rfl,Record,new,ha,hb]
      exact ⟨keep _ _ mem ne.symm, hw.1,hw.2.2,z,hz,close⟩
    · have ticket := d.ok old
      have stays : (f c e).1 ≠ x := by
        intro eq
        exact absent r h ticket ((r.high h hx).2 _ ticket.2.1 (eq ▸ ticket.2.2.1))
      simp only [f',ite_eq_right ca,Record,still c ca]
      exact ⟨keep _ _ ticket.1 stays,ticket.2⟩
  · intro c e m n ce mn eq
    rcases sub c e ce with ⟨ca,eb⟩ | ⟨ca,old⟩ <;>
      rcases sub m n mn with ⟨ma,nb⟩ | ⟨ma,prev⟩
    · exact eb.trans nb.symm
    · exact (fresh prev (by simpa [f',ca,ma] using congrArg Prod.snd eq.symm)).elim
    · exact (fresh old (by simpa [f',ca,ma] using congrArg Prod.snd eq)).elim
    · exact d.unique old prev (by simpa [f',ca,ma] using eq)

def Separated (B : Board A I S J V) (G : SimpleGraph V) (s : S) :=
  ∀ ⦃j i k x u z w⦄, B.occurs s j → B.active j i x → B.active j k u → x ≠ u →
    B.Pick G i x z → B.Pick G k u w → z ≠ w ∧ ¬ G.Adj z w

/-- One position works simultaneously for every witness, every pair
of active highs and every qualified choice, including within a group. -/
theorem separate [Nonempty S] [Nonempty V] : ∃ s, B.Separated G s := by
  classical
  let slots := (univ : Finset A).toList
  have init : B.Valid G (fun _ _ => False) := by
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨s,fun _ _ => (v,v),fun nope => nope.elim,fun nope => nope.elim⟩
  obtain ⟨l,ps,cov,⟨s,f,d⟩,opt⟩ := separation slots (nodup_toList _) _ init
  refine ⟨s,?_⟩
  intro j i k x u z w h hx hu ne hz hw
  obtain ⟨a,ha,fa⟩ := free_place r h hx d
  obtain ⟨b,hb,fb⟩ := free_place r h hu d
  obtain ⟨p,hp⟩ := start cov (by simp [slots]) fa
  obtain ⟨q,hq⟩ := start cov (by simp [slots]) fb
  have deny (cl : z = w ∨ G.Adj z w) : False :=
    opt a b p q hp hq (overwrite r h d hx hu ne hz hw cl ha hb)
      (overwrite r h d hu hx ne.symm hw hz (cl.imp Eq.symm Adj.symm) hb ha)
  exact ⟨fun e => deny (.inl e),fun e => deny (.inr e)⟩

#print axioms separate
end Board
end ThreeEdges
