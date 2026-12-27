import TripleStars
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! One mixed label with three singleton ports, visible on just one
board. See docs/TRIANGLE_ISOLATED.md for the construction of the
local cuts and the projection inputs. -/
namespace TripleIsolated
open TripleGrowth TripleReplay Finset
open scoped Classical

variable {V L : Type} [Fintype L] {B : Board V L}
  {K : Finset L} {S : Finset V} {X Z : L}

/-- The guards already inside are retired. Other labels outside K
may have a chosen edge outside the cut, so they need only be clear. -/
def Trial (B : Board V L) (K : Finset L) (S : Finset V) : Prop :=
  ∃ J, B.Fixed J S ∧ (∃ d ∈ B.demands, d ∉ J) ∧ (J ∩ B.demands).Nonempty ∧
    ∀ l ∈ J, l ∉ K → B.Clear l S

theorem Trial.block (h : Trial B K S) (trap : B.Trapped) :
    ∃ l ∈ K, ¬ B.Clear l S := by
  obtain ⟨J,f,n,a,c⟩ := h
  obtain ⟨l,m,b⟩ := B.block trap f n a
  exact ⟨l,by by_contra out; exact b (c _ m out),b⟩

theorem Trial.need (h : Trial B K S) (trap : B.Trapped) : 3 ≤ B.room K S := by
  obtain ⟨l,m,b⟩ := h.block trap
  have := B.erase_room m S
  have := B.three b
  omega

/-- Two paths share a tip t. The edge of X out of m leads to w,
a second tip shared by two other paths. If their guard blocks,
one can complete one of those paths with a middle adding at most
degree_X(w) - 1 live incidences. -/
structure Collision (B : Board V L) where
  K : Finset L
  m : V
  t : V
  w : V
  mt : m ≠ t
  mw : m ≠ w
  tw : t ≠ w
  x : ℕ
  pos : 1 ≤ x
  trial : Trial B K {m,t,w}
  capM : B.room K {m} ≤ 1
  capT : B.room K {t} ≤ 1
  capW : B.room K {w} + x ≤ 4
  background : ∀ l ∈ K, l ∉ B.demands → B.useAt l t = 0 ∧ B.useAt l w + x + 2 ≤ 4
  guard : ∀ l ∈ K, l ∈ B.demands → B.useAt l m = 0 ∧ B.useAt l w ≤ 2
  reply : ∀ l ∈ K, l ∈ B.demands → B.useAt l t = 1 → B.useAt l w = 2 →
    ∃ q, q ∉ ({m,t,w} : Finset V) ∧ Trial B (K.erase l) {q,m,t,w} ∧
      (∑ r ∈ K.erase l, B.useAt r q) + 1 ≤ x

theorem collision (trap : B.Trapped) (A : Collision B) : False := by
  obtain ⟨l,k,b⟩ := A.trial.block trap
  have h := B.three b
  have e := B.erase_room k {A.m,A.t,A.w}
  have m := B.erase_room k {A.m}
  have t := B.erase_room k {A.t}
  have u := A.capM
  have v := A.capT
  have w := A.capW
  have x := A.pos
  have sum : B.room A.K {A.m,A.t,A.w} =
      B.room A.K {A.m} + (B.room A.K {A.t} + B.room A.K {A.w}) := by
    simp [Board.room,Board.used,sum_insert,A.mt,A.mw,A.tw,sum_add_distrib]
  simp only [Board.used,sum_insert (show A.m ∉ ({A.t,A.w} : Finset V) by simp [A.mt,A.mw]),
    sum_pair A.tw,sum_singleton] at h e m t
  by_cases d : l ∈ B.demands
  · obtain ⟨a,c⟩ := A.guard l k d
    obtain ⟨q,o,r,z⟩ := A.reply l k d (by omega) (by omega)
    have := r.need trap
    rw [B.insert_room _ o] at this
    omega
  obtain ⟨_,_⟩ := A.background l k d
  omega

/-- Three singleton edges. Only their support matters. -/
def Singles (B : Board V L) (Z : L) : Prop :=
  ∀ p, ∃ u v, u ≠ v ∧ (∀ w, 0 < B.mark Z p w false ↔ w = u ∨ w = v) ∧
    ∀ w, B.mark Z p w true = 0

/-- One singleton suffices to join two disjoint trials. -/
def OneSingle (B : Board V L) (Z : L) : Prop :=
  ∃ p, ∀ w, B.mark Z p w true = 0

theorem Singles.one (s : Singles B Z) : OneSingle B Z := by
  obtain ⟨_,_,_,_,h⟩ := s 0
  exact ⟨0,h⟩

theorem join {T U : Finset V} {t : V}
    (single : OneSingle B Z) (dis : Disjoint S T) (off : B.useAt Z t = 0)
    (sub : S ∪ T ⊆ U) (s : ¬ B.Clear Z (insert t S)) (r : ¬ B.Clear Z (insert t T)) :
    B.Clear Z U := by
  have hit (D : Finset V) (b : ¬ B.Clear Z (insert t D)) (p : C) :
      ∃ w ∈ D, 0 < B.wt Z p w := by
    obtain ⟨w,m,a⟩ := B.touch b p
    rcases mem_insert.mp m with rfl|h
    · have := B.port_le Z p w
      omega
    exact ⟨w,h,a⟩
  obtain ⟨p,z⟩ := single
  obtain ⟨x,hx,ax⟩ := hit S s p
  obtain ⟨y,hy,ay⟩ := hit T r p
  have ne : x ≠ y := by rintro rfl; exact disjoint_left.mp dis hx hy
  simp only [Board.wt,z,add_zero] at ax ay
  refine ⟨p,?_⟩
  intro i w _ m
  cases i
  · by_cases eq : w = x
    · exact ⟨y,sub (mem_union_right _ hy),eq.symm ▸ ne.symm,ay⟩
    exact ⟨x,sub (mem_union_left _ hx),Ne.symm eq,ax⟩
  simp [z] at m

/-- Both paths of the pair belong to one guard. The two trials add
one middle and its neighbor apiece. The common tip has no room. -/
structure Twins (B : Board V L) (Z : L) where
  K : Finset L
  t : V
  arm : Bool → Finset V
  apart : Disjoint (arm false) (arm true)
  tip : B.room K {t} = 0
  trial : ∀ i, Trial B K (insert t (arm i))
  both : Trial B K (insert t (arm false ∪ arm true))
  cap : ∀ i, B.room K (arm i) ≤ 4
  mono : ∀ i l, l ∈ K → l ≠ Z → l ∉ B.demands → B.used l (arm i) ≤ 2
  guard : ∀ i l, l ∈ K → l ∈ B.demands → B.Clear l (insert t (arm i))

theorem twins (trap : B.Trapped) (single : OneSingle B Z) (A : Twins B Z) : False := by
  have tip (l) (m : l ∈ A.K) : B.useAt l A.t = 0 := by
    have := B.erase_room m {A.t}
    rw [A.tip,Board.used,sum_singleton] at this
    omega
  have hit (i) : Z ∈ A.K ∧ ¬ B.Clear Z (insert A.t (A.arm i)) ∧
      B.room (A.K.erase Z) (A.arm i) ≤ 1 := by
    obtain ⟨l,k,b⟩ := (A.trial i).block trap
    have h := B.three b
    have cost : 3 ≤ B.used l (A.arm i) := by
      by_cases m : A.t ∈ A.arm i
      · rwa [insert_eq_of_mem m] at h
      unfold Board.used at h
      rwa [sum_insert m,tip l k,zero_add] at h
    have eq : l = Z := by
      by_contra ne
      have := A.mono i l k ne (fun d => b (A.guard i l k d))
      omega
    subst l
    have := B.erase_room k (A.arm i)
    have := A.cap i
    exact ⟨k,b,by omega⟩
  obtain ⟨k,a,r⟩ := hit false
  obtain ⟨_,b,s⟩ := hit true
  obtain ⟨l,m,c⟩ := A.both.block trap
  have ne : l ≠ Z := by
    rintro rfl
    exact c (join single A.apart (tip _ k) (subset_insert _ _) a b)
  have low := B.three c
  have h := B.erase_room (mem_erase.mpr ⟨ne,m⟩) (A.arm false ∪ A.arm true)
  rw [merge A.apart (A.K.erase Z)] at h
  by_cases u : A.t ∈ A.arm false ∪ A.arm true
  · rw [insert_eq_of_mem u] at low
    omega
  have e : B.used l (insert A.t (A.arm false ∪ A.arm true)) =
      B.useAt l A.t + B.used l (A.arm false ∪ A.arm true) := sum_insert u
  have := tip l m
  omega

/-- A tip shared by two clients with just four ends of X among
them. Each other client must meet one of the two far ends on the
third port. If these ends coincide we count the vertex only once.
The common-end trial is the union of the two paths with this vertex. -/
structure Fork (B : Board V L) (Z : L) (rest bonus : ℕ) where
  others : Finset V
  count : others.card = rest
  tip : V → V
  far : Bool → V
  pick : V → Bool
  meet : ∀ m ∈ others, far (pick m) = m ∨ far (pick m) = tip m
  apart : ∀ m ∈ others, tip m ∉ others
  crowded : ∀ i m n, m ∈ others → n ∈ others → m ≠ n →
    far i = tip m → far i = tip n →
    Nonempty (Collision B) ∨ ∃ K S, Trial B K S ∧ ∀ l ∈ K, B.used l S ≤ 2
  both : bonus = 1 → ∀ m n, m ∈ others → n ∈ others →
    far (pick m) ≠ far (pick n) → Nonempty (Twins B Z)

theorem fork (trap : B.Trapped) (single : OneSingle B Z) {r b : ℕ} (A : Fork B Z r b) :
    r ≤ 2 ∧ (b = 1 → r ≤ 1) := by
  have diff (m n) (hm : m ∈ A.others) (hn : n ∈ A.others) (ne : m ≠ n) :
      A.far (A.pick m) ≠ A.far (A.pick n) := by
    intro e
    have p := A.meet m hm
    have q := A.meet n hn
    rw [← e] at q
    rcases p with u|u
    · rw [u] at q
      exact A.apart n hn ((q.resolve_left ne) ▸ hm)
    rcases q with v|v
    · exact A.apart m hm ((v.symm.trans u) ▸ hn)
    rcases A.crowded _ m n hm hn ne u v with c|⟨K,S,t,a⟩
    · exact collision trap c.some
    obtain ⟨l,k,h⟩ := t.block trap
    have := a l k
    have := B.three h
    omega
  have inj : Set.InjOn A.pick A.others := by
    intro m hm n hn e
    by_contra ne
    exact diff m n hm hn ne (congrArg A.far e)
  have bound : (A.others.image A.pick).card ≤ 2 := card_le_univ _
  rw [card_image_of_injOn inj,A.count] at bound
  refine ⟨bound,fun e => ?_⟩
  by_contra! h
  obtain ⟨m,hm,n,hn,ne⟩ := one_lt_card.mp (show 1 < A.others.card by rwa [A.count])
  exact twins trap single (A.both e m n hm hn (diff m n hm hn ne)).some

#print axioms collision
#print axioms twins
#print axioms fork

/-- Group the clients of X by their tips. A bonus marks a pair of
mixed paths from the same demand. All the vertices here are on the
one board where Z survives. -/
structure Clients (B : Board V L) (X Z : L) where
  tips : Finset V
  mids : V → Finset V
  bonus : V → ℕ
  size : ∀ t ∈ tips, 1 ≤ (mids t).card ∧ (mids t).card ≤ 2
  off : ∀ t ∈ tips, t ∉ mids t
  apart : (tips : Set V).PairwiseDisjoint (fun t => insert t (mids t))
  ends : B.used X (tips.biUnion fun t => insert t (mids t)) ≤ 12
  degree : ∀ t ∈ tips, B.useAt X t ≤ 2
  block : ∀ t ∈ tips, ∀ m ∈ mids t, 3 ≤ B.useAt X t + B.useAt X m
  paid : ∀ t ∈ tips, bonus t ≤ 1 ∧ (bonus t = 1 →
    (mids t).card = 2 ∧ ∀ m ∈ mids t, B.useAt X m ≤ 1)
  port : ∀ t ∈ tips, (mids t).card = 2 → (∀ m ∈ mids t, B.useAt X m = 1) →
    Nonempty (Fork B Z ((∑ v ∈ tips, (mids v).card) - 2) (bonus t))

namespace Clients
variable (A : Clients B X Z)

noncomputable def paths := ∑ t ∈ A.tips, (A.mids t).card
noncomputable def bonuses := ∑ t ∈ A.tips, A.bonus t
noncomputable def cost (t : V) := B.used X (insert t (A.mids t))

theorem budget : (∑ t ∈ A.tips, A.cost t) ≤ 12 := by
  have h := A.ends
  unfold Board.used at h
  rw [sum_biUnion A.apart] at h
  exact h

/-- A single client costs three ends. Two cost at least five
unless both middles use just one each. -/
theorem localCost (t : V) (ht : t ∈ A.tips) :
    5 * (A.mids t).card ≤ 2 * A.cost t ∨
    ((A.mids t).card = 2 ∧ ∀ m ∈ A.mids t, B.useAt X m = 1) := by
  obtain ⟨lo,hi⟩ := A.size t ht
  have d := A.degree t ht
  have h := A.block t ht
  unfold cost Board.used
  rw [sum_insert (A.off t ht)]
  by_cases e : (A.mids t).card = 1
  · obtain ⟨m,eq⟩ := card_eq_one.mp e
    rw [eq] at h ⊢
    have := h m (by simp)
    simp only [sum_singleton,card_singleton]
    exact .inl (by omega)
  have two : (A.mids t).card = 2 := by omega
  obtain ⟨m,n,ne,eq⟩ := card_eq_two.mp two
  rw [eq] at h two ⊢
  rw [sum_pair ne,two]
  have := h m (by simp)
  have := h n (by simp)
  by_cases le : 5 ≤ B.useAt X t + (B.useAt X m + B.useAt X n)
  · exact .inl (by omega)
  refine .inr ⟨rfl,fun v hv => ?_⟩
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl <;> omega

theorem four (trap : B.Trapped) (single : OneSingle B Z) : A.paths ≤ 4 := by
  by_contra! bad
  have each (t) (ht : t ∈ A.tips) : 5 * (A.mids t).card ≤ 2 * A.cost t := by
    rcases A.localCost t ht with h|⟨two,one⟩
    · exact h
    have h := (fork trap single (A.port t ht two one).some).1
    unfold paths at bad
    omega
  have h := sum_le_sum each
  rw [← mul_sum,← mul_sum] at h
  have := A.budget
  unfold paths at bad
  omega

theorem load (trap : B.Trapped) (single : OneSingle B Z) : A.paths + A.bonuses ≤ 4 := by
  have p := A.four trap single
  have each (t) (ht : t ∈ A.tips) : 2 * A.bonus t ≤ (A.mids t).card := by
    obtain ⟨small,b⟩ := A.paid t ht
    by_cases e : A.bonus t = 1
    · have := (b e).1
      omega
    omega
  have h := sum_le_sum each
  rw [← mul_sum] at h
  change 2 * A.bonuses ≤ A.paths at h
  by_cases e : A.paths = 4
  · have none (t) (ht : t ∈ A.tips) : A.bonus t = 0 := by
      by_contra n
      obtain ⟨small,b⟩ := A.paid t ht
      have one : A.bonus t = 1 := by omega
      obtain ⟨two,u⟩ := b one
      have mid (m) (hm : m ∈ A.mids t) : B.useAt X m = 1 := by
        have := A.degree t ht
        have := A.block t ht m hm
        have := u m hm
        omega
      have z := (fork trap single (A.port t ht two mid).some).2 one
      unfold paths at e
      omega
    have z : A.bonuses = 0 := sum_eq_zero none
    omega
  omega
end Clients

#print axioms Clients.load

/-- At a middle which is also a tip the two clients cannot
be partitioned into disjoint groups. TRIANGLE_FOURTH §3 bounds that
load directly. Use the fork argument for all larger loads. -/
structure Full (B : Board V L) (X Z : L) where
  paths : ℕ
  bonuses : ℕ
  groups : 2 < paths + bonuses →
    ∃ U : Clients B X Z, U.paths = paths ∧ U.bonuses = bonuses

theorem Full.load (U : Full B X Z) (trap : B.Trapped) (single : OneSingle B Z) :
    U.paths + U.bonuses ≤ 4 := by
  by_cases e : 2 < U.paths + U.bonuses
  · obtain ⟨D,h,k⟩ := U.groups e
    rw [← h,← k]
    exact D.load trap single
  omega

#print axioms Full.load

/-- In the projection using the minority first color the edges are
ab, cd, ef. Here a,c are the two majority middles, b,d their tips,
and e,f the demand and minority middle. -/
theorem commonTip (a b c d e f u v : V)
    (apart : ∀ w, (w = a ∨ w = b) → (w = c ∨ w = d) → b = d)
    (out : ∀ w, (w = e ∨ w = f) → ¬ (w = a ∨ w = b) ∧ ¬ (w = c ∨ w = d))
    (p : (u = a ∨ u = b) ∨ (v = a ∨ v = b))
    (q : (u = c ∨ u = d) ∨ (v = c ∨ v = d))
    (r : (u = e ∨ u = f) ∨ (v = e ∨ v = f)) : b = d := by
  rcases r with h|h
  · exact apart v (p.resolve_left (out _ h).1) (q.resolve_left (out _ h).2)
  exact apart u (p.resolve_right (out _ h).1) (q.resolve_right (out _ h).2)

/-- A port missing a shared tip must meet both middles. If that
port is a singleton we can put both clients inside. -/
theorem noShared (trap : B.Trapped) (single : Singles B Z)
    (m n t : V) (ne : m ≠ n) (a : m ≠ t) (b : n ≠ t)
    (degree : B.useAt Z t ≤ 2)
    (left : ¬ B.Clear Z {m,t}) (right : ¬ B.Clear Z {n,t})
    (trial : Trial B K {m,n,t}) (k : Z ∈ K)
    (cap : B.room K {m,n,t} ≤ 6) : False := by
  have lo := B.three left
  have hi := B.three right
  obtain ⟨p,h⟩ := B.low_port (S := {t}) (l := Z) (n := 1)
    (by simpa [Board.used] using (show B.useAt Z t < 3 by omega))
  rw [sum_singleton] at h
  obtain ⟨u,v,_,_,z⟩ := single p
  have hit (w) (cross : ¬ B.Clear Z {w,t}) : 0 < B.mark Z p w false := by
    obtain ⟨y,hy,g⟩ := B.touch cross p
    rcases mem_insert.mp hy with eq|mem
    · subst y
      simpa [Board.wt,z] using g
    rw [mem_singleton.mp mem] at g
    omega
  have clear : B.Clear Z {m,n,t} := by
    refine ⟨p,?_⟩
    intro i w _ g
    cases i
    · by_cases e : w = m
      · exact ⟨n,by simp,e.symm ▸ ne.symm,hit n right⟩
      exact ⟨m,by simp,Ne.symm e,hit m left⟩
    simp [z] at g
  obtain ⟨l,hl,c⟩ := trial.block trap
  have out : l ≠ Z := by rintro rfl; contradiction
  have := B.erase_room k {m,n,t}
  have := B.erase_room (mem_erase.mpr ⟨out,hl⟩) {m,n,t}
  have := B.three c
  have cost : 4 ≤ B.used Z {m,n,t} := by
    simp only [Board.used,sum_insert (show m ∉ ({n,t} : Finset V) by simp [ne,a]),
      sum_pair a,sum_pair b] at lo hi ⊢
    omega
  omega

/-- A direct client spends all its middle contacts and, when there
is just one, one tip contact. The projection tests reserve three
contacts per second client. -/
structure Short (B : Board V L) (Z : L) (budget : ℕ := 6) where
  sites : Finset V
  mid : Finset V
  tip : V → V
  lock : V → ℕ
  extra : ℕ
  ends : B.used Z sites ≤ budget
  inside : mid ⊆ sites
  reach : ∀ m ∈ mid, B.useAt Z m = 1 → tip m ∈ sites ∧ tip m ∉ mid
  small : ∀ m ∈ mid, 1 ≤ B.useAt Z m ∧ B.useAt Z m ≤ 2
  cost : ∀ m ∈ mid, 3 ≤ B.useAt Z m + B.useAt Z (tip m)
  twice : ∀ t ∈ sites, (mid.filter fun m => tip m = t).card ≤ 2
  reservations : 3 * extra ≤ ∑ v ∈ sites, lock v
  reserved : ∀ v ∈ sites, 0 < lock v → lock v ≤ B.useAt Z v ∧ v ∉ mid ∧
    ∀ m ∈ mid, tip m = v → B.useAt Z m = 2

theorem short {budget : ℕ} (A : Short B Z budget) : 2 * A.mid.card + 3 * A.extra ≤ budget := by
  let f := A.mid.filter fun m => B.useAt Z m = 1
  let t (v) := (f.filter fun m => A.tip m = v).card
  have total : ∑ v ∈ A.sites, t v = f.card := by
    have e (v) : t v = ∑ m ∈ f, if A.tip m = v then 1 else 0 := by
      rw [← sum_filter]
      simp [t]
    simp_rw [e]
    rw [sum_comm]
    have g (m) (hm : m ∈ f) : (∑ v ∈ A.sites, if A.tip m = v then 1 else 0) = 1 := by
      simp [(A.reach m (mem_filter.mp hm).1 (mem_filter.mp hm).2).1]
    rw [sum_congr rfl g]
    simp
  have each (v) (hv : v ∈ A.sites) :
      (if v ∈ A.mid then B.useAt Z v else 0) + t v + A.lock v ≤ B.useAt Z v := by
    by_cases n : 0 < t v
    · obtain ⟨m,hm⟩ := card_pos.mp n
      obtain ⟨mf,e⟩ := mem_filter.mp hm
      obtain ⟨mi,y⟩ := mem_filter.mp mf
      have z := A.cost m mi
      rw [e] at z
      have out := (A.reach m mi y).2
      rw [e] at out
      rw [ite_eq_right out]
      have free : A.lock v = 0 := by
        by_contra! pos
        have := (A.reserved v hv (by omega)).2.2 m mi e
        omega
      have l : t v ≤ 2 := (card_le_card (filter_subset_filter
        (fun m => A.tip m = v) (filter_subset _ A.mid))).trans (A.twice v hv)
      omega
    by_cases h : 0 < A.lock v
    · obtain ⟨l,out,_⟩ := A.reserved v hv h
      rw [ite_eq_right out]
      omega
    split <;> omega
  have s := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,total,
    show (A.sites.filter fun v => v ∈ A.mid) = A.mid by
      ext v; simp only [mem_filter]; exact and_iff_right_of_imp (@A.inside v)] at s
  have e (m) (hm : m ∈ A.mid) :
      B.useAt Z m + (if B.useAt Z m = 1 then 1 else 0) = 2 := by
    obtain ⟨_,_⟩ := A.small m hm
    split <;> omega
  have g := sum_congr rfl e
  rw [sum_add_distrib,← sum_filter] at g
  simp at g
  have := A.reservations
  have := A.ends
  unfold Board.used at this
  unfold f at s
  omega
#print axioms noShared
#print axioms short

/-- Z with one use on each port loses a whole port on each of
the two targets it uses. -/
def Active (color : C → C) (z : C) := ∀ i, color i ≠ z

theorem isolated (color : C → C) {a b z : C} (ne : a ≠ b)
    (ha : ∃ i, color i = a) (hb : ∃ j, color j = b)
    (pair : ∀ i, color i = a ∨ color i = b) (oa : z ≠ a) (ob : z ≠ b) :
    ∀ w, Active color w ↔ w = z := by
  intro w
  constructor
  · intro h
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    have := h i
    have := h j
    unfold C at *
    omega
  rintro rfl i
  rcases pair i with h|h
  · exact fun eq => oa (eq.symm.trans h)
  · exact fun eq => ob (eq.symm.trans h)

/-- In each pair of other boards put a good board first. The
second can host a double receipt, paid by a reservation. Receiving
on both boards costs a bonus at a pair of the guard's own paths. -/
structure Receipts (G : Type) where
  guards : Finset G
  left : G → ℕ
  right : G → ℕ
  many : 12 ≤ guards.card
  first : ∀ g ∈ guards, left g ≤ 1
  second : ∀ g ∈ guards, right g ≤ 2

namespace Receipts
variable {G : Type} (A : Receipts G)
noncomputable def both := (A.guards.filter fun i => 0 < A.left i ∧ 0 < A.right i).card
noncomputable def extra := (A.guards.filter fun i => A.right i = 2).card
noncomputable def ordinary := ∑ i ∈ A.guards, (A.left i + A.right i)

theorem count : A.ordinary ≤ A.guards.card + A.both + A.extra := by
  have localBound (i) (hi : i ∈ A.guards) :
      A.left i + A.right i ≤ 1 + (if 0 < A.left i ∧ 0 < A.right i then 1 else 0)
        + (if A.right i = 2 then 1 else 0) := by
    have := A.first i hi
    have := A.second i hi
    split_ifs <;> omega
  have := sum_le_sum localBound
  simp only [sum_add_distrib,← sum_filter] at this
  simpa [ordinary,both,extra,sum_add_distrib] using this

/-- Each of the two unaffected boards has only two full
monochromatic backgrounds. Count their receipts and bonuses. -/
theorem lower (good bonuses paths paid : ℕ)
    (all : 3 * A.guards.card ≤ A.ordinary + good + paths)
    (pairs : A.both ≤ bonuses + paid) (bound : good + bonuses ≤ 4 * 3) :
    12 ≤ paths + paid + A.extra := by
  have := A.count
  have := A.many
  omega

theorem exclude {Y : L} (trap : B.Trapped) (single : Singles B Z)
    (U : Full B X Z) (W : Full B Y Z) (D : Short B Z)
    (good bonuses : ℕ) (bound : good + bonuses ≤ 4 * 3)
    (all : 3 * A.guards.card ≤ A.ordinary + good + (U.paths + W.paths + D.mid.card))
    (pairs : A.both ≤ bonuses + (U.bonuses + W.bonuses))
    (reserved : A.extra ≤ D.extra) : False := by
  have := A.lower _ _ _ _ all pairs bound
  have := U.load trap single.one
  have := W.load trap single.one
  have := short D
  omega

/-- In a star contraction set aside the one affected ordinary label,
if any, on both boards where it receives. Of those two projections
at least one is unchanged and hence receives at most one, unless
the original guard had a split. In that case its two projections
together receive at most two plus a single bonus. -/
theorem star (good bonuses other paid e d : ℕ)
    (bound : good + bonuses ≤ 4 * 3) (bad : other + paid ≤ 2 * 3)
    (exception : e + d ≤ 4) (ordinary : A.extra = 0)
    (all : 3 * A.guards.card ≤ A.ordinary + good + (other + e))
    (pairs : A.both ≤ bonuses + (paid + d)) : False := by
  have := A.lower _ _ _ _ all pairs bound
  omega
end Receipts

/-- At the center of a three-edge star the fourth slot has the
minority color. Contract along the singleton of this color. -/
theorem suppress (major minor x y : ℕ)
    (a : major + 2 ≤ 2) (b : minor + 1 ≤ 2)
    (c : x ≤ 2) (d : y + 1 ≤ 2) :
    major + x ≤ 2 ∧ minor + y ≤ 2 ∧ major + minor ≤ 1 := by omega

/-- The two forms of the graph-to-board reduction, after choosing the
unique target on which all three singleton ports survive. -/
def Projected (V L : Type) [Fintype L] : Prop :=
  ∃ (A : Receipts L) (good bonuses : ℕ), good + bonuses ≤ 4 * 3 ∧
    ((∃ (B : Board V L) (X Y Z : L) (U : Full B X Z) (W : Full B Y Z)
        (D : Short B Z), B.Trapped ∧ Singles B Z ∧
        3 * A.guards.card ≤ A.ordinary + good + (U.paths + W.paths + D.mid.card) ∧
        A.both ≤ bonuses + (U.bonuses + W.bonuses) ∧ A.extra ≤ D.extra) ∨
     (∃ other paid e d, other + paid ≤ 2 * 3 ∧ e + d ≤ 4 ∧ A.extra = 0 ∧
        3 * A.guards.card ≤ A.ordinary + good + (other + e) ∧
        A.both ≤ bonuses + (paid + d)))

theorem impossible (data : Projected V L) : False := by
  obtain ⟨A,g,b,h,main|starCase⟩ := data
  · obtain ⟨_,_,_,_,U,W,D,t,s,a,p,r⟩ := main
    exact A.exclude t s U W D g b h a p r
  obtain ⟨o,p,e,d,i,j,k,a,both⟩ := starCase
  exact A.star g b o p e d h i j k a both

/-- Only three spare rows can leave a single extra active label.
In the two-color case only one of the three boards needs reduction. -/
theorem rows (P : L → C → Prop) (F : Finset L)
    (red : TripleStars.Reduced P F V) (present : ∀ l ∈ F, ∃ z, P l z)
    (r terminals guards spare : ℕ)
    (account : terminals + 6 * (guards + F.card) + spare = r)
    (t : 15 ≤ terminals) (top : terminals ≤ 18) (g : 12 ≤ guards)
    (more : terminals < 18 → 14 ≤ guards)
    (reduce : terminals = 18 → guards = 12 → F.card = 3 → spare ≤ 3 →
      (∀ l ∈ F, (TripleStars.colors P l).card = 1) →
      guards ≤ 3 * F.card + 1 ∨
      (spare = 3 ∧ ∃ (color : C → C) (a b z : C), a ≠ b ∧
        (∃ i, color i = a) ∧ (∃ j, color j = b) ∧ (∀ i, color i = a ∨ color i = b) ∧
        z ≠ a ∧ z ≠ b ∧ ((∀ w, Active color w ↔ w = z) → Projected V L))) :
    112 ≤ r := by
  obtain ⟨lo,rigid⟩ := TripleStars.rigid P F red present
  by_contra! low
  rcases reduce (by omega) (by omega) (by omega) (by omega) (rigid (by omega)) with
    h|⟨_,color,a,b,z,ne,ha,hb,p,oa,ob,pr⟩
  · omega
  exact impossible (pr (isolated color ne ha hb p oa ob))

theorem order (r stationary selectors : ℕ) (low : 112 ≤ r)
    (pairs : r ≤ 3 * stationary - 3)
    (slots : r ≤ 6 * selectors) :
    39 ≤ stationary ∧ 19 ≤ selectors ∧ 58 ≤ stationary + selectors := by omega

#print axioms commonTip
#print axioms isolated
#print axioms Receipts.count
#print axioms Receipts.exclude
#print axioms Receipts.star
#print axioms suppress
#print axioms impossible
#print axioms rows
#print axioms order
end TripleIsolated
