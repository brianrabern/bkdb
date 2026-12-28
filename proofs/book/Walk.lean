import Return

/-! # Stop at the first return

Only the reverse trials in the departing group must persist.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel K.Adj] {A T W L D : Finset V} {x : V}

/-- A walk from immediately after the exchange back to the original state.
While the group and old shore are undisturbed, 'kept' holds. A step either
preserves that condition or touches the shore or the group. Only
the union of the two shores at the touch matters for capacity. -/
structure Walk (G : SimpleGraph V) [DecidableRel G.Adj] (A L : Finset V) (x : V) where
  State : Type
  step : State → State → Prop
  start : State
  home : State
  path : Relation.ReflTransGen step start home
  ordinary : State → Finset V
  back : x ∈ ordinary home
  left : x ∉ A
  kept : State → Prop
  initial : kept start
  away : ∀ s, kept s → x ∉ ordinary s
  stays : ∀ s, kept s → A ⊆ ordinary s
  mate : V
  remains : mate ∈ A
  trial : V → V → Prop
  advance : ∀ s u, kept s → step s u → kept u ∨
    ∃ T K W, CriticalOn K T ∧ K ≤ G ∧ T ⊆ ordinary s ∧
      (mate ∈ T ∨ ∃ v ∈ A, v ∈ T) ∧
      A ⊆ W ∧ T ⊆ W ∧ (∀ v, trial v x → v ∈ W) ∧
      (∀ v ∈ T, degIn G T v ≤ 5) ∧
      (∀ v ∈ A ∩ T, degIn G W v ≤
        degIn G (insert x A) v + if v ∈ L then 1 else 0) ∧
      ∀ v w, trial v w → ∀ z ∈ T, z ≠ v → G.Adj w z → G.Adj v z

/-- The first return retains the replacement even if the witness omits it. -/
theorem Walk.first (p : Walk G A L x) :
    ∃ W T K, Return G K A T W L x ∧ (∀ v, p.trial v x → v ∈ W) ∧
      (∀ v ∈ T, degIn G T v ≤ 5) ∧
      ∀ v w, p.trial v w → ∀ z ∈ T, z ≠ v → G.Adj w z → G.Adj v z := by
  suffices aux : ∀ s, Relation.ReflTransGen p.step s p.home → p.kept s →
      ∃ W T K, Return G K A T W L x ∧ (∀ v, p.trial v x → v ∈ W) ∧
        (∀ v ∈ T, degIn G T v ≤ 5) ∧
        ∀ v w, p.trial v w → ∀ z ∈ T, z ≠ v → G.Adj w z → G.Adj v z from aux p.start p.path p.initial
  intro s path
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun k => (p.away _ k p.back).elim
  | @head s u step _ ih =>
    intro k
    rcases p.advance s u k step with next |
      ⟨T,K,W,crit,host,_,touch,old,sub,here,cap,capacity,law⟩
    · exact ih next
    have meets : (A ∩ T).Nonempty := by
      rcases touch with m | ⟨v,hv,t⟩
      · exact ⟨_,mem_inter.mpr ⟨p.remains,m⟩⟩
      · exact ⟨v,mem_inter.mpr ⟨hv,t⟩⟩
    exact ⟨W,T,K,⟨crit,host,old,sub,meets,p.left,capacity⟩,here,cap,law⟩

def Walk.Misses (p : Walk G A L x) (z : V) :=
  ∃ v w, p.trial v w ∧ z ≠ v ∧ G.Adj w z ∧ ¬ G.Adj v z

theorem Walk.stop (p : Walk G A L x) (miss : ∀ z ∈ D, p.Misses z) :
    ∃ W T K, Return G K A T W L x ∧ Disjoint D T := by
  obtain ⟨W,T,K,r,_,_,law⟩ := p.first
  refine ⟨W,T,K,r,Finset.disjoint_left.mpr ?_⟩
  intro z hz hin
  obtain ⟨v,w,ok,ne,adj,no⟩ := miss z hz
  exact no (law _ _ ok _ hin ne adj)

theorem Walk.remote (p : Walk G A L x) {w : V} (test : p.trial w x)
    (out : w ∉ A) (few : degIn G A w ≤ 3) (col : ColOn G A 4) :
    3 ≤ L.card ∨ 2 ≤ (L.filter fun v => ¬ G.Adj x v ∧ ¬ G.Adj w v).card := by
  classical
  obtain ⟨W,T,K,r,here,cap,law⟩ := p.first
  have sub : (A ∩ T) ∩ L ⊆ L := inter_subset_right
  rcases r.two_cuts col out (here w test) (fun v h => law w x test v (mem_inter.mp h).2
    (fun e => out (e ▸ (mem_inter.mp h).1))) few (cap w) with many | ⟨_,_,far⟩
  · exact .inl (many.trans (card_le_card sub))
  exact .inr (far.trans (card_le_card (filter_subset_filter _ sub)))

theorem Walk.two_lows (p : Walk G A L x) {w : V} (test : p.trial w x)
    (out : w ∉ A) (few : degIn G A w ≤ 3) (col : ColOn G A 4) : 2 ≤ L.card := by
  rcases p.remote test out few col with many | far
  · omega
  exact far.trans (card_le_card (filter_subset ..))

namespace Return
variable (r : Return G K A T W L x)
include r

/-- Four ordinary neighbours are already committed at a returning vertex. -/
theorem cost {v : V} (hv : v ∈ T) (near : D ⊆ anchors G A v) (off : Disjoint D T) :
    4 + D.card ≤ degIn G W v := by
  have sub : anchors K T v ∪ D ⊆ anchors G W v := by
    refine union_subset ?_ (near.trans (filter_subset_filter _ r.stays))
    intro u hu
    obtain ⟨m,e⟩ := mem_anchors.mp hu
    exact mem_anchors.mpr ⟨r.inside m,r.host e⟩
  have c := card_le_card sub
  rw [card_union_of_disjoint (off.symm.mono_left (show anchors K T v ⊆ T from filter_subset ..))] at c
  exact (Nat.add_le_add_right (r.critical.min_degree hv) _).trans c

theorem propagate {t v : V} (out : t ∉ T) (atA : t ∈ A) (adj : G.Adj v t)
    (fixed : v ∈ T → degIn G W v ≤ 4) : v ∉ T := by
  intro inside
  have c := r.cost inside (singleton_subset_iff.mpr (mem_anchors.mpr ⟨atA,adj⟩))
    (disjoint_singleton_left.mpr out)
  rw [card_singleton] at c
  have := fixed inside
  omega
end Return

/-- The two local Ore configurations. The small one permits extra host
edges. It specifies just the two vertices that may survive after the
triangle, its other high, and the fixed pair are removed. -/
structure Terminal (G : SimpleGraph V) [DecidableRel G.Adj] (A L : Finset V) (x : V) where
  walk : Walk G A L x
  triangle : Finset V
  three : triangle.card = 3
  near : triangle ⊆ anchors G A x
  clique : G.IsClique (triangle : Set V)
  fixed : ∀ v ∈ triangle, v ∉ L ∧ degIn G (insert x A) v ≤ 4
  missed : ∃ t ∈ triangle, walk.Misses t
  shape : (ColOn G A 4 ∧ L.card ≤ 1 ∧ degIn G A x ≤ 5) ∨
    ∃ c ∈ A, triangle ⊆ anchors G A c ∧ c ∉ L ∧ degIn G (insert x A) c ≤ 5 ∧
      ∃ P : Finset V, P.card ≤ 2 ∧ ∀ v ∈ A, v ∉ triangle → v ≠ c → v ∉ P →
        G.Adj v c ∧ v ∉ L ∧ degIn G (insert x A) v ≤ 4

theorem Terminal.impossible (p : Terminal G A L x) : False := by
  classical
  obtain ⟨t,ht,miss⟩ := p.missed
  obtain ⟨W,T,K,r,off⟩ := p.walk.stop (D := {t}) (by simpa using miss)
  have fixed {v : V} (hv : v ∈ A) (low : v ∉ L) (m : v ∈ T) :
      degIn G W v ≤ degIn G (insert x A) v := by
    simpa [low] using r.capacity v (mem_inter.mpr ⟨hv,m⟩)
  have gone : Disjoint p.triangle T := by
    apply Finset.disjoint_left.mpr
    intro v hv
    have no := disjoint_singleton_left.mp off
    by_cases e : v = t
    · exact e.symm ▸ no
    exact r.propagate no (mem_anchors.mp (p.near ht)).1 (p.clique hv ht e)
      (fun m => (fixed (mem_anchors.mp (p.near hv)).1 (p.fixed v hv).1 m).trans (p.fixed v hv).2)
  rcases p.shape with ⟨col,slack,deg⟩ | ⟨c,hc,near,low,maxc,P,small,rest⟩
  · have b := r.budget col p.near gone
    rw [p.three] at b
    omega
  have out : c ∉ T := by
    intro m
    have b := (r.cost m near gone).trans ((fixed hc low m).trans maxc)
    rw [p.three] at b
    omega
  apply r.tiny
  apply le_trans (card_le_card ?_) small
  intro v hv
  obtain ⟨va,vt⟩ := mem_inter.mp hv
  by_contra no
  obtain ⟨adj,lo,cap⟩ := rest v va (fun m => Finset.disjoint_left.mp gone m vt)
    (fun e => out (e ▸ vt)) no
  exact r.propagate out hc adj (fun m => (fixed va lo m).trans cap) vt

#print axioms Terminal.impossible
end ThreeEdges
