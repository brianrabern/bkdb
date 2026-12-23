import Partition.AttachedContacts

/-! # A353 v2 VIII §1. Choose the joint maximum after the declaration maximum -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p r : Position V} {D I T : Finset V} {l k : Lift V} {x y : V}

/-- The original X reference is p. The new B reference is l. The current
state k maximises the number of H vertices originally on B. -/
structure Joint (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V)
    (D : Finset V) (l k : Lift V) : Prop where
  all : ∀ n, ReflTransGen (Transit G p D) l n → Histories.Compelled G p D n
  path : ReflTransGen (Transit G p D) l k
  best : ∀ n, ReflTransGen (Transit G p D) l n →
    (n.state.H ∩ l.state.B).card ≤ (k.state.H ∩ l.state.B).card

theorem joint_exists (m : Reverse.Minimum G) : ∃ p D l k, Joint G p D l k := by
  classical
  obtain ⟨p,D,l,h⟩ := Histories.compelled_exists m
  let := Fintype.ofFinite (Lift V)
  let states := univ.filter (ReflTransGen (Transit G p D) l)
  have own : l ∈ states := mem_filter.mpr ⟨mem_univ _,.refl⟩
  obtain ⟨k,hk,best⟩ := exists_max_image states
    (fun n => (n.state.H ∩ l.state.B).card) ⟨_,own⟩
  exact ⟨p,D,l,k,h,(mem_filter.mp hk).2,fun n path =>
    best n (mem_filter.mpr ⟨mem_univ _,path⟩)⟩

theorem Joint.stage (j : Joint G p D l k) : Stage G p D k := (j.all _ j.path).toStage

theorem Joint.base (j : Joint G p D l k) : Stage G p D l := (j.all _ .refl).toStage

theorem Joint.back (j : Joint G p D l k) : ReflTransGen (Transit G p D) k l :=
  j.base.terminal _ j.path

/-- This is the exact restriction available even in the third additional test. -/
theorem Joint.specified (j : Joint G p D l k) (m : Reverse.Minimum G)
    (a : Initiate G p D k.state x y r) (old : y ∈ l.state.B) : x ∈ l.state.B := by
  by_contra out
  have w := a.wide m
  have yb := (mem_anchors.mp (w.effect m).hit).1
  have yh := disjoint_left.mp (a.source.stable m).primary.disj yb
  have sub : insert y (k.state.H ∩ l.state.B) ⊆ r.H ∩ l.state.B := by
    rw [w.right]
    refine insert_subset (mem_inter.mpr ⟨mem_insert_self _ _,old⟩) ?_
    intro v hv
    obtain ⟨hh,hb⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun e => out (e ▸ hb),hh⟩),hb⟩
  have bound : (insert y (k.state.H ∩ l.state.B)).card ≤ (k.state.H ∩ l.state.B).card :=
    (card_le_card sub).trans (j.best _ (j.path.tail (a.advance (l := k))))
  rw [card_insert_of_notMem (fun h => yh (mem_inter.mp h).1)] at bound
  omega

/-- All available entrants and the departure are actual occupants.
A four on reference B is disjoint from them if x was on reference H. -/
theorem Joint.alternatives (j : Joint G p D l k) (m : Reverse.Minimum G)
    (a : Initiate G p D k.state x y r) (eq : k.rows I = anchors G k.state.B x)
    (sub : T ⊆ anchors G k.state.B x)
    (act : ∀ t ∈ T, ∃ s, Initiate G p D k.state x t s)
    (cap : (actualRows G p D k I).card ≤ 4 + T.card) : x ∈ l.state.B := by
  by_contra out
  have f : FourIndex G k I :=
    ⟨by rw [eq]; exact filter_subset _ _,by rw [eq]; exact (a.wide m).four m⟩
  have base := (f.walk m j.back).1
  have dis : Disjoint (l.rows I) (insert x T) := by
    apply disjoint_left.mpr
    intro v hv hit
    have old := base.sub hv
    rcases mem_insert.mp hit with e | t
    · exact out (e ▸ old)
    obtain ⟨s,u⟩ := act _ t
    exact out (j.specified m u old)
  have included : l.rows I ∪ insert x T ⊆ actualRows G p D k I :=
    union_subset (actualRows_in j.back I)
      (insert_subset (a.departure_row m eq) ((show T ⊆ k.rows I by rw [eq]; exact sub).trans
        (actualRows_in .refl I)))
  have bound := (card_le_card included).trans cap
  have xt : x ∉ T := fun h => (mem_anchors.mp (sub h)).2.ne rfl
  rw [card_union_of_disjoint dis,base.four.card_eq,card_insert_of_notMem xt] at bound
  omega

end BK9.V3.Partition
