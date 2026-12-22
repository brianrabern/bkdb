import SharedSeven

/-! # XI §4. Supplier choices and the final repair at an isolated eight low -/

namespace BK9.V3.Static
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q A : Finset V} {P : Finset (Finset V)} {u v x y a b w : V} {c : V → ℕ}

def Supplies (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (x a : V) :=
  a ∈ highs G S ∧ ∃ v ∈ mates P x, (exterior G P).Adj v a

def Served (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (c : V → ℕ) (x : V) :=
  ∃ v ∈ mates P x, Repeat G S c v

omit [Finite V] in
theorem Supplies.off (h : Supplies G S P x a) (p : SevenPair G S P x) : a ∉ group P x := by
  obtain ⟨_,v,hv,e⟩ := h
  rw [← p.same hv]
  exact e.2

omit [Finite V] in
theorem Supplies.served (h : Supplies G S P x a) (p : SevenPair G S P x) (eq : c x = c a) :
    Served G S P c x := by
  obtain ⟨hi,v,hv,e⟩ := h
  exact ⟨v,hv,p.copies (p.lows hv) p.high (by rw [p.same hv];exact p.high_self p.high) hi e eq⟩

structure Separate (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (C : Finset V) : Prop extends Positive G S P C where
  inj : Set.InjOn (group P) ↑(sevenHighs G S P)

namespace Separate
variable (m : Separate G S P C)
include m

omit [Finite V] in
theorem pair (sx : x ∈ sevenHighs G S P) : SevenPair G S P x := by
  refine ⟨toCliques m.toStatic,sx,?_⟩
  intro v hv
  obtain ⟨ne,vq⟩ := mem_erase.mp hv
  have q := m.group_mem (mem_filter.mp sx).1
  have eq := m.group_eq q vq
  apply (m.high_or_low (m.support _ q vq)).resolve_left
  intro hi
  exact ne (m.inj (mem_filter.mpr ⟨hi,by rw [eq,(mem_filter.mp sx).2]⟩) sx eq)

theorem different (free : u ∈ ungrouped S P) (ah : a ∈ highs G S) (bh : b ∈ highs G S)
    (ea : G.Adj u a) (eb : G.Adj u b) (ne : a ≠ b) : group P a ≠ group P b := by
  intro k
  obtain ⟨sa,sb⟩ := m.same_contact free ah bh ea eb ne k
  exact ne (m.inj sa sb k)

theorem supplier (sx : x ∈ sevenHighs G S P) : ∃ a, Supplies G S P x a := by
  have p := m.pair sx
  by_contra no
  have both (v) (hv : v ∈ mates P x) : extra G S P v = 2 := by
    have zero : receipts G S P v = 0 := card_eq_zero.mpr
      (filter_eq_empty_iff.mpr (fun a h k => no ⟨a,h,v,hv,k⟩))
    have eq := m.low_charge (p.lows hv)
    rw [zero,(p.extra_seven (p.lows hv) p.group_mem' (mem_erase.mp hv).2 p.three).1] at eq
    omega
  have le := (extras_mono p.lows).trans m.total.le
  rw [extras,sum_const_nat both,p.size'] at le
  omega

theorem other_supplier (sx : x ∈ sevenHighs G S P) (isolated : Disjoint (mates P x) C)
    (q : Q ∈ eights P) : ∃ a, Supplies G S P x a ∧ a ∉ Q := by
  have p := m.pair sx
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (mates P x).card by rw [p.size'];decide)
  have lo := p.lows hv
  have bill := m.low_charge lo
  rw [(p.extra_seven lo p.group_mem' (mem_erase.mp hv).2 p.three).1,
    m.zero_outside lo (disjoint_left.mp isolated hv),Nat.add_zero] at bill
  have out : v ∉ Q := by
    intro vq
    have k := p.same hv
    rw [m.group_eq (mem_filter.mp q).1 vq] at k
    have := (mem_filter.mp q).2
    rw [k,p.three] at this
    omega
  by_contra no
  apply m.two_in_group (mem_filter.mp q).1 (mem_filter.mp q).2 v
    (mem_sdiff.mpr ⟨(mem_filter.mp lo).1,out⟩)
  refine ⟨bill.ge,?_⟩
  intro a ha
  obtain ⟨hi,e⟩ := mem_anchors.mp ha
  exact by_contra fun miss => no ⟨a,⟨hi,v,hv,e⟩,miss⟩

omit [Finite V] in
theorem copy (col : GroupColour P (highs G S) c) (sx : x ∈ sevenHighs G S P)
    (a : V) (hi : a ∈ highs G S) :
    GroupColour P (highs G S) (Function.update c x (c a)) := by
  have p := m.pair sx
  apply col.update (col.bound _ hi)
  intro z zh same ne
  have zq : z ∈ group P x := same ▸ m.high_self zh
  exact False.elim (disjoint_left.mp StaticCore.high_low zh (p.lows (mem_erase.mpr ⟨ne,zq⟩)))

theorem avoid_two (low : w ∈ eightLows G S P) (uout : u ∉ group P w) (vout : v ∉ group P w)
    (us : u ∈ S) (vs : v ∈ S) : ∃ z ∈ group P w, z ∈ highs G S ∧ ¬G.Adj u z ∧ ¬G.Adj v z := by
  obtain ⟨q,wq⟩ := m.on_group (Eights.low_position low)
  have four := (mem_filter.mp low).2
  have one (a) (ha : a ∈ S) (no : a ∉ group P w) : (anchors G (group P w) a).card ≤ 1 :=
    m.single _ q four a (mem_sdiff.mpr ⟨ha,no⟩)
  have lt : (insert w (anchors G (group P w) u ∪ anchors G (group P w) v)).card <
      (group P w).card := by
    have le := card_insert_le w (anchors G (group P w) u ∪ anchors G (group P w) v)
    have := card_union_le (anchors G (group P w) u) (anchors G (group P w) v)
    have := one u us uout
    have := one v vs vout
    omega
  obtain ⟨z,zq,miss⟩ := exists_mem_notMem_of_card_lt_card lt
  rw [mem_insert,mem_union,not_or,not_or] at miss
  exact ⟨z,zq,m.eight_mate low zq miss.1,fun e => miss.2.1 (mem_anchors.mpr ⟨zq,e⟩),
    fun e => miss.2.2 (mem_anchors.mpr ⟨zq,e⟩)⟩

theorem finish (col : GroupColour P (highs G S) c)
    (main : ∃ u ∈ C, u ∉ eightLows G S P ∧ Repeat G S c u)
    (served : ∀ x ∈ sevenHighs G S P, Served G S P c x)
    (others : ∀ w ∈ eightLows G S P, w ∉ C → Repeat G S c w) : False := by
  obtain ⟨u,hu,_,rep⟩ := main
  apply m.repeat_finish col
  intro z zl
  by_cases zc : z ∈ C
  · exact ⟨u,m.comp.sub hu,rep,Reach.mono (m.comp.conn _ zc _ hu) m.comp.sub⟩
  rcases m.grouped_or_free zl with k | k | ⟨x,sx,zx⟩
  · exact False.elim (zc (m.all_free k))
  · exact ⟨z,zl,others _ k zc,.refl⟩
  obtain ⟨v,hv,r⟩ := served x sx
  have p := m.pair sx
  exact ⟨v,p.lows hv,r,Reach.mono ((clique_two_conn p.mate_clique).1 z zx v hv) p.lows⟩

end Separate
end BK9.V3.Static
