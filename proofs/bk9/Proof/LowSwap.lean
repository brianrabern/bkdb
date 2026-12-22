import EightExcess

/-! # X §3. Repairing two intergroup conflicts deterministically -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S A B Q : Finset V} {P : Finset (Finset V)} {u v w : V} {c : V → ℕ}

/-- Permuting the positions of a group preserves a proper group colouring. -/
theorem GroupColour.swap (col : GroupColour P A c) (hu : u ∈ A) (hv : v ∈ A)
    (same : group P u = group P v) : GroupColour P A (c ∘ Equiv.swap u v) := by
  have aux (z) (hz : z ∈ A) :
      Equiv.swap u v z ∈ A ∧ group P (Equiv.swap u v z) = group P z := by
    by_cases zu : z = u
    · subst z
      rw [Equiv.swap_apply_left]
      exact ⟨hv,same.symm⟩
    by_cases zv : z = v
    · subst z
      rw [Equiv.swap_apply_right]
      exact ⟨hu,same⟩
    rw [Equiv.swap_apply_of_ne_of_ne zu zv]
    exact ⟨hz,rfl⟩
  refine ⟨fun z hz => col.bound _ (aux z hz).1,?_⟩
  intro a ha b hb eq h
  exact (Equiv.swap u v).injective (col.proper _ (aux a ha).1 _ (aux b hb).1
    ((aux a ha).2.trans (eq.trans (aux b hb).2.symm)) h)

def Safe (G : SimpleGraph V) (S : Finset V) (P : Finset (Finset V)) (c : V → ℕ) (v : V) :=
  ∀ z ∈ S \ ungrouped S P, (exterior G P).Adj v z → c v ≠ c z

namespace Eights
variable (m : Eights G S P)
include m

theorem choose_swap (inj : Set.InjOn (group P) ↑A)
    (hv : v ∈ eightLows G S P) (hw : w ∈ S) :
    ∃ u ∈ group P v, u ≠ v ∧ u ∉ A ∧ u ≠ w ∧ ¬ (exterior G P).Adj w u := by
  let Q := group P v
  obtain ⟨q,vq⟩ := m.on_group (low_position hv)
  have four : Q.card = 4 := m.four _ q
  have one : (Q ∩ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨aq,aa⟩ := mem_inter.mp ha
    obtain ⟨bq,ba⟩ := mem_inter.mp hb
    exact inj aa ba ((m.group_eq q aq).trans (m.group_eq q bq).symm)
  let F := if w ∈ Q then {w} else anchors G Q w
  have small : F.card ≤ 1 := by
    unfold F
    split
    · simp
    · exact m.single _ q four _ (mem_sdiff.mpr ⟨hw,by assumption⟩)
  have lt : (insert v ((Q ∩ A) ∪ F)).card < Q.card := by
    have := card_insert_le v ((Q ∩ A) ∪ F)
    have := card_union_le (Q ∩ A) F
    omega
  obtain ⟨u,uq,no⟩ := exists_mem_notMem_of_card_lt_card lt
  have ne : u ≠ v := fun eq => no (mem_insert.mpr (.inl eq))
  have miss : u ∉ F := fun h => no (mem_insert_of_mem (mem_union_right _ h))
  refine ⟨u,uq,ne,fun ua =>
    no (mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨uq,ua⟩))),?_⟩
  by_cases wq : w ∈ Q
  · rw [show F = {w} from ite_eq_left wq] at miss
    exact ⟨fun h => miss (mem_singleton.mpr h),
      fun e => e.2 ((m.group_eq q wq).symm ▸ uq)⟩
  rw [show F = anchors G Q w from ite_eq_right wq] at miss
  exact ⟨fun h => wq (h ▸ uq),fun e => miss (mem_anchors.mpr ⟨uq,e.1⟩)⟩

theorem repair (sub : A ⊆ highs G S) (inj : Set.InjOn (group P) ↑A)
    (col : GroupColour P (S \ ungrouped S P) c) (hv : v ∈ eightLows G S P)
    (hw : w ∈ eightLows G S P) (ne : v ≠ w) :
    ∃ d, GroupColour P (S \ ungrouped S P) d ∧ (∀ z ∈ A, d z = c z) ∧
      Safe G S P d v ∧ (Safe G S P c w → Safe G S P d w) := by
  by_cases safe : Safe G S P c v
  · exact ⟨c,col,fun _ _ => rfl,safe,id⟩
  unfold Safe at safe
  push Not at safe
  obtain ⟨x,hx,e,bad⟩ := safe
  obtain ⟨u,uq,uv,ua,uw,blocked⟩ := m.choose_swap inj hv (mem_filter.mp (mem_filter.mp hw).1).1
  have vp := low_position hv
  have wp := low_position hw
  have q := (m.on_group vp).1
  have up := m.on_position q uq
  have same := m.group_eq q uq
  let d := c ∘ Equiv.swap v u
  have fixed (z) (zv : z ≠ v) (zu : z ≠ u) : d z = c z := by
    simp [d,Equiv.swap_apply_of_ne_of_ne zv zu]
  have ok : Safe G S P d v := by
    intro z hz k
    have one : degIn G (S \ group P v) v ≤ 1 := by
      have := m.positions vp
      have := (mem_filter.mp (mem_filter.mp hv).1).2
      omega
    have eq := card_le_one.mp one x (mem_anchors.mpr
      ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,e.2⟩,e.1⟩) z (mem_anchors.mpr
        ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,k.2⟩,k.1⟩)
    rw [fixed z k.1.ne.symm (fun h => k.2 (h.symm ▸ uq)),← eq,← bad,
      show d v = c u by simp [d]]
    exact fun h => uv (col.proper u up v vp same h)
  refine ⟨d,col.swap vp up same.symm,?_,ok,?_⟩
  · intro z hz
    exact fixed z (fun h => disjoint_left.mp StaticCore.high_low (h ▸ sub hz)
      (mem_filter.mp hv).1) (fun h => ua (h ▸ hz))
  intro old z hz k
  by_cases zv : z = v
  · subst z
    exact (ok w wp k.symm).symm
  rw [fixed w ne.symm uw.symm,fixed z zv (fun h => blocked (h ▸ k))]
  exact old z hz k

theorem prescribed (d : (eightLows G S P).card = 2) (sub : A ⊆ highs G S)
    (inj : Set.InjOn (group P) ↑A) :
    ∃ c, FourOn G (S \ ungrouped S P) c ∧ ∀ z ∈ A, c z = 0 := by
  obtain ⟨v,w,ne,eq⟩ := card_eq_two.mp d
  have hv : v ∈ eightLows G S P := by simp [eq]
  have hw : w ∈ eightLows G S P := by simp [eq]
  obtain ⟨c,col,zero,_⟩ := m.prescribe_two (fun z h => m.high_position (sub h))
    (empty_subset _) (disjoint_empty_right _) inj (by simp)
  obtain ⟨f,a,af,safe,_⟩ := m.repair sub inj col hv hw ne
  obtain ⟨g,b,bf,safe',keep⟩ := m.repair sub inj a hw hv ne.symm
  have good (z) (hz : z ∈ S \ ungrouped S P) (lo : z ∈ lowPart G 4 S) : Safe G S P g z := by
    have hit : z ∈ eightLows G S P := mem_filter.mpr ⟨lo,m.four _ (m.on_group hz).1⟩
    rw [eq,mem_insert,mem_singleton] at hit
    rcases hit with rfl | rfl
    · exact keep safe
    · exact safe'
  refine ⟨g,⟨b.bound,?_⟩,fun z h => (bf z h).trans ((af z h).trans (zero z h))⟩
  intro i hi j hj e
  by_cases same : j ∈ group P i
  · have eq := m.group_eq (m.on_group hi).1 same
    exact fun h => e.ne (b.proper i hi j hj eq.symm h)
  have edge : (exterior G P).Adj i j := ⟨e,same⟩
  rcases m.high_or_low (mem_sdiff.mp hi).1 with ih | il
  · have jl := (m.high_or_low (mem_sdiff.mp hj).1).resolve_left
      (fun jh => same (m.separate i ih j jh e))
    exact (good j hj jl i hi edge.symm).symm
  exact good i hi il j hj edge

theorem impossible_two [Finite V] (pot : potential G S = 2)
    (d : (eightLows G S P).card = 2) : False := by
  obtain ⟨v,hv,two⟩ := m.two_contacts pot d
  obtain ⟨c,col,same⟩ := m.prescribed d (filter_subset ..) (m.different hv)
  apply m.critical.bad
  apply col.extend_repeats m.ungrouped_low
  intro u hu
  exact ⟨v,hv,row_repeats m.ungrouped_low two same,m.connected pot d u hu v hv⟩

theorem no_potential_two [Finite V] (pot : potential G S = 2) : False := by
  have := m.parity
  have := m.bound
  have := m.bounds
  have := m.zeros
  by_cases zero : (eightLows G S P).card = 0
  · exact (m.full zero).impossible_two pot
  by_cases two : (eightLows G S P).card = 2
  · exact m.impossible_two pot two
  exact m.no_four (by omega)

end Eights
end BK9.V3.Static
