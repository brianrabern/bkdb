import PairService

/-! # XI §4. Preserving two repeats at an isolated eight low -/

namespace BK9.V3.Static
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q A : Finset V} {P : Finset (Finset V)} {u v x y a b w : V} {c d : V → ℕ}

omit [Finite V] [DecidableEq V] in
theorem Repeat.preserve (h : Repeat G S c u) (keep : ∀ z, z ≠ b → d z = c z)
    (avoid : ¬ G.Adj u b) : Repeat G S d u := by
  intro inj
  apply h
  intro z hz r hr eq
  apply inj hz hr
  rw [keep _ (fun h => avoid (h ▸ (mem_anchors.mp hz).2)),
    keep _ (fun h => avoid (h ▸ (mem_anchors.mp hr).2)),eq]

omit [Finite V] in
theorem SevenPair.not_eight (p : SevenPair G S P x) (hv : v ∈ mates P x) :
    v ∉ eightLows G S P := by
  intro k
  have four := (mem_filter.mp k).2
  rw [p.same hv,p.three] at four
  contradiction

omit [Finite V] in
theorem void_group (hi : x ∈ sevenHighs G S P) (ha : a ∈ eightHighs G S P) :
    group P x ≠ group P a := by
  intro eq
  have three := (mem_filter.mp hi).2
  rw [eq,(mem_filter.mp ha).2] at three
  contradiction

omit [Finite V] in
theorem group_insert (inj : Set.InjOn (group P) ↑A)
    (diff : ∀ v ∈ A, group P x ≠ group P v) : Set.InjOn (group P) ↑(insert x A) := by
  intro u hu v hv eq
  rcases mem_insert.mp hu with rfl | k <;> rcases mem_insert.mp hv with rfl | j
  · rfl
  · exact (diff _ j eq).elim
  · exact (diff _ k eq.symm).elim
  exact inj k j eq

namespace Separate
variable (m : Separate G S P C)
include m

theorem complete (col : GroupColour P (highs G S) c)
    (served : ∀ x ∈ sevenHighs G S P, Served G S P c x)
    (main : (∃ x ∈ sevenHighs G S P, ¬ Disjoint (mates P x) C) ∨
      (∃ u ∈ ungrouped S P, Repeat G S c u)) : False := by
  have key : ∃ u ∈ C, u ∉ eightLows G S P ∧ Repeat G S c u := by
    rcases main with ⟨x,sx,h⟩ | ⟨u,free,rep⟩
    · obtain ⟨z,zm,zc⟩ := not_disjoint_iff.mp h
      obtain ⟨v,vm,rep⟩ := served x sx
      have p := m.pair sx
      have reach := Reach.mono ((clique_two_conn p.mate_clique).1 z zm v vm) p.lows
      exact ⟨v,m.comp.contains zc reach,p.not_eight vm,rep⟩
    exact ⟨u,m.all_free free,disjoint_left.mp Eights.low_disjoint free,rep⟩
  by_cases need : ∃ w ∈ eightLows G S P, w ∉ C
  · obtain ⟨w,low,miss⟩ := need
    have one : (sevenHighs G S P).card ≤ 1 := by
      have := card_pos.mpr (show (eightLows G S P).Nonempty from ⟨w,low⟩)
      have := m.two_base
      omega
    obtain ⟨x,sx⟩ := card_pos.mp m.positive
    obtain ⟨v,vm,rv⟩ := served x sx
    obtain ⟨u,uc,nu,ru⟩ := key
    have p := m.pair sx
    obtain ⟨q,wq⟩ := m.on_group (Eights.low_position low)
    have off {z} (lo : z ∈ lowPart G 4 S) (ne : z ∉ eightLows G S P) : z ∉ group P w :=
      fun zq => ne (mem_filter.mpr ⟨lo,by rw [m.group_eq q zq,(mem_filter.mp low).2]⟩)
    obtain ⟨b,bq,bh,bu,bv⟩ := m.avoid_two low (off (m.comp.sub uc) nu)
      (off (p.lows vm) (p.not_eight vm)) (mem_filter.mp (m.comp.sub uc)).1
      (mem_filter.mp (p.lows vm)).1
    have wl := (mem_filter.mp low).1
    have bill := ((toCliques m.toStatic).extra_eight low).1
    rw [m.zero_outside wl miss] at bill
    have := m.low_charge wl
    obtain ⟨a,ah,e⟩ := degIn_pos_iff.mp (show 0 < receipts G S P w by omega)
    obtain ⟨d,cd,keep,rep⟩ := m.copy_input col wl bh bq ah e
    apply m.finish cd ⟨u,uc,nu,ru.preserve keep bu⟩
    · intro z sz
      rw [card_le_one.mp one z sz x sx]
      exact ⟨v,vm,rv.preserve keep bv⟩
    intro z hz _
    rw [card_le_one.mp m.few_eight z hz w low]
    exact rep
  exact m.finish col key served (fun w hw miss => False.elim (need ⟨w,hw,miss⟩))

omit [Finite V] in
theorem set_input (col : GroupColour P (highs G S) c)
    (sx : x ∈ sevenHighs G S P) (sup : Supplies G S P x a) :
    ∃ d, GroupColour P (highs G S) d ∧ (∀ z, z ≠ x → d z = c z) ∧ Served G S P d x := by
  have p := m.pair sx
  have ne : a ≠ x := fun h => sup.off p (h.symm ▸ m.high_self p.high)
  exact ⟨_,m.copy col sx _ sup.1,fun _ h => Function.update_of_ne h _ _,
    sup.served p (by rw [Function.update_self,Function.update_of_ne ne])⟩

omit [Finite V] in
theorem group_of_supplier (sx : x ∈ sevenHighs G S P) (sup : Supplies G S P x a) :
    group P x ≠ group P a :=
  fun h => sup.off (m.pair sx) (h.symm ▸ m.high_self sup.1)

omit [Finite V] in
theorem eight_inj (sub : A ⊆ eightHighs G S P) (inj : Set.InjOn (group P) ↑A) :
    Set.InjOn (group P) ↑(sevenHighs G S P ∪ A) := by
  intro i hi j hj eq
  rcases mem_union.mp hi with l | l <;> rcases mem_union.mp hj with r | r
  · exact m.inj l r eq
  · exact False.elim (void_group l (sub r) eq)
  · exact False.elim (void_group r (sub l) eq.symm)
  exact inj l r eq

end Separate
end BK9.V3.Static
