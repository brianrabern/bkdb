import PositiveComponent

/-! # XI §4. Two seven highs belonging to the same group -/

namespace BK9.V3.Static
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q A : Finset V} {P : Finset (Finset V)} {u v x y a b : V}

namespace Minimum
variable (m : Minimum G S P)
include m

theorem same_contact (free : u ∈ ungrouped S P) (ah : a ∈ highs G S) (bh : b ∈ highs G S)
    (ea : G.Adj u a) (eb : G.Adj u b) (ne : a ≠ b) (same : group P a = group P b) :
    a ∈ sevenHighs G S P ∧ b ∈ sevenHighs G S P := by
  have q := m.group_mem ah
  rcases (toCliques m.toStatic).three_or_four m.zero q with three | four
  · exact ⟨mem_filter.mpr ⟨ah,three⟩,mem_filter.mpr ⟨bh,by rw [← same,three]⟩⟩
  have one := m.single _ q four _ (mem_sdiff.mpr ⟨(mem_filter.mp free).1,ungrouped_out free q⟩)
  exact False.elim (ne (card_le_one.mp one a (mem_anchors.mpr ⟨m.high_self ah,ea⟩)
    b (mem_anchors.mpr ⟨same.symm ▸ m.high_self bh,eb⟩)))

omit [Finite V] in
theorem seven_capacity (sx : x ∈ sevenHighs G S P) : degIn G (ungrouped S P) x ≤ 3 := by
  obtain ⟨hi,three⟩ := mem_filter.mp sx
  have le := StaticCore.degree_ungrouped (G := G) (S := S) (m.group_mem hi) x
  have add := degIn_union (G := G) (disjoint_sdiff (s := group P x) (t := S)) x
  rw [union_sdiff_of_subset (m.support _ (m.group_mem hi)),(mem_filter.mp hi).2] at add
  have := m.group_degree hi
  omega

theorem split_seven : (sevenHighs G S P).card = 1 ∧ (eightLows G S P).card = 1 ∨
    (sevenHighs G S P).card = 2 ∧ (eightLows G S P).card = 0 := by
  have := m.positive
  have := m.two_base
  omega

end Minimum

namespace Positive
variable (m : Positive G S P C)
include m

omit [Finite V] [DecidableEq V] m in
theorem pair_row (two : degIn G (highs G S) u = 2) :
    ∃ a ∈ highs G S, ∃ b ∈ highs G S, a ≠ b ∧ G.Adj u a ∧ G.Adj u b := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < degIn G (highs G S) u by omega)
  exact ⟨a,(mem_anchors.mp ha).1,b,(mem_anchors.mp hb).1,ne,(mem_anchors.mp ha).2,(mem_anchors.mp hb).2⟩

theorem shared_seven (eq : sevenHighs G S P = {x,y}) (ne : x ≠ y)
    (same : group P x = group P y) : False := by
  have sx : x ∈ sevenHighs G S P := by simp [eq]
  have sy : y ∈ sevenHighs G S P := by simp [eq]
  have xh := (mem_filter.mp sx).1
  have yh := (mem_filter.mp sy).1
  have n : (sevenHighs G S P).card = 2 := by rw [eq,card_pair ne]
  have g : (sevens P).card = 1 := by rw [← m.seven_image,eq];simp [same]
  have size := (m.ungrouped_size m.pot).2 n g
  obtain ⟨u,free,avoid,two⟩ := m.free_row (anchors G (ungrouped S P) x)
    (by have : (anchors G (ungrouped S P) x).card ≤ 3 := m.seven_capacity sx;omega)
  obtain ⟨a,ah,b,bh,ab,ea,eb⟩ := pair_row two
  have diff : group P a ≠ group P b := by
    intro k
    obtain ⟨sa,sb⟩ := m.same_contact free ah bh ea eb ab k
    rw [eq,mem_insert,mem_singleton] at sa sb
    apply avoid
    refine mem_anchors.mpr ⟨free,?_⟩
    rcases sa with ax | ay
    · exact ax ▸ ea.symm
    exact (sb.resolve_right (fun by' => ab (ay.trans by'.symm))) ▸ eb.symm
  obtain ⟨c,col,equal⟩ := m.prescribe_pair ah bh diff
  have main (v) (hv : v ∈ C) := Reach.mono (m.comp.conn _ hv u (m.all_free free)) m.comp.sub
  have ul := m.ungrouped_low free
  by_cases all : lowPart G 4 S ⊆ C
  · exact m.repeat_finish col (fun z hz =>
      ⟨u,ul,repeated ah bh ea eb ab equal,main _ (all hz)⟩)
  obtain ⟨v,vl,no⟩ := not_subset.mp all
  have q := m.group_mem xh
  have xq := m.high_self xh
  have yq : y ∈ group P x := same.symm ▸ m.high_self yh
  have outside (z) (zl : z ∈ lowPart G 4 S) (miss : z ∉ C) : z ∈ group P x := by
    rcases m.grouped_or_free zl with k | k | ⟨i,hi,zi⟩
    · exact False.elim (miss (m.all_free k))
    · have := card_pos.mpr (show (eightLows G S P).Nonempty from ⟨z,k⟩)
      have := m.two_base
      omega
    rw [eq,mem_insert,mem_singleton] at hi
    rcases hi with h | h
    · rw [h] at zi;exact (mem_erase.mp zi).2
    rw [h] at zi;exact same.symm ▸ (mem_erase.mp zi).2
  have vq := outside v vl no
  have k := ((toCliques m.toStatic).extra_seven vl q vq (mem_filter.mp sx).2).1
  rw [m.zero_outside vl no] at k
  have pos : 0 < receipts G S P v := by have := m.low_charge vl;omega
  obtain ⟨r,rh,edge⟩ := degIn_pos_iff.mp pos
  have choose : ∃ t ∈ group P x, t ∈ highs G S ∧ t ≠ a ∧ t ≠ b := by
    by_cases good : x ≠ a ∧ x ≠ b
    · exact ⟨x,xq,xh,good⟩
    refine ⟨y,yq,yh,?_⟩
    by_contra bad
    have ex : x = a ∨ x = b := by tauto
    have ey : y = a ∨ y = b := by tauto
    rcases ex with h | h <;> rcases ey with k | k
    · exact ne (h.trans k.symm)
    · exact diff (by rw [← h,← k,same])
    · exact diff (by rw [← k,← h,same])
    exact ne (h.trans k.symm)
  obtain ⟨t,tq,th,ta,tb⟩ := choose
  obtain ⟨d,cd,keep,rep⟩ := m.copy_input col vl th (by rw [m.group_eq q vq];exact tq) rh edge
  have same' : d a = d b := by rw [keep _ ta.symm,keep _ tb.symm,equal]
  apply m.repeat_finish cd
  intro z zl
  by_cases zc : z ∈ C
  · exact ⟨u,ul,repeated ah bh ea eb ab same',main _ zc⟩
  refine ⟨v,vl,rep,?_⟩
  by_cases zv : z = v
  · subst z; exact .refl
  exact .single ⟨m.clique _ q _ (outside _ zl zc) _ vq zv,vl⟩

end Positive
end BK9.V3.Static
