import TipGroups

/-! # IX §2. Excluding the low triangle by identification -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C T Q : Finset V} {P : Finset (Finset V)} {x y u v : V}

namespace Tips
variable (p : Tips G S P T x y)
include p


variable [DecidableRel (LowTriangle.reduced G S T x y).Adj]

omit [Finite V] in
theorem high_iff : v ∈ highs (LowTriangle.reduced G S T x y) (insert x (LowTriangle.rest S T x y)) ↔ v ∈ (LowTriangle.rest S T x y) ∧ v ∈ highs G S := by
  obtain ⟨_,_,_,_,d,eq⟩ := p.low.degrees p.data.critical (p.data.cap _ p.low.hx)
    (p.data.cap _ p.low.hy)
  constructor
  · intro hi
    obtain ⟨h,deg⟩ := mem_filter.mp hi
    rcases mem_insert.mp h with rfl | k
    · omega
    exact ⟨k,mem_filter.mpr ⟨(mem_sdiff.mp k).1,(eq v k).trans deg⟩⟩
  rintro ⟨k,hi⟩
  exact mem_filter.mpr ⟨mem_insert_of_mem k,(eq v k).symm.trans (mem_filter.mp hi).2⟩

theorem four_high (q : Q ∈ eights P) : Q ⊆ highs (LowTriangle.reduced G S T x y) (insert x (LowTriangle.rest S T x y)) :=
  fun _ hv => p.high_iff.mpr ⟨p.retained q hv,p.full q hv⟩

theorem new_low (hi : v ∈ highs (LowTriangle.reduced G S T x y) (insert x (LowTriangle.rest S T x y))) : ¬ (LowTriangle.reduced G S T x y).Adj x v := by
  obtain ⟨vr,vh⟩ := p.high_iff.mp hi
  have q := p.surviving vr vh
  intro edge
  rcases ((p.low.reverse_join p.data.critical).split v vr).mp edge with ex | ey
  · exact p.outside q p.low.hx p.low.first (p.data.separate v vh x p.high.1 ex.symm)
  · exact p.outside q p.low.hy p.low.second (p.data.separate v vh y p.high.2 ey.symm)

theorem cap_low (lo : v ∈ lowPart (LowTriangle.reduced G S T x y) 4 (insert x (LowTriangle.rest S T x y))) : receipts (LowTriangle.reduced G S T x y) (insert x (LowTriangle.rest S T x y)) (eights P) v ≤ 2 := by
  have r := (mem_filter.mp lo).1
  rcases mem_insert.mp r with eqv | vr
  · subst v
    have no : anchors (exterior (LowTriangle.reduced G S T x y) (eights P)) (highs (LowTriangle.reduced G S T x y) (insert x (LowTriangle.rest S T x y))) x = ∅ :=
      filter_eq_empty_iff.mpr (fun _ h e => p.new_low h e.1)
    simp [receipts,degIn,no]
  have old : v ∈ lowPart G 4 S :=
    (p.data.high_or_low (mem_sdiff.mp vr).1).resolve_left (fun h =>
      disjoint_left.mp StaticCore.high_low (p.high_iff.mpr ⟨vr,h⟩) lo)
  refine le_trans (card_le_card ?_) (p.data.low_cap _ old)
  intro w hw
  obtain ⟨h,e⟩ := mem_anchors.mp hw
  obtain ⟨wr,wh⟩ := p.high_iff.mp h
  have q := p.surviving wr wh
  refine mem_anchors.mpr ⟨wh,((p.low.reverse_join p.data.critical).interior v vr w wr).mp e.1,?_⟩
  intro hit
  exact disjoint_left.mp StaticCore.high_low (p.full q (same_group.mp hit)) old

omit [Finite V] [DecidableRel (LowTriangle.reduced G S T x y).Adj] in
theorem clique (q : Q ∈ eights P) : CliqueOn (LowTriangle.reduced G S T x y) Q := by
  intro v hv w hw ne
  exact ((p.low.reverse_join p.data.critical).interior _ (p.retained q hv) _ (p.retained q hw)).mpr
    (p.data.clique _ (mem_filter.mp q).1 _ hv _ hw ne)

theorem single (q : Q ∈ eights P) (hv : v ∈ (insert x (LowTriangle.rest S T x y)) \ Q) : degIn (LowTriangle.reduced G S T x y) Q v ≤ 1 := by
  obtain ⟨h,no⟩ := mem_sdiff.mp hv
  rcases mem_insert.mp h with eqv | vr
  · subst v
    have empty : anchors (LowTriangle.reduced G S T x y) Q x = ∅ := filter_eq_empty_iff.mpr
      (fun _ h => p.new_low (p.four_high q h))
    simp [degIn,empty]
  have sub : anchors (LowTriangle.reduced G S T x y) Q v ⊆ anchors G Q v := by
    intro w hw
    obtain ⟨wq,e⟩ := mem_anchors.mp hw
    exact mem_anchors.mpr ⟨wq,
      ((p.low.reverse_join p.data.critical).interior _ vr _ (p.retained q wq)).mp e⟩
  exact (card_le_card sub).trans (p.data.single Q (mem_filter.mp q).1 (mem_filter.mp q).2
    v (mem_sdiff.mpr ⟨(mem_sdiff.mp vr).1,no⟩))

theorem reduced_full : Full (LowTriangle.reduced G S T x y) (insert x (LowTriangle.rest S T x y)) (eights P) := by
  have core : StaticCore (LowTriangle.reduced G S T x y) (insert x (LowTriangle.rest S T x y)) (eights P) := by
    refine ⟨p.low.critical p.data.critical,fun ore => p.data.nonOre (p.low.reverse_ore p.data.critical ore),
      p.low.cap p.data.critical p.data.cap,fun _ q _ h => mem_insert_of_mem (p.retained q h),
      fun _ q => (mem_filter.mp q).2.le,
      fun _ q _ r ne => p.data.disjoint _ (mem_filter.mp q).1 _ (mem_filter.mp r).1 ne,
      ?_,?_,fun _ q _ h _ _ k ne => p.clique q _ h _ k ne,?_,fun _ lo => p.cap_low lo⟩
    · intro Q q
      obtain ⟨v,vq,_⟩ := p.data.contains _ (mem_filter.mp q).1
      exact ⟨v,vq,p.four_high q vq⟩
    · intro v hv
      obtain ⟨vr,hi⟩ := p.high_iff.mp hv
      exact ⟨_,p.surviving vr hi,p.data.high_self hi⟩
    intro v hv w hw e
    obtain ⟨vr,hi⟩ := p.high_iff.mp hv
    obtain ⟨wr,wh⟩ := p.high_iff.mp hw
    exact mem_group.mpr ⟨_,p.surviving vr hi,p.data.high_self hi,
      p.data.separate v hi w wh (((p.low.reverse_join p.data.critical).interior _ vr _ wr).mp e)⟩
  exact ⟨⟨⟨core,fun _ q => p.clique q,fun _ q _ _ hv => p.single q hv⟩,
    fun _ q => (mem_filter.mp q).2⟩,fun _ q => p.four_high q⟩

omit [DecidableRel (LowTriangle.reduced G S T x y).Adj] in
theorem impossible : False := by
  classical
  exact p.reduced_full.impossible_two
    ((p.low.potential_preserved p.data.critical).symm.trans (p.data.small_cases p.pos).1)

end Tips

theorem no_tips (m : Static G S P) (pos : 0 < (smallHighs G S P).card)
    (T : Finset V) (x y : V) : ¬ LowTriangle G S T x y :=
  fun low => Tips.impossible ⟨m,low,pos⟩

omit [Finite V] in
theorem ungrouped_component (m : StaticCore G S P) (comp : Component G (ungrouped S P) C)
    (outside : ∀ v ∈ C, ∀ w ∈ lowPart G 4 S, G.Adj v w → w ∈ ungrouped S P) :
    Component G (lowPart G 4 S) C :=
  ⟨comp.sub.trans m.ungrouped_low,comp.nonempty,comp.conn,
    fun _ hv _ hw e => comp.closed _ hv _ (outside _ hv _ hw e) e⟩

theorem cycle (m : Static G S P) (comp : Component G (lowPart G 4 S) C)
    (reg : ∀ v ∈ C, degIn G C v = 2)
    (free : (smallHighs G S P).card = 0 → C ⊆ ungrouped S P) : CycleData G S P C :=
  ⟨m,comp,reg,free,fun pos => m.no_tips pos⟩

theorem no_small_cycle (m : Static G S P) (pos : 0 < (smallHighs G S P).card)
    (comp : Component G (lowPart G 4 S) C) (reg : ∀ v ∈ C, degIn G C v = 2) : False := by
  obtain ⟨pot,cases⟩ := m.small_cases pos
  exact (m.cycle comp reg (fun _ => by omega)).no_cycle pot (by omega)

end BK9.V3.Static
