import SevenTerminal

/-! # XI §2. Tracing the groups through the critical triangle reduction -/

namespace BK9.V3.Static.Terminal
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S Q C A B : Finset V} {P : Finset (Finset V)} {x y v u : V}
variable (p : Terminal G S P C x y)
include p

variable [DecidableRel (LowTriangle.reduced G S C x y).Adj]
local notation "R" => LowTriangle.rest S C x y
local notation "K" => LowTriangle.reduced G S C x y
local notation "Z" => insert x R
local notation "W" => traces G S P R

omit [Finite V] in
theorem high_iff : v ∈ highs K Z ↔ v ∈ R ∧ v ∈ highs G S := by
  obtain ⟨_,_,_,_,d,eq⟩ := p.triangle.degrees p.critical (p.cap _ p.triangle.hx)
    (p.cap _ p.triangle.hy)
  constructor
  · intro hi
    obtain ⟨h,deg⟩ := mem_filter.mp hi
    rcases mem_insert.mp h with eqv | k
    · subst v;omega
    exact ⟨k,mem_filter.mpr ⟨(mem_sdiff.mp k).1,(eq v k).trans deg⟩⟩
  rintro ⟨k,hi⟩
  exact mem_filter.mpr ⟨mem_insert_of_mem k,(eq v k).symm.trans (mem_filter.mp hi).2⟩

theorem tip_cap : receipts K Z W x ≤ 2 := by
  have sub : anchors (exterior K W) (highs K Z) x ⊆ sevenHighs G S P \ {x,y} := by
    intro v hv
    obtain ⟨hi,e⟩ := mem_anchors.mp hv
    obtain ⟨vr,vh⟩ := p.high_iff.mp hi
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨vh,p.from_tip vr e.1⟩,
      fun h => (mem_sdiff.mp vr).2 (insert_subset (mem_insert_self ..)
        (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self ..))) h)⟩
  have both : ({x,y} : Finset V) ⊆ sevenHighs G S P :=
    insert_subset p.left (singleton_subset_iff.mpr p.right)
  apply (card_le_card sub).trans
  rw [card_sdiff_of_subset both,card_pair p.triangle.ne]
  have := p.base_charge
  have := p.bounds
  omega

theorem low_bound (lo : v ∈ lowPart K 4 Z) : receipts K Z W v ≤ 2 := by
  rcases mem_insert.mp (mem_filter.mp lo).1 with eqv | vr
  · subst v
    exact p.tip_cap
  have old : v ∈ lowPart G 4 S :=
    (p.high_or_low (mem_sdiff.mp vr).1).resolve_left (fun h =>
      disjoint_left.mp StaticCore.high_low (p.high_iff.mpr ⟨vr,h⟩) lo)
  refine le_trans (card_le_card ?_) (p.low_cap _ old)
  intro w hw
  obtain ⟨h,e⟩ := mem_anchors.mp hw
  obtain ⟨wr,wh⟩ := p.high_iff.mp h
  exact mem_anchors.mpr ⟨wh,((p.triangle.reverse_join p.critical).interior v vr w wr).mp e.1,
    fun hit => e.2 (same_group.mp (trace_adj p.toStaticCore wh wr vr (same_group.mp hit)))⟩

omit [Finite V] [DecidableRel (LowTriangle.reduced G S C x y).Adj] in
theorem trace_clique (a : A ∈ W) : CliqueOn K A := by
  intro v hv w hw ne
  apply ((p.triangle.reverse_join p.critical).interior _ (trace_sub a hv) _ (trace_sub a hw)).mpr
  obtain ⟨Q,q,rfl,_⟩ := trace_iff.mp a
  exact p.clique _ q v (mem_inter.mp hv).1 w (mem_inter.mp hw).1 ne

omit [Finite V] in
theorem trace_single (a : A ∈ W) (four : A.card = 4) (hv : v ∈ Z \ A) :
    degIn K A v ≤ 1 := by
  have q := p.trace_four a four
  obtain ⟨h,no⟩ := mem_sdiff.mp hv
  rcases mem_insert.mp h with eqv | vr
  · subst v
    have empty : anchors K A x = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro w hw e
      have three := p.from_tip (trace_sub a hw) e
      rw [p.group_eq q hw,four] at three
      omega
    simp [degIn,empty]
  have sub : anchors K A v ⊆ anchors G A v := by
    intro w hw
    obtain ⟨wa,e⟩ := mem_anchors.mp hw
    exact mem_anchors.mpr ⟨wa,
      ((p.triangle.reverse_join p.critical).interior _ vr _ (trace_sub a wa)).mp e⟩
  exact (card_le_card sub).trans (p.single A q four _ (mem_sdiff.mpr ⟨(mem_sdiff.mp vr).1,no⟩))

theorem reduced_static : Static K Z W := by
  refine ⟨⟨p.triangle.critical p.critical,fun ore => p.nonOre (p.triangle.reverse_ore p.critical ore),
    p.triangle.cap p.critical p.cap,fun _ a _ h => mem_insert_of_mem (trace_sub a h),
    ?_,?_,?_,?_,fun _ a _ h _ _ k ne => p.trace_clique a _ h _ k ne,?_,
    fun _ lo => p.low_bound lo⟩,fun _ a => p.trace_clique a,fun _ a k _ hv => p.trace_single a k hv⟩
  · intro A a
    obtain ⟨Q,q,rfl,_⟩ := trace_iff.mp a
    exact (card_le_card inter_subset_left).trans (p.size _ q)
  · intro A a B b ne
    obtain ⟨Q,q,rfl,_⟩ := trace_iff.mp a
    obtain ⟨F,f,rfl,_⟩ := trace_iff.mp b
    exact (p.disjoint Q q F f (fun h => ne (by rw [h]))).mono inter_subset_left inter_subset_left
  · intro A a
    obtain ⟨_,_,_,z,hz,hi⟩ := trace_iff.mp a
    exact ⟨z,hz,p.high_iff.mpr ⟨trace_sub a hz,hi⟩⟩
  · intro v hv
    obtain ⟨vr,hi⟩ := p.high_iff.mp hv
    exact ⟨_,trace_high p.toStaticCore hi vr,mem_inter.mpr ⟨p.high_self hi,vr⟩⟩
  intro v hv w hw e
  obtain ⟨vr,hi⟩ := p.high_iff.mp hv
  obtain ⟨wr,wh⟩ := p.high_iff.mp hw
  exact trace_adj p.toStaticCore hi vr wr
    (p.separate v hi w wh (((p.triangle.reverse_join p.critical).interior _ vr _ wr).mp e))

omit [DecidableRel (LowTriangle.reduced G S C x y).Adj] in
theorem impossible (m : Minimum G S P) : False := by
  classical
  have := p.triangle.size_reduction p.critical
  exact m.smaller K Z W (by omega) p.reduced_static

end BK9.V3.Static.Terminal
