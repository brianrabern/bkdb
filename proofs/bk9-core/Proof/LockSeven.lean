import FreezeSeven

/-! # XI §4. Fixing the sevens that occur at a chosen ordinary row -/

namespace BK9.V3.Static.Separate
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q : Finset V} {P : Finset (Finset V)} {u x y a b : V}
variable (m : Separate G S P C)
include m

theorem supplier_away (sx : x ∈ sevenHighs G S P) (hb : b ∈ eightHighs G S P) :
    ∃ a, Supplies G S P x a ∧ group P a ≠ group P b := by
  obtain ⟨hi,four⟩ := mem_filter.mp hb
  obtain ⟨a,h,no⟩ := m.other_supplier sx (m.isolated sx)
    (mem_filter.mpr ⟨m.group_mem hi,four⟩)
  exact ⟨a,h,fun eq => no (eq ▸ m.high_self h.1)⟩

/-- If one seven can copy from a fixed eight high b or from another
seven, freeze every seven together with b. At most one further supplier
is needed, and it can be chosen away from the group of b. -/
theorem lock_all (sx : x ∈ sevenHighs G S P) (hb : b ∈ eightHighs G S P)
    (seed : ∃ a ∈ insert b (sevenHighs G S P), Supplies G S P x a) :
    ∃ c, GroupColour P (highs G S) c ∧ (∀ x ∈ sevenHighs G S P, Served G S P c x) ∧
      ∀ z ∈ insert b (sevenHighs G S P), c z = 0 := by
  let J := insert b (sevenHighs G S P)
  have sub : J ⊆ highs G S := insert_subset (mem_filter.mp hb).1 (filter_subset ..)
  have inj : Set.InjOn (group P) ↑J := group_insert m.inj (fun _ h => (void_group h hb).symm)
  suffices sol : ∃ c, GroupColour P (highs G S) c ∧ (∀ z ∈ J, c z = 0) ∧
      ∀ y ∈ sevenHighs G S P, y ≠ x → Served G S P c y by
    obtain ⟨c,col,fixed,other⟩ := sol
    refine ⟨c,col,?_,fixed⟩
    intro y sy
    by_cases eq : y = x
    · subst y
      obtain ⟨a,ja,sa⟩ := seed
      exact sa.served (m.pair sx)
        ((fixed _ (mem_insert_of_mem sx)).trans (fixed _ ja).symm)
    exact other y sy eq
  by_cases has : ∃ y ∈ sevenHighs G S P, y ≠ x
  · obtain ⟨y,sy,ne⟩ := has
    have eq : ({y,x} : Finset V) = sevenHighs G S P := by
      apply eq_of_subset_of_card_le (insert_subset sy (singleton_subset_iff.mpr sx))
      rw [card_pair ne];have := m.two_base;omega
    obtain ⟨a,h,diff⟩ := m.supplier_away sy hb
    have all : Set.InjOn (group P) ↑(insert a J) := by
      rcases m.seven_or_eight h.1 with k | k
      · rw [insert_eq_of_mem (show a ∈ J from mem_insert_of_mem k)]
        exact inj
      apply group_insert inj
      intro v hv
      rcases mem_insert.mp hv with rfl | sv
      · exact diff
      exact (void_group sv k).symm
    obtain ⟨c,col,fixed⟩ := m.prescribe_zero (insert_subset h.1 sub) all
    refine ⟨c,col,fun _ k => fixed _ (mem_insert_of_mem k),?_⟩
    intro z sz zx
    rw [← eq,mem_insert,mem_singleton] at sz
    rw [sz.resolve_right zx]
    exact h.served (m.pair sy) ((fixed _ (mem_insert_of_mem (mem_insert_of_mem sy))).trans
      (fixed _ (mem_insert_self ..)).symm)
  obtain ⟨c,col,fixed⟩ := m.prescribe_zero sub inj
  exact ⟨c,col,fixed,fun z sz ne => False.elim (has ⟨z,sz,ne⟩)⟩

theorem seven_eight (free : u ∈ ungrouped S P) (sx : x ∈ sevenHighs G S P)
    (hb : b ∈ eightHighs G S P) (ex : G.Adj u x) (eb : G.Adj u b) : False := by
  have xh := (mem_filter.mp sx).1
  have bh := (mem_filter.mp hb).1
  have ne : x ≠ b := fun eq => void_group sx hb (congrArg _ eq)
  by_cases seed : ∃ a ∈ insert b (sevenHighs G S P), Supplies G S P x a
  · obtain ⟨c,col,done,fixed⟩ := m.lock_all sx hb seed
    exact m.complete col done (.inr ⟨u,free,repeated xh bh ex eb ne
      ((fixed _ (mem_insert_of_mem sx)).trans (fixed _ (mem_insert_self ..)).symm)⟩)
  obtain ⟨a,h,diff⟩ := m.supplier_away sx hb
  have a8 := (m.seven_or_eight h.1).resolve_left (fun k => seed ⟨a,mem_insert_of_mem k,h⟩)
  have sub : ({a,b} : Finset V) ⊆ eightHighs G S P :=
    insert_subset a8 (singleton_subset_iff.mpr hb)
  have inj : Set.InjOn (group P) ↑({a,b} : Finset V) := by
    apply group_insert (by simp)
    simpa using diff
  obtain ⟨c,col,zero⟩ := m.prescribe_zero
    (union_subset (filter_subset ..) (sub.trans (filter_subset ..))) (m.eight_inj sub inj)
  let F := (sevenHighs G S P).erase x
  have copied (v) (sv : v ∈ sevenHighs G S P) (miss : v ∉ F) : Copied G S P c F v := by
    have eq : v = x := by_contra fun k => miss (mem_erase.mpr ⟨k,sv⟩)
    subst v
    refine ⟨a,h,fun ha => void_group (mem_erase.mp ha).2 a8 rfl,?_⟩
    exact (zero _ (mem_union_left _ sx)).trans
      (zero _ (mem_union_right _ (mem_insert_self ..))).symm
  obtain ⟨d,cd,keep,done⟩ := m.freeze F (erase_subset ..) col copied
  have off : b ∉ F := fun hb' => void_group (mem_erase.mp hb').2 hb rfl
  apply m.complete cd done
  right
  refine ⟨u,free,repeated xh bh ex eb ne ?_⟩
  rw [keep x (notMem_erase _ _),keep b off]
  exact (zero _ (mem_union_left _ sx)).trans
    (zero _ (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))).symm

theorem two_sevens (free : u ∈ ungrouped S P) (sx : x ∈ sevenHighs G S P)
    (sy : y ∈ sevenHighs G S P) (ex : G.Adj u x) (ey : G.Adj u y) (ne : x ≠ y) : False := by
  obtain ⟨a,h⟩ := m.supplier sx
  have seed : ∃ b ∈ eightHighs G S P, a ∈ insert b (sevenHighs G S P) := by
    rcases m.seven_or_eight h.1 with k | k
    · obtain ⟨Q,hq⟩ := card_pos.mp m.four_exists
      obtain ⟨q,four⟩ := mem_filter.mp hq
      obtain ⟨b,bq,bh⟩ := m.contains _ q
      exact ⟨b,mem_filter.mpr ⟨bh,by rw [m.group_eq q bq,four]⟩,mem_insert_of_mem k⟩
    exact ⟨a,k,mem_insert_self ..⟩
  obtain ⟨b,hb,ab⟩ := seed
  obtain ⟨c,col,done,fixed⟩ := m.lock_all sx hb ⟨a,ab,h⟩
  exact m.complete col done (.inr ⟨u,free,repeated (mem_filter.mp sx).1 (mem_filter.mp sy).1
    ex ey ne ((fixed _ (mem_insert_of_mem sx)).trans (fixed _ (mem_insert_of_mem sy)).symm)⟩)

theorem impossible : False := by
  obtain ⟨u,free,two⟩ := m.any_free_row
  obtain ⟨a,ah,b,bh,ne,ea,eb⟩ := Positive.pair_row two
  rcases m.seven_or_eight ah with sa | ha <;> rcases m.seven_or_eight bh with sb | hb
  · exact m.two_sevens free sa sb ea eb ne
  · exact m.seven_eight free sa hb ea eb
  · exact m.seven_eight free sb ha eb ea
  exact m.no_two_eights free ha hb ea eb ne

end BK9.V3.Static.Separate

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C : Finset V} {P : Finset (Finset V)}

theorem Positive.impossible (m : Positive G S P C) : False := by
  apply Separate.impossible (C := C) (G := G) (S := S) (P := P)
  refine ⟨m,?_⟩
  intro x sx y sy eq
  by_contra ne
  have both : sevenHighs G S P = {x,y} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset sx (singleton_subset_iff.mpr sy))
    rw [card_pair ne];have := m.two_base;omega
  exact m.shared_seven both ne eq

theorem Minimum.low_potential (m : Minimum G S P) : potential G S = 1 := by
  rcases m.counts with ⟨_,pot,_⟩ | ⟨_,⟨one,_⟩ | ⟨pot,_⟩⟩
  · obtain ⟨C,p⟩ := m.component pot
    exact p.impossible.elim
  · exact one
  obtain ⟨C,p⟩ := m.component pot
  exact p.impossible.elim

end BK9.V3.Static
