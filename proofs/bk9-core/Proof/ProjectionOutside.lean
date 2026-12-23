import ProjectionShift

/-! # IX §4. The cut has size at least eight if the projection misses a vertex -/

namespace BK9.V3.Static.TwoProjection
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] {S C A B X : Finset V} {P : Finset (Finset V)}
variable {x y u v : V}
variable (p : TwoProjection G S P C A B x H X)
include p

omit [Finite V] in
theorem disjoint_cycle : Disjoint C X :=
  Finset.disjoint_left.mpr fun _ hc hx => (mem_sdiff.mp (p.off hx)).2 hc

omit [Finite V] in
theorem partition_cut :
    cut G S X = crossing G C X + crossing G X (rest S C X) := by
  have dis : Disjoint C (rest S C X) := disjoint_sdiff.mono_right sdiff_subset
  have eq : S \ X = C ∪ rest S C X := by
    ext u
    simp only [rest,mem_sdiff,mem_union]
    have h : u ∈ C → u ∈ S := fun a => p.cycle.sub a
    have out : u ∈ C → u ∉ X := fun a => disjoint_left.mp p.disjoint_cycle a
    tauto
  rw [cut,eq,crossing_comm G X,crossing,crossing,crossing]
  simp only [degIn_union dis,sum_add_distrib]

omit [Finite V] in
theorem partition_cycle : crossing G C X + crossing G C (rest S C X) = 2 * C.card := by
  have eq := sum_union (f := degIn G C) (disjoint_sdiff (s := X) (t := S \ C))
  rw [union_sdiff_of_subset p.off] at eq
  have all : crossing G C (S \ C) = 2 * C.card := by
    rw [crossing_comm,crossing,sum_const_nat (fun v h => show degIn G (S \ C) v = 2 from p.cycle.row_size h),mul_comm]
  exact eq.symm.trans all

omit [Finite V] in
theorem three_x : (insert x B).card = 3 ∧ insert x B ⊆ X ∧
    insert x B ⊆ touching G (S \ C) C :=
  ⟨by rw [card_insert_of_notMem p.star.out,p.cycle.pair_size p.b],
    insert_subset p.star.center p.star.sub, insert_subset p.tx (pair_touches p.b)⟩

omit [Finite V] in
theorem min_sum : 3 * degIn G C x ≤ crossing G C X ∧ 3 ≤ crossing G C X := by
  obtain ⟨size,sub,hit⟩ := p.three_x
  have le := (sum_le_sum (s := insert x B) (fun v hv => p.least v (hit hv))).trans
    (sum_le_sum_of_subset sub)
  rw [sum_const,smul_eq_mul,size] at le
  have pos : 0 < degIn G C x := degIn_pos_iff.mpr (mem_touching.mp p.tx).2
  exact ⟨le,by unfold crossing;omega⟩

omit [Finite V] in
theorem extra_row (vx : v ∈ X) (no : v ∉ insert x B) :
    3 + degIn G C v ≤ crossing G C X := by
  obtain ⟨size,sub,hit⟩ := p.three_x
  have one (w) (hw : w ∈ insert x B) : 1 ≤ degIn G C w :=
    degIn_pos_iff.mpr (mem_touching.mp (hit hw)).2
  have lo := sum_le_sum one
  rw [sum_const,smul_eq_mul,size] at lo
  have le := sum_le_sum_of_subset (f := degIn G C) (insert_subset vx sub)
  rw [sum_insert no] at le
  unfold crossing
  omega

theorem two_tail (small : crossing G C X ≤ 4) :
    2 ≤ (touching G (rest S C X) C).card := by
  have total := p.partition_cycle
  have size := p.cycle.odd.1
  have d : 2 ≤ crossing G C (rest S C X) := by omega
  have eq : crossing G C (rest S C X) =
      ∑ v ∈ touching G (rest S C X) C, degIn G C v :=
    (sum_filter_of_ne (fun _ _ ne => degIn_pos_iff.mp (Nat.pos_of_ne_zero ne))).symm
  rw [eq] at d
  by_contra! few
  obtain ⟨u,tu,many⟩ : ∃ u ∈ touching G (rest S C X) C, 2 ≤ degIn G C u := by
    by_contra! no
    have le := sum_le_card_nsmul _ _ 1 (fun v hv => Nat.le_of_lt_succ (no v hv))
    rw [smul_eq_mul,mul_one] at le
    change (∑ v ∈ touching G (rest S C X) C, degIn G C v) ≤ _ at le
    omega
  obtain ⟨D,pair,du⟩ := touching_pair (tail_touch tu)
  obtain ⟨v,dv,ne⟩ := exists_mem_ne
    (show 1 < D.card by rw [p.cycle.pair_size pair];decide) u
  have same : degIn G C v = degIn G C u := congrArg card (p.cycle.same_rows pair dv du)
  have tv := pair_touches pair dv
  have vx : v ∈ X := by
    by_contra no
    obtain ⟨k,w,hw,e⟩ := mem_touching.mp tv
    have h : v ∈ touching G (rest S C X) C :=
      mem_touching.mpr ⟨mem_sdiff.mpr ⟨k,no⟩,w,hw,e⟩
    exact ne (card_le_one.mp (by omega) v h u tu)
  have vb : v ∉ B := by
    intro hit
    have eq : D = B := by
      by_contra no
      exact disjoint_left.mp (p.cycle.disjoint_pairs pair p.b no) dv hit
    have ux := p.star.sub (eq ▸ du)
    exact (mem_sdiff.mp (mem_touching.mp tu).1).2 ux
  have notx : v ≠ x := by
    rintro rfl
    have := p.min_sum.1
    omega
  have := p.extra_row vx (by simp [notx,vb])
  omega

theorem three_links (three : crossing G C X = 3) : 5 ≤ crossing G X (rest S C X) := by
  obtain ⟨u,ua,ne⟩ := exists_mem_ne
    (show 1 < A.card by rw [p.cycle.pair_size p.a];decide) x
  have out : u ∉ B := disjoint_left.mp (p.cycle.disjoint_pairs p.a p.b p.ne) ua
  obtain ⟨us,w,hw,e⟩ := mem_touching.mp (pair_touches p.a ua)
  have no : u ∉ X := by
    intro ux
    have pos : 0 < degIn G C u := degIn_pos_iff.mpr ⟨w,hw,e⟩
    have := p.extra_row ux (by simp [ne,out])
    omega
  have tu : u ∈ touching G (rest S C X) C :=
    mem_touching.mpr ⟨mem_sdiff.mpr ⟨us,no⟩,w,hw,e⟩
  obtain ⟨v,tv,diff⟩ := exists_mem_ne (p.two_tail (by omega)) u
  exact (p.two_links tu tv diff.symm).2 (fun _ col => p.fixed_split p.a ne.symm p.xa ua
    p.star.center (mem_touching.mp tu).1 col)

theorem cut_large (nonempty : (rest S C X).Nonempty) : 8 ≤ cut G S X := by
  have balance := p.partition_cut
  have three := p.min_sum.2
  by_cases small : crossing G C X ≤ 4
  · by_cases exact3 : crossing G C X = 3
    · have := p.three_links exact3
      omega
    obtain ⟨u,tu,v,tv,ne⟩ := one_lt_card.mp (p.two_tail small)
    have := (p.two_links tu tv ne).1
    omega
  by_cases any : (touching G (rest S C X) C).Nonempty
  · obtain ⟨u,hu⟩ := any
    have := p.one_link hu
    omega
  have sub : rest S C X ⊂ S :=
    Finset.ssubset_of_subset_of_ssubset sdiff_subset
      (sdiff_ssubset p.cycle.sub p.cycle.comp.nonempty)
  have le := p.cycle.data.critical.cut_sdiff sub nonempty
  have eq : S \ rest S C X = C ∪ X := by
    ext v
    simp only [rest,mem_sdiff,mem_union]
    have cs : v ∈ C → v ∈ S := fun k => p.cycle.sub k
    have xs : v ∈ X → v ∈ S := fun k => p.sub.1 k
    tauto
  have zero (v) (hv : v ∈ rest S C X) : degIn G C v = 0 := by
    by_contra no
    exact any ⟨v,mem_touching.mpr ⟨hv,degIn_pos_iff.mp (Nat.pos_of_ne_zero no)⟩⟩
  rw [eq,crossing_comm,crossing] at le
  simp only [degIn_union p.disjoint_cycle,sum_add_distrib,sum_eq_zero zero,zero_add] at le
  have : 4 ≤ crossing G X (rest S C X) := le
  omega

end BK9.V3.Static.TwoProjection
