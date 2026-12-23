import MergeColour

/-! # XI §3. Two high outputs with two parallel dummy positions -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q T F : Finset V} {P : Finset (Finset V)} {x y v w a : V}

variable {B : Finset V → Finset V} {i : Finset V → V} {c : V → ℕ}

namespace Allocation
variable (m : Allocation G S P F C x y B i)
include m

theorem parallel (same : group P x = group P y) (ne : x ≠ y) : False := by
  have xh := (mem_filter.mp m.left).1
  have yh := (mem_filter.mp m.right).1
  have zero8 : (eightLows G S P).card = 0 := by
    have h := m.two_base
    rw [m.pair,card_pair ne] at h
    omega
  have low : 2 ≤ (lowPart G 4 S).card := by
    have := m.four_high
    have := m.difference
    have := m.low_potential
    omega
  obtain ⟨d,hd,e,he,de⟩ := one_lt_card.mp low
  let D : Finset V := {d,e}
  have subD : D ⊆ lowPart G 4 S := insert_subset hd (singleton_subset_iff.mpr he)
  have two : D.card = 2 := card_pair de
  have dis : Disjoint (highs G S) D := StaticCore.high_low.mono_right subD
  let K := sevenHighs G S P ∪ D
  let E := highs G S ∪ D
  have ks : K ⊆ E := union_subset_union (filter_subset ..) Subset.rfl
  have size : K.card = 4 := by
    unfold K
    rw [card_union_of_disjoint (show Disjoint (sevenHighs G S P) D from dis.mono_left (filter_subset ..)),
      m.pair,card_pair ne,two]
  let l (v) := if v ∈ highs G S then group P v else group P x
  have fixed (v) (hv : v ∈ highs G S) : l v = group P v := ite_eq_left hv
  have all (v) (hv : v ∈ K) : l v = group P x := by
    rcases mem_union.mp hv with s | d
    · rw [fixed _ (mem_filter.mp s).1]
      rw [m.pair,mem_insert,mem_singleton] at s
      rcases s with rfl | rfl
      · rfl
      exact same.symm
    exact ite_eq_right (disjoint_right.mp dis d)
  have four (Q) : edgeDegree E l Q ≤ 4 := by
    by_cases eq : Q = group P x
    · apply le_trans _ size.le
      apply card_le_card
      intro v hv
      obtain ⟨h,k⟩ := mem_filter.mp hv
      rcases mem_union.mp h with hi | d
      · rw [fixed v hi,eq] at k
        exact mem_union_left _ (mem_filter.mpr ⟨hi,by rw [k,(mem_filter.mp m.left).2]⟩)
      exact mem_union_right _ d
    apply le_trans _ (m.edge_degree (A := highs G S) (fun _ h => m.high_position h) Q)
    apply card_le_card
    intro v hv
    obtain ⟨h,k⟩ := mem_filter.mp hv
    rcases mem_union.mp h with hi | d
    · exact mem_filter.mpr ⟨hi,(fixed _ hi).symm.trans k⟩
    exact (eq (k.symm.trans (all _ (mem_union_right _ d)))).elim
  have q : group P x ∈ sevens P := mem_filter.mpr ⟨m.group_mem xh,(mem_filter.mp m.left).2⟩
  let a := i (group P x)
  have ah := (mem_filter.mp (m.supply _ q).1).1
  have ad : a ∉ D := disjoint_left.mp dis ah
  let A : Option (Finset V) → Finset V := fun r => Option.elim r (insert a D) B
  have sub (r) : A r ⊆ E := by
    cases r with
    | none => exact insert_subset (mem_union_left _ ah) subset_union_right
    | some T => exact (m.sub T).trans subset_union_left
  have width (r) : (A r).card ≤ 3 := by
    cases r with
    | none => change (insert a D).card ≤ 3;rw [card_insert_of_notMem ad,two]
    | some T => exact m.three T
  have apart (T) : Disjoint (insert a D) (B T) := by
    apply Finset.disjoint_left.mpr
    intro v hv h
    rcases mem_insert.mp hv with rfl | d
    · exact m.unused _ q T h
    exact disjoint_left.mp dis (m.sub T h) d
  have sep : Pairwise fun r s => Disjoint (A r) (A s) := by
    intro r s no
    cases r <;> cases s
    · contradiction
    · exact apart _
    · exact (apart _).symm
    exact m.dis (fun h => no (congrArg some h))
  have sparse (r) (h : x ∈ A r) (Q) (eq : Q ≠ l x) :
      edgeDegree (B C ∪ A r) l Q ≤ 3 := by
    cases r with
    | none =>
      rcases mem_insert.mp h with e | d
      · have : a ∉ F := (m.supply _ q).2.1
        exact (this (e ▸ m.forbidden m.left)).elim
      exact (disjoint_left.mp dis xh d).elim
    | some T =>
      simpa [A] using m.sparse id l (fun v e => ⟨rfl,fixed v (mem_filter.mp e).1⟩) T Q eq
  obtain ⟨c,bound,proper,inj,cx,diff⟩ := shared_sets l four (mem_union_left _ xh)
    ((m.sub C).trans subset_union_left) m.miss m.two sub width sep sparse
  have col : GroupColour P (highs G S) c := by
    refine ⟨fun _ h => bound _ (mem_union_left _ h),?_⟩
    intro u hu v hv e
    exact proper _ (mem_union_left _ hu) _ (mem_union_left _ hv)
      ((fixed u hu).trans (e.trans (fixed v hv).symm))
  apply m.finish col (fun T => inj (some T)) (fun _ h => (diff _ h).ne.trans_eq cx.symm)
  · intro Q h
    have eq : Q = group P x := by
      rw [← m.seven_image,m.pair,image_insert,image_singleton,← same] at h
      simpa using h
    subst Q
    have k : Set.InjOn c ↑K := by
      intro u hu v hv
      exact proper _ (ks hu) _ (ks hv) ((all _ hu).trans (all _ hv).symm)
    have hit : c a ∈ K.image c := by
      rw [four_palette size (fun _ h => bound _ (ks h)) k]
      exact mem_range.mpr (bound _ (mem_union_left _ ah))
    obtain ⟨v,hv,e⟩ := mem_image.mp hit
    rcases mem_union.mp hv with s | d
    · refine ⟨v,?_,(mem_filter.mp s).1,e⟩
      rw [m.pair,mem_insert,mem_singleton] at s
      rcases s with rfl | rfl
      · exact m.high_self xh
      rw [same];exact m.high_self yh
    exact (ad ((inj none (mem_insert_of_mem d) (mem_insert_self ..) e) ▸ d)).elim
  intro v hv
  rw [card_eq_zero.mp zero8] at hv
  exact (notMem_empty v hv).elim

end Allocation
end BK9.V3.Static
