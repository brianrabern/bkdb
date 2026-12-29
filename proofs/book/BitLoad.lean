import BitTriangle

/-! # Distributing the unfinished requests to second bits -/
namespace ThreeEdges.Bits
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V}

/-- A change can newly open at most one other test, of lower priority. -/
def Down (near : T → Finset V) (p : T → ℕ) (x : V) (t : T) : Prop :=
  (∀ u, x ∈ near u → u ≠ t → p u < p t) ∧
  ∀ u v, x ∈ near u → u ≠ t → x ∈ near v → v ≠ t → u = v

omit [Fintype V] [DecidableEq V] [Fintype T] in
/-- Minimise cardinality first, then the sum of the priorities. -/
theorem down_step {A B : Finset T} {t : T} {p : T → ℕ} {near : T → Finset V} {x : V}
    (best : A.card ≤ B.card) (tie : A.card = B.card → ∑ i ∈ A, p i ≤ ∑ i ∈ B, p i)
    (h : Down near p x t) (old : t ∈ A) (gone : t ∉ B)
    (arrive : ∀ u ∈ B, u ∉ A → x ∈ near u) : False := by
  classical
  have ex : ∃ u ∈ B, u ∉ A := by
    by_contra! sub
    exact gone ((eq_of_subset_of_card_le (show B ⊆ A from sub) best).symm ▸ old)
  obtain ⟨u,b,a⟩ := ex
  have ne (v) (k : v ∈ B) : v ≠ t := by rintro rfl; contradiction
  have sub : B ⊆ insert u (A.erase t) := by
    intro v k
    by_cases i : v ∈ A
    · exact mem_insert_of_mem (mem_erase.mpr ⟨ne _ k,i⟩)
    exact mem_insert.mpr (.inl (h.2 v u (arrive v k i) (ne _ k) (arrive u b a) (ne _ b)))
  have out : u ∉ A.erase t := fun k => a (mem_erase.mp k).2
  have count : (insert u (A.erase t)).card = A.card := by
    rw [card_insert_of_notMem out,card_erase_add_one old]
  have eq := eq_of_subset_of_card_le sub (count.le.trans best)
  have cmp := tie ((congrArg Finset.card eq).trans count).symm
  rw [eq,sum_insert out,← add_sum_erase A p old] at cmp
  have := h.1 u (arrive u b a) (ne _ b)
  omega

structure Tests (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (T : Type)
    [Fintype T] where
  ports : T → Finset V
  near : T → Finset V
  sees : ∀ t, ports t ⊆ near t
  sub : ∀ t, ports t ⊆ H
  weight : T → V → ℕ
  supported : ∀ t x, 0 < weight t x → x ∈ ports t
  loss : T → ℕ
  small : ∑ t, loss t ≤ 11
  six : ∀ t, 12 ≤ (∑ x ∈ H, weight t x) + loss t
  total : ∀ x ∈ H, ∑ t, weight t x ≤ 6
  priority : T → ℕ
  adjacent : ∀ x ∈ H, ∀ y ∈ H, G.Adj x y → ∀ t u, 0 < weight t x → 0 < weight u y →
    weight t x + weight u y ≤ 6 ∨ Down near priority x t ∨ Down near priority y u
  three : ∀ x ∈ H, (univ.filter fun t => x ∈ near t).card ≤ 3
  live : T → (V → Colour) → Prop
  flip : ∀ t c d x, (d x).1 ≠ (c x).1 → (∀ v, v ≠ x → d v = c v) →
    (x ∈ ports t → live t c → ¬live t d) ∧ (x ∉ near t → live t d → live t c)
  done : T → (V → Colour) → Prop
  closed : ∀ t c, Good G H c → ¬live t c → ∀ f, done t (paint G H c f)
  fix : ∀ t c, Good G H c → ∀ x ∈ ports t,
    Can (fun f => done t (paint G H c f)) (cell G H c x)

variable (fr : Frame G H) (a : Tests G H T)
include fr

theorem simultaneous : ∃ c, Good G H c ∧ ∀ t, a.done t c := by
  classical
  let active (c) := univ.filter fun t => a.live t c
  let choices := univ.filter (Good G H)
  obtain ⟨c₀,h₀,min₀⟩ := exists_min_image choices
    (fun c => (active c).card) (by obtain ⟨c,h⟩ := fr.start; exact ⟨c,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  obtain ⟨c,hc,tie⟩ := exists_min_image (choices.filter fun d => (active d).card = (active c₀).card)
    (fun d => ∑ t ∈ active d, a.priority t) ⟨c₀,mem_filter.mpr ⟨h₀,rfl⟩⟩
  obtain ⟨member,size⟩ := mem_filter.mp hc
  have proper := (mem_filter.mp member).2
  have best (d) (hd : d ∈ choices) : (active c).card ≤ (active d).card :=
    size.le.trans (min₀ d hd)
  have safe (x) (i : x ∈ H) (pair : 1 < (cell G H c x).card)
      (t) (live : t ∈ active c) (use : x ∈ a.ports t) : ¬ Down a.near a.priority x t := by
    intro down
    obtain ⟨d,hd,diff,same⟩ := turn fr proper i pair
    have k : d ∈ choices := mem_filter.mpr ⟨mem_univ _,hd⟩
    refine down_step (best d k) (fun e => tie d (mem_filter.mpr ⟨k,e.symm.trans size⟩))
      down live (fun m => (a.flip t c d x diff same).1 use (mem_filter.mp live).2 (mem_filter.mp m).2) ?_
    intro u v n
    by_contra miss
    exact n (mem_filter.mpr ⟨mem_univ _,(a.flip u c d x diff same).2 miss (mem_filter.mp v).2⟩)
  let hits (x : V) := univ.filter fun t => x ∈ a.near t
  let N (x : V) := active c ∩ (univ.filter fun t => x ∈ a.ports t)
  have limit (x) (i : x ∈ H) (pair : 1 < (cell G H c x).card) : (N x).card ≤ 1 := by
    obtain ⟨d,hd,diff,same⟩ := turn fr proper i pair
    have k : (active c).card ≤ (active d).card :=
      best _ (mem_filter.mpr ⟨mem_univ _,hd⟩)
    have inc : active d ⊆ (active c \ N x) ∪ (hits x \ N x) := by
      intro t ht
      have u := (mem_filter.mp ht).2
      obtain ⟨l,r⟩ := a.flip t c d x diff same
      have out : t ∉ N x := by
        intro n
        obtain ⟨j,h⟩ := mem_inter.mp n
        exact l (mem_filter.mp h).2 (mem_filter.mp j).2 u
      by_cases h : x ∈ a.near t
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,out⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,r h u⟩,out⟩)
    have size := (card_le_card inc).trans (card_union_le ..)
    have := card_sdiff_add_card_eq_card (show N x ⊆ active c from inter_subset_left)
    have sub : N x ⊆ hits x := fun t k => mem_filter.mpr ⟨mem_univ _,a.sees _ (mem_filter.mp (mem_inter.mp k).2).2⟩
    have := card_sdiff_add_card_eq_card sub
    have : (hits x).card ≤ 3 := a.three x i
    omega
  let I := {t // t ∈ active c}
  let C := cell G H c
  let B := fun Q => H.filter fun i => C i = Q
  let w (t : I) (Q : Finset V) := ∑ v ∈ B Q, a.weight t.val v
  have pay (t : I) : 12 ≤ (∑ Q, w t Q) + a.loss t.val := by
    unfold w B
    rw [sum_fiberwise_of_maps_to (fun i (_ : i ∈ H) => mem_univ (C i))]
    exact a.six t.val
  let cost := fun v => ∑ t : I, a.weight t.val v
  have cap (v) (i : v ∈ H) : cost v ≤ 6 := by
    have h := sum_le_sum_of_subset (f := fun t => a.weight t v) (subset_univ (active c))
    rw [← sum_attach] at h
    exact h.trans (a.total v i)
  have load (Q : Finset V) : ∑ t, w t Q ≤ 6 := by
    unfold w
    rw [sum_comm]
    change ∑ v ∈ B Q, cost v ≤ 6
    have inc : B Q ⊆ Q := by
      intro x i
      obtain ⟨u,k⟩ := mem_filter.mp i
      rw [← k]
      exact self_cell u
    rcases (B Q).eq_empty_or_nonempty with e|⟨v,h⟩
    · simp [e]
    have small : (B Q).card ≤ 2 := by
      have := mem_filter.mp h
      exact (card_le_card inc).trans (this.2 ▸ short fr proper this.1)
    by_cases b : 1 < (B Q).card
    · have unique (x) (i : x ∈ B Q) (pos : 0 < cost x) :
          ∃ t, cost x = a.weight t x ∧ ¬Down a.near a.priority x t := by
        obtain ⟨u,k⟩ := mem_filter.mp i
        have one := limit x u (by change 1 < (C x).card; rw [k]; exact b.trans_le (card_le_card inc))
        have nz : ∃ t : I, 0 < a.weight t.val x := by
          by_contra! no
          have z := sum_eq_zero (s := univ) (fun t _ => Nat.eq_zero_of_le_zero (no t))
          exact pos.ne' z
        obtain ⟨t,ht⟩ := nz
        have mem (d : I) (k : 0 < a.weight d.val x) : d.val ∈ N x :=
          mem_inter.mpr ⟨d.property,mem_filter.mpr ⟨mem_univ _,a.supported d.val x k⟩⟩
        have no := safe x u (by change 1 < (C x).card; rw [k]; exact b.trans_le (card_le_card inc))
          t.val t.property (a.supported _ _ ht)
        refine ⟨t.val,Finset.sum_eq_single_of_mem t (mem_univ _) ?_,no⟩
        intro j _ ne
        by_contra n
        exact ne (Subtype.ext (card_le_one.mp one _ (mem j (Nat.pos_of_ne_zero n)) _ (mem t ht)))
      obtain ⟨x,y,n,e⟩ := card_eq_two.mp (show (B Q).card = 2 by omega)
      have hx : x ∈ B Q := e.symm ▸ mem_insert_self ..
      have hy : y ∈ B Q := e.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      obtain ⟨ix,kx⟩ := mem_filter.mp hx
      obtain ⟨iy,ky⟩ := mem_filter.mp hy
      have edge : G.Adj x y := by
        have j : x ∈ C y := ky.symm ▸ inc hx
        exact (mem_filter.mp j).2.1.resolve_left n
      rw [e,sum_pair n]
      by_cases px : 0 < cost x
      · by_cases py : 0 < cost y
        · obtain ⟨t,tx,nt⟩ := unique x hx px
          obtain ⟨u,uy,nu⟩ := unique y hy py
          rw [tx,uy]
          exact (a.adjacent _ ix _ iy edge t u (tx ▸ px) (uy ▸ py)).resolve_right
            (fun d => d.elim nt nu)
        have := cap x ix
        omega
      have := cap y iy
      omega
    have step := sum_le_sum (s := B Q) (fun x i => cap x (mem_filter.mp i).1)
    rw [sum_const,smul_eq_mul] at step
    omega
  have small : ∑ t : I, a.loss t.val ≤ 11 := by
    have h := (sum_le_sum_of_subset (f := a.loss) (subset_univ (active c))).trans a.small
    rw [← sum_attach] at h
    exact h
  obtain ⟨f,done⟩ := switches (fun (t : I) f => a.done t.val (paint G H c f)) w _ small pay load (by
    intro t Q pos
    have nz : ∃ x ∈ B Q, 0 < a.weight t.val x := by
      by_contra! no
      exact pos.ne' (sum_eq_zero fun x h => Nat.eq_zero_of_le_zero (no x h))
    obtain ⟨x,hx,k⟩ := nz
    rw [← (mem_filter.mp hx).2]
    exact a.fix _ c proper _ (a.supported _ x k))
  refine ⟨_,painted fr proper f,fun t => ?_⟩
  by_cases live : a.live t c
  · exact done ⟨t,mem_filter.mpr ⟨mem_univ _,live⟩⟩
  exact a.closed _ c proper live f

end ThreeEdges.Bits
