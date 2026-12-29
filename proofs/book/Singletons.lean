import BalancedRows

/-! # More singles than triples

On the actual low rows each difference has at most six entries. This
turns the colouring criterion into one comparison, even on high fours.
-/
namespace ThreeEdges.Rotate
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Cut ThreeEdges.Bits
open scoped Classical
variable {V I : Type} [DecidableEq I] [DecidableEq V] {D : Finset V} {b : V → I}

omit [DecidableEq V] in
theorem six_entries [Fintype I] (small : D.card ≤ 6)
    (unpaired : ∃ i, (slice b D i).card ≠ 0 ∧ (slice b D i).card ≠ 2)
    (ratio : 2 * singleCount b D ≤ oddCount b D) : BalancedRow b D := by
  classical
  unfold BalancedRow
  by_cases large : ∃ i, D.card < 2 * (slice b D i).card
  · exact Or.inl large
  right
  rcases lt_or_eq_of_le ratio with lt|eq
  · exact Or.inl lt
  refine Or.inr ⟨eq,?_⟩
  let w (i) := (slice b D i).card
  have cap (i) : 2 * w i ≤ D.card := le_of_not_gt (fun h => large ⟨i,h⟩)
  have cost : ∑ i, w i = D.card := by
    simpa [w,slice] using sum_fiberwise D b (fun _ => (1 : ℕ))
  let B := univ.filter fun i => Odd (w i)
  let E := univ.filter fun i => w i = 1
  have se : E ⊆ B := fun i h => mem_filter.mpr ⟨mem_univ _,by
    rw [(mem_filter.mp h).2]; decide⟩
  change 2 * E.card = B.card at eq
  obtain ⟨i,l,n⟩ := unpaired
  change w i ≠ 0 at l
  change w i ≠ 2 at n
  have pos : 0 < B.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by
    have := cap i
    rcases (by omega : w i = 1 ∨ w i = 3) with h|h <;> rw [h] <;> decide⟩⟩
  have fe : B.filter (fun i => w i = 1) = E := by
    ext j
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨se h,(mem_filter.mp h).2⟩⟩
  have lo := odd_cost (B := B) (w := w) (fun j m => (mem_filter.mp m).2)
  rw [fe] at lo
  have hi : ∑ i ∈ B, w i ≤ D.card := (sum_le_sum_of_subset (subset_univ _)).trans_eq cost
  have one : E.card = 1 := by omega
  obtain ⟨a,ha⟩ := card_eq_one.mp one
  have wa : w a = 1 := (mem_filter.mp (show a ∈ E by rw [ha]; simp)).2
  obtain ⟨d,hd⟩ := card_eq_one.mp (show (B \ E).card = 1 by
    rw [card_sdiff_of_subset se]; omega)
  have md : d ∈ B \ E := by rw [hd]; simp
  have wd : w d = 3 := by
    have := cap d
    have n1 : w d ≠ 1 := fun h => (mem_sdiff.mp md).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨k,t⟩ := (show Odd (w d) from (mem_filter.mp (mem_sdiff.mp md).1).2)
    omega
  have tot : ∑ j ∈ B, w j = 4 := by
    rw [← sum_sdiff se,hd,ha,sum_singleton,sum_singleton,wa,wd]
  have two : ∑ j ∈ univ \ B, w j = 2 := by
    have h := sum_sdiff (f := w) (subset_univ B)
    have := cap d
    omega
  have ex : ∃ j ∈ univ \ B, w j ≠ 0 := by
    by_contra! h
    exact (by decide : (2 : ℕ) ≠ 0) (two.symm.trans (sum_eq_zero h))
  obtain ⟨j,hj,z⟩ := ex
  have weight (k) (m : k ∈ univ \ B) (non : w k ≠ 0) : w k = 2 := by
    have := cap k
    obtain ⟨u,v⟩ := Nat.not_odd_iff_even.mp (show ¬Odd (w k) from
      fun h => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
    omega
  refine ⟨j,weight j hj z,fun k nk => ?_⟩
  by_contra! fail
  have hk : k ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ _,fun a => (Nat.not_odd_iff_even.mpr fail.2) (mem_filter.mp a).2⟩
  have le := sum_le_sum_of_subset (f := w) (show ({k,j} : Finset I) ⊆ univ \ B from
    insert_subset hk (singleton_subset_iff.mpr hj))
  rw [sum_pair nk,weight k hk fail.1,weight j hj z,two] at le
  omega

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {S L : Finset V}

omit [Fintype V] in
theorem size_pick {R : Finset V} (ls : L ⊆ lo G S) (sub : D ⊆ L)
    (p : Pick G (S \ L) D R) : R.card ≤ 6 := by
  obtain ⟨B,h,t,x,a,y,k,rfl⟩ := p
  by_cases e : x = y
  · simp [e,diff]
  have low (v) (l : v ∈ B) (u) (j : u ∈ B) (n : v ≠ u) : degIn G (S \ L) v ≤ 3 := by
    have pos : 0 < degIn G L v := by
      have r : Reach G B u v := t.1 u j v l
      rcases Relation.ReflTransGen.cases_tail r with rfl|⟨z,q,edge⟩
      · exact (n rfl).elim
      exact degIn_pos_iff.mpr ⟨z,sub (h (Reach.mem q j)),edge.1.symm⟩
    have tot := degrees ls v
    have four := (mem_filter.mp (ls (sub (h l)))).2
    omega
  have ax := (mem_filter.mp a).1
  have ky := (mem_filter.mp k).1
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_le_card sdiff_subset).trans (low _ ax _ ky e))
    ((card_le_card sdiff_subset).trans (low _ ky _ ax (Ne.symm e))))

theorem no_majority (ls : L ⊆ lo G S) (cap : ∀ x ∈ S, degIn G S x ≤ 5)
    (cl : Cluster G (S \ L)) (col : ColOn G (S \ L) 4)
    (R : Rest G S L → Finset V)
    (pick : ∀ d, Pick G (S \ L) d.val.val (R d)) (pos : ∀ d, (R d).Nonempty)
    (rate : ∀ d, 2 * singleCount (box G (S \ L)) (R d) ≤ oddCount (box G (S \ L)) (R d)) :
    ColOn G S 4 := by
  apply balanced_rows ls cap cl col R pick
  intro d
  apply six_entries (size_pick ls d.val.property.sub (pick d)) _ (rate d)
  by_contra! h
  apply d.property
  obtain ⟨B,u,t,x,a,y,k,e⟩ := pick d
  refine ⟨B,u,t,Or.inl ⟨x,a,y,k,?_⟩⟩
  rw [← e]
  refine ⟨pos d,fun i m => h i ?_⟩
  obtain ⟨v,hv,b⟩ := mem_image.mp m
  exact (card_pos.mpr ⟨_,mem_filter.mpr ⟨hv,b⟩⟩).ne'


def Majority (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∃ d : Rest G S (lo G S), ∀ R, Pick G (hi G S) d.val.val R → R.Nonempty →
    oddCount (box G (hi G S)) R < 2 * singleCount (box G (hi G S)) R

theorem majority (m : Core G S) (low : (lo G S).Nonempty) : Majority G S := by
  classical
  obtain ⟨x,hx⟩ := low
  obtain ⟨f,b,p⟩ := m.crit.crit.2 x (low_sub hx)
  have inc : hi G S ⊆ S.erase x := by
    intro y a
    obtain ⟨w,n⟩ := mem_sdiff.mp a
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,w⟩
  have col : ColOn G (hi G S) 4 :=
    ⟨f,fun _ a => b _ (inc a),fun _ a _ k => p _ (inc a) _ (inc k)⟩
  unfold Majority
  by_contra! no
  choose R h using no
  exact m.crit.bad (no_majority Subset.rfl m.degree
    (fun x a y k z t => m.cluster x y z (high m a) (high m k) (high m t))
    col R (fun j => (h j).1) (fun j => (h j).2.1) (fun j => (h j).2.2))

/-- The two excess inequalities remain open without the density theorem. -/
theorem book_of_majority
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V), Core G S → 5 < S.card → FiveAcross G S → Resists G S →
        Concentrated G S → Majority G S → Bounds G S)
    (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply book_of_concentration _ k hk
  intro V ft eq G adj S m big five res conc
  rcases (lo G S).eq_empty_or_nonempty with empty|pos
  · have e := m.crit.potential_low_high m.degree
    change potential G S = ((lo G S).card : ℤ) - _ at e
    rw [empty,card_empty] at e
    exact ⟨by omega,fun _ => by omega⟩
  exact h V G S m big five res conc (majority m pos)

end ThreeEdges.Rotate
