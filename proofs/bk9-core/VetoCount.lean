import Veto

/-! Count the distinct additional rows forced by the vetoes. -/
namespace Reopen.Door
open Finset Function Relation Joint
open scoped Classical
variable {W Q : Type} [Fintype W] [Fintype Q] {B : Net W Q}
  {f : State W} {q : Q} {x : W} {s : Slot} {i a : C}

noncomputable def tax (B : Net W Q) (f : State W) (q : Q) :=
  univ.filter fun x => ¬Free B f q x
noncomputable def targets (B : Net W Q) (f : State W) (q : Q) :=
  (tax B f q).filter (Root B f)
noncomputable def helpers (B : Net W Q) (f : State W) (q : Q) :=
  univ.filter (Helper B f q)

theorem fixedOrNear (H : Minimum B f) (m : x ∈ tax B f q) :
    x ∈ fixedRows B f q ∨ ∃ i a, Near B f q i a x := by
  have no := (mem_filter.mp m).2
  have hit : Meets B q x := Classical.byContradiction fun h => no (away H.live h)
  obtain ⟨s,rfl⟩ := hit
  by_cases h : Mobile (view B f q) s.1
  · right
    by_contra! bad
    exact no (freeOfNoNear (fun _ => movable H.simple h) bad)
  exact .inl (mem_image.mpr ⟨s,mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_univ _⟩,rfl⟩)

theorem nearBound (H : Minimum B f) (n : Near B f q i a x) :
    #(tax B f q) ≤ 3 := by
  obtain ⟨s,rfl⟩ := incident n.1
  let A := (univ : Finset Bool).image fun d => B q (i,d)
  have sub : tax B f q ⊆ insert (B q s) A := by
    intro y m
    have no := (mem_filter.mp m).2
    obtain ⟨t,rfl⟩ : Meets B q y := Classical.byContradiction fun h => no (away H.live h)
    by_cases e : t.1 = i
    · exact mem_insert_of_mem (mem_image.mpr ⟨t.2,mem_univ _,by rw [← e]⟩)
    exact mem_insert.mpr (.inl (Classical.byContradiction fun d =>
      no (safeNear H.simple H.live n (touchPanel _ _ t e) d)))
  have le : #A ≤ 2 := card_image_le.trans (by simp)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))

theorem capacity (H : Minimum B f) (q : Q) :
    #(tax B f q) + (if Wall (view B f q) then 2 else 0) ≤ 4 := by
  by_cases h : ∃ i a x, Near B f q i a x
  · obtain ⟨i,a,x,n⟩ := h
    have no := nearNotWall H.simple H.live n
    simpa [no] using (nearBound H n).trans (by decide : 3 ≤ 4)
  have sub : tax B f q ⊆ fixedRows B f q := by
    intro x m
    rcases fixedOrNear H m with p|⟨i,a,n⟩
    · exact p
    exact (h ⟨i,a,x,n⟩).elim
  exact (Nat.add_le_add_right (card_le_card sub) _).trans (room H.live q)

noncomputable def outputs (B : Net W Q) (f : State W) (P : W → Prop) (q : Q) :=
  univ.filter (fun y => ∃ x, P x ∧ Link B f q x y)

variable {P : W → Prop}

theorem nearHelp (H : Minimum B f) (m : x ∈ (tax B f q).filter P)
    (n : Near B f q i a x) : 5 ≤ #(outputs B f P q) := by
  obtain ⟨s,rfl⟩ := incident n.1
  obtain ⟨t,root⟩ := mem_filter.mp m
  have sub : (panel B q i).erase (B q s) ⊆ outputs B f P q := by
    intro y v
    obtain ⟨d,u⟩ := mem_erase.mp v
    exact mem_filter.mpr ⟨mem_univ _,⟨B q s,root,(mem_filter.mp t).2,
      (nearNotWall H.simple H.live n),⟨_,n.2.2 y u d⟩,incident u,
      (safeNear H.simple H.live n u d),fun _ => releaseNear H.simple H.live n u d⟩⟩
  have le := card_le_card sub
  rwa [card_erase_of_mem n.1,panelSize H.simple] at le

noncomputable def asked (B : Net W Q) (f : State W) (P : W → Prop) (q : Q) :=
  univ.filter fun i => ¬Mobile (view B f q) i ∧ ∃ b, B q (i,b) ∈ (tax B f q).filter P

theorem paid (H : Minimum B f) (nw : ¬Wall (view B f q)) {π}
    (ok : Legal (view B f q) π) (m : i ∈ asked B f P q) :
    (pay (view B f q) (π i)).image (B q) ⊆ outputs B f P q := by
  obtain ⟨pin,b,v⟩ := (mem_filter.mp m).2
  obtain ⟨obj,root⟩ := mem_filter.mp v
  intro y h
  obtain ⟨t,mt,rfl⟩ := mem_image.mp h
  obtain ⟨move,e,_⟩ := (mem_filter.mp mt).2
  have no := (mem_filter.mp obj).2
  have free := supportFree H.simple H.live (s := (i,b)) (t := t) ok pin move e
  exact mem_filter.mpr ⟨mem_univ _,⟨B q (i,b),root,no,nw,⟨_,e⟩,⟨t,rfl⟩,free,
    fun _ => release H.simple H.live (s := (i,b)) ok pin no mt⟩⟩

/-- The number of distinct helpers of a clique outside the walls
pays for the objections in P. A near wall costs one unit of capacity. -/
theorem outletBound (H : Minimum B f) (P : W → Prop) (q : Q) :
    (#(tax B f q) + 2 * #((tax B f q).filter P) ≤
      4 + 3 * #(outputs B f P q) + (if Wall (view B f q) then 2 else 0) ∧
    #((tax B f q).filter P) ≤ 2 * #(outputs B f P q) + (if Wall (view B f q) then 2 else 0)) ∧
    (¬Wall (view B f q) → #((tax B f q).filter P) ≤ #(outputs B f P q) ∨
      #(outputs B f P q) = 1) := by
  have small := capacity H q
  have le : #((tax B f q).filter P) ≤ #(tax B f q) := card_le_card (filter_subset _ _)
  by_cases wall : Wall (view B f q)
  · rw [ite_eq_left wall] at small ⊢
    grind
  simp only [wall,↓reduceIte,Nat.add_zero,not_false_eq_true,true_implies] at small ⊢
  by_cases v : ∃ x ∈ (tax B f q).filter P, ∃ i a, Near B f q i a x
  · obtain ⟨x,m,i,a,n⟩ := v
    have := nearHelp H m n
    grind
  have cover : ((tax B f q).filter P) ⊆ (asked B f P q ×ˢ (univ : Finset Bool)).image (B q) := by
    intro x m
    rcases fixedOrNear H (mem_filter.mp m).1 with p|n
    · obtain ⟨s,t,rfl⟩ := mem_image.mp p
      exact mem_image.mpr ⟨s,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp (mem_product.mp t).1).2,s.2,m⟩,mem_univ _⟩,rfl⟩
    exact (v ⟨x,m,n⟩).elim
  have many := (card_le_card cover).trans card_image_le
  rw [card_product,card_univ,Fintype.card_bool] at many
  by_cases zero : #(asked B f P q) = 0
  · grind
  obtain ⟨i,mi⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨π,ok⟩ := H.live q
  have payI := card_le_card (paid H wall ok mi)
  rw [card_image_of_injective _ (H.simple q)] at payI
  have pin := (mem_filter.mp mi).2.1
  have enough := (exitCount ok pin).2.1 wall
  by_cases second : ∃ j, j ≠ i ∧ ¬Mobile (view B f q) j
  · obtain ⟨j,ne,fixed⟩ := second
    have twice := (exitCount ok pin).2.2 j ne fixed
    by_cases more : 1 < #(asked B f P q)
    · obtain ⟨k,mk,d⟩ := exists_mem_notMem_of_card_lt_card
        (show #({i} : Finset C) < #(asked B f P q) by simpa)
      have ki : k ≠ i := by simpa using d
      have twoK := (exitCount ok (mem_filter.mp mk).2.1).2.2 i (Ne.symm ki) pin
      have dis : Disjoint (pay (view B f q) (π k)) (pay (view B f q) (π i)) := by
        refine disjoint_left.mpr fun s u t => ?_
        exact ki (ok.1 (Option.some.inj ((mem_filter.mp u).2.2.1.symm.trans
          (mem_filter.mp t).2.2.1)))
      have sub := image_union (f := B q) (pay (view B f q) (π k)) (pay (view B f q) (π i))
      have bound := card_le_card (sub.subset.trans (union_subset (paid H wall ok mk) (paid H wall ok mi)))
      rw [card_image_of_injective _ (H.simple q),card_union_of_disjoint dis] at bound
      grind
    grind
  have only : asked B f P q ⊆ {i} := fun j mj => mem_singleton.mpr
    (Classical.byContradiction fun d => second ⟨j,d,(mem_filter.mp mj).2.1⟩)
  have one := card_le_card only
  rw [card_singleton] at one
  have three : #(tax B f q) ≤ 3 := by
    by_cases n : ∃ j b x, Near B f q j b x
    · obtain ⟨_,_,_,n⟩ := n; exact nearBound H n
    have sub : tax B f q ⊆ (univ : Finset Bool).image (fun b => B q (i,b)) := by
      intro x mx
      rcases fixedOrNear H mx with p|⟨l,c,h⟩
      · obtain ⟨s,t,rfl⟩ := mem_image.mp p
        have si : s.1 = i := Classical.byContradiction fun d =>
          second ⟨s.1,d,(mem_filter.mp (mem_product.mp t).1).2⟩
        exact mem_image.mpr ⟨s.2,mem_univ _,by rw [← si]⟩
      exact (n ⟨l,c,x,h⟩).elim
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  grind

theorem expansion (H : Minimum B f) (P : W → Prop) (q : Q) :
    #(tax B f q) + 2 * #((tax B f q).filter P) ≤
      4 + 3 * #(outputs B f P q) + (if Wall (view B f q) then 2 else 0) ∧
    #((tax B f q).filter P) ≤ 2 * #(outputs B f P q) + (if Wall (view B f q) then 2 else 0) :=
  (outletBound H P q).1

theorem localPrice (H : Minimum B f) (q : Q) :
    #(tax B f q) + 2 * #(targets B f q) ≤
      4 + 3 * #(helpers B f q) + (if Wall (view B f q) then 2 else 0) ∧
    #(targets B f q) ≤ 2 * #(helpers B f q) + (if Wall (view B f q) then 2 else 0) := by
  have sub : outputs B f (Root B f) q ⊆ helpers B f q := by
    intro y m
    obtain ⟨x,root,e⟩ := (mem_filter.mp m).2
    obtain ⟨_,a⟩ := e.colored
    exact mem_filter.mpr ⟨mem_univ _,charge H root e.ban e.outside a e.hit e.free e.lift⟩
  have := card_le_card sub
  have := expansion H (Root B f) q
  unfold targets
  constructor <;> omega

theorem panelDemand (H : Minimum B f) (t : Solid B f q i a) (m : x ∈ panel B q i) :
    3 ≤ #(objections B f x) := by
  have sub : (univ.filter fun r => Meets B r x).erase q ⊆ objections B f x := by
    intro r mr
    obtain ⟨n,h⟩ := mem_erase.mp mr
    exact mem_filter.mpr ⟨mem_univ _,outsideWall H t m n (mem_filter.mp h).2⟩
  have le := card_le_card sub
  rw [card_erase_of_mem (show q ∈ univ.filter (fun r => Meets B r x) from
    mem_filter.mpr ⟨mem_univ _,incident m⟩),show #(univ.filter fun r => Meets B r x) = 4
      from H.exactDeg x] at le
  exact le

theorem rootBounds (H : Minimum B f) :
    1 + 6 * #(walls B f) ≤ #(univ.filter (Root B f)) ∧
    4 + 18 * #(walls B f) ≤ ∑ q, #(targets B f q) := by
  let R := univ.filter (Root B f)
  have eq : ∑ q, #(targets B f q) = ∑ x ∈ R, #(objections B f x) := by
    have term (q) : #(targets B f q) = #(R.filter fun x => ¬Free B f q x) := by
      unfold targets tax R
      rw [filter_filter,filter_filter]; simp_rw [and_comm]
    simp_rw [term]
    simp only [objections,card_filter]
    rw [sum_comm]
  rw [eq]
  have pick (q) : ∃ i a, q ∈ walls B f → Solid B f q i a := by
    by_cases w : q ∈ walls B f
    · obtain ⟨i,a,t⟩ := wall_iff.mp (mem_filter.mp w).2
      exact ⟨i,a,fun _ => t⟩
    exact ⟨0,0,fun m => (w m).elim⟩
  choose i a solid using pick
  let D := fun q => panel B q (i q)
  let U := (walls B f).biUnion D
  have dis : (↑(walls B f) : Set Q).PairwiseDisjoint D :=
    fun _ m _ l ne => apart H (solid _ m) (solid _ l) (Ne.symm ne)
  have size : #U = #(walls B f) * 6 := by
    unfold U
    rw [card_biUnion dis]
    simp [D,panelSize H.simple]
  obtain ⟨w,mw⟩ := card_pos.mp (show 0 < #(holes f) from H.one.symm ▸ Nat.zero_lt_one)
  have e := (mem_filter.mp mw).2
  have out : w ∉ U := by
    intro h
    obtain ⟨q,m,n⟩ := mem_biUnion.mp h
    have := solid q m w n
    rw [e] at this; contradiction
  have sub : insert w U ⊆ R := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,.inl e⟩) ?_
    intro x h
    obtain ⟨q,m,n⟩ := mem_biUnion.mp h
    exact mem_filter.mpr ⟨mem_univ _,.inr ⟨q,_,_,solid q m,n⟩⟩
  constructor
  · have := card_le_card sub
    rw [card_insert_of_notMem out,size] at this
    unfold R at this
    omega
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_insert out]
  apply Nat.add_le_add
  · rw [← H.exactDeg w]
    apply card_le_card
    exact fun q m => mem_filter.mpr ⟨mem_univ _,noBlankFree H e (mem_filter.mp m).2⟩
  calc
    _ = ∑ _x ∈ U, 3 := by simp [size]; omega
    _ ≤ _ := by
      apply sum_le_sum
      intro y h
      obtain ⟨q,m,n⟩ := mem_biUnion.mp h
      exact panelDemand H (solid q m) n

theorem rootTotal (H : Minimum B f) :
    4 + 18 * #(walls B f) ≤ ∑ q, #(targets B f q) := (rootBounds H).2

noncomputable def allHelpers (B : Net W Q) (f : State W) := univ.biUnion (helpers B f)

theorem helperSum (H : Minimum B f) :
    #(allHelpers B f) = ∑ q, #(helpers B f q) := by
  apply card_biUnion
  intro q _ r _ ne
  exact disjoint_left.mpr fun y m n => ne (uniqueHelper H (mem_filter.mp m).2 (mem_filter.mp n).2)

theorem lower (B : Net W Q) (f : State W) :
    (∑ q, #(targets B f q)) + 3 * #(allHelpers B f) ≤ ∑ q, #(tax B f q) := by
  let U := allHelpers B f
  have term (q) : #(targets B f q) + #(U.filter (fun x => ¬Free B f q x)) ≤ #(tax B f q) := by
    have dis : Disjoint (targets B f q) (U.filter fun x => ¬Free B f q x) := by
      refine disjoint_left.mpr fun x m n => ?_
      obtain ⟨_,_,d⟩ := mem_biUnion.mp (mem_filter.mp n).1
      exact (mem_filter.mp d).2.1 (mem_filter.mp m).2
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (fun x n =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp n).2⟩))
  have le := sum_le_sum (s := univ) (fun q _ => term q)
  rw [sum_add_distrib] at le
  refine le_trans (Nat.add_le_add_left ?_ _) le
  calc
    _ = ∑ _x ∈ U, 3 := by simp [U,Nat.mul_comm]
    _ ≤ ∑ x ∈ U, #(objections B f x) := by
      apply sum_le_sum
      intro x m
      obtain ⟨_,_,d⟩ := mem_biUnion.mp m
      exact (mem_filter.mp d).2.2.2.2
    _ = _ := by simp only [objections,card_filter]; rw [sum_comm]

/-- Every wall forces eight additional distinct helpers on average,
plus two for the blank. -/
theorem helperCount (H : Minimum B f) :
    2 + 8 * #(walls B f) ≤ #(allHelpers B f) := by
  have u := sum_le_sum (s := univ) (fun q _ => (localPrice H q).2)
  rw [sum_add_distrib,← mul_sum,← helperSum H,← sum_filter] at u
  simp at u
  have l := rootTotal H
  unfold walls at *
  omega

theorem price (H : Minimum B f) :
    12 + 52 * #(walls B f) ≤ 4 * Fintype.card Q := by
  have u := sum_le_sum (s := univ) (fun q _ => (localPrice H q).1)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← helperSum H,
    ← sum_filter] at u
  simp at u
  have l := rootTotal H
  have b := lower B f
  unfold walls at *
  omega

theorem through28 (simpB : Simple B) (degree : ∀ x, deg B x = 4)
    {p : Witness Q} (inj : ∀ q, Injective (p q)) (one : #(bad B p p) = 1)
    (few : Fintype.card Q ≤ 28) :
    ∃ r, ReflTransGen (High B 1) p r ∧ bad B r r = ∅ := by
  obtain ⟨r,path,done|⟨_,g,_,H,_⟩⟩ := splitRainbow simpB degree inj one
  · exact ⟨r,path,done⟩
  have many : 2 ≤ #(walls B g) := (twoWalls H.toSearch).trans
    (card_le_card (filter_subset_filter _ (subset_univ _)))
  have := price H
  omega

end Reopen.Door
