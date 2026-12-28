import VetoBranch

/-! Every completely free row can copy the other entry on its port.
At a minimum of the total objections, some incident clique must
therefore have spare capacity. -/
namespace Reopen.Door
open Finset Function Relation Joint
open scoped Classical
variable {W Q : Type} [Fintype W] [Fintype Q] {B : Net W Q}
  {f g : State W} {q : Q} {x : W} {s : Slot}

theorem distinctPair (H : Minimum B f) (full : #(tax B f q) = 4)
    (free : Free B f q (B q s)) :
    f (B q (s.1,!s.2)) ≠ none ∧ f (B q s) ≠ f (B q (s.1,!s.2)) := by
  have sub : tax B f q ⊆ fixedRows B f q := by
    intro x m
    rcases fixedOrNear H m with h|⟨i,a,n⟩
    · exact h
    have := nearBound H n
    omega
  have eq := eq_of_subset_of_card_le sub (show #(fixedRows B f q) ≤ #(tax B f q) by
    have := room H.live q; omega)
  have mob : Mobile (view B f q) s.1 := by
    by_contra no
    have t : B q s ∈ fixedRows B f q := mem_image.mpr ⟨s,mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,no⟩,mem_univ _⟩,rfl⟩
    exact (mem_filter.mp (eq.symm ▸ t : B q s ∈ tax B f q)).2 free
  let F := univ.filter (fun i => ¬Mobile (view B f q) i)
  have many : 2 ≤ #F := by
    have a : #(fixedRows B f q) ≤ #(F ×ˢ (univ : Finset Bool)) := card_image_le
    rw [card_product,card_univ,Fintype.card_bool,← eq] at a
    omega
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < #F by omega)
  obtain ⟨j,n,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i} : Finset C) < #F by simp; omega)
  have ji : j ≠ i := by simpa using ne
  obtain ⟨π,ok⟩ := H.live q
  obtain ⟨a,ha⟩ := covers ok (mem_filter.mp m).2 mob
  obtain ⟨b,hb⟩ := covers ok (mem_filter.mp n).2 mob
  have ab : a ≠ b := by
    rintro rfl
    exact ji (ok.1 (Option.some.inj (hb.symm.trans ha)))
  have cases' : (a = s.2 ∧ b = !s.2) ∨ (b = s.2 ∧ a = !s.2) :=
    (by decide : ∀ a b c : Bool, a ≠ b → (a = c ∧ b = !c) ∨ (b = c ∧ a = !c)) _ _ _ ab
  change view B f q (s.1,!s.2) ≠ none ∧ view B f q (s.1,s.2) ≠ view B f q (s.1,!s.2)
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ha,hb,ok.1.eq_iff,ji,Ne.symm ji]

theorem recolorFree (H : Minimum B f) (free : ∀ q, Free B f q x)
    (ch : Change f g x) (val : g x ≠ none) : Minimum B g ∧ ∀ q, Free B g q x := by
  obtain ⟨d,e⟩ := Option.ne_none_iff_exists'.mp val
  have use (q) := free q d g ch e
  have l : Live B g := fun q => (use q).1
  have old : f x ≠ none := by
    intro b
    have many := rootDemand H (.inl b)
    simp [objections,free] at many
  have eq : holes g = holes f := by
    ext w
    by_cases t : w = x
    · subst w; simp [holes,val,old]
    simp [holes,ch _ t]
  have one := (congrArg card eq).trans H.one
  have path : ReflTransGen (Low B 1) f g := .single
    ⟨toFits H.live H.one.le,toFits l one.le,.inl ⟨x,fun w n => (ch w n).symm⟩⟩
  have sub : walls B g ⊆ walls B f := fun q m =>
    mem_filter.mpr ⟨mem_univ _,(use q).2 (mem_filter.mp m).2⟩
  have same := eq_of_subset_of_card_le sub (H.least g path l eq)
  refine ⟨⟨⟨H.simple,H.exactDeg,l,one,?_⟩,?_⟩,?_⟩
  · rintro ⟨u,w,h,z⟩
    exact H.trapped ⟨u,path.trans w,h,z⟩
  · intro u w h z
    rw [same]
    exact H.least u (path.trans w) h (z.trans eq)
  intro r
  by_contra no
  have t : r ∈ objections B g x := mem_filter.mpr ⟨mem_univ _,no⟩
  rw [sameObjections ch same] at t
  exact (mem_filter.mp t).2 (free r)


theorem freeOutside (H : Minimum B f) (free : ∀ r, Free B f r x)
    (hit : Meets B q x) : ¬Wall (view B f q) := by
  intro wall
  obtain ⟨i,a,t⟩ := wall_iff.mp wall
  have off : x ∉ panel B q i := by
    intro m
    have many := panelDemand H t m
    simp [objections,free] at many
  obtain ⟨s,rfl⟩ := hit
  have si : s.1 = i := Classical.byContradiction fun ne => off (touchPanel _ _ s ne)
  let g := fun w => if w = B q s then some a else f w
  obtain ⟨π,ok⟩ := (free q a g (fun w d => by simp [g,d]) (by simp [g])).1
  obtain ⟨j,e⟩ := Finite.surjective_of_injective ok.1 a
  by_cases h : j = i
  · exact ok.2 s (by simp [view,g,si,← h,e])
  have m := touchPanel B q (j,false) (i := i) h
  have ne : B q (j,false) ≠ B q s := by rintro d; exact off (d ▸ m)
  exact ok.2 (j,false) (by simp [view,g,ne,t _ m,e])

noncomputable def zeros (B : Net W Q) (f : State W) :=
  univ.filter fun x => ∀ q, Free B f q x

noncomputable def totalTax (B : Net W Q) (f : State W) := ∑ q, #(tax B f q)

def Frugal (B : Net W Q) (f : State W) :=
  ∀ g, Minimum B g → totalTax B f ≤ totalTax B g

theorem copy (H : Minimum B f) (best : Frugal B f) (m : x ∈ zeros B f) :
    ∃ q, Meets B q x ∧ #(tax B f q) < 4 := by
  have free := (mem_filter.mp m).2
  by_contra! sat
  have full (q) (h : Meets B q x) : #(tax B f q) = 4 := by
    have := capacity H q
    have := sat q h
    omega
  obtain ⟨q,mq⟩ := card_pos.mp (show 0 < deg B x by rw [H.exactDeg]; decide)
  obtain ⟨s,rfl⟩ := (mem_filter.mp mq).2
  have good := full q ⟨s,rfl⟩
  let c := f (B q (s.1,!s.2))
  have occ : c ≠ none := (distinctPair H good (free q)).1
  let g := fun w => if w = B q s then c else f w
  have ch : Change f g (B q s) := fun w d => by simp [g,d]
  obtain ⟨K,still⟩ := recolorFree H free ch (show g (B q s) ≠ none by simp [g,occ])
  have le (r) : #(tax B g r) ≤ #(tax B f r) := by
    by_cases h : Meets B r (B q s)
    · rw [full r h]
      have := capacity K r; omega
    have eq : view B g r = view B f r := funext fun t => ch _ (fun d => h ⟨t,d⟩)
    exact card_le_card fun w mw => mem_filter.mpr
      ⟨mem_univ _,fun u => (mem_filter.mp mw).2 (u.keep eq.symm)⟩
  have strict : #(tax B g q) < #(tax B f q) := by
    apply lt_of_le_of_ne (le q)
    intro eq
    have sep := (distinctPair K (eq.trans good) (still q)).2
    exact sep (by simp [g,c])
  exact (best g K).not_gt (sum_lt_sum (fun r _ => le r) ⟨q,mem_univ _,strict⟩)


theorem rowCount (H : Minimum B f) : Fintype.card W = 2 * Fintype.card Q := by
  have a (q) : #(univ.filter fun x => Meets B q x) = 8 := by
    have eq : (univ.filter fun x => Meets B q x) = univ.image (B q) := by
      ext; simp [Meets]
    rw [eq,card_image_of_injective _ (H.simple q)]
    simp [Slot,C]
  have e : (∑ q, #(univ.filter fun x => Meets B q x)) = ∑ x, deg B x := by
    simp only [deg,card_filter]
    rw [sum_comm]
  simp [a,H.exactDeg] at e
  omega

theorem zeroLower (H : Minimum B f) :
    2 * Fintype.card Q + 2 * #(univ.filter (Root B f)) + 2 * #(allHelpers B f) ≤
      #(zeros B f) + totalTax B f := by
  let R := univ.filter (Root B f)
  let U := allHelpers B f
  have h (x) (m : x ∈ U) : ¬Root B f x ∧ 3 ≤ #(objections B f x) := by
    obtain ⟨_,_,t⟩ := mem_biUnion.mp m
    have p := (mem_filter.mp t).2
    exact ⟨p.1,p.2.2.2⟩
  have dis : Disjoint R U := disjoint_left.mpr fun x a b => (h x b).1 (mem_filter.mp a).2
  have term (x) : 1 + (if x ∈ R ∪ U then 2 else 0) ≤
      (if x ∈ zeros B f then 1 else 0) + #(objections B f x) := by
    split
    · next m =>
      have l : 3 ≤ #(objections B f x) := (mem_union.mp m).elim
        (fun t => rootDemand H (mem_filter.mp t).2) (fun t => (h x t).2)
      omega
    split
    · omega
    next n =>
      have p : ¬∀ q, Free B f q x := fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩)
      obtain ⟨r,m⟩ := not_forall.mp p
      rw [add_zero,zero_add]
      exact card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,m⟩⟩
  have b := sum_le_sum (s := univ) (fun x _ => term x)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at b
  have eq : (∑ x, #(objections B f x)) = totalTax B f := by
    simp only [totalTax,objections,tax,card_filter]; rw [sum_comm]
  rw [eq] at b
  rw [show (univ.filter fun x => x ∈ R ∪ U) = R ∪ U by ext; simp, sum_const, sum_const,card_union_of_disjoint dis] at b
  simp [rowCount H] at b
  change _ + 2 * #R + 2 * #U ≤ _
  omega

theorem zeroUpper (H : Minimum B f) (best : Frugal B f) :
    #(zeros B f) + 5 * totalTax B f + 10 * #(walls B f) ≤ 20 * Fintype.card Q := by
  let F := fun q => (zeros B f).filter fun x => Meets B q x ∧ #(tax B f q) < 4
  have sub : zeros B f ⊆ univ.biUnion F := by
    intro x m
    obtain ⟨q,t⟩ := copy H best m
    exact mem_biUnion.mpr ⟨q,mem_univ _,mem_filter.mpr ⟨m,t⟩⟩
  have term (q) : #(F q) + 5 * #(tax B f q) + (if Wall (view B f q) then 10 else 0) ≤ 20 := by
    have c := capacity H q
    by_cases w : Wall (view B f q)
    · have e : F q = ∅ := eq_empty_of_forall_notMem fun x m =>
        freeOutside H (mem_filter.mp (mem_filter.mp m).1).2 (mem_filter.mp m).2.1 w
      rw [ite_eq_left w,e,card_empty]
      rw [ite_eq_left w] at c
      omega
    rw [ite_eq_right w]
    rw [ite_eq_right w] at c
    by_cases lt : #(tax B f q) < 4
    · have dis : Disjoint (F q) (tax B f q) := disjoint_left.mpr fun x m t =>
        (mem_filter.mp t).2 ((mem_filter.mp (mem_filter.mp m).1).2 q)
      have inc : F q ∪ tax B f q ⊆ univ.image (B q) := by
        intro x m
        have hit : Meets B q x := (mem_union.mp m).elim (fun a => (mem_filter.mp a).2.1)
          (fun b => Classical.byContradiction fun no => (mem_filter.mp b).2 (away H.live no))
        obtain ⟨s,d⟩ := hit
        exact mem_image.mpr ⟨s,mem_univ _,d⟩
      have bound := (card_le_card inc).trans card_image_le
      rw [card_union_of_disjoint dis,card_univ,show Fintype.card Slot = 8 by simp [Slot,C]] at bound
      omega
    have e : F q = ∅ := eq_empty_of_forall_notMem fun _ m => lt (mem_filter.mp m).2.2
    rw [e,card_empty]
    omega
  have u := sum_le_sum (s := univ) (fun q _ => term q)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter] at u
  simp at u
  have lo := (card_le_card sub).trans card_biUnion_le
  unfold totalTax walls
  omega


/-- Copying a mate forces slack beyond the count of supporting rows. -/
theorem copyBound (H : Minimum B f) (best : Frugal B f) :
    74 + 318 * #(walls B f) ≤ 18 * Fintype.card Q := by
  have := zeroLower H
  have := zeroUpper H best
  have := twiceTotal H
  obtain ⟨_,_⟩ := rootBounds H
  have := lower B f
  unfold totalTax at *
  omega

theorem through39 (simpB : Simple B) (degree : ∀ x, deg B x = 4)
    {p : Witness Q} (inj : ∀ q, Injective (p q)) (one : #(bad B p p) = 1)
    (few : Fintype.card Q ≤ 39) :
    ∃ r, ReflTransGen (High B 1) p r ∧ bad B r r = ∅ := by
  obtain ⟨r,path,done|⟨_,g,_,H,_⟩⟩ := splitRainbow simpB degree inj one
  · exact ⟨r,path,done⟩
  obtain ⟨u,m,h⟩ := exists_min_image (univ.filter (Minimum B)) (totalTax B)
    ⟨g,mem_filter.mpr ⟨mem_univ _,H⟩⟩
  have K := (mem_filter.mp m).2
  have many : 2 ≤ #(walls B u) := (twoWalls K.toSearch).trans
    (card_le_card (filter_subset_filter _ (subset_univ _)))
  have := copyBound K (fun v d => h v (mem_filter.mpr ⟨mem_univ _,d⟩))
  omega

end Reopen.Door
