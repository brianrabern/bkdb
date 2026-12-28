import VetoChange

/-! A veto with a single support survives one edit off that support.
Hence a lost link on a shortest route must occur at a branch. -/
namespace Reopen.Door
open Finset Function Relation Joint
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g : State W} {q r : Q}
  {x v y : W} {s t : Slot} {i : C} {π : C → C}

/-- Transfer forces an occurrence of the fixed color on every movable port. -/
theorem covers {b : Board} (ok : Legal b π) (pin : ¬ Mobile b i) {j : C}
    (mov : Mobile b j) : ∃ e, b (j,e) = some (π i) := by
  obtain ⟨σ,inj,atJ,rest⟩ := transfer ok pin mov
  by_contra! miss
  have fit : Legal b σ := by
    refine ⟨inj,fun u => ?_⟩
    by_cases h : u.1 = j
    · rw [h,atJ]; simpa [← h] using miss u.2
    exact rest u h
  have d : i ≠ j := by rintro rfl; contradiction
  exact pin ⟨_,_,fit,ok,fun e => d (inj (e.trans atJ.symm))⟩

theorem doubles {b : Board} (ok : Legal b π) (pin : ¬Mobile b i)
    (one : #(pay b (π i)) ≤ 1) (m : t ∈ pay b (π i))
    {j : C} (ji : j ≠ i) (jt : j ≠ t.1) : Loaded b (π i) j := by
  have move : Mobile b j := by
    by_contra no
    have := (exitCount ok pin).2.2 j ji no
    omega
  obtain ⟨a,e⟩ := covers ok pin move
  intro d
  by_contra miss
  have single : (j,a) ∈ pay b (π i) := by
    refine mem_filter.mpr ⟨mem_univ _,move,e,?_⟩
    intro c h
    by_contra ne
    have ad : a ≠ d := by rintro rfl; contradiction
    have cd : c = d := by cases a <;> cases c <;> cases d <;> simp_all
    exact miss (cd ▸ h)
  exact jt (congrArg Prod.fst (card_le_one.mp one _ single _ m))

/-- There are two doubles off the outlet port. After one other edit,
the fixed color is still present on all three ports. The outlet
cannot become fixed, as this would require two copies of a different
color on the other two ports. -/
theorem keepPay (S : Simple B) (live : Live B g) (ch : Change f g y)
    (off : B q t ≠ y) (ok : Legal (view B f q) π) (pin : ¬Mobile (view B f q) i)
    (one : #(pay (view B f q) (π i)) ≤ 1) (m : t ∈ pay (view B f q) (π i))
    (nw : ¬Wall (view B g q)) :
    ∃ σ, Legal (view B g q) σ ∧ ¬Mobile (view B g q) i ∧ t ∈ pay (view B g q) (σ i) := by
  obtain ⟨move,val,only⟩ := (mem_filter.mp m).2
  have ti : t.1 ≠ i := by rintro h; exact pin (h ▸ move)
  have kept : view B g q t = some (π i) := (ch _ off).trans val
  have atI {σ} (a : Legal (view B g q) σ) : σ i = π i := by
    obtain ⟨j,h⟩ := Finite.surjective_of_injective a.1 (π i)
    by_contra ne
    have ji : j ≠ i := by rintro rfl; contradiction
    have jt : j ≠ t.1 := by
      rintro rfl
      exact a.2 t (kept.trans (congrArg some h.symm))
    obtain ⟨e,d⟩ : ∃ e, B q (j,e) ≠ y := by
      by_contra! both
      exact Bool.false_ne_true (congrArg Prod.snd (S q ((both false).trans (both true).symm)))
    exact a.2 (j,e) ((ch _ d).trans ((doubles ok pin one m ji jt e).trans (congrArg some h.symm)))
  obtain ⟨σ,a⟩ := live q
  have fixed : ¬Mobile (view B g q) i := by
    rintro ⟨_,_,l,k,d⟩
    exact d ((atI l).trans (atI k).symm)
  have free : Mobile (view B g q) t.1 := by
    by_contra stop
    have two := (exitCount a stop).2.2 i (Ne.symm ti) fixed
    have sub : ∀ u ∈ pay (view B g q) (σ t.1), B q u = y := by
      intro u mu
      obtain ⟨mob,e,_⟩ := (mem_filter.mp mu).2
      have ui : u.1 ≠ i := fun d => fixed (d ▸ mob)
      have ut : u.1 ≠ t.1 := fun d => stop (d ▸ mob)
      by_contra ne
      have old := doubles ok pin one m ui ut u.2
      exact ti (a.1 ((Option.some.inj (e.symm.trans ((ch _ ne).trans old))).trans (atI a).symm))
    have le : #(pay (view B g q) (σ t.1)) ≤ 1 := card_le_one.mpr
      (fun u h v k => S q ((sub u h).trans (sub v k).symm))
    omega
  refine ⟨σ,a,fixed,mem_filter.mpr ⟨mem_univ _,free,by rw [atI a]; exact kept,?_⟩⟩
  intro d h
  rw [atI a] at h
  by_contra ne
  have changed : B q (t.1,d) = y := Classical.byContradiction fun miss =>
    ne (only d ((ch _ miss).symm.trans h))
  apply nw
  refine ⟨i,π i,fun j ji e => ?_⟩
  by_cases jt : j = t.1
  · subst j
    have either : e = d ∨ e = t.2 := (by decide : ∀ b c a : Bool, b ≠ c → a = b ∨ a = c) _ _ _ ne
    rcases either with hd|ht
    · rw [hd]; exact h
    rw [ht]; exact kept
  have diff : B q (j,e) ≠ y := fun eq => jt (congrArg Prod.fst (S q (eq.trans changed.symm)))
  exact (ch _ diff).trans (doubles ok pin one m ji jt e)


variable [Fintype W] [Fintype Q]

/-- No edit at a third row can destroy the only link while keeping
the objection and avoiding a wall. -/
theorem uniquePersists (H : Minimum B f) (K : Minimum B g)
    (e : Link B f q x v) (ch : Change f g y) (off : v ≠ y)
    (ban : ¬Free B g q x) (nw : ¬Wall (view B g q))
    (one : ∀ w, Link B f q x w → w = v) : Link B g q x v := by
  have m : x ∈ (tax B f q).filter (fun w => w = x) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e.ban⟩,rfl⟩
  have sub : outputs B f (fun w => w = x) q ⊆ {v} := by
    intro w mw
    obtain ⟨_,rfl,h⟩ := (mem_filter.mp mw).2
    exact mem_singleton.mpr (one w h)
  have le := card_le_card sub
  rw [card_singleton] at le
  rcases fixedOrNear H (mem_filter.mp m).1 with h|⟨i,a,n⟩
  · obtain ⟨s,t,rfl⟩ := mem_image.mp h
    have pin := (mem_filter.mp (mem_product.mp t).1).2
    have ask : s.1 ∈ asked B f (fun w => w = B q s) q :=
      mem_filter.mpr ⟨mem_univ _,pin,s.2,m⟩
    obtain ⟨π,ok⟩ := H.live q
    have small := card_le_card ((paid H e.outside ok ask).trans sub)
    rw [card_image_of_injective _ (H.simple q),card_singleton] at small
    obtain ⟨u,p⟩ := card_pos.mp ((exitCount ok pin).2.1 e.outside)
    have uv := mem_singleton.mp (sub (paid H e.outside ok ask
      (mem_image.mpr ⟨u,p,rfl⟩)))
    subst v
    obtain ⟨σ,l,k,a⟩ := keepPay H.simple K.live ch off ok pin small p nw
    obtain ⟨mov,val,_⟩ := (mem_filter.mp a).2
    exact ⟨ban,nw,e.colored.elim fun d h => ⟨d,(ch _ off).trans h⟩,e.hit,
      supportFree K.simple K.live (s := s) (t := u) l k mov val,
      fun _ => release K.simple K.live (s := s) l k ban a⟩
  have := nearHelp H m n
  omega

theorem branches (H : Minimum B f) (K : Minimum B g)
    (e : Link B f q x v) (ch : Change f g y) (off : v ≠ y)
    (ban : ¬Free B g q x) (nw : ¬Wall (view B g q))
    (lost : ¬Link B g q x v) : ∃ w, Link B f q x w ∧ w ≠ v := by
  by_contra! one
  exact lost (uniquePersists H K e ch off ban nw one)


/-- The unique support of a root can demand supports of its own. -/
def Shield (B : Net W Q) (f : State W) (q : Q) (v : W) :=
  ∃ x, Root B f x ∧ Link B f q x v ∧ ∀ w, Link B f q x w → w = v

theorem Shield.helper (d : Shield B f q v) (H : Minimum B f) : Helper B f q v := by
  obtain ⟨_,root,e,_⟩ := d
  obtain ⟨_,a⟩ := e.colored
  exact charge H root e.ban e.outside a e.hit e.free e.lift

theorem secondCharge (H : Minimum B f) (d : Shield B f q v) (l : Link B f r v y) :
    Helper B f r y := by
  have old := d.helper H
  have ne : r ≠ q := by rintro rfl; exact l.ban old.2.2.1
  obtain ⟨x,root,e,one⟩ := d
  have off : v ≠ y := l.diff
  have no := l.notRoot H
  refine ⟨no,l.hit,l.free,?_⟩
  by_contra! few
  obtain ⟨_,a⟩ := l.colored
  obtain ⟨g,K,ch,diff,same⟩ := prepare H a (by omega)
  have kept : Root B g x := by
    rcases root with b|⟨u,i,c,t,m⟩
    · exact .inl ((ch x (by rintro rfl; exact no (.inl b))).trans b)
    exact .inr ⟨u,i,c,fun w mw =>
      (ch w (fun h => no (.inr ⟨u,i,c,t,h ▸ mw⟩))).trans (t w mw),m⟩
  have nw : ¬Wall (view B g q) := by
    intro w
    have t : q ∈ walls B g := mem_filter.mpr ⟨mem_univ _,w⟩
    rw [same] at t
    exact e.outside (mem_filter.mp t).2
  have ban : ¬Free B g q x := fun h =>
    notMem_empty q ((rigidTrail K (.start x kept)).2 q (e.source H) h nw)
  -- The link survives even if it ceases to be unique.
  have k := uniquePersists H K e ch off ban nw one
  obtain ⟨_,c⟩ := k.colored
  have new := charge K kept k.ban nw c k.hit k.free k.lift
  exact ne (uniqueHelper K ⟨new.1,l.source H,l.lift g ch diff,new.2.2.2⟩ new)

noncomputable def shields (B : Net W Q) (f : State W) (q : Q) :=
  univ.filter (Shield B f q)
noncomputable def guarded (B : Net W Q) (f : State W) :=
  univ.biUnion (shields B f)
def Demand (B : Net W Q) (f : State W) (x : W) :=
  Root B f x ∨ x ∈ guarded B f

theorem guardedSum (H : Minimum B f) :
    #(guarded B f) = ∑ q, #(shields B f q) := by
  apply card_biUnion
  intro q _ r _ ne
  exact disjoint_left.mpr fun y m n => ne (uniqueHelper H
    ((mem_filter.mp m).2.helper H) ((mem_filter.mp n).2.helper H))

theorem paidTwice (H : Minimum B f) (q : Q) :
    #(targets B f q) + #((tax B f q).filter (Demand B f)) ≤
      2 * #(helpers B f q) + 2 * #(shields B f q) + (if Wall (view B f q) then 4 else 0) := by
  have sub : outputs B f (Demand B f) q ⊆ helpers B f q := by
    intro y m
    obtain ⟨x,h,e⟩ := (mem_filter.mp m).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases h with root|m
    · obtain ⟨_,a⟩ := e.colored
      exact charge H root e.ban e.outside a e.hit e.free e.lift
    obtain ⟨r,_,t⟩ := mem_biUnion.mp m
    exact secondCharge H (mem_filter.mp t).2 e
  have le := card_le_card sub
  have inc : targets B f q ⊆ (tax B f q).filter (Demand B f) :=
    fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,.inl (mem_filter.mp m).2⟩
  have b := card_le_card inc
  have u := (expansion H (Demand B f) q).2
  by_cases wall : Wall (view B f q)
  · have c := capacity H q
    have := card_le_card (filter_subset (Demand B f) (tax B f q))
    rw [ite_eq_left wall] at c ⊢
    omega
  rw [ite_eq_right wall] at u ⊢
  rcases (outletBound H (Demand B f) q).2 wall with small|single
  · omega
  by_cases pos : (targets B f q).Nonempty
  · obtain ⟨x,m⟩ := pos
    obtain ⟨a,root⟩ := mem_filter.mp m
    obtain ⟨y,e⟩ := replacement H (mem_filter.mp a).2 wall
    have out (w) (l : Link B f q x w) : w ∈ outputs B f (Demand B f) q :=
      mem_filter.mpr ⟨mem_univ _,x,.inl root,l⟩
    have h : 0 < #(shields B f q) := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,x,root,e,
      fun w l => card_le_one.mp single.le _ (out w l) _ (out y e)⟩⟩
    omega
  rw [not_nonempty_iff_eq_empty.mp pos,card_empty]
  omega


theorem extraDemand (H : Minimum B f) :
    (∑ q, #(targets B f q)) + 3 * #(guarded B f) ≤
      ∑ q, #((tax B f q).filter (Demand B f)) := by
  let U := guarded B f
  have h (x) (m : x ∈ U) : ¬Root B f x ∧ 3 ≤ #(objections B f x) := by
    obtain ⟨r,_,t⟩ := mem_biUnion.mp m
    have p := (mem_filter.mp t).2.helper H
    exact ⟨p.1,p.2.2.2⟩
  have term (q) : #(targets B f q) + #(U.filter (fun x => ¬Free B f q x)) ≤
      #((tax B f q).filter (Demand B f)) := by
    have dis : Disjoint (targets B f q) (U.filter fun x => ¬Free B f q x) :=
      disjoint_left.mpr fun x m n => (h x (mem_filter.mp n).1).1 (mem_filter.mp m).2
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (fun x m => mem_filter.mpr
      ⟨(mem_filter.mp m).1,.inl (mem_filter.mp m).2⟩) (fun x n =>
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp n).2⟩,.inr (mem_filter.mp n).1⟩))
  have le := sum_le_sum (s := univ) (fun q _ => term q)
  rw [sum_add_distrib] at le
  refine le_trans (Nat.add_le_add_left ?_ _) le
  calc
    _ = ∑ _x ∈ U, 3 := by simp [U,Nat.mul_comm]
    _ ≤ ∑ x ∈ U, #(objections B f x) := sum_le_sum fun x m => (h x m).2
    _ = _ := by simp only [objections,card_filter]; rw [sum_comm]

theorem twiceTotal (H : Minimum B f) :
    2 * (∑ q, #(targets B f q)) + #(guarded B f) ≤
      2 * #(allHelpers B f) + 4 * #(walls B f) := by
  have u := sum_le_sum (s := univ) (fun q _ => paidTwice H q)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← helperSum H,← guardedSum H,← sum_filter] at u
  simp at u
  have low := extraDemand H
  unfold walls
  omega

theorem totalCapacity (H : Minimum B f) :
    (∑ q, #(tax B f q)) + 2 * #(walls B f) ≤ 4 * Fintype.card Q := by
  have u := sum_le_sum (s := univ) (fun q _ => capacity H q)
  rw [sum_add_distrib,← sum_filter] at u
  simpa [walls,Nat.mul_comm] using u

theorem branchBound (H : Minimum B f) :
    4 + 17 * #(walls B f) ≤ Fintype.card Q := by
  have := twiceTotal H
  have := rootTotal H
  have := lower B f
  have := totalCapacity H
  omega

theorem through37 (simpB : Simple B) (degree : ∀ x, deg B x = 4)
    {p : Witness Q} (inj : ∀ q, Injective (p q)) (one : #(bad B p p) = 1)
    (few : Fintype.card Q ≤ 37) :
    ∃ r, ReflTransGen (High B 1) p r ∧ bad B r r = ∅ := by
  obtain ⟨r,path,done|⟨_,g,_,H,_⟩⟩ := splitRainbow simpB degree inj one
  · exact ⟨r,path,done⟩
  have many : 2 ≤ #(walls B g) := (twoWalls H.toSearch).trans
    (card_le_card (filter_subset_filter _ (subset_univ _)))
  have := branchBound H
  omega

end Reopen.Door
