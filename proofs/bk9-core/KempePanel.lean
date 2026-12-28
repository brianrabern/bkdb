import KempeRoute

/-! No support can transpose the vetoes of a wall, even with
an arbitrary choice of the new color. -/
namespace Reopen.Door
open Finset Function Joint Relation
open scoped Classical
variable {W Q : Type} [Fintype W] [Fintype Q] {B : Net W Q} {f g : State W}
  {q r l : Q} {x y z : W} {i a b c d : C}

theorem spareColor (H : Minimum B f) (val : f y = some a)
    (few : #(objections B f y) ≤ 1) (b : C) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ ∀ q, Accept B f q y d := by
  choose p good using fun q => oneBan H.simple H.live q val
  obtain ⟨d,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #(insert a (insert b ((objections B f y).image p))) < #(univ : Finset C) by
      have := card_insert_le a (insert b ((objections B f y).image p))
      have := card_insert_le b ((objections B f y).image p)
      have := card_image_le (s := objections B f y) (f := p)
      rw [card_univ,Fintype.card_fin]; omega)
  simp only [mem_insert,not_or] at out
  refine ⟨d,out.1,out.2.1,fun q => ?_⟩
  by_cases h : Free B f q y
  · exact h d
  exact (good q).2 d (fun e => out.2.2 (mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,h⟩,e.symm⟩))

theorem threeFree (H : Minimum B f) (qr : q ≠ r) (ql : q ≠ l) (rl : r ≠ l)
    (u : Meets B q y) (v : Meets B r y) (w : Meets B l y)
    (p : Free B f q y) (s : Free B f r y) (t : Free B f l y) :
    #(objections B f y) ≤ 1 := by
  let T := objections B f y
  have sub : insert q (insert r (insert l T)) ⊆ univ.filter fun j => Meets B j y :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,u⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,v⟩)
        (insert_subset (mem_filter.mpr ⟨mem_univ _,w⟩) (boundRow H _)))
  have nq : q ∉ insert r (insert l T) := by simp [qr,ql,T,objections,p]
  have nr : r ∉ insert l T := by simp [rl,T,objections,s]
  have nl : l ∉ T := by simp [T,objections,t]
  have le := card_le_card sub
  rw [card_insert_of_notMem nq,card_insert_of_notMem nr,card_insert_of_notMem nl] at le
  change #T + 1 + 1 + 1 ≤ deg B y at le
  rw [H.exactDeg] at le
  change #T ≤ 1
  omega

/-- If the veto changes, neither of its two values is the
current color of the panel row. -/
theorem outsidePair (H : Minimum B f) (K : Minimum B g)
    (ch : Change f g y) (diff : g y ≠ f y) (xy : x ≠ y) (val : f x = some c)
    (before : ¬Accept B f q x a) (after : ¬Accept B g q x b) (ne : a ≠ b) :
    f x ≠ f y ∧ f x ≠ g y := by
  obtain ⟨s,rfl⟩ : Meets B q x :=
    Classical.byContradiction fun miss => before (away H.live miss a)
  obtain ⟨π,p⟩ := H.live q
  obtain ⟨σ,o⟩ := K.live q
  have old := vetoPin H.simple p before (changedHard H.simple H.live K.live ch diff xy val before after ne)
  have rev : Change g f y := fun w h => (ch w h).symm
  have fresh := (ch _ xy).trans val
  have new := vetoPin K.simple o after
    (changedHard K.simple K.live H.live rev (Ne.symm diff) xy fresh after before (Ne.symm ne))
  have na : f (B q s) ≠ some a := by rw [← old]; exact p.2 s
  have nb : f (B q s) ≠ some b := by rw [← ch _ xy,← new]; exact o.2 s
  have v := direction H.simple H.live K.live ch diff xy val before after ne
  have w := direction K.simple K.live H.live rev (Ne.symm diff) xy fresh after before (Ne.symm ne)
  rcases v with ⟨_,_⟩|⟨_,_⟩ <;> rcases w with ⟨_,_⟩|⟨_,_⟩ <;> grind

/-- Even one changed panel veto forces two objections at the
center. Otherwise a third color allows both high orientations. -/
theorem thirdColor (H : Minimum B f) (K : Minimum B g)
    (ch : Change f g y) (fa : f y = some a) (gb : g y = some b)
    (diff : g y ≠ f y) (nr : ¬Root B f y)
    (wall : Solid B f r i c) (m : x ∈ panel B r i)
    (qr : q ≠ r) (hit : Meets B q x)
    {v w : C} (before : ¬Accept B f q x v) (after : ¬Accept B g q x w) (ne : v ≠ w) :
    2 ≤ #(objections B f y) := by
  have xy : x ≠ y := fun e => nr (.inr ⟨r,i,c,wall,e ▸ m⟩)
  have u := splitVeto H.simple H.live K.live ch diff xy (wall x m) before after ne
  obtain ⟨xa,xb⟩ := outsidePair H K ch diff xy (wall x m) before after ne
  rw [fa] at xa
  rw [gb] at xb
  by_contra! few
  obtain ⟨d,da,db,ok⟩ := spareColor H fa (by omega) b
  let h := fun v => if v = y then some d else f v
  have step : Change f h y := fun v n => by simp [h,n]
  have val : h y = some d := by simp [h]
  have J := (safeStep H fa ok step val).1
  have kept : Solid B h r i c := fun v mv =>
    (step v (fun e => nr (.inr ⟨r,i,c,wall,e ▸ mv⟩))).trans (wall v mv)
  exact outsideWall J kept m qr hit (u.releaseThird H.simple H.live K.live ch fa gb
    xa xb hit (w := f) (fun _ _ => rfl) xy xa xb (.inr ⟨xa,xb⟩) step
    (by simp [val,da]) (by simp [val,db]))

/-- Every edit of a support preserves the veto at every panel.
There is no shortest-route or single-split hypothesis here. -/
theorem supportStable (H : Minimum B f) (K : Minimum B g)
    (ch : Change f g y) (diff : g y ≠ f y) (e : Link B f l z y)
    (wall : Solid B f r i c) (m : x ∈ panel B r i)
    (qr : q ≠ r) (hit : Meets B q x) :
    ¬SplitAt B f g q ∧ ∃ d, ¬Accept B f q x d ∧ ¬Accept B g q x d := by
  have nr := e.notRoot H
  by_cases one : AtMostOne B f g
  · exact panelStable H K ch diff nr one wall m qr hit
  unfold AtMostOne at one
  push Not at one
  obtain ⟨p,t,u,v,pt⟩ := one
  obtain ⟨a,fa⟩ := e.colored
  obtain ⟨s,rfl⟩ := u.contact H.live ch
  obtain ⟨π,o⟩ := H.live p
  have gb : g (B p s) = some (π s.1) := Classical.byContradiction fun h =>
    u ⟨π,o,still H.simple o ch h⟩
  have pl : p ≠ l := by rintro rfl; exact e.common H K.live ch fa gb u
  have tl : t ≠ l := by rintro rfl; exact e.common H K.live ch fa gb v
  have few := threeFree H pt pl tl (u.contact H.live ch) (v.contact H.live ch) e.hit
    (u.free H.simple H.live K.live ch fa gb) (v.free H.simple H.live K.live ch fa gb) e.free
  have new : Solid B g r i c := fun w mw =>
    (ch w (fun h => nr (.inr ⟨r,i,c,wall,h ▸ mw⟩))).trans (wall w mw)
  obtain ⟨b,_,_,old,_⟩ := bans H wall m
  obtain ⟨d,_,_,fresh,_⟩ := bans K new m
  have was := old q qr hit
  have now := fresh q qr hit
  have eq : b q = d q := by
    by_contra ne
    have := thirdColor H K ch fa gb diff nr wall m qr hit was now ne
    omega
  rw [← eq] at now
  exact ⟨sameVetoCommon H K ch was now,b q,was,now⟩

theorem supportSurvives (H : Minimum B f) (K : Minimum B g)
    (ch : Change f g y) (diff : g y ≠ f y) (same : walls B g = walls B f)
    (e : Link B f l z y) (wall : Solid B f r i c) (m : x ∈ panel B r i)
    (nw : ¬Wall (view B f q)) (hit : Meets B q x) :
    ∃ w, Link B f q x w ∧ Link B g q x w := by
  have qr : q ≠ r := by rintro rfl; exact nw (wall_iff.mpr ⟨i,c,wall⟩)
  have xy : x ≠ y := fun h => e.notRoot H (.inr ⟨r,i,c,wall,h ▸ m⟩)
  have outside : ¬Wall (view B g q) := by
    intro t
    have h : q ∈ walls B g := mem_filter.mpr ⟨mem_univ _,t⟩
    rw [same] at h
    exact nw (mem_filter.mp h).2
  obtain ⟨_,_,old,fresh⟩ := supportStable H K ch diff e wall m qr hit
  exact commonSupport H.simple H.live K.live ch diff xy nw outside old fresh


/-- At any order, repair or a reachable branch with a common
witness. The exchange that exposes it changes at most one K4. -/
theorem repairOrFork (S : Simple B) (degree : ∀ x, deg B x = 4)
    {p : Witness Q} (inj : ∀ q, Injective (p q)) (one : #(bad B p p) = 1) :
    (∃ r, ReflTransGen (High B 1) p r ∧ bad B r r = ∅) ∨
    ∃ h g u v n x q y a b, ReflTransGen (High B 1) p u ∧ High B 1 u v ∧
      Fits B 1 u h ∧ Fits B 1 v g ∧ Minimum B h ∧ Minimum B g ∧
      walls B g = walls B h ∧ Change h g y ∧ h y = some a ∧ g y = some b ∧ a ≠ b ∧
      (∀ r, ¬SplitAt B h g r → v r = u r) ∧
      (∀ r, v r = u r ∨ v r = Equiv.swap a b ∘ u r) ∧
      (∀ r l, v r ≠ u r → v l ≠ u l → r = l) ∧
      Route B h false n x ∧ Link B h q x y ∧ Free B g q x ∧ Forked B h g n y := by
  obtain ⟨r,path,done|⟨_,f,fit,H,_⟩⟩ := splitRainbow S degree inj one
  · exact .inl ⟨r,path,done⟩
  obtain ⟨h,walk,K,_,_,n,x,q,y,g,pre,e,_,J,ch,diff,short,same,_,free,fork⟩ :=
    kempeObstruction H
  obtain ⟨a,fa⟩ := e.colored
  have busy : g y ≠ none := by
    intro blank
    have sub : holes h ⊆ holes g := by
      intro w m
      have old := (mem_filter.mp m).2
      have ne : w ≠ y := by rintro rfl; rw [old] at fa; contradiction
      exact mem_filter.mpr ⟨mem_univ _,(ch _ ne).trans old⟩
    have eq := eq_of_subset_of_card_le sub (by rw [K.one,J.one])
    have m : y ∈ holes h := eq.symm ▸ (show y ∈ holes g from mem_filter.mpr ⟨mem_univ _,blank⟩)
    exact (by simp [holes,fa] at m)
  obtain ⟨b,gb⟩ := Option.ne_none_iff_exists'.mp busy
  obtain ⟨u,v,F,G,step,sw,keep⟩ := kempeStep S K.live J.live ch fa gb K.one.le
  refine .inr ⟨h,g,u,v,n,x,q,y,a,b,path.trans ((exactWidth fit F).mp walk),
    step,F,G,K,J,same,ch,fa,gb,by rintro rfl; rw [gb,fa] at diff; contradiction,
    fun l t => (keep l t).1,?_,?_,pre,e,free,fork⟩
  · intro l
    by_cases t : SplitAt B h g l
    · exact .inr (sw l t).1
    exact .inl (keep l t).1
  intro l j d t
  exact short (Classical.byContradiction fun m => d (keep l m).1)
    (Classical.byContradiction fun m => t (keep j m).1)

end Reopen.Door
