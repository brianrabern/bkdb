import RainbowCount

/-! Charge a veto to the rows keeping it in place. A clique can
object either to losing liveness or to the creation of a new wall. -/
namespace Reopen.Door
open Finset Function Joint Relation
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g : State W} {q r : Q}
  {x y : W} {a i : C} {s t : Slot}

def Free (B : Net W Q) (f : State W) (q : Q) (x : W) := ∀ d, Accept B f q x d
def Root (B : Net W Q) (f : State W) (x : W) :=
  f x = none ∨ ∃ q i a, Solid B f q i a ∧ x ∈ panel B q i

theorem away (l : Live B f) (n : ¬Meets B q x) : Free B f q x := by
  intro _ u ch _
  have eq : view B u q = view B f q := funext fun s => ch _ (fun e => n ⟨s,e⟩)
  rw [eq]; exact ⟨l q,id⟩

theorem touchPanel (B : Net W Q) (q : Q) (s : Slot) (n : s.1 ≠ i) :
    B q s ∈ panel B q i := mem_image.mpr ⟨s,by simp [n],rfl⟩

theorem pinPanel (S : Simple B) (m : B q s ∈ panel B q i) : s.1 ≠ i := by
  obtain ⟨t,h,e⟩ := mem_image.mp m
  exact S q e ▸ (mem_erase.mp (mem_product.mp h).1).1

theorem still (S : Simple B) {π} (ok : Legal (view B f q) π) (ch : Change f g (B q s))
    (e : g (B q s) ≠ some (π s.1)) : Legal (view B g q) π := by
  refine ⟨ok.1,fun u => ?_⟩
  by_cases eq : u = s
  · subst u; exact e
  change g (B q u) ≠ _
  rw [ch _ ((S q).ne eq)]
  exact ok.2 u

theorem movable (S : Simple B) (m : Mobile (view B f q) s.1)
    (ch : Change f g (B q s)) : ∃ π, Legal (view B g q) π := by
  obtain ⟨π,ρ,p,u,ne⟩ := m
  by_cases eq : g (B q s) = some (π s.1)
  · exact ⟨ρ,still S u ch (fun e => ne (Option.some.inj (eq.symm.trans e)))⟩
  exact ⟨π,still S p ch eq⟩


theorem nearPin (S : Simple B) (n : Near B f q i a x) {π} (ok : Legal (view B f q) π) :
    π i = a := by
  obtain ⟨k,e⟩ := Finite.surjective_of_injective ok.1 a
  by_cases eq : k = i
  · exact eq ▸ e
  obtain ⟨u,d⟩ : ∃ b, B q (k,b) ≠ x := by
    by_contra! no
    exact Bool.false_ne_true (congrArg Prod.snd (S q ((no false).trans (no true).symm)))
  exact (ok.2 (k,u) ((n.2.2 _ (touchPanel B q (k,u) eq) d).trans (congrArg some e.symm))).elim

theorem nearMoves (S : Simple B) (l : Live B f) (n : Near B f q i a (B q s))
    {k : C} (ki : k ≠ i) : Mobile (view B f q) k := by
  obtain ⟨π,ok⟩ := l q
  have ia := nearPin S n ok
  let T := if k = s.1 then univ.filter fun v => f (B q s) = some (π v) else {s.1}
  have small : #T ≤ 1 := by
    unfold T; split
    · exact card_le_one.mpr fun j h v m => ok.1 (Option.some.inj
        ((mem_filter.mp h).2.symm.trans (mem_filter.mp m).2))
    simp
  obtain ⟨j,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #(insert i (insert k T)) < #(univ : Finset C) by
      have := card_insert_le i (insert k T)
      have := card_insert_le k T
      rw [card_univ,Fintype.card_fin]; omega)
  simp only [mem_insert,not_or] at out
  obtain ⟨ji,jk,jt⟩ := out
  let σ := Equiv.swap k j
  have atI : σ i = i := Equiv.swap_apply_of_ne_of_ne (Ne.symm ki) (Ne.symm ji)
  refine ⟨π,π ∘ σ,ok,⟨ok.1.comp σ.injective,?_⟩,by simp [σ,ok.1.eq_iff,Ne.symm jk]⟩
  intro v
  by_cases vi : v.1 = i
  · rw [comp_apply,vi,atI,← vi]; exact ok.2 v
  by_cases vs : v = s
  · subst v
    by_cases e : k = s.1
    · simp [T,e] at jt
      rw [comp_apply,← e,show σ k = j from Equiv.swap_apply_left _ _]; exact jt
    simp [T,e] at jt
    rw [comp_apply,show σ s.1 = s.1 from Equiv.swap_apply_of_ne_of_ne (Ne.symm e) (Ne.symm jt)]
    exact ok.2 s
  have u := n.2.2 _ (touchPanel B q v vi) ((S q).ne vs)
  change f (B q v) ≠ _
  rw [u,← ia,comp_apply]
  exact fun e => vi (σ.injective ((ok.1 (Option.some.inj e)).symm.trans atI.symm))

theorem freeOfNoNear (all : ∀ g, Change f g x → ∃ π, Legal (view B g q) π)
    (no : ∀ i a, ¬Near B f q i a x) : Free B f q x := by
  refine fun d g ch _ => ⟨all g ch,fun wall => ?_⟩
  by_contra out
  obtain ⟨j,b,h,_⟩ := creates ch wall out
  exact no j b h

/-- A witness to a fixed color cannot itself be a near-wall exception. -/
theorem supportFree (S : Simple B) (l : Live B f) {π} (ok : Legal (view B f q) π)
    (pin : ¬Mobile (view B f q) s.1) (move : Mobile (view B f q) t.1)
    (e : f (B q t) = some (π s.1)) : Free B f q (B q t) := by
  apply freeOfNoNear fun _ => movable S move
  intro k c n
  have eq : s.1 = k := Classical.byContradiction fun d => pin (nearMoves S l n d)
  exact n.2.1 (e.trans (congrArg some ((congrArg π eq).trans (nearPin S n ok))))

/-- A sole supporter changes. The old veto cannot survive as a
threat to complete a new wall at the same row. -/
theorem release (S : Simple B) (l : Live B f)
    {π} (ok : Legal (view B f q) π) (pin : ¬Mobile (view B f q) s.1)
    (ban : ¬Free B f q (B q s)) (e : t ∈ pay (view B f q) (π s.1))
    (ch : Change f g (B q t)) (diff : g (B q t) ≠ f (B q t)) :
    Free B g q (B q s) := by
  obtain ⟨mov,old,only⟩ := (mem_filter.mp e).2
  have ne : t.1 ≠ s.1 := fun h => pin (h ▸ mov)
  -- Choose an old legal permutation which also avoids the new entry.
  have keep : ∃ σ, Legal (view B f q) σ ∧ Legal (view B g q) σ := by
    obtain ⟨p,r,h,k,d⟩ := mov
    by_cases z : g (B q t) = some (p t.1)
    · exact ⟨r,k,still S k ch (fun e => d (Option.some.inj (z.symm.trans e)))⟩
    exact ⟨p,h,still S h ch z⟩
  obtain ⟨σ,p,k⟩ := keep
  have same : σ s.1 = π s.1 := Classical.byContradiction fun d => pin ⟨_,_,p,ok,d⟩
  obtain ⟨τ,inj,m,rest⟩ := transfer ok pin mov
  have rotated : Legal (view B g q) τ := by
    refine ⟨inj,fun v => ?_⟩
    change g (B q v) ≠ _
    by_cases et : v = t
    · subst v; rw [m,← old]; exact diff
    rw [ch _ ((S q).ne et)]
    by_cases eq : v.1 = t.1
    · rw [eq,m]
      intro d
      exact et (Prod.ext eq (only v.2 (by rw [← eq]; exact d)))
    exact rest v eq
  have moves : Mobile (view B g q) s.1 :=
    ⟨_,_,k,rotated,fun d => ne (inj (m.trans (same.symm.trans d)))⟩
  apply freeOfNoNear fun _ => movable S moves
  intro i a n
  apply ban
  apply freeOfNoNear
  · intro v change
    let h := fun w => if w = B q s then some a else f w
    have ia := pinPanel S n.1
    have choice : a ≠ σ s.1 := fun z => ia (p.1 (z.symm.trans (nearPin S n k).symm))
    have good := still S p (g := h) (s := s) (fun w e => by simp [h,e]) (by simp [h,choice])
    refine relaxAt S ⟨σ,good⟩ n.1 (z := B q t) (a := a) ?_ ?_
    · intro w mw off
      by_cases e : w = B q s
      · simp [h,e]
      simpa [h,e,ch _ off] using n.2.2 w mw e
    intro w d; simp [change _ d,h,d]
  intro j b n'
  exact pin (nearMoves S l n' (pinPanel S n'.1))

/-- If the veto merely threatens a new wall, any one of the five
matching entries releases it. -/
theorem releaseNear (S : Simple B) (l : Live B f) (n : Near B f q i a (B q s))
    (m : y ∈ panel B q i) (ne : y ≠ B q s) (ch : Change f g y)
    (diff : g y ≠ f y) : Free B g q (B q s) := by
  let h := fun w => if w = B q s then some a else f w
  have restore : Change f h (B q s) := fun w e => by simp [h,e]
  have hl := relax S l n.1 n.2.2 restore
  have all : Solid B h q i a := by
    intro w u
    by_cases e : w = B q s
    · simp [h,e]
    exact (restore w e).trans (n.2.2 w u e)
  let k := fun w => if w = B q s then some a else g w
  have edit : Change h k y := by
    intro w e
    simp [h,k,ch _ e]
  have kl := relaxAt S hl m (z := y) (a := a) (fun w u _ => all w u) edit
  have shy : k y ≠ some a := by simpa [k,ne,n.2.2 y m ne] using diff
  have near : Near B k q i a y :=
    ⟨m,shy,fun w u e => (edit w e).trans (all w u)⟩
  apply freeOfNoNear
  · intro v change
    apply relaxAt S kl n.1 near.2.2
    intro w d; simp [k,d,change _ d]
  intro j b other
  obtain ⟨w,m1,m2,w1,w2⟩ := overlap S q i j (B q s) y
  have same := (n.2.2 w m1 w1).symm.trans ((ch w w2).symm.trans (other.2.2 w m2 w1))
  obtain ⟨π,ok⟩ := kl
  have other' : Solid B k q j a := by
    intro v mv
    by_cases e : v = B q s
    · simp [k,e]
    simpa [k,e,same] using other.2.2 v mv e
  have ji : j = i := by
    by_contra h
    exact ok.2 (i,false) ((other' _ (touchPanel B q (i,false) (Ne.symm h))).trans
      (congrArg some (nearPin S near ok).symm))
  subst j
  exact shy (other' _ m)

/-- An objection at x is lifted by any change at y. -/
structure Link (B : Net W Q) (f : State W) (q : Q) (x y : W) : Prop where
  ban : ¬Free B f q x
  outside : ¬Wall (view B f q)
  colored : ∃ a, f y = some a
  hit : Meets B q y
  free : Free B f q y
  lift : ∀ g, Change f g y → g y ≠ f y → Free B g q x

variable [Fintype W] [Fintype Q]

noncomputable def objections (B : Net W Q) (f : State W) (x : W) :=
  univ.filter fun q => ¬Free B f q x

theorem noBlankFree (H : Minimum B f) (b : f x = none) (m : Meets B q x) :
    ¬Free B f q x := by
  obtain ⟨s,rfl⟩ := m
  obtain ⟨π,ok⟩ := H.live q
  let h := fun w => if w = B q s then some (π s.1) else f w
  intro free
  obtain ⟨ρ,t⟩ := (free (π s.1) h (fun w n => by simp [h,n]) (by simp [h])).1
  have orig : Legal (view B f q) ρ := by
    refine ⟨t.1,fun u => ?_⟩
    by_cases e : u = s
    · subst u; simp [view,b]
    simpa [view,h,(H.simple q).ne e] using t.2 u
  exact pinned H.toSearch (.start _ b) (s := s) rfl
    ⟨_,_,ok,orig,fun e => t.2 s (by simp [view,h,e])⟩

theorem outsideWall (H : Minimum B f) (m : Solid B f r i a) (u : x ∈ panel B r i)
    (ne : q ≠ r) (hit : Meets B q x) : ¬Free B f q x := by
  obtain ⟨b,_,_,d,_⟩ := bans H m u
  exact fun free => d q ne hit (free (b q))

theorem boundRow (H : Minimum B f) (x : W) :
    objections B f x ⊆ univ.filter fun q => Meets B q x := by
  intro q m
  exact mem_filter.mpr ⟨mem_univ _,Classical.byContradiction fun no => (mem_filter.mp m).2
    (away H.live no)⟩

/-- At most two objecting cliques leave an alternative that creates
no wall. The new state is still a minimum. -/
theorem prepare (H : Minimum B f) (e : f y = some a) (few : #(objections B f y) ≤ 2) :
    ∃ g, Minimum B g ∧ Change f g y ∧ g y ≠ f y ∧ walls B g = walls B f := by
  choose b hb using fun q => oneBan H.simple H.live q e
  obtain ⟨d,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #(insert a ((objections B f y).image b)) < #(univ : Finset C) by
      have := card_insert_le a ((objections B f y).image b)
      have := card_image_le (s := objections B f y) (f := b)
      rw [card_univ,Fintype.card_fin]; omega)
  rw [mem_insert,not_or] at out
  let g := fun w => if w = y then some d else f w
  have val : g y = some d := by simp [g]
  have ch : Change f g y := fun w n => by simp [g,n]
  have ok (q) : Accept B f q y d := by
    by_cases t : Free B f q y
    · exact t d
    exact (hb q).2 d (fun h => out.2 (mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,t⟩,h.symm⟩))
  have live : Live B g := fun q => (ok q g ch val).1
  have eq : holes g = holes f := by
    ext w
    by_cases h : w = y
    · subst w; simp [holes,val,e]
    simp [holes,ch _ h]
  have one := (congrArg card eq).trans H.one
  have path : ReflTransGen (Low B 1) f g := .single
    ⟨toFits H.live H.one.le,toFits live one.le,.inl ⟨y,fun w n => (ch w n).symm⟩⟩
  have sub : walls B g ⊆ walls B f := fun q m =>
    mem_filter.mpr ⟨mem_univ _,(ok q g ch val).2 (mem_filter.mp m).2⟩
  have same := eq_of_subset_of_card_le sub (H.least g path live eq)
  refine ⟨g,⟨⟨H.simple,H.exactDeg,live,one,?_⟩,?_⟩,ch,by simp [val,e,out.1],same⟩
  · rintro ⟨u,w,l,z⟩
    exact H.trapped ⟨u,path.trans w,l,z⟩
  intro u w l z
  rw [same]
  exact H.least u (path.trans w) l (z.trans eq)

def Helper (B : Net W Q) (f : State W) (q : Q) (y : W) :=
  ¬Root B f y ∧ Meets B q y ∧ Free B f q y ∧ 3 ≤ #(objections B f y)

/-- Any release of an objection at a root must use a row that is
under pressure at all three of its other cliques. -/
theorem charge (H : Minimum B f) (root : Root B f x)
    (ban : ¬Free B f q x) (nowall : ¬Wall (view B f q))
    (e : f y = some a) (m : Meets B q y) (free : Free B f q y)
    (escape : ∀ g, Change f g y → g y ≠ f y → Free B g q x) : Helper B f q y := by
  have no : ¬Root B f y := by
    rintro (blank|⟨l,k,c,t,m'⟩)
    · simp [blank] at e
    have ne : q ≠ l := by rintro rfl; exact nowall (wall_iff.mpr ⟨k,c,t⟩)
    exact outsideWall H t m' ne m free
  refine ⟨no,m,free,?_⟩
  by_contra! few
  obtain ⟨g,K,ch,diff,_⟩ := prepare H e (Nat.le_of_lt_succ few)
  have hit : Meets B q x := Classical.byContradiction fun u => ban (away H.live u)
  have n := escape g ch diff
  rcases root with b|⟨l,k,c,t,m'⟩
  · have xy : x ≠ y := by rintro rfl; simp [b] at e
    exact noBlankFree K ((ch _ xy).trans b) hit n
  have ne : q ≠ l := by rintro rfl; exact nowall (wall_iff.mpr ⟨k,c,t⟩)
  have kept : Solid B g l k c := fun w mw =>
    (ch w (fun h => no (.inr ⟨l,k,c,t,h ▸ mw⟩))).trans (t w mw)
  exact outsideWall K kept m' ne hit n

theorem uniqueHelper (H : Minimum B f) (b : Helper B f q y) (d : Helper B f r y) :
    q = r := by
  by_contra ne
  let U := univ.filter fun q => Meets B q y
  have sub : insert q (insert r (objections B f y)) ⊆ U :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,b.2.1⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,d.2.1⟩) (boundRow H _))
  have le := card_le_card sub
  have qr : q ∉ insert r (objections B f y) := fun m =>
    (mem_filter.mp ((mem_insert.mp m).resolve_left ne)).2 b.2.2.1
  have nr : r ∉ objections B f y := fun m => (mem_filter.mp m).2 d.2.2.1
  rw [card_insert_of_notMem qr,card_insert_of_notMem nr,show #U = 4 from H.exactDeg y] at le
  have := b.2.2.2
  omega

end Reopen.Door
