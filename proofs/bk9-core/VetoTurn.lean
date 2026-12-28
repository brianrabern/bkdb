import VetoBranch

/-! A changed veto has a direction. If the two rows are on
different ports, the old veto is the edited row's old color.
A permutation of the vetoes therefore requires a common port. -/
namespace Reopen.Door
open Finset Function Joint
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g : State W} {q r : Q}
  {x y : W} {s t : Slot} {i a b c : C}

def Together (B : Net W Q) (q : Q) (x y : W) :=
  ∃ i d e, B q (i,d) = x ∧ B q (i,e) = y

theorem nearLink (S : Simple B) (l : Live B f) (ban : ¬Free B f q x)
    (n : Near B f q i a x) {v : W} (m : v ∈ panel B q i) (ne : v ≠ x) :
    Link B f q x v := by
  obtain ⟨s,rfl⟩ := incident n.1
  exact ⟨ban,nearNotWall S l n,⟨_,n.2.2 _ m ne⟩,incident m,
    safeNear S l n m ne,fun _ => releaseNear S l n m ne⟩

theorem vetoPin (S : Simple B) {π} (ok : Legal (view B f q) π)
    (no : ¬Accept B f q (B q s) a) (none : ¬∃ i c, Near B f q i c (B q s)) :
    π s.1 = a := by
  by_contra ne
  apply no
  intro h ch val
  refine ⟨⟨π,still S ok ch (by simp [val,Ne.symm ne])⟩,fun wall => ?_⟩
  by_contra nw
  obtain ⟨i,c,n,_⟩ := creates ch wall nw
  exact none ⟨i,c,n⟩

theorem nearVeto (S : Simple B) (l : Live B f) (n : Near B f q i a x) :
    ¬Accept B f q x a := by
  intro acc
  let h := fun v => if v = x then some a else f v
  have solid : Solid B h q i a := by
    intro v m
    by_cases d : v = x
    · simp [h,d]
    simp [h,d,n.2.2 v m d]
  exact nearNotWall S l n ((acc h (fun v d => by simp [h,d]) (by simp [h])).2
    (wall_iff.mpr ⟨i,a,solid⟩))

theorem uniqueVeto (S : Simple B) (l : Live B f) (val : f x = some c)
    (h : ¬Accept B f q x a) (k : ¬Accept B f q x b) : a = b := by
  obtain ⟨d,_,good⟩ := oneBan S l q val
  have ad : a = d := Classical.byContradiction fun e => h (good a e)
  have bd : b = d := Classical.byContradiction fun e => k (good b e)
  exact ad.trans bd.symm

theorem changedHard (S : Simple B) (l : Live B f) (k : Live B g)
    (ch : Change f g y) (diff : g y ≠ f y) (xy : x ≠ y) (val : f x = some c)
    (before : ¬Accept B f q x a) (after : ¬Accept B g q x b) (ne : a ≠ b) :
    ¬∃ i d, Near B f q i d x := by
  rintro ⟨j,d,n⟩
  have out : y ∉ panel B q j := fun m => after
    ((nearLink S l (fun h => before (h a)) n m (Ne.symm xy)).lift g ch diff b)
  have keep : Near B g q j d x :=
    ⟨n.1,by rw [ch _ xy]; exact n.2.1,fun v m e =>
      (ch v (by rintro rfl; contradiction)).trans (n.2.2 v m e)⟩
  exact ne ((uniqueVeto S l val before (nearVeto S l n)).trans
    (uniqueVeto S k ((ch x xy).trans val) (nearVeto S k keep) after))

theorem thirdMoves {d : Board} {π} (ok : Legal d π) (p : ¬Mobile d s.1)
    (h : ¬Mobile d t.1) (st : s.1 ≠ t.1) {j : C} (js : j ≠ s.1) (jt : j ≠ t.1) :
    Mobile d j := by
  obtain ⟨A,sz,_,move⟩ := Fork.mobile (choices _ _) (diag ok) (wide ok)
  have mob (v) (hv : v ∈ A) : Mobile d v := by
    obtain ⟨τ,inj,fit,b⟩ := move v hv
    exact ⟨_,π ∘ τ,ok,⟨ok.1.comp inj,fun t => (mem_filter.mp (fit t.1)).2 t.2⟩,
      fun e => b (ok.1 e.symm)⟩
  by_contra n
  have sub : A ⊆ ((univ.erase s.1).erase t.1).erase j := by
    intro v mv
    have a := mob v mv
    simp only [mem_erase,mem_univ,and_true]
    exact ⟨by rintro rfl; contradiction,by rintro rfl; contradiction,by rintro rfl; contradiction⟩
  have le := card_le_card sub
  rw [card_erase_of_mem (by simp [js,jt]),card_erase_of_mem (by simp [Ne.symm st]),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
  omega

theorem direction (S : Simple B) (l : Live B f) (k : Live B g)
    (ch : Change f g y) (diff : g y ≠ f y) (xy : x ≠ y) (val : f x = some c)
    (before : ¬Accept B f q x a) (after : ¬Accept B g q x b) (ne : a ≠ b) :
    (Together B q x y ∧ g y = some a) ∨ (¬Together B q x y ∧ f y = some a) := by
  have old := changedHard S l k ch diff xy val before after ne
  have rev : Change g f y := fun w d => (ch w d).symm
  have new := changedHard S k l rev (Ne.symm diff) xy ((ch x xy).trans val)
    after before (Ne.symm ne)
  obtain ⟨s,rfl⟩ : Meets B q x :=
    Classical.byContradiction fun miss => before (away l miss a)
  obtain ⟨π,p⟩ := l q
  obtain ⟨σ,h⟩ := k q
  have clash (ρ) (u : Legal (view B f q) ρ) (v : Legal (view B g q) ρ) : False :=
    ne ((vetoPin S u before old).symm.trans (vetoPin S v after new))
  obtain ⟨t,rfl⟩ : Meets B q y := by
    by_contra miss
    exact clash π p ⟨p.1,fun u => by
      change g (B q u) ≠ _
      rw [ch _ (fun e => miss ⟨u,e⟩)]; exact p.2 u⟩
  have atY (ρ) (ok : Legal (view B g q) ρ) : f (B q t) = some (ρ t.1) :=
    Classical.byContradiction fun e => clash ρ (still S ok rev e) ok
  by_cases eq : s.1 = t.1
  · left
    refine ⟨⟨_,s.2,t.2,rfl,by rw [eq]⟩,?_⟩
    have atT : g (B q t) = some (π t.1) := Classical.byContradiction fun e =>
      clash π p (still S p ch e)
    rw [atT,← eq,vetoPin S p before old]
  right
  have apart : ¬Together B q (B q s) (B q t) := by
    rintro ⟨i,d,e,u,v⟩
    have hu := congrArg Prod.fst (S q u)
    have hv := congrArg Prod.fst (S q v)
    exact eq (hu.symm.trans hv)
  refine ⟨apart,?_⟩
  have pin : ¬Mobile (view B g q) s.1 := by
    rintro ⟨_,_,u,v,d⟩
    exact d ((vetoPin S u after new).trans (vetoPin S v after new).symm)
  have fixed : ¬Mobile (view B g q) t.1 := by
    rintro ⟨_,_,u,v,d⟩
    exact d (Option.some.inj ((atY _ u).symm.trans (atY _ v)))
  obtain ⟨j,m⟩ := Finite.surjective_of_injective p.1 (σ t.1)
  have jt : j ≠ t.1 := by
    intro d
    exact p.2 t ((atY _ h).trans (congrArg some (by rw [← m,d])))
  have js : j = s.1 := by
    by_contra d
    obtain ⟨e,b⟩ := covers h fixed (thirdMoves h pin fixed eq d jt)
    have off : B q (j,e) ≠ B q t := (S q).ne (fun z => jt (congrArg Prod.fst z))
    exact p.2 (j,e) ((rev _ off).trans (b.trans (congrArg some m.symm)))
  rw [atY _ h,← m,js,vetoPin S p before old]

theorem paidLink (S : Simple B) (l : Live B f) (nw : ¬Wall (view B f q))
    {π} (ok : Legal (view B f q) π) (pin : ¬Mobile (view B f q) s.1)
    (ban : ¬Free B f q (B q s)) (m : t ∈ pay (view B f q) (π s.1)) :
    Link B f q (B q s) (B q t) := by
  obtain ⟨move,val,_⟩ := (mem_filter.mp m).2
  exact ⟨ban,nw,⟨_,val⟩,⟨t,rfl⟩,supportFree S l (s := s) (t := t) ok pin move val,
    fun _ => release S l (s := s) ok pin ban m⟩

theorem payInj {d : Board} {u : Slot} (m : t ∈ pay d a) (n : u ∈ pay d a)
    (eq : t.1 = u.1) : t = u :=
  Prod.ext eq ((mem_filter.mp n).2.2.2 t.2 (by rw [← eq]; exact (mem_filter.mp m).2.2.1))

theorem commonPay (S : Simple B) (l : Live B f) (k : Live B g)
    (ch : Change f g y) (diff : g y ≠ f y)
    (old : ¬Wall (view B f q)) (nw : ¬Wall (view B g q))
    {π σ} (ok : Legal (view B f q) π) (after : Legal (view B g q) σ)
    (fixed : ¬Mobile (view B f q) s.1) (pin : ¬Mobile (view B g q) s.1)
    (same : π s.1 = σ s.1)
    (ban : ¬Free B f q (B q s)) (still : ¬Free B g q (B q s)) :
    ∃ v, Link B f q (B q s) v ∧ Link B g q (B q s) v := by
  let P := pay (view B f q) (π s.1)
  have off (u) (m : u ∈ P) : B q u ≠ y := by
    intro e
    have edge := paidLink S l old ok fixed ban m
    rw [e] at edge
    exact still (edge.lift g ch diff)
  have val (u) (m : u ∈ P) : view B g q u = some (σ s.1) :=
    (ch _ (off u m)).trans ((mem_filter.mp m).2.2.1.trans (congrArg some same))
  obtain ⟨t,m⟩ := card_pos.mp ((exitCount ok fixed).2.1 old)
  by_cases one : #P ≤ 1
  · obtain ⟨ρ,b,d,h⟩ := keepPay S k ch (off t m) ok fixed one m nw
    exact ⟨_,paidLink S l old ok fixed ban m,paidLink S k nw b d still h⟩
  by_contra! none
  have lost (u) (n : u ∈ P) : u ∉ pay (view B g q) (σ s.1) := fun h =>
    none _ (paidLink S l old ok fixed ban n) (paidLink S k nw after pin still h)
  apply one
  by_cases stop : ∃ j, j ≠ s.1 ∧ ¬Mobile (view B g q) j
  · obtain ⟨j,d,p⟩ := stop
    have loc (u) (n : u ∈ P) : u.1 = j := by
      by_contra ne
      have us : u.1 ≠ s.1 := fun e => fixed (e ▸ (mem_filter.mp n).2.1)
      have mov := thirdMoves (t := (j,false)) after pin p (Ne.symm d) us ne
      obtain ⟨z,h⟩ := covers after p mov
      apply lost u n
      refine mem_filter.mpr ⟨mem_univ _,mov,val u n,fun e w => ?_⟩
      have ze : z ≠ e := fun r => d (after.1 (Option.some.inj (h.symm.trans (r.symm ▸ w))))
      have zt : z ≠ u.2 := fun r => d (after.1 (Option.some.inj (h.symm.trans (r.symm ▸ val u n))))
      exact (by decide : ∀ z d e : Bool, z ≠ d → z ≠ e → d = e) _ _ _ ze zt
    exact card_le_one.mpr fun u a v b => payInj a b ((loc u a).trans (loc v b).symm)
  have loc (u) (n : u ∈ P) : ∃ d, B q (u.1,d) = y := by
    by_contra! miss
    have us : u.1 ≠ s.1 := fun e => fixed (e ▸ (mem_filter.mp n).2.1)
    have mob : Mobile (view B g q) u.1 := Classical.byContradiction fun h => stop ⟨_,us,h⟩
    refine lost u n (mem_filter.mpr ⟨mem_univ _,mob,val u n,fun d e => ?_⟩)
    exact (mem_filter.mp n).2.2.2 d ((ch _ (miss d)).symm.trans (e.trans (congrArg some same.symm)))
  apply card_le_one.mpr
  intro u b v c
  obtain ⟨d,ed⟩ := loc u b
  obtain ⟨e,ee⟩ := loc v c
  have eq := congrArg Prod.fst (S q (ed.trans ee.symm))
  exact payInj b c eq

theorem commonNear (S : Simple B) (l : Live B f) (k : Live B g)
    (ch : Change f g y) (diff : g y ≠ f y) (xy : x ≠ y)
    (ban : ¬Free B f q x) (after : ¬Free B g q x) (n : Near B f q i a x) :
    ∃ v, Link B f q x v ∧ Link B g q x v := by
  have out : y ∉ panel B q i := fun m => after
    ((nearLink S l ban n m (Ne.symm xy)).lift g ch diff)
  have h : Near B g q i a x :=
    ⟨n.1,by rw [ch _ xy]; exact n.2.1,fun v m d =>
      (ch v (by rintro rfl; contradiction)).trans (n.2.2 v m d)⟩
  obtain ⟨v,m,_,ne,_⟩ := overlap S q i i x x
  exact ⟨v,nearLink S l ban n m ne,nearLink S k after h m ne⟩

theorem commonSupport (S : Simple B) (l : Live B f) (k : Live B g)
    (ch : Change f g y) (diff : g y ≠ f y) (xy : x ≠ y)
    (old : ¬Wall (view B f q)) (nw : ¬Wall (view B g q))
    (before : ¬Accept B f q x a) (after : ¬Accept B g q x a) :
    ∃ v, Link B f q x v ∧ Link B g q x v := by
  have b : ¬Free B f q x := fun t => before (t a)
  have d : ¬Free B g q x := fun t => after (t a)
  by_cases h : ∃ i c, Near B f q i c x
  · obtain ⟨_,_,n⟩ := h
    exact commonNear S l k ch diff xy b d n
  by_cases j : ∃ i c, Near B g q i c x
  · obtain ⟨_,_,n⟩ := j
    obtain ⟨v,e,p⟩ := commonNear S k l (fun w u => (ch w u).symm) (Ne.symm diff) xy d b n
    exact ⟨v,p,e⟩
  obtain ⟨s,rfl⟩ : Meets B q x := Classical.byContradiction fun m => b (away l m)
  obtain ⟨π,p⟩ := l q
  obtain ⟨σ,o⟩ := k q
  refine commonPay S l k ch diff old nw p o ?_ ?_
    ((vetoPin S p before h).trans (vetoPin S o after j).symm) b d
  · rintro ⟨_,_,u,v,ne⟩
    exact ne ((vetoPin S u before h).trans (vetoPin S v before h).symm)
  rintro ⟨_,_,u,v,ne⟩
  exact ne ((vetoPin S u after j).trans (vetoPin S v after j).symm)


variable [Fintype W] [Fintype Q]

/-- In the absence of a common support, the two rows must exchange
veto colors at two outside cliques. In exactly one they share a port. -/
theorem panelSwap (H : Minimum B f) (K : Minimum B g)
    (ch : Change f g y) (diff : g y ≠ f y) (xy : x ≠ y)
    (old : ¬Wall (view B f q)) (nw : ¬Wall (view B g q))
    (src : Meets B q x) (panelF : Solid B f r i c) (panelG : Solid B g r i c)
    (m : x ∈ panel B r i) :
    (∃ v, Link B f q x v ∧ Link B g q x v) ∨
      ∃ l a b, l ≠ q ∧ l ≠ r ∧ Meets B l x ∧ Meets B l y ∧ Meets B q y ∧
        a ≠ b ∧ ¬Accept B f q x a ∧ ¬Accept B g q x b ∧
        ¬Accept B f l x b ∧ ¬Accept B g l x a ∧
        (Together B q x y ↔ ¬Together B l x y) := by
  obtain ⟨p,_,split,req,inj⟩ := bans H panelF m
  obtain ⟨u,fresh,_,need,inj'⟩ := bans K panelG m
  have qr : q ≠ r := by rintro rfl; exact old (wall_iff.mpr ⟨i,c,panelF⟩)
  have before := req q qr src
  have after := need q qr src
  by_cases eq : p q = u q
  · rw [← eq] at after
    exact .inl (commonSupport H.simple H.live K.live ch diff xy old nw before after)
  have exist : ∃ l, l ≠ r ∧ Meets B l x ∧ p l = u q := by
    by_contra miss
    let h := fun v => if v = x then some (u q) else f v
    have edit : Change f h x := fun v d => by simp [h,d]
    have val : h x = some (u q) := by simp [h]
    have all (l) : Accept B f l x (u q) :=
      (split l (u q)).resolve_right fun e => miss ⟨l,e⟩
    have live : Live B h := fun l => (all l h edit val).1
    obtain ⟨_,_,l,j,d,t,_,n⟩ := advance H panelF m live edit (by simp [val])
      (by simp [val,panelF x m,fresh q])
    exact n ((all l h edit val).2 (wall_iff.mpr ⟨j,d,t⟩))
  obtain ⟨l,lr,hit,pl⟩ := exist
  have lq : l ≠ q := by rintro rfl; contradiction
  have ul : u l ≠ u q := fun d => lq (inj'
    (show l ∈ (univ.filter fun j => Meets B j x).erase r from
      mem_erase.mpr ⟨lr,mem_filter.mpr ⟨mem_univ _,hit⟩⟩)
    (show q ∈ (univ.filter fun j => Meets B j x).erase r from
      mem_erase.mpr ⟨qr,mem_filter.mpr ⟨mem_univ _,src⟩⟩) d)
  have other := req l lr hit
  rw [pl] at other
  have last := need l lr hit
  have left := direction H.simple H.live K.live ch diff xy (panelF x m) before after eq
  have right := direction H.simple H.live K.live ch diff xy (panelF x m) other last (Ne.symm ul)
  have back := direction K.simple K.live H.live (fun v d => (ch v d).symm)
    (Ne.symm diff) xy (panelG x m) last other ul
  have turn : u l = p q ∧ (Together B q x y ↔ ¬Together B l x y) := by
    rcases left with ⟨_,_⟩|⟨_,_⟩ <;> rcases right with ⟨_,_⟩|⟨_,_⟩ <;>
      rcases back with ⟨_,_⟩|⟨_,_⟩ <;> grind
  have contact (j : Q) (a b : C) (v : ¬Accept B f j x a) (w : ¬Accept B g j x b)
      (d : a ≠ b) : Meets B j y := by
    by_contra miss
    have e : view B f j = view B g j := funext fun t => (ch _ (fun h => miss ⟨t,h⟩)).symm
    apply d
    apply uniqueVeto H.simple H.live (panelF x m) v
    intro accept
    apply w
    intro h step val
    obtain ⟨z,keep,ev,ez⟩ := patch e h step
    have := accept z keep (ev.trans val)
    rwa [ez,e] at this
  exact .inr ⟨l,p q,u q,lq,lr,hit,contact l _ _ other last (Ne.symm ul),
    contact q _ _ before after eq,eq,before,after,other,by rw [← turn.1]; exact last,turn.2⟩

end Reopen.Door
