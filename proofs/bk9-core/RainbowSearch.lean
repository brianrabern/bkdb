import RainbowDoor

/-! A breadth-first count for one rainbow. Every clique visited for
the first time pays for its reachable contacts with new blanks, except
for a clique having six identical entries in the initial assignment. -/
namespace Reopen.Door
open Finset Function Joint Relation
open scoped Classical
variable {W Q : Type} [Fintype W] [Fintype Q]

def view (B : Net W Q) (f : State W) (q : Q) : Board := f ∘ B q
def Live (B : Net W Q) (f : State W) := ∀ q, ∃ π, Legal (view B f q) π
def Won (B : Net W Q) (f : State W) :=
  ∃ h, ReflTransGen (Low B 1) f h ∧ Live B h ∧ ∀ w, h w ≠ none

variable {B : Net W Q} {f g : State W} {x y : W} {n : ℕ} {q r : Q} {s t : Slot}

structure Search (B : Net W Q) (f : State W) : Prop where
  simple : Simple B
  exactDeg : ∀ x, deg B x = 4
  live : Live B f
  one : #(holes f) = 1
  trapped : ¬Won B f

/-- Only slides, without recoloring occupied rows. -/
inductive Walk (B : Net W Q) (f : State W) : ℕ → State W → W → Prop where
  | start (x : W) (h : f x = none) : Walk B f 0 f x
  | step {n : ℕ} {g : State W} {x : W} (path : Walk B f n g x) (h : State W) (y : W)
      (good : Live B h) (new : h y = none) (old : h x ≠ none)
      (same : ∀ v, v ≠ x → v ≠ y → h v = g v) : Walk B f (n+1) h y

omit [Fintype Q] in
theorem toFits (l : Live B g) (small : #(holes g) ≤ 1) : ∃ p, Fits B 1 p g := by
  choose p hp using l
  refine ⟨p,fun q => (hp q).1,small,?_⟩
  rintro _ c e q s rfl eq
  exact (hp q).2 s (e.trans (congrArg some eq))

variable (H : Search B f)
include H

theorem status (w : Walk B f n g x) :
    ReflTransGen (Low B 1) f g ∧ Live B g ∧ g x = none ∧ holes g = {x} := by
  induction w with
  | start v h =>
    exact ⟨.refl,H.live,h,(eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ v,h⟩) : {v} ⊆ holes f)
      (by simp [H.one])).symm⟩
  | @step n g x path h y good new old same ih =>
    obtain ⟨reach,l,e,eq⟩ := ih
    have holes' : holes h = {y} := by
      ext v
      simp only [holes,mem_filter,mem_univ,true_and,mem_singleton]
      refine ⟨fun u => ?_,fun a => a.symm ▸ new⟩
      by_contra ne
      have vx : v ≠ x := by rintro rfl; contradiction
      have m : v ∈ holes g := mem_filter.mpr ⟨mem_univ _,(same v vx ne).symm.trans u⟩
      exact vx (mem_singleton.mp (eq ▸ m))
    exact ⟨reach.tail ⟨toFits l (by simp [eq]),toFits good (by simp [holes']),
      .inr ⟨y,x,e,new,fun v a b => (same v b a).symm⟩⟩,good,new,holes'⟩

theorem rainbow (w : Walk B f n g x) {p : Witness Q} (valid : ∀ q, Legal (view B g q) (p q))
    (a : C) : ∃ q s, B q s = x ∧ p q s.1 = a := by
  by_contra! no
  obtain ⟨path,live,hx,eq⟩ := status H w
  let h : State W := fun v => if v = x then some a else g v
  have l : Live B h := by
    intro q
    refine ⟨p q,(valid q).1,?_⟩
    intro s
    change h (B q s) ≠ _
    unfold h
    split
    · next e => exact fun z => no q s e (Option.some.inj z.symm)
    exact (valid q).2 s
  have full : ∀ v, h v ≠ none := by
    intro v
    unfold h
    split
    · simp
    next ne => exact fun e => ne (mem_singleton.mp (eq ▸
      (mem_filter.mpr ⟨mem_univ v,e⟩ : v ∈ holes g)))
  exact H.trapped ⟨h,path.tail ⟨toFits live (by simp [eq]),toFits l (by simp [holes,full]),
    .inl ⟨x,fun v ne => by simp [h,ne]⟩⟩,l,full⟩

theorem separate (w : Walk B f n g x) (m : B q s = x) (d : B r t = x) (ne : q ≠ r)
    {π ρ} (a : Legal (view B g q) π) (b : Legal (view B g r) ρ) : π s.1 ≠ ρ t.1 := by
  choose p hp using (status H w).2.1
  let z : Witness Q := fun l => if l = q then π else if l = r then ρ else p l
  have good (l) : Legal (view B g l) (z l) := by
    unfold z; split
    · next e => exact e.symm ▸ a
    split
    · next e => exact e.symm ▸ b
    exact hp l
  let A := univ.filter fun l => Meets B l x
  let c (l : Q) : C := if h : Meets B l x then z l h.choose.1 else 0
  have hit (l u) (e : B l u = x) : c l = z l u.1 := by
    have h : Meets B l x := ⟨u,e⟩
    have same := H.simple l (h.choose_spec.trans e.symm)
    simp [c,h,same]
  have covers : univ ⊆ A.image c := by
    intro i _
    obtain ⟨l,u,e,v⟩ := rainbow H w good i
    exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,u,e⟩,(hit l u e).trans v⟩
  have one : Set.InjOn c A := injOn_of_card_image_eq (by
    apply le_antisymm card_image_le
    have := card_le_card covers
    rw [card_univ,Fintype.card_fin] at this
    exact (H.exactDeg x).le.trans this)
  intro eq
  apply ne
  apply one (show q ∈ A from mem_filter.mpr ⟨mem_univ _,s,m⟩)
    (show r ∈ A from mem_filter.mpr ⟨mem_univ _,t,d⟩)
  rw [hit q s m,hit r t d]
  simpa [z,Ne.symm ne] using eq

theorem pinned (w : Walk B f n g x) (m : B q s = x) : ¬Mobile (view B g q) s.1 := by
  rintro ⟨π,ρ,a,b,ne⟩
  choose p hp using (status H w).2.1
  let z : Witness Q := fun l => if l = q then π else p l
  have good (l) : Legal (view B g l) (z l) := by
    unfold z; split
    · next e => exact e.symm ▸ a
    exact hp l
  obtain ⟨r,t,e,v⟩ := rainbow H w good (ρ s.1)
  by_cases rq : r = q
  · subst r
    have := H.simple q (e.trans m.symm)
    subst t
    exact ne (by simpa [z] using v)
  exact separate H w e m rq (good r) b v

omit H [Fintype W] [Fintype Q] in
theorem unchanged (w : Walk B f n g x) (ne : y ≠ x)
    (early : ∀ k h, Walk B f k h y → n ≤ k) : g y = f y := by
  induction w with
  | start => rfl
  | @step n g v path h z _ _ _ same ih =>
    have diff : y ≠ v := by
      rintro rfl
      have := early _ _ path
      omega
    exact (same _ diff ne).trans (ih diff (fun k l u => Nat.le_of_succ_le (early k l u)))

/-- Two equal doubles cannot be visited even once. -/
theorem inaccessible (w : Walk B f n g x) (m : B q s = x) :
    ¬Twin (view B f q) s.1 := by
  rintro ⟨j,a,ne,left,right⟩
  let P := fun l => ∃ h u, Walk B f l h (B q u) ∧ (u.1 = s.1 ∨ u.1 = j)
  have seen : ∃ l, P l := ⟨n,g,s,m.symm ▸ w,.inl rfl⟩
  obtain ⟨h,u,visit,pos⟩ := Nat.find_spec seen
  have kept (v : Slot) (d : v.1 = s.1 ∨ v.1 = j) (diff : v ≠ u) :
      view B h q v = some a := by
    have eq := unchanged visit ((H.simple q).ne diff)
      (fun _ l p => Nat.find_min' seen ⟨l,v,p,d⟩)
    change h _ = _
    rw [eq]
    rcases d with e|e
    · exact (show view B f q v = some a by change view B f q (v.1,v.2) = _; rw [e]; apply left)
    exact (show view B f q v = some a by change view B f q (v.1,v.2) = _; rw [e]; apply right)
  obtain ⟨π,ok⟩ := (status H visit).2.1 q
  have away (i) (d : i = s.1 ∨ i = j) : a ≠ π i := by
    obtain ⟨b,diff⟩ : ∃ b : Bool, (i,b) ≠ u := ⟨!u.2,fun e => by
      have t : (!u.2) = u.2 := congrArg Prod.snd e
      exact (by decide : ∀ b : Bool, (!b) ≠ b) u.2 t⟩
    intro e
    exact ok.2 (i,b) ((kept (i,b) d diff).trans (congrArg some e))
  have flip : Legal (view B h q) (π ∘ Equiv.swap s.1 j) := by
    refine ⟨ok.1.comp (Equiv.swap _ _).injective,fun v => ?_⟩
    by_cases e : v = u
    · subst v
      change h (B q u) ≠ _
      rw [(status H visit).2.2.1]
      simp
    rw [comp_apply]
    by_cases d : v.1 = s.1
    · rw [kept v (.inl d) e,d,Equiv.swap_apply_left]
      exact fun z => away j (.inr rfl) (Option.some.inj z)
    by_cases b : v.1 = j
    · rw [kept v (.inr b) e,b,Equiv.swap_apply_right]
      exact fun z => away s.1 (.inl rfl) (Option.some.inj z)
    rw [Equiv.swap_apply_of_ne_of_ne d b]
    exact ok.2 v
  apply pinned H visit (q := q) (s := u) rfl
  exact ⟨_,_,ok,flip,by rcases pos with e|e <;> simp [e,ok.1.eq_iff,ne,Ne.symm ne]⟩

structure First (B : Net W Q) (f : State W) (q : Q) where
  age : ℕ
  g : State W
  s : Slot
  walk : Walk B f age g (B q s)
  least : ∀ k h t, Walk B f k h (B q t) → age ≤ k

omit H [Fintype W] [Fintype Q] in
theorem intact (w : Walk B f n g x) (a : First B f q) (le : n ≤ a.age)
    {π} (l : Legal (view B f q) π) : Legal (view B g q) π := by
  have blank : g x = none := by cases w <;> assumption
  refine ⟨l.1,fun t => ?_⟩
  change g (B q t) ≠ _
  by_cases e : B q t = x
  · rw [e,blank]; simp
  rw [unchanged w e (fun _ h u => le.trans (a.least _ h t u))]
  exact l.2 t

theorem firstPin (a : First B f q) : ¬Mobile (view B f q) a.s.1 := by
  rintro ⟨π,ρ,p,r,ne⟩
  exact pinned H a.walk (s := a.s) rfl
    ⟨π,ρ,intact a.walk a le_rfl p,intact a.walk a le_rfl r,ne⟩

/-- An exit from q gives a blank at y. At any other clique first
visited no earlier than q, the port of y must have been fixed already. -/
theorem exitRow (a : First B f q) {π} (ok : Legal (view B f q) π)
    (mt : t ∈ pay (view B f q) (π a.s.1)) :
    (∃ n h, Walk B f n h (B q t)) ∧
    ∀ r, r ≠ q → ∀ b : First B f r, a.age ≤ b.age → ∀ u, B r u = B q t →
      ¬Mobile (view B f r) u.1 := by
  let x := B q a.s
  let y := B q t
  let c := π a.s.1
  obtain ⟨mov,e,one⟩ := (mem_filter.mp mt).2
  have diff : t.1 ≠ a.s.1 := fun eq => firstPin H a (eq ▸ mov)
  have yx : y ≠ x := fun eq => diff (congrArg Prod.fst (H.simple q eq))
  let h : State W := fun v => if v = y then none else if v = x then some c else a.g v
  have hx : h x = some c := by simp [h,Ne.symm yx]
  have hy : h y = none := by simp [h]
  have base := intact a.walk a le_rfl ok
  have keep {l} (ne : l ≠ q) {ρ} (good : Legal (view B a.g l) ρ) :
      Legal (view B h l) ρ := by
    refine ⟨good.1,fun v => ?_⟩
    change h (B l v) ≠ _
    unfold h
    split
    · simp
    split
    · next z => exact fun u =>
        separate H a.walk (q := q) (s := a.s) rfl z (Ne.symm ne) base good (Option.some.inj u)
    exact good.2 v
  have live : Live B h := by
    intro l
    by_cases ne : l = q
    · subst l
      obtain ⟨ρ,inj,atJ,fit⟩ := transfer ok (firstPin H a) mov
      refine ⟨ρ,inj,fun v => ?_⟩
      change h (B q v) ≠ _
      unfold h
      split
      · simp
      next off =>
        split
        · next z =>
            have vu := H.simple q (show B q v = B q a.s from z)
            exact fun u => diff ((inj (atJ.trans (Option.some.inj u))).trans
              (congrArg Prod.fst vu))
        next z =>
          rw [unchanged a.walk z (fun _ l w => a.least _ l v w)]
          by_cases d : v.1 = t.1
          · rw [d,atJ]
            intro clash
            have e' : v.2 = t.2 := one v.2 (by rw [← d]; exact clash)
            exact off (congrArg (B q) (Prod.ext d e'))
          exact fit v d
    obtain ⟨ρ,g⟩ := (status H a.walk).2.1 l
    exact ⟨ρ,keep ne g⟩
  have walk : Walk B f (a.age+1) h y := .step a.walk h y live hy (by simp [show B q a.s = x from rfl,hx])
    (fun v d n => by simp [h,n,show v ≠ x from d])
  refine ⟨⟨_,_,walk⟩,?_⟩
  rintro l ne b le u z ⟨ρ,σ,g,d,e'⟩
  exact pinned H walk z ⟨ρ,σ,keep ne (intact a.walk b le g),keep ne (intact a.walk b le d),e'⟩

noncomputable def reached (B : Net W Q) (f : State W) :=
  univ.filter fun x => ∃ n g, Walk B f n g x
noncomputable def active (B : Net W Q) (f : State W) :=
  univ.filter fun q => ∃ x ∈ reached B f, Meets B q x

omit H [Fintype Q] in
noncomputable def arrival (m : q ∈ active B f) : First B f q := by
  have seen : ∃ n, ∃ g s, Walk B f n g (B q s) := by
    obtain ⟨x,t,s,rfl⟩ := (mem_filter.mp m).2
    obtain ⟨n,g,w⟩ := (mem_filter.mp t).2
    exact ⟨n,g,s,w⟩
  let h := Nat.find_spec seen
  exact ⟨Nat.find seen,h.choose,h.choose_spec.choose,h.choose_spec.choose_spec,
    fun k g s w => Nat.find_min' seen ⟨g,s,w⟩⟩

/-- Every reachable row contributes all four of its contacts. -/
theorem total :
    ∑ q ∈ active B f, #((reached B f).filter (Meets B q)) = #(reached B f) * 4 := by
  simp only [card_filter]
  rw [sum_comm]
  have inner (x) (m : x ∈ reached B f) : #((active B f).filter fun q => Meets B q x) = 4 := by
    have eq : (active B f).filter (fun q => Meets B q x) = univ.filter (fun q => Meets B q x) := by
      ext q
      simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
      exact fun e => mem_filter.mpr ⟨mem_univ _,x,m,e⟩
    rw [eq]
    exact H.exactDeg x
  calc
    _ = ∑ _x ∈ reached B f, 4 := sum_congr rfl fun x m => by
      simpa only [card_filter] using inner x m
    _ = _ := by simp

theorem twoWalls : 2 ≤ #((active B f).filter fun q => Wall (view B f q)) := by
  choose p hp using H.live
  let A := active B f
  let color := fun q => if m : q ∈ A then p q (arrival m).s.1 else 0
  let T := fun q => pay (view B f q) (color q)
  let Y := fun q => (T q).image (B q)
  have exits (q) (m : q ∈ A) (s) (t : s ∈ T q) :=
    exitRow H (arrival m) (hp q) (t := s) (by simpa [T,color,m] using t)
  have fresh (q) (m : q ∈ A) (r) (l : r ∈ A) (ne : r ≠ q)
      (le : (arrival m).age ≤ (arrival l).age) : Disjoint (Y q) (Y r) := by
    refine disjoint_left.mpr ?_
    intro x a b
    obtain ⟨s,ms,rfl⟩ := mem_image.mp a
    obtain ⟨t,mt,e⟩ := mem_image.mp b
    exact (exits q m s ms).2 r ne (arrival l) le t e (mem_filter.mp mt).2.1
  have dis : (↑A : Set Q).PairwiseDisjoint Y := by
    intro q m r l ne
    rcases le_total (arrival m).age (arrival l).age with h|h
    · exact fresh q m r l (Ne.symm ne) h
    exact (fresh r l q m ne h).symm
  have sub : A.biUnion Y ⊆ reached B f \ holes f := by
    intro x a
    obtain ⟨q,m,t⟩ := mem_biUnion.mp a
    obtain ⟨s,z,rfl⟩ := mem_image.mp t
    have notBlank : f (B q s) ≠ none := by
      have e : f (B q s) = some (color q) := (mem_filter.mp z).2.2.1
      simp [e]
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(exits q m s z).1⟩,
      fun u => notBlank (mem_filter.mp u).2⟩
  have inc : holes f ⊆ reached B f := fun x m =>
    mem_filter.mpr ⟨mem_univ _,0,f,.start x (mem_filter.mp m).2⟩
  have bound := card_le_card sub
  rw [card_biUnion dis,card_sdiff_of_subset inc,H.one] at bound
  have localBound (q) (m : q ∈ A) :
      #((reached B f).filter (Meets B q)) ≤ 4 * #(Y q) + (if Wall (view B f q) then 2 else 0) := by
    have cover : (reached B f).filter (Meets B q) ⊆ (openSlots (view B f q)).image (B q) := by
      intro x h
      obtain ⟨z,s,e⟩ := mem_filter.mp h
      obtain ⟨n,g,w⟩ := (mem_filter.mp z).2
      exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,inaccessible H w e⟩,e⟩
    have slots : #(Y q) = #(pay (view B f q) (p q (arrival m).s.1)) := by
      unfold Y
      rw [card_image_of_injective _ (H.simple q)]
      simp [T,color,m]
    rw [slots]
    exact ((card_le_card cover).trans card_image_le).trans (toll (hp q) (firstPin H (arrival m)))
  have u := sum_le_sum localBound
  rw [sum_add_distrib,← mul_sum,total H] at u
  have eq : (∑ q ∈ A, if Wall (view B f q) then 2 else 0) =
      #((active B f).filter fun q => Wall (view B f q)) * 2 := by
    rw [← sum_filter]; simp [A]
  rw [eq] at u
  have pos := card_le_card inc
  rw [H.one] at pos
  omega

omit H in
theorem win (simpB : Simple B) (degree : ∀ x, deg B x = 4) (live : Live B f)
    (one : #(holes f) = 1)
    (few : #(univ.filter fun q => Wall (view B f q)) ≤ 1) : Won B f := by
  by_contra no
  have h := twoWalls (B := B) (f := f) ⟨simpB,degree,live,one,no⟩
  have le := card_le_card (filter_subset_filter (fun q => Wall (view B f q)) (subset_univ (active B f)))
  omega

omit H in
/-- Start at any witness with a single rainbow. Choose one missing
color at each of the other rows. Only this initial choice is tested. -/
theorem repair {p : Witness Q} (simpB : Simple B) (degree : ∀ x, deg B x = 4)
    (start : Fits B 1 p f) (few : #(univ.filter fun q => Wall (view B f q)) ≤ 1) :
    ∃ r, ReflTransGen (High B 1) p r ∧ bad B r r = ∅ := by
  by_cases one : #(holes f) = 1
  · have live : Live B f := by
      intro q
      exact ⟨p q,start.perm q,fun s e => start.ok _ _ e q s rfl rfl⟩
    obtain ⟨g,path,l,done⟩ := win simpB degree live one few
    have empty : holes g = ∅ := by ext; simp [holes,done]
    obtain ⟨r,h⟩ := toFits l (by simp [empty])
    refine ⟨r,(exactWidth start h).mp path,?_⟩
    ext w
    simp only [bad,mem_filter,mem_univ,true_and,not_not,notMem_empty,iff_false]
    obtain ⟨c,e⟩ := Option.ne_none_iff_exists'.mp (done w)
    exact ⟨c,h.ok w c e,h.ok w c e⟩
  have le := start.bound
  have empty : #(holes f) = 0 := by omega
  refine ⟨p,.refl,?_⟩
  ext w
  have out : f w ≠ none := by
    intro e
    have := card_pos.mpr (show (holes f).Nonempty from ⟨w,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    omega
  obtain ⟨c,e⟩ := Option.ne_none_iff_exists'.mp out
  simp only [bad,mem_filter,mem_univ,true_and,not_not,notMem_empty,iff_false]
  exact ⟨c,start.ok w c e,start.ok w c e⟩

end Reopen.Door
