import RainbowSearch

/-! Follow a wall to one with five forced rows. -/
namespace Reopen.Door
open Finset Function Joint Relation
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g : State W} {q r : Q} {x y z : W} {a c i j : C}

noncomputable def panel (B : Net W Q) (q : Q) (i : C) :=
  ((univ.erase i) ×ˢ (univ : Finset Bool)).image (B q)
def Solid (B : Net W Q) (f : State W) (q : Q) (i a : C) :=
  ∀ x ∈ panel B q i, f x = some a
def Near (B : Net W Q) (f : State W) (q : Q) (i a : C) (z : W) :=
  z ∈ panel B q i ∧ f z ≠ some a ∧ ∀ x ∈ panel B q i, x ≠ z → f x = some a
def Change (f g : State W) (x : W) := ∀ w, w ≠ x → g w = f w
def Accept (B : Net W Q) (f : State W) (q : Q) (x : W) (d : C) :=
  ∀ g, Change f g x → g x = some d →
    (∃ π, Legal (view B g q) π) ∧ (Wall (view B g q) → Wall (view B f q))

theorem panelSize (S : Simple B) (q : Q) (i : C) : #(panel B q i) = 6 := by
  unfold panel
  rw [card_image_of_injective _ (S q),card_product]
  simp [C]

theorem wall_iff : Wall (view B f q) ↔ ∃ i a, Solid B f q i a := by
  constructor
  · rintro ⟨i,a,h⟩
    refine ⟨i,a,?_⟩
    intro x m
    obtain ⟨s,t,rfl⟩ := mem_image.mp m
    exact h s.1 (mem_erase.mp (mem_product.mp t).1).1 s.2
  rintro ⟨i,a,h⟩
  exact ⟨i,a,fun j ne b => h _ (mem_image.mpr ⟨(j,b),by simp [ne],rfl⟩)⟩

theorem overlap (S : Simple B) (q : Q) (i j : C) (x z : W) :
    ∃ w ∈ panel B q i, w ∈ panel B q j ∧ w ≠ x ∧ w ≠ z := by
  have ub : #(panel B q i ∪ panel B q j) ≤ 8 := by
    have sub (l) : panel B q l ⊆ univ.image (B q) := image_subset_image (subset_univ _)
    exact (card_le_card (union_subset (sub i) (sub j))).trans
      (card_image_le.trans (by simp [Slot,C]))
  have e := card_union_add_card_inter (panel B q i) (panel B q j)
  rw [panelSize S,panelSize S] at e
  obtain ⟨w,m,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x,z} : Finset W) < #(panel B q i ∩ panel B q j) by
      have := card_insert_le x {z}; rw [card_singleton] at this; omega)
  simp at n
  exact ⟨w,(mem_inter.mp m).1,(mem_inter.mp m).2,n⟩

/-- In a panel with at most one exception all six rows can be
individually changed to any color at this clique. -/
theorem relaxAt (S : Simple B) (live : ∃ π, Legal (view B f q) π) (m : x ∈ panel B q i)
    (almost : ∀ w ∈ panel B q i, w ≠ z → f w = some a)
    (chg : Change f g x) : ∃ π, Legal (view B g q) π := by
  obtain ⟨π,ok⟩ := live
  obtain ⟨s,t,rfl⟩ := mem_image.mp m
  have si := (mem_erase.mp (mem_product.mp t).1).1
  have mate (k : C) : ∃ b, B q (k,b) ≠ z := by
    by_contra! no
    exact Bool.false_ne_true (congrArg Prod.snd (S q ((no false).trans (no true).symm)))
  have out (k : C) (ki : k ≠ i) : a ≠ π k := by
    obtain ⟨b,ne⟩ := mate k
    exact fun e => ok.2 (k,b) ((almost _ (mem_image.mpr ⟨(k,b),by simp [ki],rfl⟩) ne).trans
      (congrArg some e))
  have off (v : Slot) (ne : v ≠ s) : view B g q v = view B f q v := chg _ ((S q).ne ne)
  by_cases safe : g (B q s) ≠ some (π s.1)
  · refine ⟨π,ok.1,fun v => ?_⟩
    by_cases e : v = s
    · subst v; exact safe
    rw [off _ e]; exact ok.2 v
  let T := univ.filter fun k => ∃ v, B q v = z ∧ (if v.1 = s.1 then f z = some (π k) else v.1 = k)
  have size : #T ≤ 1 := by
    apply card_le_one.mpr
    intro k mk l ml
    obtain ⟨v,e,b⟩ := (mem_filter.mp mk).2
    obtain ⟨u,h,c⟩ := (mem_filter.mp ml).2
    have eq := S q (e.trans h.symm)
    subst u
    split at b <;> rename_i m <;> simp [m] at c
    · exact ok.1 (Option.some.inj (b.symm.trans c))
    exact b.symm.trans c
  obtain ⟨k,_,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #(insert i (insert s.1 T)) < #(univ : Finset C) by
      have := card_insert_le i (insert s.1 T)
      have := card_insert_le s.1 T
      rw [card_univ,Fintype.card_fin]; omega)
  simp only [mem_insert,not_or] at n
  obtain ⟨ki,ks,nt⟩ := n
  refine ⟨π ∘ Equiv.swap s.1 k,ok.1.comp (Equiv.swap _ _).injective,fun v => ?_⟩
  rw [comp_apply]
  by_cases d : v = s
  · subst v
    rw [Equiv.swap_apply_left]
    change g (B q s) ≠ _
    rw [not_not.mp safe]
    exact fun e => ks (ok.1 (Option.some.inj e.symm))
  rw [off v d]
  by_cases vs : v.1 = s.1
  · rw [vs,Equiv.swap_apply_left]
    by_cases e : B q v = z
    · intro eq
      exact nt (mem_filter.mpr ⟨mem_univ _,v,e,by simpa [vs,view,e] using eq⟩)
    exact fun eq => out k ki (Option.some.inj
      ((almost _ (mem_image.mpr ⟨v,by simp [vs,si],rfl⟩) e).symm.trans eq))
  by_cases vk : v.1 = k
  · rw [vk,Equiv.swap_apply_right]
    have ne : B q v ≠ z := fun eq => nt (mem_filter.mpr ⟨mem_univ _,v,eq,by simpa [vs] using vk⟩)
    exact fun eq => out s.1 si (Option.some.inj
      ((almost _ (mem_image.mpr ⟨v,by simp [vk,ki],rfl⟩) ne).symm.trans eq))
  rw [Equiv.swap_apply_of_ne_of_ne vs vk]
  exact ok.2 v

theorem relax (S : Simple B) (live : Live B f) (m : x ∈ panel B q i)
    (almost : ∀ w ∈ panel B q i, w ≠ z → f w = some a)
    (chg : Change f g x) : ∃ π, Legal (view B g q) π :=
  relaxAt S (live q) m almost chg

theorem creates (chg : Change f g x) (new : Wall (view B g q)) (old : ¬Wall (view B f q)) :
    ∃ i a, Near B f q i a x ∧ Solid B g q i a ∧ g x = some a := by
  obtain ⟨j,b,t⟩ := wall_iff.mp new
  have miss : ¬Solid B f q j b := fun h => old (wall_iff.mpr ⟨j,b,h⟩)
  have pre : ∀ w ∈ panel B q j, w ≠ x → f w = some b :=
    fun w m ne => (chg w ne).symm.trans (t w m)
  have m : x ∈ panel B q j := by
    by_contra no
    exact miss (fun w mw => pre w mw (by rintro rfl; contradiction))
  have ne : f x ≠ some b := by
    intro e
    exact miss (fun w mw => if h : w = x then h.symm ▸ e else pre w mw h)
  exact ⟨j,b,⟨m,ne,pre⟩,t,t x m⟩

theorem safeSolid (S : Simple B) (live : Live B f) (t : Solid B f q i a)
    (m : x ∈ panel B q i) (d : C) : Accept B f q x d :=
  fun _ chg _ => ⟨relax S live m (z := x) (fun w mw _ => t w mw) chg,
    fun _ => wall_iff.mpr ⟨i,a,t⟩⟩

theorem safeNear (S : Simple B) (live : Live B f) (t : Near B f q i a z)
    (m : x ∈ panel B q i) (ne : x ≠ z) (d : C) : Accept B f q x d := by
  refine fun g chg _ => ⟨relax S live m t.2.2 chg,fun new => ?_⟩
  by_contra old
  obtain ⟨j,b,n,_,_⟩ := creates chg new old
  obtain ⟨v,v1,v2,vx,vz⟩ := overlap S q i j x z
  have eq := (t.2.2 v v1 vz).symm.trans (n.2.2 v v2 vx)
  exact n.2.1 ((t.2.2 x m ne).trans eq)

theorem oneBan (S : Simple B) (live : Live B f) (q : Q) (h : f x = some c) :
    ∃ b : C, b ≠ c ∧ ∀ d, d ≠ b → Accept B f q x d := by
  by_cases risk : ∃ g, Change f g x ∧ Wall (view B g q) ∧ ¬Wall (view B f q)
  · obtain ⟨g,e,w,no⟩ := risk
    obtain ⟨i,a,t,_,_⟩ := creates e w no
    refine ⟨a,fun eq => t.2.1 (h.trans (congrArg some eq.symm)),?_⟩
    intro d ne u chg atX
    refine ⟨relax S live t.1 t.2.2 chg,fun wall => ?_⟩
    obtain ⟨j,b,n,_,eq⟩ := creates chg wall no
    obtain ⟨v,v1,v2,vx,_⟩ := overlap S q i j x x
    exact (ne (Option.some.inj (atX.symm.trans
      (eq.trans ((n.2.2 v v2 vx).symm.trans (t.2.2 v v1 vx)))))).elim
  obtain ⟨π,l⟩ := live q
  by_cases touch : Meets B q x
  · obtain ⟨s,rfl⟩ := touch
    refine ⟨π s.1,fun eq => l.2 s (h.trans (congrArg some eq.symm)),?_⟩
    intro d ne g chg atX
    refine ⟨⟨π,l.1,fun u => ?_⟩,fun w => Classical.byContradiction fun no => risk ⟨g,chg,w,no⟩⟩
    change g (B q u) ≠ _
    by_cases e : u = s
    · subst u; rw [atX]; exact fun z => ne (Option.some.inj z)
    rw [chg _ ((S q).ne e)]
    exact l.2 u
  refine ⟨other c 0,fresh _ _,fun d _ g chg _ => ?_⟩
  have eq : view B g q = view B f q := funext fun u => chg _ (fun e => touch ⟨u,e⟩)
  rw [eq]
  exact ⟨⟨π,l⟩,id⟩

theorem nearNotWall (S : Simple B) (live : Live B f) (n : Near B f q i a x) :
    ¬Wall (view B f q) := by
  intro wall
  obtain ⟨j,b,t⟩ := wall_iff.mp wall
  obtain ⟨v,m1,m2,vx,_⟩ := overlap S q i j x x
  have eq := (n.2.2 v m1 vx).symm.trans (t v m2)
  obtain ⟨π,ok⟩ := live q
  obtain ⟨k,e⟩ := Finite.surjective_of_injective ok.1 a
  have ki : k = i := by
    by_contra ne
    obtain ⟨u,nu⟩ : ∃ u, B q (k,u) ≠ x := by
      by_contra! no
      exact Bool.false_ne_true (congrArg Prod.snd (S q ((no false).trans (no true).symm)))
    exact ok.2 (k,u) ((n.2.2 _ (mem_image.mpr ⟨(k,u),by simp [ne],rfl⟩) nu).trans
      (congrArg some e.symm))
  have kj : k = j := by
    by_contra ne
    exact ok.2 (k,false) ((t _ (mem_image.mpr ⟨(k,false),by simp [ne],rfl⟩)).trans
      (eq.symm.trans (congrArg some e.symm)))
  subst k; subst j
  exact n.2.1 ((t _ n.1).trans eq.symm)

variable [Fintype W] [Fintype Q]

noncomputable def walls (B : Net W Q) (f : State W) :=
  univ.filter fun q => Wall (view B f q)

structure Minimum (B : Net W Q) (f : State W) : Prop extends Search B f where
  least : ∀ g, ReflTransGen (Low B 1) f g → Live B g → holes g = holes f →
    #(walls B f) ≤ #(walls B g)

def CanMove (B : Net W Q) (f : State W) (x : W) :=
  ∃ g, Live B g ∧ Change f g x ∧ g x ≠ none ∧ g x ≠ f x

theorem advance (H : Minimum B f) (solid : Solid B f q i a) (m : x ∈ panel B q i)
    (live : Live B g) (chg : Change f g x) (filled : g x ≠ none) (diff : g x ≠ f x) :
    (#(walls B g) ≤ #(walls B f) → Minimum B g) ∧
    ¬Wall (view B g q) ∧ ∃ r j b, Solid B g r j b ∧ x ∈ panel B r j ∧ ¬Wall (view B f r) := by
  have holes' : holes g = holes f := by
    ext v
    by_cases e : v = x
    · subst v; simp [holes,filled,solid _ m]
    simp [holes,chg _ e]
  have one := (congrArg card holes').trans H.one
  have path : ReflTransGen (Low B 1) f g := .single
    ⟨toFits H.live H.one.le,toFits live one.le,.inl ⟨x,fun w ne => (chg w ne).symm⟩⟩
  have le := H.least g path live holes'
  have absent := nearNotWall H.simple live (q := q) (i := i) (a := a) (x := x)
    ⟨m,by rw [← solid _ m]; exact diff,fun w mw ne => (chg w ne).trans (solid w mw)⟩
  have lost : q ∈ walls B f := mem_filter.mpr ⟨mem_univ _,wall_iff.mpr ⟨i,a,solid⟩⟩
  obtain ⟨r,mr,nr⟩ := exists_mem_notMem_of_card_lt_card
    (show #((walls B f).erase q) < #(walls B g) by
      have := card_erase_add_one lost; omega)
  have no : ¬Wall (view B f r) := by
    intro h
    exact nr (mem_erase.mpr ⟨fun e => absent (e ▸ (mem_filter.mp mr).2),mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  obtain ⟨j,b,t,s,_⟩ := creates chg (mem_filter.mp mr).2 no
  refine ⟨fun _ => ⟨⟨H.simple,H.exactDeg,live,one,?_⟩,?_⟩,absent,r,j,b,s,t.1,no⟩
  · rintro ⟨u,w,l,d⟩
    exact H.trapped ⟨u,path.trans w,l,d⟩
  rename_i h
  exact fun u w l e => h.trans (H.least u (path.trans w) l (e.trans holes'))

omit [Fintype W] [Fintype Q] in
theorem incident (m : x ∈ panel B q i) : Meets B q x := by
  obtain ⟨s,_,e⟩ := mem_image.mp m
  exact ⟨s,e⟩

/-- All three other incidences are necessary. Each accounts for a
different alternative, either by forbidding it or by creating a wall. -/
theorem bans (H : Minimum B f) (solid : Solid B f q i a) (m : x ∈ panel B q i) :
    ∃ b : Q → C, (∀ r, b r ≠ a) ∧ (∀ r, ∀ d, Accept B f r x d ∨ (r ≠ q ∧ Meets B r x ∧ b r = d)) ∧
      (∀ r, r ≠ q → Meets B r x → ¬Accept B f r x (b r)) ∧
      Set.InjOn b (↑((univ.filter fun r => Meets B r x).erase q) : Set Q) := by
  let T := (univ.filter fun r => Meets B r x).erase q
  have size : #T = 3 := by
    unfold T
    rw [card_erase_of_mem (show q ∈ univ.filter (fun r => Meets B r x) from mem_filter.mpr ⟨mem_univ _,incident m⟩)]
    exact congrArg (fun n : ℕ => n - 1) (H.exactDeg x)
  choose b good using fun r => oneBan H.simple H.live r (solid x m)
  have split (r d) : Accept B f r x d ∨ (r ≠ q ∧ Meets B r x ∧ b r = d) := by
    by_cases e : r = q
    · subst r; exact .inl (safeSolid H.simple H.live solid m d)
    by_cases u : Meets B r x
    · exact or_iff_not_imp_left.mpr fun no =>
        ⟨e,u,Classical.byContradiction fun n => no ((good r).2 d (Ne.symm n))⟩
    refine .inl (fun g chg _ => ?_)
    have eq : view B g r = view B f r := funext fun s => chg _ (fun z => u ⟨s,z⟩)
    rw [eq]; exact ⟨H.live r,id⟩
  have required (d : C) (ne : d ≠ a) : ∃ r ∈ T, b r = d ∧ ¬Accept B f r x d := by
    by_contra no
    have all (r) : Accept B f r x d := by
      by_contra n
      obtain ⟨rq,v,e⟩ := (split r d).resolve_left n
      exact no ⟨r,mem_erase.mpr ⟨rq,mem_filter.mpr ⟨mem_univ _,v⟩⟩,e,n⟩
    let g : State W := fun w => if w = x then some d else f w
    have chg : Change f g x := fun w nw => by simp [g,nw]
    have dx : g x = some d := by simp [g]
    obtain ⟨_,_,r,j,c,t,_,out⟩ := advance H solid m (fun r => (all r g chg dx).1) chg
      (by simp [dx]) (by simp [dx,solid _ m,ne])
    exact out ((all r g chg dx).2 (wall_iff.mpr ⟨j,c,t⟩))
  have cover : univ.erase a ⊆ T.image b := by
    intro d v
    obtain ⟨r,m,e,_⟩ := required d (mem_erase.mp v).1
    exact mem_image.mpr ⟨r,m,e⟩
  have inj : Set.InjOn b T := injOn_of_card_image_eq (le_antisymm card_image_le
    (by have := card_le_card cover; simpa [size,C] using this))
  refine ⟨b,fun r => (good r).1,split,?_,inj⟩
  intro r rq v
  obtain ⟨l,m',e,n⟩ := required (b r) (good r).1
  exact (inj m' (show r ∈ T from mem_erase.mpr ⟨rq,mem_filter.mpr ⟨mem_univ _,v⟩⟩) e) ▸ n

theorem nextWall (H : Minimum B f) (solid : Solid B f q i a) (m : x ∈ panel B q i)
    (change : CanMove B f x) :
    ∃ g r j b, Minimum B g ∧ Solid B g r j b ∧ x ∈ panel B r j ∧ Near B g q i a x ∧
      Change f g x ∧ ¬Wall (view B f r) := by
  obtain ⟨g,live,chg,filled,diff⟩ := change
  obtain ⟨keep,notWall,r,j,c,s,t,n⟩ := advance H solid m live chg filled diff
  obtain ⟨b,_,split,_,inj⟩ := bans H solid m
  have ban (l) (new : Wall (view B g l)) (old : ¬Wall (view B f l)) :
      l ∈ ((univ.filter fun r => Meets B r x).erase q) ∧ some (b l) = g x := by
    obtain ⟨d,e⟩ := Option.ne_none_iff_exists'.mp filled
    obtain ⟨ne,u,h⟩ := (split l d).resolve_left fun z => old ((z g chg e).2 new)
    exact ⟨mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,u⟩⟩,by simp [h,e]⟩
  obtain ⟨mr,br⟩ := ban r (wall_iff.mpr ⟨j,c,s⟩) n
  have near : Near B g q i a x := ⟨m,by rw [← solid _ m]; exact diff,
    fun w mw ne => (chg w ne).trans (solid w mw)⟩
  have sub : walls B g ⊆ insert r ((walls B f).erase q) := by
    intro l h
    have z := (mem_filter.mp h).2
    by_cases old : Wall (view B f l)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => notWall (e ▸ z),mem_filter.mpr ⟨mem_univ _,old⟩⟩)
    obtain ⟨ml,bl⟩ := ban l z old
    exact mem_insert.mpr (.inl (inj ml mr (Option.some.inj (bl.trans br.symm))))
  have le := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_erase_add_one (show q ∈ walls B f from mem_filter.mpr
    ⟨mem_univ _,wall_iff.mpr ⟨i,a,solid⟩⟩)] at le
  exact ⟨g,r,j,c,keep le,s,t,near,chg,n⟩

theorem excluded (H : Minimum B f) (solid : Solid B f q i a) (near : Near B f r j c z)
    (m : x ∈ panel B q i) (t : x ∈ panel B r j) (ne : x ≠ z) : False := by
  obtain ⟨b,_,_,ban,_⟩ := bans H solid m
  have rq : r ≠ q := by
    rintro rfl
    exact nearNotWall H.simple H.live near (wall_iff.mpr ⟨i,a,solid⟩)
  exact ban r rq (incident t) (safeNear H.simple H.live near t ne (b r))

/-- Record a row in a broken wall by remembering a still mismatched row. -/
def Saved (B : Net W Q) (f : State W) (D : Finset W) (z : W) :=
  ∀ w ∈ D, ∃ r j b u, Near B f r j b u ∧ u ∈ insert z D ∧ w ∈ panel B r j ∧ w ≠ u

theorem outside {D : Finset W} (H : Minimum B f) (solid : Solid B f q i a)
    (saved : Saved B f D z) (m : x ∈ panel B q i) : x ∉ D := by
  intro h
  obtain ⟨_,_,_,_,n,_,t,ne⟩ := saved x h
  exact excluded H solid n m t ne

theorem save {D : Finset W} (H : Minimum B f) (solid : Solid B f q i a)
    (saved : Saved B f D z) (mz : z ∈ panel B q i)
    (m : x ∈ panel B q i) (ne : x ≠ z)
    (near : Near B g q i a x) (chg : Change f g x) : Saved B g (insert z D) x := by
  intro w h
  rcases mem_insert.mp h with rfl|mw
  · exact ⟨q,i,a,x,near,mem_insert_self _ _,mz,Ne.symm ne⟩
  obtain ⟨r,j,b,u,n,t,v,d⟩ := saved w mw
  have xu : x ≠ u := by
    rintro rfl
    exact outside H solid saved m ((mem_insert.mp t).resolve_left ne)
  have same (l) (ml : l ∈ panel B r j) : g l = f l := by
    apply chg
    rintro rfl
    exact excluded H solid n m ml xu
  exact ⟨r,j,b,u,⟨n.1,by rw [same u n.1]; exact n.2.1,
    fun l ml e => (same _ ml).trans (n.2.2 l ml e)⟩,mem_insert_of_mem t,v,d⟩

theorem minimum (H : Search B f) :
    ∃ g, ReflTransGen (Low B 1) f g ∧ holes g = holes f ∧ Minimum B g := by
  let U := univ.filter fun g => ReflTransGen (Low B 1) f g ∧ holes g = holes f ∧ Live B g
  obtain ⟨g,m,best⟩ := exists_min_image U (fun g => #(walls B g))
    ⟨f,mem_filter.mpr ⟨mem_univ _,.refl,rfl,H.live⟩⟩
  obtain ⟨p,e,l⟩ := (mem_filter.mp m).2
  refine ⟨g,p,e,⟨H.simple,H.exactDeg,l,(congrArg card e).trans H.one,?_⟩,?_⟩
  · rintro ⟨u,w,h,d⟩
    exact H.trapped ⟨u,p.trans w,h,d⟩
  exact fun u w h d => best u (mem_filter.mpr ⟨mem_univ _,p.trans w,d.trans e,h⟩)

theorem apart (H : Minimum B f) (t : Solid B f q i a) (s : Solid B f r j c)
    (ne : r ≠ q) : Disjoint (panel B q i) (panel B r j) := by
  refine disjoint_left.mpr ?_
  intro v m n
  obtain ⟨b,_,_,ban,_⟩ := bans H t m
  exact ban r ne (incident n) (safeSolid H.simple H.live s n _)

theorem canOfNear (H : Minimum B f) (t : Solid B f q i a) (m : x ∈ panel B q i)
    (n : Near B f r j c x) : CanMove B f x := by
  have ne : r ≠ q := by
    rintro rfl
    exact nearNotWall H.simple H.live n (wall_iff.mpr ⟨i,a,t⟩)
  obtain ⟨b,avoid,split,_,inj⟩ := bans H t m
  let g := fun w => if w = x then some (b r) else f w
  have chg : Change f g x := fun w d => by simp [g,d]
  have val : g x = some (b r) := by simp [g]
  refine ⟨g,?_,chg,by simp [val],by simp [val,t x m,avoid r]⟩
  intro l
  rcases split l (b r) with good|⟨d,u,e⟩
  · exact (good g chg val).1
  have eq : l = r := inj (mem_erase.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,u⟩⟩)
    (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,incident n.1⟩⟩) e
  subst l
  exact relax H.simple H.live n.1 n.2.2 chg

theorem nearOfCan (H : Minimum B f) (t : Solid B f q i a) (m : x ∈ panel B q i)
    (free : CanMove B f x) : ∃ r j c, Near B f r j c x := by
  obtain ⟨g,l,chg,e,d⟩ := free
  obtain ⟨_,_,r,j,c,u,_,no⟩ := advance H t m l chg e d
  obtain ⟨k,b,n,_⟩ := creates chg (wall_iff.mpr ⟨j,c,u⟩) no
  exact ⟨r,k,b,n⟩

def Rigid (B : Net W Q) (f : State W) (q : Q) :=
  ∃ i a z, Solid B f q i a ∧ z ∈ panel B q i ∧
    ∀ x ∈ panel B q i, x ≠ z → ¬CanMove B f x
noncomputable def hardened (B : Net W Q) (f : State W) :=
  univ.filter (Rigid B f)

/-- Moving one wall preserves the individually forced rows of every
other wall. A new near-wall would have to use the changed row as a
matching entry, which the replacement wall prevents. -/
theorem persist (H : Minimum B f) (K : Minimum B g)
    (src : Solid B f q i a) (m : x ∈ panel B q i)
    (dst : Solid B g r j c) (t : x ∈ panel B r j)
    (chg : Change f g x) (different : ¬Rigid B f q) :
    hardened B f ⊆ hardened B g := by
  intro l hl
  obtain ⟨k,b,u,h,mu,rigid⟩ := (mem_filter.mp hl).2
  have ne : l ≠ q := fun e => different (e ▸ (mem_filter.mp hl).2)
  have out := disjoint_left.mp (apart H src h ne) m
  have eq (w) (mw : w ∈ panel B l k) := chg w (fun e => out (e ▸ mw))
  have h' : Solid B g l k b := fun w mw => (eq _ mw).trans (h _ mw)
  refine mem_filter.mpr ⟨mem_univ _,k,b,u,h',mu,?_⟩
  intro w mw nu move
  obtain ⟨p,o,d,n⟩ := nearOfCan K h' mw move
  have wx : w ≠ x := fun e => out (e ▸ mw)
  have miss : x ∉ panel B p o := fun h => excluded K dst n t h (Ne.symm wx)
  have old : Near B f p o d w :=
    ⟨n.1,by rw [← eq w mw]; exact n.2.1,
      fun v mv e => (chg v (fun z => miss (z ▸ mv))).symm.trans (n.2.2 v mv e)⟩
  exact rigid w mw nu (canOfNear H h mw old)

/-- Make every wall rigid at once, keeping the same blank at the
two endpoints. Every intermediate state has at most one blank. -/
theorem simultaneous (H : Search B f) :
    ∃ g, ReflTransGen (Low B 1) f g ∧ holes g = holes f ∧ Minimum B g ∧
      ∀ q ∈ walls B g, Rigid B g q := by
  let U := univ.filter fun g =>
    ReflTransGen (Low B 1) f g ∧ holes g = holes f ∧ Minimum B g
  obtain ⟨u,p,e,h⟩ := minimum H
  obtain ⟨v,m,best⟩ := exists_max_image U (fun g => #(hardened B g))
    ⟨u,mem_filter.mpr ⟨mem_univ _,p,e,h⟩⟩
  obtain ⟨path,holesV,V⟩ := (mem_filter.mp m).2
  refine ⟨v,path,holesV,V,?_⟩
  intro q wall
  by_contra loose
  let A := univ.filter fun D => ∃ g ∈ U, hardened B v ⊆ hardened B g ∧
    ∃ r i a z, Solid B g r i a ∧ ¬Rigid B g r ∧ z ∈ panel B r i ∧ Saved B g D z
  have init : ∅ ∈ A := by
    obtain ⟨i,a,t⟩ := wall_iff.mp (mem_filter.mp wall).2
    obtain ⟨z,w⟩ := card_pos.mp (show 0 < #(panel B q i) by rw [panelSize H.simple]; decide)
    exact mem_filter.mpr ⟨mem_univ _,v,m,Subset.rfl,q,i,a,z,t,loose,w,by simp [Saved]⟩
  obtain ⟨D,md,maxD⟩ := exists_max_image A card ⟨∅,init⟩
  obtain ⟨g,mg,sub,l,i,a,z,t,moving,mz,saved⟩ := (mem_filter.mp md).2
  obtain ⟨pathG,holesG,G⟩ := (mem_filter.mp mg).2
  obtain ⟨x,mx,ne,free⟩ : ∃ x ∈ panel B l i, x ≠ z ∧ CanMove B g x := by
    by_contra! no
    exact moving ⟨i,a,z,t,mz,no⟩
  obtain ⟨y,r,j,b,Y,s,w,n,chg,old⟩ := nextWall G t mx free
  have same : holes y = holes g := by
    ext d
    by_cases e : d = x
    · subst d; simp [holes,t x mx,s x w]
    simp [holes,chg _ e]
  have step : Low B 1 g y := ⟨toFits G.live G.one.le,toFits Y.live Y.one.le,
    .inl ⟨x,fun l d => (chg l d).symm⟩⟩
  have my : y ∈ U := mem_filter.mpr ⟨mem_univ _,pathG.tail step,same.trans holesG,Y⟩
  have keep := persist G Y t mx s w chg moving
  have eq := eq_of_subset_of_card_le keep ((best y my).trans (card_le_card sub))
  have next : ¬Rigid B y r := by
    intro rigid
    have prev : r ∈ hardened B g := eq.symm ▸ (mem_filter.mpr ⟨mem_univ _,rigid⟩ : r ∈ hardened B y)
    obtain ⟨d,c,_,solid,_⟩ := (mem_filter.mp prev).2
    exact old (wall_iff.mpr ⟨d,c,solid⟩)
  have le := maxD (insert z D) (mem_filter.mpr ⟨mem_univ _,y,my,sub.trans keep,
    r,j,b,x,s,next,w,save G t saved mz mx ne n chg⟩)
  rw [card_insert_of_notMem (outside G t saved mz)] at le
  omega

/-- Each individually forced row has a separate fixed veto at the
other three cliques. -/
theorem forced (H : Minimum B f) (t : Solid B f q i a) (m : x ∈ panel B q i)
    (rigid : ¬CanMove B f x) (d : C) (ne : d ≠ a) :
    ∃ r, r ≠ q ∧ ∃ s, B r s = x ∧ ∀ π, Legal (view B f r) π → π s.1 = d := by
  by_contra! no
  let g := fun w => if w = x then some d else f w
  have chg : Change f g x := fun w e => by simp [g,e]
  have val : g x = some d := by simp [g]
  refine rigid ⟨g,?_,chg,by simp [val],by simp [val,t x m,ne]⟩
  intro r
  by_cases e : r = q
  · subst r; exact (safeSolid H.simple H.live t m d g chg val).1
  by_cases meets : Meets B r x
  · obtain ⟨s,eq⟩ := meets
    obtain ⟨π,l,v⟩ := no r e s eq
    refine ⟨π,l.1,fun u => ?_⟩
    change g (B r u) ≠ _
    by_cases z : B r u = x
    · have same := H.simple r (z.trans eq.symm)
      rw [z,val,same]
      exact fun h => v (Option.some.inj h.symm)
    rw [chg _ z]; exact l.2 u
  rw [show view B g r = view B f r from funext fun u => chg _ (fun h => meets ⟨u,h⟩)]
  exact H.live r

/-- A condition on high colors alone, ignoring all low colors. -/
def Outside (B : Net W Q) (p : Witness Q) (q : Q) (i a : C) :=
  (∀ x ∈ panel B q i, Allows B p x a) ∧
  ∃ z ∈ panel B q i, ∀ x ∈ panel B q i, x ≠ z →
    ∀ d : C, d ≠ a → ∃ r, r ≠ q ∧ ∃ s, B r s = x ∧ p r s.1 = d

def Obstruction (B : Net W Q) (p : Witness Q) :=
  ∃ q r i j a b, q ≠ r ∧ Disjoint (panel B q i) (panel B r j) ∧
    Outside B p q i a ∧ Outside B p r j b

theorem project (H : Minimum B f) {p} (fit : Fits B 1 p f)
    (rigid : ∀ q ∈ walls B f, Rigid B f q) : Obstruction B p := by
  have many : 2 ≤ #(walls B f) := (twoWalls H.toSearch).trans (card_le_card
    (filter_subset_filter _ (subset_univ _)))
  obtain ⟨q,m,r,l,ne⟩ := one_lt_card.mp many
  have each (k) (h : k ∈ walls B f) : ∃ i a, Solid B f k i a ∧ Outside B p k i a := by
    obtain ⟨u,b,z,t,mz,n⟩ := rigid k h
    refine ⟨u,b,t,fun v mv => fit.ok v b (t v mv),z,mz,?_⟩
    intro v mv vz d db
    obtain ⟨s,sk,w,e,a⟩ := forced H t mv (n v mv vz) d db
    exact ⟨s,sk,w,e,a (p s) ⟨fit.perm s,fun i h => fit.ok _ _ h s i rfl rfl⟩⟩
  obtain ⟨i,a,t,v⟩ := each q m
  obtain ⟨j,b,u,w⟩ := each r l
  exact ⟨q,r,i,j,a,b,ne,apart H t u (Ne.symm ne),v,w⟩

/-- From an arbitrary rainbow, lift the simultaneous conclusion back
to the graph of permitted switches. -/
theorem splitRainbow (simpB : Simple B) (degree : ∀ x, deg B x = 4)
    {p : Witness Q} (inj : ∀ q, Injective (p q)) (one : #(bad B p p) = 1) :
    ∃ r, ReflTransGen (High B 1) p r ∧
      (bad B r r = ∅ ∨ (bad B r r = bad B p p ∧ ∃ f, Fits B 1 r f ∧ Minimum B f ∧
        ∀ q ∈ walls B f, Rigid B f q)) := by
  have get (v) (h : v ∉ bad B p p) : ∃ c, Allows B p v c := by
    by_contra no
    exact h (mem_filter.mpr ⟨mem_univ _,fun ⟨c,m,_⟩ => no ⟨c,m⟩⟩)
  let u : State W := fun v => if h : v ∈ bad B p p then none else some (get v h).choose
  have eq : holes u = bad B p p := by
    ext v
    simp only [holes,mem_filter,mem_univ,true_and,u]
    split <;> simp_all only [reduceCtorEq]
  have base : Fits B 1 p u := by
    refine ⟨inj,(congrArg card eq).trans one |>.le,?_⟩
    intro v c e
    unfold u at e
    split at e
    · contradiction
    next h => exact Option.some.inj e ▸ (get v h).choose_spec
  have live : Live B u := fun q =>
    ⟨p q,base.perm q,fun s e => base.ok _ _ e q s rfl rfl⟩
  by_cases win : Won B u
  · obtain ⟨g,path,l,d⟩ := win
    obtain ⟨r,h⟩ := toFits l (by simp [holes,d])
    refine ⟨r,(exactWidth base h).mp path,.inl ?_⟩
    ext v
    simp only [bad,mem_filter,mem_univ,true_and,not_not,notMem_empty,iff_false]
    obtain ⟨c,e⟩ := Option.ne_none_iff_exists'.mp (d v)
    exact ⟨c,h.ok v c e,h.ok v c e⟩
  obtain ⟨g,path,same,H,rigid⟩ := simultaneous
    (show Search B u from ⟨simpB,degree,live,(congrArg card eq).trans one,win⟩)
  obtain ⟨r,h⟩ := toFits H.live H.one.le
  refine ⟨r,(exactWidth base h).mp path,.inr ⟨?_,g,h,H,rigid⟩⟩
  rw [← eq,← same]
  ext v
  simp only [holes,bad,mem_filter,mem_univ,true_and]
  constructor
  · intro no
    by_contra n
    obtain ⟨c,e⟩ := Option.ne_none_iff_exists'.mp n
    exact no ⟨c,h.ok v c e,h.ok v c e⟩
  rintro e ⟨c,m,_⟩
  obtain ⟨l,s,z,b⟩ := rainbow H.toSearch (.start v e)
    (p := r) (fun l => ⟨h.perm l,fun s d => h.ok _ _ d l s rfl rfl⟩) c
  exact m _ _ z b.symm

/-- If no repair is possible, the same rainbow can coexist with two
disjoint six-row panels, each having five prescribed outside triples. -/
theorem alternative (simpB : Simple B) (degree : ∀ x, deg B x = 4)
    {p : Witness Q} (inj : ∀ q, Injective (p q)) (one : #(bad B p p) = 1) :
    ∃ r, ReflTransGen (High B 1) p r ∧
      (bad B r r = ∅ ∨ (bad B r r = bad B p p ∧ Obstruction B r)) := by
  obtain ⟨r,path,done|⟨e,g,h,H,rigid⟩⟩ := splitRainbow simpB degree inj one
  · exact ⟨r,path,.inl done⟩
  exact ⟨r,path,.inr ⟨e,project H h rigid⟩⟩

end Reopen.Door
