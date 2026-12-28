import KempePair

/-! Choose a Kempe exchange with at most one clique on a shortest
route to a movable row. No earlier veto can change color. -/
namespace Reopen.Door
open Finset Function Joint Relation
open scoped Classical
variable {W Q : Type} [Fintype W] [Fintype Q] {B : Net W Q} {f g : State W}
  {q r : Q} {x y z : W} {a b c d : C} {n : ℕ}

theorem Link.common (e : Link B f q x y) (H : Minimum B f)
    (k : Live B g) (ch : Change f g y) (fa : f y = some a) (gb : g y = some b) :
    ¬SplitAt B f g q := by
  intro u
  obtain ⟨t,rfl⟩ := e.hit
  obtain ⟨s,rfl⟩ := e.source H
  obtain ⟨π,p⟩ := H.live q
  obtain ⟨σ,o⟩ := k q
  have D := barsOfSplit u H.simple ch fa gb k p
  have tb := u.pin H.simple ch gb p
  have diff : g (B q t) ≠ f (B q t) := by simp [fa,gb,Ne.symm D.ne]
  have pair : f (B q s) = some a ∨ f (B q s) = some b := by
    by_contra! no
    exact u.rev.blocks H.simple k H.live (fun w h => (ch w h).symm) gb fa ⟨s,rfl⟩
      (by rw [ch _ e.diff]; exact no.2) (by rw [ch _ e.diff]; exact no.1) (e.lift g ch diff)
  have out : ¬(π s.1 = a ∨ π s.1 = b) := fun h =>
    e.diff (isolated ch p (kempeLocal u H.simple ch fa gb k p) h pair)
  obtain ⟨j,ja⟩ := Finite.surjective_of_injective p.1 a
  have jt : j ≠ t.1 := fun h => D.ne (ja.symm.trans (h.symm ▸ tb))
  have fixed := acrossFixed u H.simple ch gb o (samePair u H.simple ch fa gb p o ja)
  have pin := u.fixed H.simple ch gb
  have mob := thirdMoves (t := (j,false)) p pin fixed (Ne.symm jt)
    (show s.1 ≠ t.1 from fun h => out (.inr ((congrArg π h).trans tb)))
    (fun h => out (.inl ((congrArg π h).trans ja)))
  apply e.ban
  rcases pair with v|v
  · exact supportFree (s := (j,false)) H.simple H.live p fixed mob (by simpa [ja])
  exact supportFree H.simple H.live p pin mob (by simpa [tb])

def Ready (B : Net W Q) (f : State W) (x : W) :=
  ∃ d, f x ≠ some d ∧ ∀ q, Accept B f q x d

theorem readyOfFew (H : Minimum B f) (e : f y = some a) (few : #(objections B f y) ≤ 2) :
    Ready B f y := by
  choose b hb using fun q => oneBan H.simple H.live q e
  obtain ⟨d,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #(insert a ((objections B f y).image b)) < #(univ : Finset C) by
      have := card_insert_le a ((objections B f y).image b)
      have := card_image_le (s := objections B f y) (f := b)
      rw [card_univ,Fintype.card_fin]; omega)
  rw [mem_insert,not_or] at out
  refine ⟨d,by simp [e,Ne.symm out.1],fun q => ?_⟩
  by_cases t : Free B f q y
  · exact t d
  exact (hb q).2 d (fun h => out.2 (mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,t⟩,h.symm⟩))

theorem safeStep (H : Minimum B f) (e : f y = some a)
    (ok : ∀ q, Accept B f q y d) (ch : Change f g y) (val : g y = some d) :
    Minimum B g ∧ walls B g = walls B f ∧ holes g = holes f ∧ Low B 1 f g := by
  have live : Live B g := fun q => (ok q g ch val).1
  have eq : holes g = holes f := by
    ext w
    by_cases h : w = y
    · subst w; simp [holes,val,e]
    simp [holes,ch _ h]
  have one := (congrArg card eq).trans H.one
  have move : Low B 1 f g :=
    ⟨toFits H.live H.one.le,toFits live one.le,.inl ⟨y,fun w n => (ch w n).symm⟩⟩
  have path : ReflTransGen (Low B 1) f g := .single move
  have sub : walls B g ⊆ walls B f := fun q m =>
    mem_filter.mpr ⟨mem_univ _,(ok q g ch val).2 (mem_filter.mp m).2⟩
  have same := eq_of_subset_of_card_le sub (H.least g path live eq)
  refine ⟨⟨⟨H.simple,H.exactDeg,live,one,?_⟩,?_⟩,same,eq,move⟩
  · rintro ⟨u,w,l,z⟩
    exact H.trapped ⟨u,path.trans w,l,z⟩
  intro u w l z
  rw [same]
  exact H.least u (path.trans w) l (z.trans eq)

/-- An incident clique labels at most one alternative color. If it
objects, use its veto. Otherwise mark the color seen there. -/
theorem markChoice (H : Minimum B f) (fa : f y = some a) (q : Q) :
    ∃ b, (∀ d, d ≠ b → Accept B f q y d) ∧
      ∀ g, Live B g → Change f g y → SplitAt B f g q → g y = some b := by
  by_cases free : Free B f q y
  · by_cases hit : Meets B q y
    · obtain ⟨t,rfl⟩ := hit
      obtain ⟨π,p⟩ := H.live q
      refine ⟨π t.1,fun d _ => free d,fun g _ ch u => ?_⟩
      exact Classical.byContradiction fun h => u ⟨π,p,still H.simple p ch h⟩
    exact ⟨a,fun d _ => free d,fun _ _ ch u => (hit (u.contact H.live ch)).elim⟩
  obtain ⟨b,_,good⟩ := oneBan H.simple H.live q fa
  refine ⟨b,good,fun g k ch u => ?_⟩
  obtain ⟨t,rfl⟩ := u.contact H.live ch
  obtain ⟨π,p⟩ := H.live q
  have val : g (B q t) = some (π t.1) := Classical.byContradiction fun h =>
    u ⟨π,p,still H.simple p ch h⟩
  exact (free (u.free H.simple H.live k ch fa val)).elim

def AtMostOne (B : Net W Q) (f g : State W) :=
  ∀ ⦃q r⦄, SplitAt B f g q → SplitAt B f g r → q = r

theorem threeOthers (H : Minimum B f) (hit : Meets B q y) :
    #((univ.filter fun r => Meets B r y).erase q) = 3 := by
  rw [card_erase_of_mem (show q ∈ univ.filter (fun r => Meets B r y) from
    mem_filter.mpr ⟨mem_univ _,hit⟩)]
  exact congrArg (fun n : ℕ => n - 1) (H.exactDeg y)

/-- A movable support always has an edit needing at most one edge
in its Kempe component apart from the edge to the low vertex. -/
theorem shortExchange (H : Minimum B f) (e : Link B f q x y) (go : Ready B f y) :
    ∃ g, Minimum B g ∧ Change f g y ∧ g y ≠ f y ∧ AtMostOne B f g ∧
      walls B g = walls B f ∧ holes g = holes f ∧ Low B 1 f g := by
  obtain ⟨a,fa⟩ := e.colored
  choose b good forced using markChoice H fa
  let T := (univ.filter fun r => Meets B r y).erase q
  have size : #T = 3 := threeOthers H e.hit
  have ex : ∃ d, f y ≠ some d ∧ (∀ r, Accept B f r y d) ∧
      ∀ r ∈ T, ∀ l ∈ T, b r = d → b l = d → r = l := by
    by_cases cover : univ.erase a ⊆ T.image b
    · have inj : Set.InjOn b T := injOn_of_card_image_eq (le_antisymm card_image_le
        (by have := card_le_card cover; simpa [size,C] using this))
      obtain ⟨d,n,ok⟩ := go
      exact ⟨d,n,ok,fun _ m _ j h k => inj m j (h.trans k.symm)⟩
    obtain ⟨d,m,out⟩ := not_subset.mp cover
    have miss (r) (v : r ∈ T) : b r ≠ d := fun h => out (mem_image.mpr ⟨r,v,h⟩)
    refine ⟨d,by simp [fa,Ne.symm (mem_erase.mp m).1],fun r => ?_,
      fun r v _ _ h => (miss r v h).elim⟩
    by_cases rq : r = q
    · exact rq.symm ▸ e.free d
    by_cases hit : Meets B r y
    · exact good r d (Ne.symm (miss r (mem_erase.mpr ⟨rq,mem_filter.mpr ⟨mem_univ _,hit⟩⟩)))
    exact away H.live hit d
  obtain ⟨d,diff,ok,one⟩ := ex
  let g := fun v => if v = y then some d else f v
  have ch : Change f g y := fun v n => by simp [g,n]
  have val : g y = some d := by simp [g]
  obtain ⟨K,same,holes',step⟩ := safeStep H fa ok ch val
  have loc (r) (u : SplitAt B f g r) : r ∈ T ∧ b r = d := by
    have rq : r ≠ q := by rintro rfl; exact e.common H K.live ch fa val u
    exact ⟨mem_erase.mpr ⟨rq,mem_filter.mpr ⟨mem_univ _,u.contact H.live ch⟩⟩,
      Option.some.inj ((forced r g K.live ch u).symm.trans val)⟩
  exact ⟨g,K,ch,by rw [val]; exact Ne.symm diff,fun r l u v =>
    one r (loc r u).1 l (loc l v).1 (loc r u).2 (loc l v).2,same,holes',step⟩

/-- A row with one free incidence and no safe alternative has
a bijection from its remaining incidences to its other colors. -/
theorem lockedBans (H : Minimum B f) (val : f x = some a) (stop : ¬Ready B f x)
    (hit : Meets B r x) (free : Free B f r x) :
    let T := (univ.filter fun q => Meets B q x).erase r
    ∃ b : Q → C, Set.InjOn b T ∧ (∀ q ∈ T, ¬Accept B f q x (b q)) ∧
      ∀ d, d ≠ a → ∃ q ∈ T, b q = d := by
  intro T
  choose b hb using fun q => oneBan H.simple H.live q val
  have req (d) (n : d ≠ a) : ∃ q ∈ T, b q = d ∧ ¬Accept B f q x d := by
    have deny : ¬∀ q, Accept B f q x d := fun h => stop ⟨d,by simp [val,Ne.symm n],h⟩
    obtain ⟨q,no⟩ := not_forall.mp deny
    have qr : q ≠ r := by rintro rfl; exact no (free d)
    have touch : Meets B q x := Classical.byContradiction fun m => no (away H.live m d)
    exact ⟨q,mem_erase.mpr ⟨qr,mem_filter.mpr ⟨mem_univ _,touch⟩⟩,
      Classical.byContradiction fun e => no ((hb q).2 d (Ne.symm e)),no⟩
  have cover : univ.erase a ⊆ T.image b := by
    intro d m
    obtain ⟨q,v,e,_⟩ := req d (mem_erase.mp m).1
    exact mem_image.mpr ⟨q,v,e⟩
  have size : #T = 3 := threeOthers H hit
  have inj : Set.InjOn b T := injOn_of_card_image_eq (le_antisymm card_image_le
    (by have := card_le_card cover; simpa [size,C] using this))
  refine ⟨b,inj,?_,fun d n => ?_⟩
  · intro q v
    obtain ⟨l,m,e,no⟩ := req (b q) (hb q).1
    have eq : l = q := inj m v e
    subst l; exact no
  obtain ⟨q,v,e,_⟩ := req d n
  exact ⟨q,v,e⟩

theorem stableBan (H : Minimum B f) (K : Minimum B g) (ch : Change f g y)
    (diff : g y ≠ f y) (one : AtMostOne B f g)
    (val : f x = some a) (xy : x ≠ y) (stop : ¬Ready B f x) (stop' : ¬Ready B g x)
    (hit : Meets B r x) (free : Free B f r x) (free' : Free B g r x)
    (ban : ¬Free B f q x) :
    ∃ d, ¬Accept B f q x d ∧ ¬Accept B g q x d := by
  let T := (univ.filter fun l => Meets B l x).erase r
  have fresh := (ch x xy).trans val
  obtain ⟨p,_,old,cover⟩ := lockedBans H val stop hit free
  obtain ⟨u,inj,new,_⟩ := lockedBans K fresh stop' hit free'
  have qr : q ≠ r := by rintro rfl; contradiction
  have src : Meets B q x := Classical.byContradiction fun miss => ban (away H.live miss)
  have m : q ∈ T := mem_erase.mpr ⟨qr,mem_filter.mpr ⟨mem_univ _,src⟩⟩
  refine ⟨p q,old q m,?_⟩
  by_cases eq : p q = u q
  · rw [eq]; exact new q m
  have split := splitVeto H.simple H.live K.live ch diff xy val (old q m) (new q m) eq
  have na : u q ≠ a := by
    intro e
    apply new q m
    intro h edit v
    have same : h = g := funext fun w => by
      by_cases n : w = x
      · rw [n,v,e,fresh]
      exact edit w n
    subst h; exact ⟨K.live q,id⟩
  obtain ⟨l,t,pl⟩ := cover (u q) na
  have ne : l ≠ q := fun e => eq (e ▸ pl)
  have d : p l ≠ u l := fun e => ne (inj t m (e.symm.trans pl))
  exact (ne (one (splitVeto H.simple H.live K.live ch diff xy val (old l t) (new l t) d) split)).elim

omit [Fintype W] [Fintype Q] in
theorem Route.occupied (p : Route B f false n x) : ∃ c, f x = some c := by
  cases p with
  | start x h =>
    exact Option.ne_none_iff_exists'.mp (h.2.resolve_left (by decide))
  | step _ e => exact e.colored

theorem seedStop (H : Minimum B f) (root : Seed B f false x) : ¬Ready B f x := by
  rintro ⟨d,ne,good⟩
  rcases root.1 with b|⟨l,i,a,h,m⟩
  · exact (root.2.resolve_left (by decide) b).elim
  let g := fun v => if v = x then some d else f v
  have ch : Change f g x := fun v n => by simp [g,n]
  have val : g x = some d := by simp [g]
  obtain ⟨_,_,q,j,c,t,_,no⟩ := advance H h m (fun q => (good q g ch val).1)
    ch (by simp [val]) (by rw [val]; exact Ne.symm ne)
  exact no ((good q g ch val).2 (wall_iff.mpr ⟨j,c,t⟩))

/-- The failing branch can keep the same high permutation. -/
theorem sameVetoCommon (H : Minimum B f) (K : Minimum B g)
    (ch : Change f g y)
    (before : ¬Accept B f q x d) (after : ¬Accept B g q x d) :
    ¬SplitAt B f g q := by
  intro u
  obtain ⟨t,rfl⟩ := u.contact H.live ch
  obtain ⟨s,rfl⟩ : Meets B q x :=
    Classical.byContradiction fun miss => before (away H.live miss d)
  obtain ⟨π,p⟩ := H.live q
  obtain ⟨σ,o⟩ := K.live q
  have rev : Change g f (B q t) := fun w n => (ch w n).symm
  have fa : f (B q t) = some (σ t.1) := Classical.byContradiction fun v =>
    u ⟨σ,still H.simple o rev v,o⟩
  have gb : g (B q t) = some (π t.1) := Classical.byContradiction fun v =>
    u ⟨π,p,still H.simple p ch v⟩
  have D := barsOfSplit u H.simple ch fa gb K.live p
  have pair : π s.1 = σ t.1 ∨ π s.1 = π t.1 := by
    by_contra! n
    obtain ⟨j,ja⟩ := Finite.surjective_of_injective p.1 (σ t.1)
    have jt : j ≠ t.1 := fun h => D.ne (ja.symm.trans (congrArg π h))
    have fixed := acrossFixed u H.simple ch gb o (samePair u H.simple ch fa gb p o ja)
    have pin := u.fixed H.simple ch gb
    have move := thirdMoves (t := (j,false)) p pin fixed (Ne.symm jt)
      (show s.1 ≠ t.1 from fun h => n.2 (congrArg π h))
      (fun h => n.1 ((congrArg π h).trans ja))
    obtain ⟨ma,mb⟩ := D.both _ n.1 n.2
    apply before
    rcases twoEntries (w := fun e => f (B q (s.1,e))) D.ne ma mb s.2 with v|v
    · exact supportFree (s := (j,false)) H.simple H.live p fixed move (by simpa [ja]) d
    exact supportFree H.simple H.live p pin move v d
  have E := D.retain ch (.inr rfl) H.simple
  have pa := vetoPin H.simple p before (fun ⟨_,_,h⟩ => D.noNear H.simple pair h)
  have pb := vetoPin K.simple (kempeLocal u H.simple ch fa gb K.live p) after
    (fun ⟨_,_,h⟩ => E.noNear H.simple pair h)
  have eq := pa.trans pb.symm
  rcases pair with e|e <;> simp [e,D.ne,Ne.symm D.ne] at eq

/-- At the first lost link the very same veto is still in force.
Some other support works on both sides. -/
def Forked (B : Net W Q) (f g : State W) (n : ℕ) (y : W) :=
  ∃ j < n, ∃ q u v w d, Route B f false j u ∧ Route B g false j u ∧
    Meets B q y ∧ ¬SplitAt B f g q ∧ u ≠ y ∧ v ≠ y ∧ w ≠ v ∧ w ≠ y ∧
    ¬Accept B f q u d ∧ ¬Accept B g q u d ∧
    Link B f q u v ∧ ¬Link B g q u v ∧ Link B f q u w ∧ Link B g q u w ∧
    ¬Ready B f v ∧ ¬Ready B f w ∧ ¬Ready B g w

theorem carry (H : Minimum B f) (K : Minimum B g) (ch : Change f g y)
    (diff : g y ≠ f y) (one : AtMostOne B f g) (same : walls B g = walls B f)
    (go : Ready B f y) (nr : ¬Root B f y)
    (short : ∀ h, h = f ∨ h = g → ∀ j ≤ n, ∀ u, Route B h false j u → ¬Ready B h u)
    (ok : ¬Forked B f g n y)
    {j : ℕ} (path : Route B f false j x) (le : j ≤ n) :
    Route B g false j x ∧ ∃ r, Meets B r x ∧ Free B f r x ∧ Free B g r x := by
  induction path with
  | start x root =>
    rcases root.1 with val|⟨l,i,c,t,m⟩
    · exact (root.2.resolve_left (by decide) val).elim
    have kept : Solid B g l i c := fun w mw =>
      (ch w (fun e => nr (.inr ⟨l,i,c,t,e ▸ mw⟩))).trans (t w mw)
    exact ⟨.start x ⟨.inr ⟨l,i,c,kept,m⟩,.inr (by simp [kept x m])⟩,l,incident m,
      safeSolid H.simple H.live t m,safeSolid K.simple K.live kept m⟩
  | @step k q u v pre e ih =>
    obtain ⟨new,r,hit,free,free'⟩ := ih (by omega)
    have oldStop := short f (.inl rfl) k (by omega) u pre
    have newStop := short g (.inr rfl) k (by omega) u new
    have uy : u ≠ y := by rintro rfl; contradiction
    have vy : v ≠ y := by rintro rfl; exact short f (.inl rfl) _ le _ (.step pre e) go
    obtain ⟨a,val⟩ := pre.occupied
    obtain ⟨d,was,now⟩ := stableBan H K ch diff one val uy oldStop newStop hit free free' e.ban
    have kept : Link B g q u v := by
      by_contra lost
      have touch : Meets B q y := Classical.byContradiction fun miss =>
        lost (e.keep (funext fun s => (ch _ (fun h => miss ⟨s,h⟩)).symm))
      have nw : ¬Wall (view B g q) := by
        intro wall
        have m : q ∈ walls B g := mem_filter.mpr ⟨mem_univ _,wall⟩
        rw [same] at m
        exact e.outside (mem_filter.mp m).2
      obtain ⟨w,old,fresh⟩ := commonSupport H.simple H.live K.live ch diff uy
        e.outside nw was now
      have stop := short f (.inl rfl) _ le w (.step pre old)
      exact ok ⟨k,by omega,q,u,v,w,d,pre,new,touch,sameVetoCommon H K ch was now,uy,vy,by rintro rfl; contradiction,
        by rintro rfl; contradiction,was,now,e,lost,old,fresh,
        short f (.inl rfl) _ le _ (.step pre e),stop,short g (.inr rfl) _ le _ (.step new fresh)⟩
    exact ⟨.step new kept,q,e.hit,e.free,kept.free⟩

/-- Every trapped minimum has a shortest-route exchange.
The terminal objection disappears. At an earlier branch a veto
and a common support survive but a different support drops out. -/
theorem kempeObstruction (H : Minimum B f) :
    ∃ h, ReflTransGen (Low B 1) f h ∧ Minimum B h ∧
      holes h = holes f ∧ walls B h = walls B f ∧
      ∃ n x q y g, Route B h false n x ∧ Link B h q x y ∧ Ready B h y ∧
        Minimum B g ∧ Change h g y ∧ g y ≠ h y ∧ AtMostOne B h g ∧
        walls B g = walls B h ∧ Low B 1 h g ∧ Free B g q x ∧ Forked B h g n y := by
  let P := fun n => ∃ h, ReflTransGen (Low B 1) f h ∧ Minimum B h ∧
      holes h = holes f ∧ walls B h = walls B f ∧
      ∃ y, Route B h false n y ∧ Ready B h y
  have ex : ∃ n, P n := by
    obtain ⟨y,m⟩ := card_pos.mp (show 0 < #(loose B f false) by
      have := looseRows H false
      have many : 2 ≤ #(walls B f) := (twoWalls H.toSearch).trans
        (card_le_card (filter_subset_filter _ (subset_univ _)))
      omega)
    obtain ⟨⟨n,t⟩,few⟩ := (mem_filter.mp m).2
    obtain ⟨_,val⟩ := t.occupied
    exact ⟨n,f,.refl,H,rfl,rfl,y,t,readyOfFew H val few⟩
  obtain ⟨d,p,minimal⟩ : ∃ d, P d ∧ ∀ k < d, ¬P k :=
    ⟨Nat.find ex,Nat.find_spec ex,fun _ l => Nat.find_min ex l⟩
  obtain ⟨h,path,K,blank,same,y,t,go⟩ := p
  cases t with
  | start y root => exact (seedStop K root go).elim
  | @step n q x _ pre e =>
    obtain ⟨g,J,ch,diff,one,eq,saved,move⟩ := shortExchange K e go
    have short (a) (ha : a = h ∨ a = g) (j) (l : j ≤ n) (v) (r : Route B a false j v) :
        ¬Ready B a v := by
      intro low
      apply minimal j (by omega)
      rcases ha with rfl|rfl
      · exact ⟨_,path,K,blank,same,v,r,low⟩
      exact ⟨_,path.tail move,J,saved.trans blank,eq.trans same,v,r,low⟩
    have free := e.lift g ch diff
    refine ⟨h,path,K,blank,same,n,x,q,y,g,pre,e,go,J,ch,diff,one,eq,move,free,?_⟩
    by_contra no
    obtain ⟨new,r,hit,v,w⟩ := carry K J ch diff one eq go (e.notRoot K) short no pre le_rfl
    obtain ⟨_,val⟩ := pre.occupied
    obtain ⟨b,_,bad⟩ := stableBan K J ch diff one val e.diff
      (short _ (.inl rfl) _ le_rfl _ pre) (short _ (.inr rfl) _ le_rfl _ new) hit v w e.ban
    exact bad (free b)


/-- The short exchange preserves every outside veto of every wall
panel, including panels not used to select the route. -/
theorem panelStable (H : Minimum B f) (K : Minimum B g)
    (ch : Change f g y) (diff : g y ≠ f y) (nr : ¬Root B f y)
    (one : AtMostOne B f g)
    {i : C} (wall : Solid B f r i a) (m : x ∈ panel B r i)
    (qr : q ≠ r) (hit : Meets B q x) :
    ¬SplitAt B f g q ∧ ∃ d, ¬Accept B f q x d ∧ ¬Accept B g q x d := by
  have new : Solid B g r i a := fun v mv =>
    (ch v (fun e => nr (.inr ⟨r,i,a,wall,e ▸ mv⟩))).trans (wall v mv)
  have seed (h : State W) (t : Solid B h r i a) : Seed B h false x :=
    ⟨.inr ⟨r,i,a,t,m⟩,.inr (by simp [t x m])⟩
  have xy : x ≠ y := by rintro rfl; exact nr (seed f wall).1
  obtain ⟨d,v,w⟩ := stableBan H K ch diff one (wall _ m) xy (seedStop H (seed f wall))
    (seedStop K (seed g new)) (incident m) (safeSolid H.simple H.live wall m)
    (safeSolid K.simple K.live new m) (outsideWall H wall m qr hit)
  exact ⟨sameVetoCommon H K ch v w,d,v,w⟩

end Reopen.Door
