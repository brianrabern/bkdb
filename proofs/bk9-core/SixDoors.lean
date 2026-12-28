import Slides

/-! One blank low and four independent constraints. A move fills
the blank with the color blocked by the constraint, and transfers
the blank to another low. Normalized hypotheses in docs/SIX_DOORS.md. -/
namespace SixDoors
open Finset Relation
abbrev Color := Fin 4
variable {V Q : Type*} [DecidableEq V]

structure Board (V Q : Type*) [DecidableEq V] where
  palette : V → Finset Color
  avail : ∀ i, (palette i).Nonempty
  live : V → (V → Color) → Prop
  atRow : V → Q → Prop
  block : V → Q → (V → Color) → Color
  arc : V → Q → V → Prop
  can : V → Q → V → Prop
  start : ∀ i, ∃ f, live i f
  full : ∀ {i f}, live i f → ∀ b ∈ palette i, ∃ q, atRow i q ∧ block i q f = b
  diff : ∀ {i f q p}, live i f → atRow i q → atRow i p →
    block i q f = block i p f → q = p
  valid : ∀ {i q j}, arc i q j → can i q j
  ends : ∀ {i q j}, can i q j → atRow i q ∧ atRow j q ∧ i ≠ j
  move : ∀ {i q j f}, can i q j → live i f →
    live j (Function.update f i (block i q f)) ∧
    block j q (Function.update f i (block i q f)) = f j

variable (B : Board V Q)
def Closed (S : Finset V) := ∀ i ∈ S, ∀ q j, B.arc i q j → j ∈ S
def Sink (S : Finset V) := S.Nonempty ∧ Closed B S ∧
  ∀ T ⊆ S, T.Nonempty → Closed B T → S ⊆ T

theorem sink [Fintype V] [Nonempty V] : ∃ S, Sink B S := by
  classical
  let F := univ.powerset.filter fun S => S.Nonempty ∧ Closed B S
  have all : univ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    univ_nonempty,fun _ _ _ _ _ => mem_univ _⟩
  obtain ⟨S,m,best⟩ := exists_min_image F card ⟨_,all⟩
  obtain ⟨_,n,h⟩ := mem_filter.mp m
  refine ⟨S,n,h,fun T sub ne ok => ?_⟩
  exact (eq_of_subset_of_card_le sub (best T (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),ne,ok⟩))).symm.subset

def Step (U : Set V) (i j : V) := (∃ q, B.arc i q j) ∧ j ∈ U

/-- Slide on directed arcs, preserving the readings outside U. -/
theorem walk {U : Set V} {i j : V} {f} (h : B.live i f) (m : i ∈ U)
    (p : ReflTransGen (Step B U) i j) : ∃ g, B.live j g ∧ ∀ v ∉ U, g v = f v := by
  induction p with
  | refl => exact ⟨f,h,fun _ _ => rfl⟩
  | @tail a b prev e ih =>
    obtain ⟨g,hg,fix⟩ := ih
    obtain ⟨⟨q,l⟩,_⟩ := e
    have ma : a ∈ U := by
      cases prev with
      | refl => exact m
      | tail _ h => exact h.2
    refine ⟨_,(B.move (B.valid l) hg).1,?_⟩
    intro v n
    rw [Function.update_of_ne (show v ≠ a by rintro rfl; contradiction),fix _ n]

/-- Two disjoint sets X and Y of contacts at q. Every blank in X
can be sent through q to any member of Y. Once it comes back to X,
the other protected readings force the original value at the exit y. -/
structure Barrier (q : Q) (X Y : Set V) : Prop where
  dis : ∀ i ∈ X, i ∉ Y
  cross : ∀ i ∈ X, ∀ j ∈ Y, B.can i q j
  stay : ∀ j ∈ Y, ∀ t, B.arc j q t → t ∈ Y
  force : ∀ i ∈ X, ∀ j ∈ Y, ∀ f g, B.live i f → B.live i g →
    (∀ v ∈ X ∪ Y, v ≠ i → v ≠ j → g v = f v) → g j = f j

/-- The two sets cannot both meet a sink. -/
theorem separate {q : Q} {X Y : Set V} (wall : Barrier B q X Y)
    {S : Finset V} (sinkS : Sink B S) {y : V} (my : y ∈ S) (yy : y ∈ Y) :
    ∀ x ∈ S, x ∉ X := by
  classical
  let U : Set V := (X ∪ Y)ᶜ
  let reach := fun v => ∃ j ∈ Y, ∃ t, ∃ p : Q, B.arc j p t ∧ t ∈ U ∧
    ReflTransGen (Step B U) t v
  let D := S.filter fun v => v ∈ Y ∨ reach v
  have ne : D.Nonempty := ⟨y,mem_filter.mpr ⟨my,.inl yy⟩⟩
  have inside (v) (h : reach v) : v ∈ U := by
    obtain ⟨_,_,_,_,_,m,path⟩ := h
    cases path with
    | refl => exact m
    | tail _ e => exact e.2
  have cl : Closed B D := by
    intro v mv a x e
    obtain ⟨ms,hv⟩ := mem_filter.mp mv
    refine mem_filter.mpr ⟨sinkS.2.1 _ ms _ _ e,?_⟩
    by_cases yx : x ∈ Y
    · exact .inl yx
    by_cases xx : x ∈ X
    · exfalso
      have path : ∃ j ∈ Y, ∃ t p, B.arc j p t ∧ p ≠ q ∧
          ReflTransGen (Step B (insert x U)) t x ∧ t ∈ insert x U := by
        rcases hv with m|r
        · exact ⟨v,m,x,a,e,fun eq => yx (wall.stay v m x (eq ▸ e)),.refl,Set.mem_insert _ _⟩
        obtain ⟨j,m,t,p,f,mt,rt⟩ := r
        have nq : p ≠ q := fun eq => mt (.inr (wall.stay j m t (eq ▸ f)))
        have path' : ReflTransGen (Step B (insert x U)) t v :=
          ReflTransGen.mono (fun _ _ h => ⟨h.1,Set.mem_insert_of_mem _ h.2⟩) _ _ rt
        exact ⟨j,m,t,p,f,nq,path'.tail ⟨⟨a,e⟩,Set.mem_insert _ _⟩,Set.mem_insert_of_mem _ mt⟩
      obtain ⟨j,m,t,p,f,nq,rt,mt⟩ := path
      obtain ⟨c,hc⟩ := B.start x
      have jump := wall.cross x xx j m
      obtain ⟨hj,back⟩ := B.move jump hc
      have next := B.valid f
      obtain ⟨g,hg,fix⟩ := walk B (B.move next hj).1 mt rt
      have same := wall.force x xx j m c g hc hg (by
        intro b mb bx bj
        have out : b ∉ insert x U := by
          intro h
          exact (Set.mem_insert_iff.mp h).elim bx (fun u => u mb)
        rw [fix b out,Function.update_of_ne bj,Function.update_of_ne bx])
      have out : j ∉ insert x U := by
        intro h
        exact (Set.mem_insert_iff.mp h).elim (B.ends jump).2.2.symm (fun u => u (.inr m))
      rw [fix j out,Function.update_self] at same
      exact nq (B.diff hj (B.ends next).1 (B.ends jump).2.1 (same.trans back.symm))
    have mx : x ∈ U := fun h => h.elim xx yx
    right
    rcases hv with m|r
    · exact ⟨v,m,x,a,e,mx,.refl⟩
    obtain ⟨j,m,t,p,f,mt,rt⟩ := r
    exact ⟨j,m,t,p,f,mt,rt.tail ⟨⟨a,e⟩,mx⟩⟩
  intro x hx m
  have hit := sinkS.2.2 D (filter_subset _ _) ne cl hx
  exact (mem_filter.mp hit).2.elim (wall.dis x m) (fun r => inside x r (.inl m))

/-- At an ordinary four-clique, T comprises its singly used ports'
rows. All of them other than the blank have its blocked color. -/
structure Singles (q : Q) (T : Set V) : Prop where
  two : ∃ a ∈ T, ∃ b ∈ T, a ≠ b
  touches : ∀ i ∈ T, B.atRow i q
  arcs : ∀ i, B.atRow i q → ∀ j, B.arc i q j ↔ j ∈ T ∧ i ≠ j
  same : ∀ i, B.atRow i q → ∀ f, B.live i f → ∀ j ∈ T, i ≠ j → f j = B.block i q f
  guard : ∀ i ∈ T, (∃ a ∈ T, ∃ b ∈ T, i ≠ a ∧ i ≠ b ∧ a ≠ b) ∨
    ∃ a b, B.atRow a q ∧ a ∉ T ∧ B.atRow b q ∧ b ∉ T ∧
      ∀ f, B.live i f → B.block i q f = f a ∨ B.block i q f = f b

/-- At a 2,2,2,0 clique take the pair containing the blank as X.
Both other pairs must read the same two distinct colors. -/
def Pairs (q : Q) := ∀ i, B.atRow i q → ∃ j, B.arc i q j ∧ B.arc j q i ∧
  ∃ Y : Set V, Barrier B q {i,j} Y ∧ ∃ a ∈ Y, ∃ b ∈ Y,
    ∀ f, B.live i f → B.block i q f = f a ∨ B.block i q f = f b

def Six := ∀ q, (∃ T, Singles B q T) ∨ Pairs B q

theorem core {S : Finset V} (s : Sink B S) {q T} (one : Singles B q T)
    {i} (mi : i ∈ S) (touch : B.atRow i q) : i ∈ T := by
  by_contra miss
  have wall : Barrier B q {i} T := by
    refine ⟨by simpa using miss,?_,?_,?_⟩
    · rintro a (rfl : a = i) j mj
      exact B.valid ((one.arcs _ touch _).mpr ⟨mj,fun e => miss (e.symm ▸ mj)⟩)
    · exact fun j mj t arc => ((one.arcs j (one.touches j mj) t).mp arc).1
    rintro a (rfl : a = i) j mj f g hf hg fix
    obtain ⟨u,mu,v,mv,ne⟩ := one.two
    have ex : ∃ z ∈ T, z ≠ j := by
      by_cases eq : u = j
      · exact ⟨v,mv,eq ▸ ne.symm⟩
      exact ⟨u,mu,eq⟩
    obtain ⟨z,mz,nz⟩ := ex
    have az : a ≠ z := fun e => miss (e.symm ▸ mz)
    have aj : a ≠ j := fun e => miss (e.symm ▸ mj)
    rw [one.same a touch g hg j mj aj,one.same a touch f hf j mj aj,
      ← one.same a touch g hg z mz az,← one.same a touch f hf z mz az]
    exact fix z (.inr mz) az.symm nz
  obtain ⟨y,my,_⟩ := one.two
  have edge := (one.arcs i touch y).mpr ⟨my,fun e => miss (e.symm ▸ my)⟩
  exact separate B wall s (s.2.1 _ mi _ _ edge) my i mi rfl

/-- Internal moves are reversible, and the blocked color is either
copied on at least two other rows or confined to a fixed outside pair. -/
theorem local_rule (six : Six B) {S : Finset V} (s : Sink B S) {i q}
    (mi : i ∈ S) (touch : B.atRow i q) :
    (∃ j, B.arc i q j ∧ B.arc j q i) ∧
    ((∃ a b, a ≠ b ∧ B.arc a q i ∧ B.arc b q i ∧
        ∀ f, B.live i f → f a = B.block i q f ∧ f b = B.block i q f) ∨
      ∃ a b, a ∉ S ∧ b ∉ S ∧ ∀ f, B.live i f →
        B.block i q f = f a ∨ B.block i q f = f b) := by
  rcases six q with ⟨T,h⟩|p
  · have it := core B s h mi touch
    have rev (a) (ma : a ∈ T) (ia : i ≠ a) : B.arc a q i :=
      (h.arcs a (h.touches a ma) _).mpr ⟨it,ia.symm⟩
    constructor
    · obtain ⟨a,ma,b,mb,n⟩ := h.two
      by_cases e : i = a
      · subst a
        exact ⟨b,(h.arcs _ touch b).mpr ⟨mb,n⟩,rev _ mb n⟩
      exact ⟨a,(h.arcs _ touch a).mpr ⟨ma,e⟩,rev _ ma e⟩
    rcases h.guard _ it with ⟨a,ma,b,mb,ia,ib,n⟩|⟨a,b,ha,na,hb,nb,g⟩
    · exact .inl ⟨a,b,n,rev _ ma ia,rev _ mb ib,fun f hf =>
        ⟨h.same _ touch f hf a ma ia,h.same _ touch f hf b mb ib⟩⟩
    exact .inr ⟨a,b,fun m => na (core B s h m ha),fun m => nb (core B s h m hb),g⟩
  obtain ⟨j,e,r,Y,wall,a,ma,b,mb,g⟩ := p i touch
  exact ⟨⟨j,e,r⟩,.inr ⟨a,b,fun m => separate B wall s m ma i mi (by simp),
    fun m => separate B wall s m mb i mi (by simp),g⟩⟩

def links : SimpleGraph V where
  Adj i j := ∃ q, B.arc i q j ∧ B.arc j q i
  symm := by constructor; rintro i j ⟨q,a,b⟩; exact ⟨q,b,a⟩
  loopless := ⟨by rintro i ⟨q,a,_⟩; exact (B.ends (B.valid a)).2.2 rfl⟩

/-- Route an arbitrary color through i, stopping on the first approach
that allows a return via q. No outside value, and at most one of q's
incoming neighbors, can have changed when the blank comes back. -/
theorem route {S : Finset V} (s : Sink B S) (six : Six B) {i : V} {q : Q}
    (hi : i ∈ S) (touch : B.atRow i q)
    (join : ∀ w ∈ S, (links B).Adj i w → ∀ y ∈ S, (links B).Adj i y →
      Blank.Route (links B) (Blank.Away S i) w y) {f} (hf : B.live i f) (t : Color) (mt : t ∈ B.palette i) :
    ∃ g, B.live i g ∧ B.block i q g = t ∧ (∀ v ∉ S, g v = f v) ∧
      ∃ j, ∀ v, B.arc v q i → v ≠ j → g v = f v := by
  obtain ⟨p,tp,e⟩ := B.full hf t mt
  obtain ⟨w,iw,wi⟩ := (local_rule B six s hi tp).1
  obtain ⟨y,iy,yi⟩ := (local_rule B six s hi touch).1
  have mw := s.2.1 i hi p w iw
  have path := join w mw ⟨p,iw,wi⟩ y (s.2.1 i hi q y iy) ⟨q,iy,yi⟩
  let F := fun j => ∃ d, B.live j d ∧ d i = t ∧ (∀ v ∉ S, d v = f v) ∧
    ∀ v, B.arc v q i → d v = f v
  have init : F w := by
    refine ⟨_,(B.move (B.valid iw) hf).1,by rw [Function.update_self,e],?_,?_⟩
    · intro v n
      exact Function.update_of_ne (show v ≠ i by rintro rfl; contradiction) _ _
    exact fun v a => Function.update_of_ne (B.ends (B.valid a)).2.2 _ _
  have go (j) (r : Blank.Route (links B) (Blank.Away S i) w j) :
      (F j ∧ j ∈ S) ∨ ∃ a ∈ S, F a ∧ B.arc a q i := by
    induction r with
    | refl => exact .inl ⟨init,mw⟩
    | @tail a b prev edge ih =>
      rcases ih with ⟨fa,ma⟩|done
      · by_cases ret : B.arc a q i
        · exact .inr ⟨a,ma,fa,ret⟩
        obtain ⟨l,ab,_⟩ := edge.1
        obtain ⟨d,hd,di,fix,rest⟩ := fa
        have ai : a ≠ i := by
          -- The path starts away from i and remains there.
          exact (Blank.endpoint prev (show w ∈ Blank.Away S i from
            ⟨mw,(B.ends (B.valid wi)).2.2⟩)).2
        refine .inl ⟨⟨_,(B.move (B.valid ab) hd).1,?_,?_,?_⟩,edge.2.1⟩
        · rw [Function.update_of_ne ai.symm,di]
        · intro v n
          rw [Function.update_of_ne (show v ≠ a by rintro rfl; contradiction),fix _ n]
        intro v l
        rw [Function.update_of_ne (show v ≠ a by rintro rfl; contradiction),rest _ l]
      exact .inr done
  obtain ⟨j,mj,⟨d,hd,di,fix,rest⟩,ret⟩ :
      ∃ a ∈ S, F a ∧ B.arc a q i :=
    (go _ path).elim (fun a => ⟨y,a.2,a.1,yi⟩) id
  obtain ⟨hg,eq⟩ := B.move (B.valid ret) hd
  refine ⟨_,hg,eq.trans di,?_,j,?_⟩
  · intro v n
    rw [Function.update_of_ne (show v ≠ j by rintro rfl; contradiction),fix _ n]
  intro v a n
  rw [Function.update_of_ne n,rest _ a]

/-- Every connected set of reversible moves contains at most one
row with fewer than three available colors. -/
def SparseShort (B : Board V Q) : Prop :=
  ∀ r i, (B.palette r).card < 3 → (B.palette i).card < 3 →
    Blank.Route (links B) Set.univ r i → i = r

theorem impossible [Fintype V] [Nonempty V] (six : Six B) (few : SparseShort B) : False := by
  obtain ⟨S,s⟩ := sink B
  obtain ⟨r,mr,least⟩ := exists_min_image S (fun a => (B.palette a).card) s.1
  obtain ⟨_,h⟩ := B.start r
  obtain ⟨d,md⟩ := B.avail r
  obtain ⟨p,tp,_⟩ := B.full h d md
  obtain ⟨w,rw,wr⟩ := (local_rule B six s mr tp).1
  obtain ⟨i,hi,ir,path,join⟩ := Blank.pivot (G := links B) mr ⟨w,s.2.1 _ mr _ _ rw,p,rw,wr⟩
  have large : 3 ≤ (B.palette i).card := by
    by_contra! small
    apply ir
    apply few r i ((least _ hi).trans_lt small) small
    exact Relation.ReflTransGen.mono (fun _ _ e => ⟨e.1,Set.mem_univ _⟩) _ _ path
  obtain ⟨f,hf⟩ := B.start i
  obtain ⟨z,mz⟩ := B.avail i
  obtain ⟨q,tq,zero⟩ := B.full hf z mz
  have send := route B s six hi tq join hf
  rcases (local_rule B six s hi tq).2 with ⟨a,b,ne,ai,bi,force⟩|⟨a,b,na,nb,force⟩
  · obtain ⟨t,mt,nt⟩ := exists_mem_notMem_of_card_lt_card
      (show ({z} : Finset Color).card < (B.palette i).card by rw [card_singleton]; omega)
    obtain ⟨g,hg,one,_,j,fix⟩ := send t mt
    have eq : B.block i q g = B.block i q f := by
      by_cases e : a = j
      · subst j
        rw [← (force g hg).2,← (force f hf).2,fix b bi ne.symm]
      rw [← (force g hg).1,← (force f hf).1,fix a ai e]
    exact nt (mem_singleton.mpr (one.symm.trans (eq.trans zero)))
  obtain ⟨t,mt,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({f a,f b} : Finset Color).card < (B.palette i).card by
      have le := card_insert_le (f a) ({f b} : Finset Color)
      rw [card_singleton] at le
      omega)
  obtain ⟨g,hg,e,fix,_⟩ := send t mt
  have eq := force g hg
  rw [fix a na,fix b nb,e] at eq
  exact n (by simpa using eq)

#print axioms separate
#print axioms route
#print axioms impossible
end SixDoors
