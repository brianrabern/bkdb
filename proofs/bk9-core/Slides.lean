import Blank

/-! A sliding puzzle version of Brooks. The labels away from the blank
need not be a proper coloring for the rigidity theorem. -/
namespace Blank
open SimpleGraph Finset Relation
variable {V : Type*} {G : SimpleGraph V} {H : Finset V} {k : ℕ}
  {x y z v u r : V} {c : V → Fin k}

abbrev Route (G : SimpleGraph V) (A : Set V) :=
  ReflTransGen (fun a b => G.Adj a b ∧ b ∈ A)

def Away (H : Finset V) (x : V) : Set V := {a | a ∈ H ∧ a ≠ x}

theorem endpoint {A : Set V} (p : Route G A x y) (m : x ∈ A) : y ∈ A := by
  cases p with
  | refl => exact m
  | tail _ h => exact h.2

theorem back {A : Set V} (p : Route G A x y) (m : x ∈ A) : Route G A y x := by
  induction p with
  | refl => exact .refl
  | tail q e h => exact h.head ⟨e.1.symm,endpoint q m⟩

variable [DecidableEq V] [DecidableRel G.Adj]

/- Choose a reachable blank x whose neighbors can communicate off x.
Maximize what is still reachable from the starting point r upon deletion
of x. An unseen neighbor would be a better deletion. -/
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem pivot (hr : r ∈ H) (ne : ∃ a ∈ H, G.Adj r a) :
    ∃ x ∈ H, Route G ↑H r x ∧
      ∀ w ∈ H, G.Adj x w → ∀ y ∈ H, G.Adj x y → Route G (Away H x) w y := by
  classical
  let A := H.filter fun x => x ≠ r ∧ Route G ↑H r x
  let B := fun x => H.filter fun y => Route G (Away H x) r y
  obtain ⟨a,m,e⟩ := ne
  obtain ⟨x,hx,best⟩ := exists_max_image A (fun x => (B x).card)
    ⟨a,mem_filter.mpr ⟨m,e.ne.symm,.single ⟨e,m⟩⟩⟩
  obtain ⟨mx,xr,p⟩ := mem_filter.mp hx
  have root : r ∈ Away H x := ⟨hr,xr.symm⟩
  have see (w) (mw : w ∈ H) (ew : G.Adj x w) : Route G (Away H x) r w := by
    by_contra miss
    have wr : w ≠ r := by rintro rfl; exact miss .refl
    have sub (t) (q : Route G (Away H x) r t) : Route G (Away H w) r t := by
      induction q with
      | refl => exact .refl
      | @tail i j path edge ih =>
        have jw : j ≠ w := by rintro rfl; exact miss (path.tail edge)
        exact ih.tail ⟨edge.1,edge.2.1,jw⟩
    have inc : B x ⊆ B w := by
      intro t mt
      obtain ⟨n,q⟩ := mem_filter.mp mt
      exact mem_filter.mpr ⟨n,sub t q⟩
    have cross (t) (q : Route G ↑H r t) :
        Route G (Away H x) r t ∨ Route G (Away H w) r x := by
      induction q with
      | refl => exact .inl .refl
      | @tail i j path edge ih =>
        rcases ih with h|h
        · by_cases eq : j = x
          · subst j
            exact .inr ((sub _ h).tail ⟨edge.1,mx,ew.ne⟩)
          exact .inl (h.tail ⟨edge.1,edge.2,eq⟩)
        exact .inr h
    have out : x ∉ B x := fun m => (endpoint (mem_filter.mp m).2 root).2 rfl
    have seen : x ∈ B w := mem_filter.mpr ⟨mx,(cross _ p).resolve_left
      (fun q => (endpoint q root).2 rfl)⟩
    exact (best w (mem_filter.mpr ⟨mw,wr,p.tail ⟨ew,mw⟩⟩)).not_gt
      (card_lt_card ⟨inc,fun s => out (s seen)⟩)
  exact ⟨x,mx,p,fun w mw ew y my ey => (back (see w mw ew) root).trans (see y my ey)⟩

variable {Live : V → (V → Fin k) → Prop} (T : Trap G H Live)
include T

/-- Bring label c w through x, walk to a neighbor y avoiding S, and
return to x. This replaces y's label without touching S. -/
theorem deliver (hx : x ∈ H) (h : Live x c) {w : V} (mw : w ∈ H) (xw : G.Adj x w)
    (S : Set V) (off : x ∉ S) (start : w ∉ S)
    (p : Route G (Away H x \ S) w y) (xy : G.Adj x y) :
    ∃ d, Live x d ∧ d y = c w ∧ ∀ i ∈ S, d i = c i := by
  have m : w ∈ Away H x \ S := ⟨⟨mw,xw.ne.symm⟩,start⟩
  have my := endpoint p m
  obtain ⟨f,hf,fix⟩ := walk T (S := Away H x \ S) (fun _ a => a.1.1) (T.move h hx mw xw) m p
  refine ⟨_,T.move hf my.1.1 hx xy.symm,?_,?_⟩
  · rw [Function.update_self,fix x (fun n => n.1.2 rfl),Function.update_self]
  intro i mi
  rw [Function.update_of_ne (show i ≠ y by rintro rfl; exact my.2 mi),
    fix i (fun n => n.2 mi),Function.update_of_ne (show i ≠ x by rintro rfl; contradiction)]

/-- Two adjacent occupied positions cannot agree just ahead of the blank,
even in a puzzle with no properness requirement. -/
theorem ahead (hx : x ∈ H) (h : Live x c) (hy : y ∈ H) (xy : G.Adj x y)
    (mv : v ∈ outside G H x) (yv : G.Adj y v) : c y ≠ c v := by
  have a := T.move h hx hy xy
  have m := (T.full hy a).2.1 (mem_filter.mpr ⟨hx,xy.symm⟩) (mem_filter.mpr ⟨mv.1,yv⟩)
  rw [Function.update_self,Function.update_of_ne mv.2.1] at m
  exact fun e => mv.2.1 (m e).symm

/-- At a noncut blank all exterior contacts are impossible using only slides. -/
theorem slide_sealed (three : 3 ≤ k) (hx : x ∈ H) (h : Live x c)
    (joined : ∀ w ∈ H, G.Adj x w → ∀ a ∈ H, G.Adj x a → Route G (Away H x) w a)
    (hy : y ∈ H) (xy : G.Adj x y) (mv : v ∈ outside G H x) (yv : G.Adj y v) :
    False := by
  classical
  let S : Set V := {i | Via G H x v i}
  have vs : v ∈ S := ReflTransGen.refl
  have out (i) (m : i ∈ S) : i ∈ outside G H x := via_end m mv
  have off : x ∉ S := fun e => (out x e).2.1 rfl
  let Door := fun a => a ∈ H ∧ G.Adj x a ∧ ∃ i ∈ S, G.Adj a i
  have send (t : Fin k) : ∃ a, Door a ∧ ∃ d, Live x d ∧ d a = t ∧ ∀ i ∈ S, d i = c i := by
    obtain ⟨w,mw,cw⟩ := mem_image.mp (show t ∈ (N G H x).image c by
      rw [(T.full hx h).2.2]; exact mem_univ _)
    obtain ⟨hw,xw⟩ := mem_filter.mp mw
    have ns : w ∉ S := fun m => (out w m).2.2 xw
    have start : w ∈ Away H x \ S := ⟨⟨hw,xw.ne.symm⟩,ns⟩
    have route (b) (p : Route G (Away H x) w b) :
        Route G (Away H x \ S) w b ∨ ∃ a, Door a ∧ Route G (Away H x \ S) w a := by
      induction p with
      | refl => exact .inl .refl
      | @tail i j path edge ih =>
        rcases ih with q|f
        · by_cases m : j ∈ S
          · have hi := endpoint q start
            have xi : G.Adj x i := by
              by_contra no
              exact hi.2 ((show Via G H x v j from m).tail ⟨edge.1.symm,hi.1.1,hi.1.2,no⟩)
            exact .inr ⟨i,⟨hi.1.1,xi,j,m,edge.1⟩,q⟩
          exact .inl (q.tail ⟨edge.1,edge.2,m⟩)
        exact .inr f
    have ex : ∃ a, Door a ∧ Route G (Away H x \ S) w a :=
      (route y (joined w hw xw y hy xy)).elim (fun q => ⟨y,⟨hy,xy,v,vs,yv⟩,q⟩) id
    obtain ⟨a,ma,q⟩ := ex
    exact ⟨a,ma,cw ▸ deliver T hx h hw xw S off ns q ma.2.1⟩
  by_cases other : ∃ z, Door z ∧ z ≠ y
  · obtain ⟨z,⟨hz,xz,u,us,zu⟩,zy⟩ := other
    obtain ⟨t,_,nt⟩ := exists_mem_notMem_of_card_lt_card
      (show ({c v,c u} : Finset (Fin k)).card < (univ : Finset (Fin k)).card by
        rw [card_univ,Fintype.card_fin]
        have := card_insert_le (c v) ({c u} : Finset (Fin k))
        rw [card_singleton] at this
        omega)
    obtain ⟨a,⟨ha,xa,i,m,ai⟩,d,hd,dt,fix⟩ := send t
    apply nt
    by_cases e : a = y
    · subst a
      exact mem_insert_of_mem (mem_singleton.mpr (dt.symm.trans
        ((forced T hd hx hz xz hy xy zy (out u us) zu mv yv (reverse us mv)).symm.trans
          (fix u us))))
    exact mem_insert.mpr (.inl (dt.symm.trans
      ((forced T hd hx hy xy ha xa (Ne.symm e) mv yv (out i m) ai m).symm.trans (fix v vs))))
  · obtain ⟨a,ma,d,hd,dt,fix⟩ := send (c v)
    have eq : a = y := by_contra fun n => other ⟨a,ma,n⟩
    exact ahead T hx hd hy xy mv yv (eq ▸ dt.trans (fix v vs).symm)

theorem rigidity (three : 3 ≤ k) (hr : r ∈ H) (h : Live r c) :
    ∃ D, G.IsNClique (k+1) D := by
  have ne : (N G H r).Nonempty := card_pos.mp (by rw [(T.full hr h).1]; omega)
  obtain ⟨a,ma⟩ := ne
  obtain ⟨x,hx,p,joined⟩ := pivot hr ⟨a,mem_filter.mp ma⟩
  obtain ⟨d,hd,_⟩ := walk T (S := ↑H) (fun _ m => m) h hr p
  exact ⟨_,clique_of_sealed T hx hd (fun my e => slide_sealed T three hx hd joined my e)⟩

omit T in
/-- A successful play either stops at a missing label or slides a
neighbor into a full blank and continues. The blank's own slot is ignored. -/
inductive Play (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (H : Finset V) : V → (V → Fin k) → Prop
  | stop {a f} (t : Fin k) (missing : t ∉ (N G H a).image f) : Play G H a f
  | step {a b f} (here : a ∈ H) (there : b ∈ H) (edge : G.Adj a b)
      (full : (N G H a).image f = univ)
      (next : Play G H b (Function.update f a (f b))) : Play G H a f

omit T in
/-- The puzzle theorem, for arbitrary initial labels. -/
theorem play (three : 3 ≤ k) (bound : ∀ a ∈ H, (N G H a).card ≤ k)
    (free : G.CliqueFree (k+1)) (hr : r ∈ H) (c : V → Fin k) : Play G H r c := by
  by_contra stuck
  let F := fun a (f : V → Fin k) => ¬ Play G H a f
  have full {a f} (h : F a f) : (N G H a).image f = univ := by
    apply eq_univ_of_forall
    exact fun t => by_contra fun miss => h (.stop t miss)
  have closed : Trap G H F := by
    constructor
    · intro a f m h
      have size : ((N G H a).image f).card = k := by rw [full h,card_univ,Fintype.card_fin]
      have eq := le_antisymm (bound a m) (size ▸ (card_image_le (s := N G H a) (f := f)))
      exact ⟨eq,card_image_iff.mp (size.trans eq.symm),full h⟩
    · exact fun h a b e next => h (.step a b e (full h) next)
  obtain ⟨D,hD⟩ := rigidity closed three hr stuck
  exact free D hD

/-- Population of a named color on the occupied vertices. -/
def pop (S : Finset V) (f : V → Fin k) (b : Fin k) :=
  (S.filter fun i => f i = b).card

omit T [DecidableRel G.Adj] in
theorem pop_split (hx : x ∈ H) (b : Fin k) :
    pop H c b = pop (H.erase x) c b + if c x = b then 1 else 0 := by
  unfold pop
  conv => lhs; rw [← insert_erase hx, filter_insert]
  split
  · exact card_insert_of_notMem (by simp)
  · simp

omit T [DecidableRel G.Adj] in
theorem pop_erase (t b : Fin k) :
    pop (H.erase x) (Function.update c x t) b = pop (H.erase x) c b := by
  unfold pop
  congr 1
  apply filter_congr
  intro i m
  rw [Function.update_of_ne (mem_erase.mp m).1]

omit T [DecidableRel G.Adj] in
theorem pop_slide (hx : x ∈ H) (hy : y ∈ H) (ne : x ≠ y) (b : Fin k) :
    pop (H.erase y) (Function.update c x (c y)) b = pop (H.erase x) c b := by
  rw [pop_split (mem_erase.mpr ⟨ne,hx⟩), pop_erase, Function.update_self,
    erase_right_comm, ← pop_split (mem_erase.mpr ⟨ne.symm,hy⟩)]

omit T in
/-- Kostochka–Nakprasit: slides preserve every population and the
final placement increases precisely one by one. -/
theorem Play.finish (p : Play G H r c) (bound : ∀ a ∈ H, (N G H a).card ≤ k)
    (hr : r ∈ H) (h : Hole G H r c) :
    ∃ f : V → Fin k, Proper G H f ∧ ∃ t, ∀ b,
      pop H f b = pop (H.erase r) c b + if t = b then 1 else 0 := by
  induction p with
  | @stop a f t miss =>
    refine ⟨_,place h t (fun w m e eq =>
      miss (mem_image.mpr ⟨w,mem_filter.mpr ⟨m,e⟩,eq.symm⟩)),t,?_⟩
    intro b
    rw [pop_split hr,pop_erase,Function.update_self]
  | @step a b f ma mb e full _ ih =>
    have size : ((N G H a).image f).card = k := by rw [full,card_univ,Fintype.card_fin]
    have inj := card_image_iff.mp (le_antisymm card_image_le ((bound a ma).trans size.ge))
    obtain ⟨g,hg,t,eq⟩ := ih mb (pass h inj mb e)
    exact ⟨g,hg,t,fun d => (eq d).trans (by rw [pop_slide ma mb e.ne])⟩

variable [Fintype V] (three : 3 ≤ k) (bound : ∀ x, G.degree x ≤ k)
    (free : G.CliqueFree (k+1))
include three bound free

omit T in
/-- A proper coloring on an arbitrary subset can be completed with
rearrangements without shrinking any of the named color classes. -/
theorem populations (h : Proper G H c) :
    ∃ f : G.Coloring (Fin k), ∀ b, pop H c b ≤ pop univ f b := by
  have build (S : Finset V) :
      ∃ f : V → Fin k, Proper G (S ∪ H) f ∧ ∀ b, pop H c b ≤ pop (S ∪ H) f b := by
    induction S using Finset.induction_on with
    | empty => rw [empty_union]; exact ⟨c,h,fun _ => le_rfl⟩
    | @insert x S _ ih =>
      rw [insert_union]
      by_cases m : x ∈ S ∪ H
      · rwa [insert_eq_of_mem m]
      obtain ⟨f,hf,small⟩ := ih
      have cap : ∀ a ∈ insert x (S ∪ H), (N G (insert x (S ∪ H)) a).card ≤ k := by
        intro a _
        refine le_trans (card_le_card ?_) ((G.card_neighborFinset_eq_degree a).le.trans (bound a))
        exact fun v w => (G.mem_neighborFinset a v).mpr (mem_filter.mp w).2
      have start := mem_insert_self x (S ∪ H)
      obtain ⟨g,hg,t,eq⟩ := (play three cap free start f).finish cap start
        (fun a ma na b mb nb => hf a ((mem_insert.mp ma).resolve_left na)
          b ((mem_insert.mp mb).resolve_left nb))
      refine ⟨g,hg,fun b => ?_⟩
      rw [eq,erase_insert m]
      exact (small b).trans (Nat.le_add_right _ _)
  have all := build univ
  rw [show univ ∪ H = univ from Finset.ext fun i => by simp] at all
  obtain ⟨f,hf,le⟩ := all
  exact ⟨Coloring.mk f (fun {a b} => hf a (mem_univ _) b (mem_univ _)),le⟩

omit T [DecidableEq V] in
theorem brooksViaSlides : G.Colorable k := by
  classical
  let c : V → Fin k := fun _ => ⟨0,by omega⟩
  have h : Proper G ∅ c := fun _ m => (notMem_empty _ m).elim
  exact ⟨(populations three bound free h).choose⟩

omit T [DecidableEq V] in
/-- Catlin: any designated color can have a maximum independent set
as its color class. The initial independent set may move. -/
theorem catlin (t : Fin k) :
    ∃ f : G.Coloring (Fin k), G.IsMaximumIndepSet (univ.filter fun i => f i = t) := by
  classical
  obtain ⟨I,hI⟩ := G.maximumIndepSet_exists
  have h : Proper G I (fun _ => t) := by
    intro a ma b mb e
    exact (hI.isIndepSet ma mb e.ne e).elim
  obtain ⟨f,le⟩ := populations three bound free h
  refine ⟨f,?_,fun J hj => (hI.maximum J hj).trans ?_⟩
  · intro a ma b mb _ e
    exact f.valid e (((mem_filter.mp ma).2).trans (mem_filter.mp mb).2.symm)
  · simpa [pop] using le t

#print axioms brooksViaSlides
#print axioms rigidity
#print axioms play
#print axioms Play.finish
#print axioms populations
#print axioms catlin
end Blank
