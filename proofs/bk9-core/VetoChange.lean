import VetoTrail

/-! Without any restrictions on intersections, follow objections
until reaching a row we can actually recolor. -/
namespace Reopen.Door
open Finset Function Relation Joint
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g : State W} {q r : Q}
  {x y : W} {n : ℕ}

/-- With b false we start only at a wall. With b true we also start at the blank. -/
def Seed (B : Net W Q) (f : State W) (b : Bool) (x : W) :=
  Root B f x ∧ (b = true ∨ f x ≠ none)

inductive Route (B : Net W Q) (f : State W) (b : Bool) : ℕ → W → Prop where
  | start (x : W) (h : Seed B f b x) : Route B f b 0 x
  | step {n : ℕ} {q : Q} {x y : W} (pre : Route B f b n x) (e : Link B f q x y) :
      Route B f b (n+1) y

variable [Fintype W] [Fintype Q]

def Tight (B : Net W Q) (f : State W) (b : Bool) (x : W) :=
  (∃ n, Route B f b n x) ∧ 3 ≤ #(objections B f x)

noncomputable def loose (B : Net W Q) (f : State W) (b : Bool) :=
  univ.filter fun y => (∃ n, Route B f b n y) ∧ #(objections B f y) ≤ 2

variable {b : Bool}

def PlusRoot (B : Net W Q) (f : State W) (P : W → Prop) (x : W) := P x ∨ Root B f x

private theorem allowBlank (H : Minimum B f) (P : W → Prop) (h : ∀ x, Seed B f b x → P x) :
    #(univ.filter (PlusRoot B f P)) ≤ #(univ.filter P) + (if b then 0 else 1) := by
  have sub : univ.filter (PlusRoot B f P) ⊆
      (univ.filter P) ∪ (if b then ∅ else holes f) := by
    intro x m
    by_cases p : P x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,p⟩)
    have or : P x ∨ Root B f x := (mem_filter.mp m).2
    have no : ¬(b = true ∨ f x ≠ none) := fun a => p (h x ⟨or.resolve_left p,a⟩)
    push Not at no
    exact mem_union_right _ (by rw [ite_eq_right no.1]; exact mem_filter.mpr ⟨mem_univ _,no.2⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by cases b <;> simp [H.one]))

theorem firstLayer (H : Minimum B f) (b : Bool) :
    (if b then 3 else 0) + 14 * #(walls B f) ≤ #(univ.filter (Tight B f b)) := by
  have a := allowBlank H (Seed B f b) (b := b) (fun _ t => t)
  have c := allowBlank H (Tight B f b) (b := b) (fun x h => ⟨⟨0,.start x h⟩,rootDemand H h.1⟩)
  have sub : univ.filter (Root B f) ⊆ univ.filter (PlusRoot B f (Seed B f b)) :=
    fun _ m => mem_filter.mpr ⟨mem_univ _,.inr (mem_filter.mp m).2⟩
  have r := (rootBounds H).1.trans ((card_le_card sub).trans a)
  have d := tally H (Seed B f b) (PlusRoot B f (Tight B f b)) ∅
    (fun _ h => rootDemand H h.1) (fun _ h => .inr h) (by
      intro q y m
      obtain ⟨x,h,e⟩ := (mem_filter.mp m).2
      obtain ⟨_,val⟩ := e.colored
      have z := charge H h.1 e.ban e.outside val e.hit e.free e.lift
      exact ⟨e.hit,.inr ⟨.inl ⟨⟨1,.step (.start x h) e⟩,z.2.2.2⟩,z⟩⟩)
  rw [card_empty] at d
  split_ifs at * <;> omega

theorem looseCount (H : Minimum B f) (b : Bool) :
    #(univ.filter (Tight B f b)) + (if b then 2 else 0) + 10 * #(walls B f) ≤
      8 * #(loose B f b) := by
  have c := allowBlank H (Tight B f b) (b := b) (fun x h => ⟨⟨0,.start x h⟩,rootDemand H h.1⟩)
  have d := tally H (Tight B f b) (PlusRoot B f (Tight B f b)) (loose B f b)
    (fun _ m => m.2) (fun _ h => .inr h) (by
      intro q y m
      obtain ⟨x,⟨⟨n,t⟩,_⟩,e⟩ := (mem_filter.mp m).2
      have path := Route.step t e
      refine ⟨e.hit,?_⟩
      by_cases few : #(objections B f y) ≤ 2
      · exact .inl (mem_filter.mpr ⟨mem_univ _,⟨_,path⟩,few⟩)
      exact .inr ⟨.inl ⟨⟨_,path⟩,by omega⟩,e.notRoot H,e.hit,e.free,by omega⟩)
  split_ifs at * <;> omega

theorem looseRows (H : Minimum B f) (b : Bool) :
    (if b then 1 else 0) + 3 * #(walls B f) ≤ #(loose B f b) := by
  have := firstLayer H b
  have := looseCount H b
  split_ifs at * <;> omega

theorem looseMove (H : Minimum B f) (m : y ∈ loose B f b) :
    ∃ g, Minimum B g ∧ Change f g y ∧ g y ≠ f y ∧ walls B g = walls B f := by
  obtain ⟨_,few⟩ := (mem_filter.mp m).2
  cases eq : f y with
  | none => have := rootDemand H (.inl eq); omega
  | some a => simpa [eq] using prepare H eq few

theorem replacement (K : Minimum B g) (ban : ¬Free B g r x) (nw : ¬Wall (view B g r)) :
    ∃ w, Link B g r x w := by
  have le := (expansion K (fun z => z = x) r).2
  rw [ite_eq_right nw] at le
  have pos : 0 < #((tax B g r).filter fun z => z = x) :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ban⟩,rfl⟩⟩
  obtain ⟨w,m⟩ := card_pos.mp (show 0 < #(outputs B g (fun z => z = x) r) by omega)
  obtain ⟨_,rfl,h⟩ := (mem_filter.mp m).2
  exact ⟨w,h⟩

omit [Fintype W] in
/-- The options at the changed row depend only on the other entries
and which cliques are walls. -/
theorem sameObjections (ch : Change f g y) (same : walls B g = walls B f) :
    objections B g y = objections B f y := by
  ext r
  have eq : Wall (view B g r) ↔ Wall (view B f r) := by
    simpa [walls] using (show r ∈ walls B g ↔ r ∈ walls B f by rw [same])
  have change (a : State W) : Change g a y ↔ Change f a y :=
    ⟨fun p v d => (p v d).trans (ch v d),fun p v d => (p v d).trans (ch v d).symm⟩
  unfold objections
  rw [mem_filter,mem_filter]
  simp only [Free,Accept,change,eq]

/-- A previous objection survives, but one of its releases does not. -/
def Disrupted (B : Net W Q) (f g : State W) (b : Bool) (n : ℕ) (y : W) :=
  ∃ k < n, ∃ r u v, Route B f b k u ∧ Route B g b k u ∧ Meets B r y ∧
    u ≠ y ∧ v ≠ y ∧ Link B f r u v ∧ ¬Free B g r u ∧ ¬Link B g r u v ∧
    ¬Link B f r u y ∧ ¬Link B g r u y ∧
    ∃ w, w ≠ v ∧ w ≠ y ∧ Link B g r u w ∧ 3 ≤ #(objections B g w)

theorem keepRoute (H : Minimum B f) (K : Minimum B g) (m : y ∈ loose B f b)
    (ch : Change f g y) (same : walls B g = walls B f)
    (short : ∀ h, h = f ∨ h = g → ∀ j ≤ n, ∀ u, Route B h b j u → 3 ≤ #(objections B h u))
    (ok : ¬Disrupted B f g b n y)
    {j : ℕ} (t : Route B f b j x) (le : j ≤ n) :
    Route B g b j x ∧ ∀ q, Meets B q x → ¬Wall (view B f q) → ¬Free B f q x → ¬Free B g q x := by
  have no : ¬Root B f y := by
    intro root
    have := rootDemand H root
    have := (mem_filter.mp m).2.2
    omega
  have outside (q) (nw : ¬Wall (view B f q)) : ¬Wall (view B g q) := by
    intro w
    have d : q ∈ walls B g := mem_filter.mpr ⟨mem_univ _,w⟩
    rw [same] at d
    exact nw (mem_filter.mp d).2
  induction t with
  | start x root =>
    have occ := root.2
    have hx : x ≠ y := by rintro rfl; exact no root.1
    have h : Root B g x := by
      rcases root.1 with b|⟨l,k,c,t,m⟩
      · exact .inl ((ch x (by rintro rfl; exact no (.inl b))).trans b)
      exact .inr ⟨l,k,c,fun v mv =>
        (ch v (fun h => no (.inr ⟨l,k,c,t,h ▸ mv⟩))).trans (t v mv),m⟩
    refine ⟨.start x ⟨h,by rw [ch _ hx]; exact occ⟩,fun q hit nw _ free => ?_⟩
    exact notMem_empty q ((rigidTrail K (.start x h)).2 q hit free (outside q nw))
  | @step k r u v pre e ih =>
    obtain ⟨old,ban⟩ := ih (by omega)
    have still := ban r (e.source H) e.outside e.ban
    have kept : Link B g r u v := by
      by_contra lost
      have hit : Meets B r y := Classical.byContradiction fun miss =>
        lost (e.keep (funext fun s => (ch _ (fun d => miss ⟨s,d⟩)).symm))
      have ne : v ≠ y := by
        rintro rfl
        have := short f (.inl rfl) _ le v (.step pre e)
        have := (mem_filter.mp m).2.2
        omega
      have low := (mem_filter.mp m).2.2
      have low' : #(objections B g y) ≤ 2 := (sameObjections ch same).symm ▸ low
      have uy : u ≠ y := by
        rintro rfl
        have := short f (.inl rfl) _ (by omega : k ≤ n) u pre
        omega
      have before : ¬Link B f r u y := by
        intro h
        have := short f (.inl rfl) _ le y (.step pre h)
        omega
      have after : ¬Link B g r u y := by
        intro h
        have := short g (.inr rfl) _ le y (.step old h)
        omega
      obtain ⟨w,a⟩ := replacement K still (outside r e.outside)
      exact ok ⟨k,by omega,r,u,v,pre,old,hit,uy,ne,e,still,lost,before,after,
        w,by rintro rfl; exact lost a,by rintro rfl; exact after a,a,
        short g (.inr rfl) _ le w (.step old a)⟩
    have next := Route.step old kept
    have many := short g (.inr rfl) _ le v next
    have non := kept.notRoot K
    refine ⟨next,fun q hit _ b free => ?_⟩
    have eq : q = r := uniqueHelper K ⟨non,hit,free,many⟩ ⟨non,kept.hit,kept.free,many⟩
    exact b (eq.symm ▸ e.free)

/-- Pick the shortest route to a loose row over all reachable minima
with the same walls. Every allowed change there must spoil an earlier link. -/
theorem interference (H : Minimum B f) :
    ∃ h, ReflTransGen (Low B 1) f h ∧ Minimum B h ∧
      holes h = holes f ∧ walls B h = walls B f ∧
      ∃ n x q y, Route B h false n x ∧ Link B h q x y ∧ y ∈ loose B h false ∧
        ∀ g, Minimum B g → Change h g y → g y ≠ h y → walls B g = walls B h →
          Free B g q x ∧ Disrupted B h g false n y := by
  let P := fun n => ∃ h, ReflTransGen (Low B 1) f h ∧ Minimum B h ∧
      holes h = holes f ∧ walls B h = walls B f ∧
    ∃ y, Route B h false n y ∧ #(objections B h y) ≤ 2
  have ex : ∃ n, P n := by
    obtain ⟨y,m⟩ := card_pos.mp (show 0 < #(loose B f false) by
      have := looseRows H false
      have many : 2 ≤ #(walls B f) := (twoWalls H.toSearch).trans
        (card_le_card (filter_subset_filter _ (subset_univ _)))
      omega)
    obtain ⟨⟨n,t⟩,few⟩ := (mem_filter.mp m).2
    exact ⟨n,f,.refl,H,rfl,rfl,y,t,few⟩
  obtain ⟨d,p,minimal⟩ : ∃ d, P d ∧ ∀ k < d, ¬P k :=
    ⟨Nat.find ex,Nat.find_spec ex,fun _ l => Nat.find_min ex l⟩
  obtain ⟨h,path,K,blank,same,y,t,few⟩ := p
  cases t with
  | start y root => have := rootDemand K root.1; omega
  | @step n q x _ pre e =>
    have m : y ∈ loose B h false := mem_filter.mpr ⟨mem_univ _,⟨_,.step pre e⟩,few⟩
    refine ⟨h,path,K,blank,same,n,x,q,y,pre,e,m,?_⟩
    intro g J ch diff eq
    have move : Low B 1 h g := ⟨toFits K.live K.one.le,toFits J.live J.one.le,
      .inl ⟨y,fun w d => (ch w d).symm⟩⟩
    have saved : holes g = holes f := by
      have sub : holes h ⊆ holes g := by
        intro v m
        have val := (mem_filter.mp m).2
        have ne : v ≠ y := by
          rintro rfl
          obtain ⟨_,a⟩ := e.colored
          rw [val] at a; contradiction
        exact mem_filter.mpr ⟨mem_univ _,(ch v ne).trans val⟩
      exact (eq_of_subset_of_card_le sub (by rw [J.one,K.one])).symm.trans blank
    have short (a) (ha : a = h ∨ a = g) (j) (l : j ≤ n) (v) (r : Route B a false j v) :
        3 ≤ #(objections B a v) := by
      by_contra! low
      apply minimal j (by omega)
      rcases ha with rfl|rfl
      · exact ⟨_,path,K,blank,same,v,r,by omega⟩
      exact ⟨_,path.tail move,J,saved,eq.trans same,v,r,by omega⟩
    have free := e.lift g ch diff
    refine ⟨free,Classical.byContradiction fun good => ?_⟩
    exact (keepRoute K J m ch eq short good pre le_rfl).2 q (e.source K) e.outside e.ban free

end Reopen.Door
