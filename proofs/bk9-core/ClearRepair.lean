import ClearCount

/-! One temporary blank suffices to remove the walls.
Starting wall-free needs no extra blank. -/
namespace Reopen.Door.Clear
open Finset Function Joint Relation
open scoped Classical
variable {W Q : Type} [Fintype W] [Fintype Q] {B : Net W Q} {f g : State W}
  {x : W} {q : Q} {n k : ℕ}

omit [Fintype Q] in
theorem fits (F : Live B f) (bound : #(holes f) ≤ k) : ∃ p, Fits B k p f := by
  choose p hp using F
  refine ⟨p,fun q => (hp q).1,bound,?_⟩
  rintro _ c e q s rfl eq
  exact (hp q).2 s (e.trans (congrArg some eq))


def Move (B : Net W Q) (k : ℕ) (f g : State W) :=
  Low B k f g ∧ Safe B f g

def Budget (B : Net W Q) (f : State W) (k : ℕ) :=
  #(holes f) ≤ k ∧ (walls B f ≠ ∅ → #(holes f) < k)

noncomputable def debt (B : Net W Q) (f : State W) :=
  #(holes f) + #(walls B f)

omit [Fintype W] in
theorem Safe.sub (p : Safe B f g) : walls B g ⊆ walls B f :=
  fun q m => mem_filter.mpr ⟨mem_univ _,p.keep q (mem_filter.mp m).2⟩

theorem Run.moves (S : Simple B) (p : Run B f n g x) (F : Live B f) (bound : Budget B f k) :
    ReflTransGen (Move B k) f g ∧ #(holes g) ≤ k ∧ #(holes g) ≤ #(holes f) + 1 ∧
      debt B g ≤ debt B f := by
  induction p with
  | start y root =>
    have eq : holes (cut f y) = insert y (holes f) := by
      ext v
      by_cases e : v = y
      · simp [e,holes]
      simp [e,holes,cutting _ _ _ e]
    have le : #(holes (cut f y)) ≤ #(holes f) + 1 := by
      rw [eq]; exact card_insert_le _ _
    have safe := safeCut F y
    have cost : #(holes (cut f y)) ≤ k ∧ debt B (cut f y) ≤ debt B f := by
      rcases root with blank|⟨q,i,a,solid,m⟩
      · have same : cut f y = f := by ext v; by_cases e : v = y <;> simp [cut,e,blank]
        rw [same]; exact ⟨bound.1,le_rfl⟩
      have w : q ∈ walls B f := mem_filter.mpr ⟨mem_univ _,wall_iff.mpr ⟨i,a,solid⟩⟩
      have off := nearNotWall S safe.live (wallCut solid m)
      have sub : walls B (cut f y) ⊆ (walls B f).erase q := by
        intro r u
        exact mem_erase.mpr ⟨by rintro rfl; exact off (mem_filter.mp u).2,safe.sub u⟩
      have less := (card_le_card sub).trans_lt (card_erase_lt_of_mem w)
      have := bound.2 (ne_empty_iff_nonempty.mpr ⟨q,w⟩)
      unfold debt; omega
    have move : Low B k f (cut f y) := ⟨fits F bound.1,fits safe.live cost.1,
      .inl ⟨y,fun _ d => (cutting _ _ _ d).symm⟩⟩
    exact ⟨.single ⟨move,safe⟩,cost.1,le,cost.2⟩
  | @step n g x path h y a good copy edit empty _ _ _ ih =>
    have xy : x ≠ y := by rintro rfl; rw [path.blank] at copy; contradiction
    have hx : h x = some a := (edit _ xy).trans (placed ..)
    have eq : holes h = insert y ((holes g).erase x) := by
      ext v
      by_cases e : v = y
      · simp [e,holes,empty]
      by_cases d : v = x
      · simp [d,holes,hx,xy]
      simp [holes,e,d,edit _ e,putting _ _ _ _ d]
    have same : #(holes h) = #(holes g) := by
      have off : y ∉ (holes g).erase x := by simp [holes,copy]
      have atX : x ∈ holes g := by simp [holes,path.blank]
      rw [eq,card_insert_of_notMem off,card_erase_add_one atX]
    obtain ⟨walk,small,few,cost⟩ := ih
    have lo : Low B k g h :=
      ⟨fits (path.safe F).live small,fits good.live (same.le.trans small),
       .inr ⟨y,x,path.blank,empty,fun v ne d => ((edit _ ne).trans (putting _ _ _ _ d)).symm⟩⟩
    refine ⟨walk.tail ⟨lo,good⟩,same.le.trans small,same.le.trans few,?_⟩
    have := card_le_card good.sub
    unfold debt at *; omega

/-- Never create a wall. With walls we may erase one extra row.
Without walls, the starting budget suffices. -/
theorem complete (S : Simple B) (degree : ∀ x, deg B x ≤ 4)
    (F : Live B f) (bound : Budget B f k) :
    ∃ g, ReflTransGen (Move B k) f g ∧ Valid B g ∧ holes g = ∅ := by
  induction size : debt B f using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases ne : ∃ x, Root B f x
    · obtain ⟨j,g,x,a,p,L⟩ := augment S degree F ne
      obtain ⟨path,small,few,cost⟩ := p.moves S F bound
      have fewer : #(holes (put g x a)) < #(holes g) := by
        have eq : holes (put g x a) = (holes g).erase x := by
          ext v
          by_cases e : v = x
          · simp [holes,e]
          simp [holes,e,putting _ _ _ _ e]
        rw [eq]
        exact card_erase_lt_of_mem (by simp [holes,p.blank])
      have step : Move B k g (put g x a) :=
        ⟨⟨fits (p.safe F).live small,fits L.live (fewer.le.trans small),
          .inl ⟨x,fun _ e => (putting _ _ _ _ e).symm⟩⟩,L⟩
      have drop : debt B (put g x a) < n := by
        have := card_le_card L.sub
        unfold debt at *; omega
      have room : Budget B (put g x a) k := ⟨fewer.le.trans small,fun _ => fewer.trans_le small⟩
      obtain ⟨h,tail,v,full⟩ := ih _ drop L.live room rfl
      exact ⟨h,(path.tail step).trans tail,v,full⟩
    refine ⟨f,.refl,⟨F,?_⟩,?_⟩
    · intro q w
      obtain ⟨i,a,h⟩ := wall_iff.mp w
      obtain ⟨x,m⟩ := card_pos.mp (show 0 < #(panel B q i) by rw [panelSize S]; decide)
      exact ne ⟨x,.inr ⟨q,i,a,h,m⟩⟩
    exact eq_empty_iff_forall_notMem.mpr fun x m => ne ⟨x,.inl (mem_filter.mp m).2⟩

/-- Every finite simple four-clique network with independent
low rows of degree at most four has a proper four-coloring. -/
theorem colorable (B : Net W Q) (S : Simple B) (degree : ∀ x, deg B x ≤ 4) :
    ∃ c p, Good B c p ∧ Dry B (fun x => some (c x)) := by
  let f : State W := fun _ => none
  have F : Valid B f := by
    refine ⟨fun q => ⟨id,injective_id,fun s => by simp [view,f]⟩,?_⟩
    rintro q ⟨i,a,w⟩
    obtain ⟨j,ne⟩ := exists_ne i
    have := w j ne false
    simp [view,f] at this
  obtain ⟨g,_,v,full⟩ := complete S degree F.live (k := #(holes f) + 1) ⟨by omega,fun _ => by omega⟩
  have all (x) : ∃ a, g x = some a := Option.ne_none_iff_exists'.mp fun no =>
    notMem_empty x (full ▸ (show x ∈ holes g from by simp [holes,no]))
  choose c hc using all
  choose p hp using v.live
  refine ⟨c,p,⟨fun q => (hp q).1,fun q s e => ?_⟩,?_⟩
  · exact (hp q).2 s ((hc _).trans (congrArg some e))
  rw [← show g = fun x => some (c x) from funext hc]
  exact v.dry


/-- Starting from k rainbows one additional blank suffices. -/
theorem repair (S : Simple B) (degree : ∀ x, deg B x ≤ 4)
    {p : Witness Q} (inj : ∀ q, Injective (p q)) (start : #(bad B p p) ≤ k) :
    ∃ r, ReflTransGen (High B (k+1)) p r ∧ bad B r r = ∅ := by
  have get (v) (h : v ∉ bad B p p) : ∃ c, Allows B p v c := by
    by_contra no
    exact h (mem_filter.mpr ⟨mem_univ _,fun ⟨c,m,_⟩ => no ⟨c,m⟩⟩)
  let f : State W := fun v => if h : v ∈ bad B p p then none else some (get v h).choose
  have eq : holes f = bad B p p := by
    ext v
    simp only [holes,mem_filter,mem_univ,true_and,f]
    split <;> simp_all only [reduceCtorEq]
  have le : #(holes f) ≤ k := eq.symm ▸ start
  have base : Fits B (k+1) p f := by
    refine ⟨inj,by omega,?_⟩
    intro v c e
    unfold f at e
    split at e
    · contradiction
    next h => exact (Option.some.inj e) ▸ (get v h).choose_spec
  have F : Live B f := fun q => ⟨p q,inj q,fun s h => base.ok _ _ h q s rfl rfl⟩
  obtain ⟨g,path,V,full⟩ := complete S degree F (k := k+1) ⟨by omega,fun _ => by omega⟩
  have walk : ReflTransGen (Low B (k+1)) f g := by
    clear V full
    induction path with
    | refl => exact .refl
    | tail _ u ih => exact ih.tail u.1
  obtain ⟨r,fit⟩ := fits V.live (k := k+1) (by simp [full])
  refine ⟨r,(exactWidth base fit).mp walk,eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
  have busy : g x ≠ none := fun e =>
    notMem_empty x (full ▸ (show x ∈ holes g from by simp [holes,e]))
  obtain ⟨c,e⟩ := Option.ne_none_iff_exists'.mp busy
  exact (mem_filter.mp hx).2 ⟨c,fit.ok _ _ e,fit.ok _ _ e⟩

end Reopen.Door.Clear
