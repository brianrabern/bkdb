import BitTriangle

/-! # One comparison per request

For every partition, the number of requests trapped inside the
parts must not exceed the number of identifications. This is the
graphic case of the independent transversal theorem. We give the
contraction proof directly, retaining the prescribed parities.
-/
namespace ThreeEdges.Forest
open Finset
open scoped Classical
variable {V T : Type} [Fintype V] [DecidableEq V] {S : Finset T}

def loss (p : V → V) := Fintype.card V - (univ.image p).card

theorem cost (p q : V → V) : loss (q ∘ p) ≤ loss p + loss q := by
  let A := univ.image p
  have inc : univ.image q ⊆ A.image q ∪ (univ \ A).image q := by
    rw [← image_union,union_sdiff_of_subset (subset_univ A)]
  have b := (card_le_card inc).trans (card_union_le ..)
  have h := card_image_le (s := univ \ A) (f := q)
  rw [card_sdiff_of_subset (subset_univ A),card_univ] at h
  unfold loss
  rw [← image_image]
  unfold A at *
  omega

def Closed (R : T → V → V → Prop) (p : V → V) (t : T) :=
  ∀ x y, R t x y → p x = p y

def Fits (S : Finset T) (R : T → V → V → Prop) :=
  ∀ p, (S.filter (Closed R p)).card ≤ loss p

def Win (R : T → V → V → Prop) (b : T → V → V → Bool) (c : V → Bool) (t : T) :=
  ∃ x y, R t x y ∧ (c x ^^ c y) = b t x y

variable {R : T → V → V → Prop}

theorem Fits.sub {A : Finset T} (h : Fits S R) (s : A ⊆ S) : Fits A R :=
  fun p => (card_le_card (filter_subset_filter _ s)).trans (h p)

/-- A tight partial solution can be contracted. If none exists,
any single available comparison can be contracted. -/
theorem solve (fit : Fits S R) (b : T → V → V → Bool) :
    ∃ c, ∀ t ∈ S, Win R b c t := by
  classical
  induction S using Finset.strongInductionOn generalizing R b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · exact ⟨fun _ => false,by simp⟩
    have step : ∃ (A : Finset T) (p : V → V) (d : V → Bool),
        A.Nonempty ∧ A ⊆ S ∧ (∀ t ∈ A, ∃ x y, R t x y ∧ p x = p y ∧ (d x ^^ d y) = b t x y) ∧
        ∀ q : V → V, ((S \ A).filter (Closed R (q ∘ p))).card ≤ loss q := by
      by_cases tight : ∃ p, (S.filter (Closed R p)).Nonempty ∧
          S.filter (Closed R p) ⊂ S ∧ (S.filter (Closed R p)).card = loss p
      · obtain ⟨p,pos,small,eq⟩ := tight
        let A := S.filter (Closed R p)
        obtain ⟨d,k⟩ := ih A small (fit.sub small.1) b
        refine ⟨A,p,d,pos,small.1,fun t h => ?_,fun q => ?_⟩
        · obtain ⟨x,y,u,l⟩ := k t h
          exact ⟨x,y,u,(mem_filter.mp h).2 x y u,l⟩
        have inc : A ⊆ S.filter (Closed R (q ∘ p)) := by
          intro t a
          exact mem_filter.mpr ⟨(mem_filter.mp a).1,fun x y r => congrArg q ((mem_filter.mp a).2 x y r)⟩
        have h := (fit (q ∘ p)).trans (cost p q)
        rw [show (S \ A).filter (Closed R (q ∘ p)) = S.filter (Closed R (q ∘ p)) \ A by
          ext; simp only [mem_filter,mem_sdiff,and_right_comm]]
        rw [card_sdiff_of_subset inc]
        change A.card = _ at eq
        omega
      have open_j : ¬ Closed R id j := by
        intro m
        have pos := card_pos.mpr (show (S.filter (Closed R id)).Nonempty from
          ⟨j,mem_filter.mpr ⟨hj,m⟩⟩)
        have := pos.trans_le (fit id)
        simp [loss] at this
      unfold Closed at open_j
      push Not at open_j
      obtain ⟨x,y,e,ne⟩ := open_j
      change x ≠ y at ne
      let p := Function.update (id : V → V) x y
      let d := Function.update (fun _ : V => false) x (b j x y)
      have xy : p x = p y := by simp [p,ne.symm]
      refine ⟨{j},p,d,singleton_nonempty _,singleton_subset_iff.mpr hj,?_,fun q => ?_⟩
      · intro t m
        rw [mem_singleton.mp m]
        exact ⟨x,y,e,xy,by simp [d,ne.symm]⟩
      have charge : loss p ≤ 1 := by
        have s : univ.erase x ⊆ univ.image p := by
          intro v a
          exact mem_image.mpr ⟨v,mem_univ _,by simp [p,(mem_erase.mp a).1]⟩
        have k := card_le_card s
        rw [card_erase_of_mem (mem_univ _),card_univ] at k
        unfold loss
        omega
      let B := S.filter (Closed R (q ∘ p))
      have sub : B ⊆ S := filter_subset ..
      have del : (S \ {j}).filter (Closed R (q ∘ p)) = B.erase j := by
        ext t
        simp [B,and_left_comm,and_assoc]
      rw [del]
      have z : B.card ≤ loss (q ∘ p) := fit _
      have h := cost p q
      by_cases a : j ∈ B
      · rw [card_erase_of_mem a];omega
      rw [erase_eq_of_notMem a]
      by_contra! big
      exact tight ⟨q ∘ p,card_pos.mp (by change 0 < B.card;omega),
        ⟨sub,fun n => a (n hj)⟩,by change B.card = _;omega⟩
    obtain ⟨A,p,d,pos,sub,done,rest⟩ := step
    let Q := fun t u v => ∃ x y, R t x y ∧ p x = u ∧ p y = v
    have ready : Fits (S \ A) Q := by
      intro q
      apply le_trans _ (rest q)
      apply card_le_card
      intro t h
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,fun x y e => (mem_filter.mp h).2 _ _ ⟨x,y,e,rfl,rfl⟩⟩
    have smaller : S \ A ⊂ S := by
      obtain ⟨t,m⟩ := pos
      exact ⟨sdiff_subset,fun a => (mem_sdiff.mp (a (sub m))).2 m⟩
    let r (t : T) (u v : V) := if h : Q t u v then
      let x := h.choose
      let y := h.choose_spec.choose
      b t x y ^^ (d x ^^ d y) else false
    obtain ⟨g,k⟩ := ih _ smaller ready r
    refine ⟨fun x => d x ^^ g (p x),fun t h => ?_⟩
    by_cases a : t ∈ A
    · obtain ⟨x,y,e,z,l⟩ := done t a
      refine ⟨x,y,e,?_⟩
      dsimp only
      rw [z,← l]
      exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) by decide) _ _ _
    obtain ⟨u,v,o,l⟩ := k t (mem_sdiff.mpr ⟨h,a⟩)
    have w := o.choose_spec.choose_spec
    refine ⟨_,_,w.1,?_⟩
    dsimp only
    unfold r at l
    rw [dite_eq_left o] at l
    dsimp only at l
    have pass {x y : V} (i : p x = u) (j : p y = v)
        (e : (g u ^^ g v) = (b t x y ^^ (d x ^^ d y))) :
        ((d x ^^ g (p x)) ^^ (d y ^^ g (p y))) = b t x y := by
      rw [i,j]
      exact (show ∀ i j m n b : Bool, (m ^^ n) = (b ^^ (i ^^ j)) →
        ((i ^^ m) ^^ (j ^^ n)) = b by decide) _ _ _ _ _ e
    exact pass w.2.1 w.2.2 l

end ThreeEdges.Forest
