import TriStrip

/-! Exactly six permutations. A component can bar at most two,
and at most one when the three loads are distinct. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

variable {W : Weights V} {f g : V → ℕ}

noncomputable def permute (Q : Finset V) (p : Equiv.Perm Q) (x : V) : ℕ :=
  if m : x ∈ Q then (Fintype.equivFin Q (p ⟨x,m⟩)).val else 0

noncomputable def six : Menu V := fun Q => univ.image (permute Q)

theorem sixSize (s : #Q = 3) : #(six Q) = 6 := by
  have inj : Injective (permute Q) := by
    intro a b eq
    ext x
    have e := congrFun eq x.val
    simp only [permute,dite_eq_left x.property] at e
    exact congrArg Subtype.val ((Fintype.equivFin Q).injective (Fin.ext e))
  rw [six,card_image_of_injective _ inj,card_univ,Fintype.card_perm,Fintype.card_coe,s]
  decide

theorem shape (s : #Q = 3) (a : f ∈ six Q) :
    (∀ v ∈ Q, f v < 3) ∧ Set.InjOn f ↑Q ∧ (∀ v ∉ Q, f v = 0) := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp a
  refine ⟨?_,?_,fun v m => by simp [permute,m]⟩
  · intro v m
    rw [permute,dite_eq_left m,← s,← Fintype.card_coe]
    exact Fin.isLt _
  intro x mx y my e
  change x ∈ Q at mx
  change y ∈ Q at my
  rw [permute,dite_eq_left mx,permute,dite_eq_left my] at e
  exact congrArg Subtype.val (p.injective ((Fintype.equivFin Q).injective (Fin.ext e)))

theorem fullMenu (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q) :
    Menus G six := by
  refine ⟨cov,fun _ t => card_pos.mp (by rw [sixSize t.size]; decide),?_⟩
  intro Q T f m
  obtain ⟨b,l,_⟩ := shape T.size m
  exact ⟨fun x a => (b _ a).trans (by decide),l⟩

theorem reads (s : #Q = 3) (a : f ∈ six Q) (c : ℕ) (h : c < 3) :
    ∃ x ∈ Q, f x = c := by
  have eq : Q.image f = range 3 := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun v m => mem_range.mpr ((shape s a).1 v m)))
    (by rw [card_image_iff.mpr (shape s a).2.1,s,card_range])
  exact mem_image.mp (eq.symm ▸ mem_range.mpr h : c ∈ Q.image f)

theorem readsLoad (s : #Q = 3) (a : f ∈ six Q) (m : x ∈ Q)
    (W : Weights V) (U : Finset V) (c : Fin 4) (e : f x = c.val) :
    signal G W U Q f c = load G U (W U) x := by
  unfold signal total
  rw [sum_eq_single_of_mem x m,ite_eq_left e]
  exact fun y l n => ite_eq_right (fun r => n ((shape s a).2.1 l m (r.trans e.symm)))

theorem equalAt (s : #Q = 3) (a : f ∈ six Q) (b : g ∈ six Q)
    (eq : signal G W U Q f = signal G W U Q g) (m : x ∈ Q) (n : y ∈ Q)
    (p : f x = g y) : load G U (W U) x = load G U (W U) y := by
  let c : Fin 4 := ⟨g y,((shape s b).1 y n).trans (by decide)⟩
  rw [← readsLoad s a m W U c p,eq,readsLoad s b n W U c rfl]


theorem active_iff (s : #Q = 3) :
    varies G six W Q U ↔ ∃ x ∈ Q, ∃ y ∈ Q, load G U (W U) x ≠ load G U (W U) y := by
  constructor
  · rintro ⟨f,a,g,b,n⟩
    by_contra! const
    apply n
    ext c
    by_cases d : c.val < 3
    · obtain ⟨x,m,e⟩ := reads s a _ d
      obtain ⟨y,l,r⟩ := reads s b _ d
      rw [readsLoad s a m W U c e,readsLoad s b l W U c r,const x m y l]
    have zero (h : V → ℕ) (t : h ∈ six Q) : signal G W U Q h c = 0 :=
      sum_eq_zero fun x m => ite_eq_right (fun e : h x = c.val => d (e ▸ (shape s t).1 x m))
    exact (zero f a).trans (zero g b).symm
  rintro ⟨x,m,y,l,n⟩
  let a : Equiv.Perm Q := Equiv.refl _
  let b : Equiv.Perm Q := Equiv.swap ⟨x,m⟩ ⟨y,l⟩
  have p : permute Q a ∈ six Q := mem_image_of_mem _ (mem_univ _)
  have q : permute Q b ∈ six Q := mem_image_of_mem _ (mem_univ _)
  refine ⟨_,p,_,q,fun e => n (equalAt s p q e m l ?_)⟩
  simp [permute,m,l,a,b]

theorem determine (s : #Q = 3) (a : f ∈ six Q) (b : g ∈ six Q)
    (m : x ∈ Q) (l : y ∈ Q) (d : x ≠ y) (p : f x = g x) (q : f y = g y) : f = g := by
  obtain ⟨h,i,n⟩ := shape s a
  obtain ⟨_,_,t⟩ := shape s b
  funext z
  by_cases u : z ∈ Q
  · by_cases zx : z = x
    · exact zx.symm ▸ p
    by_cases zy : z = y
    · exact zy.symm ▸ q
    obtain ⟨v,r,k⟩ := reads s b _ (h _ u)
    have eq := eq_of_subset_of_card_le
      (show ({x,y,z} : Finset V) ⊆ Q from insert_subset m (insert_subset l (singleton_subset_iff.mpr u)))
      (by rw [s,card_eq_three.mpr ⟨_,_,_,d,Ne.symm zx,Ne.symm zy,rfl⟩])
    have e : v ∈ ({x,y,z} : Finset V) := eq.symm ▸ r
    simp only [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl
    · exact (zx (i u m (k.symm.trans p.symm))).elim
    · exact (zy (i u l (k.symm.trans q.symm))).elim
    exact k.symm
  exact (n _ u).trans (t _ u).symm

theorem fixedPort (s : #Q = 3) (a : f ∈ six Q) (b : g ∈ six Q)
    (eq : signal G W U Q f = signal G W U Q g) (m : x ∈ Q)
    (uniq : ∀ y ∈ Q, load G U (W U) x = load G U (W U) y → x = y) : f x = g x := by
  obtain ⟨y,l,e⟩ := reads s b _ ((shape s a).1 x m)
  have d := uniq _ l (equalAt s a b eq m l e.symm)
  exact e.symm.trans (congrArg g d.symm)


def tariff (Q : Finset V) (a : V → ℤ) : ℕ := if Set.InjOn a ↑Q then 1 else 2

omit [Fintype V] in
theorem singletonLoad (s : #Q = 3) {a : V → ℤ} (d : ∃ x ∈ Q, ∃ y ∈ Q, a x ≠ a y) :
    ∃ x ∈ Q, ∀ y ∈ Q, a x = a y → x = y := by
  obtain ⟨x,y,z,h,k,l,rfl⟩ := card_eq_three.mp s
  simp only [mem_insert,mem_singleton] at d ⊢
  by_cases p : a x = a y
  · refine ⟨z,by simp,?_⟩; grind
  by_cases q : a x = a z
  · refine ⟨y,by simp,?_⟩; grind
  refine ⟨x,by simp,?_⟩; grind

theorem feeBound (s : #Q = 3) (d : varies G six W Q U) :
    price G six W Q U ≤ tariff Q (load G U (W U)) := by
  obtain ⟨x,m,u⟩ := singletonLoad s ((active_iff s).mp d)
  obtain ⟨y,l,k⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x} : Finset V) < #Q by rw [s,card_singleton]; decide)
  have ne : x ≠ y := fun e => k (mem_singleton.mpr e.symm)
  apply Finset.sup_le
  intro f a
  let E := (six Q).filter fun g => signal G W U Q g = signal G W U Q f
  have fix (g) (b : g ∈ E) (h) (c : h ∈ E) :=
    fixedPort s (mem_filter.mp b).1 (mem_filter.mp c).1
      ((mem_filter.mp b).2.trans (mem_filter.mp c).2.symm) m u
  unfold tariff
  split
  next inj =>
    apply card_le_one.mpr
    intro g b h c
    apply determine s (mem_filter.mp b).1 (mem_filter.mp c).1 m l ne (fix g b h c)
    exact fixedPort s (mem_filter.mp b).1 (mem_filter.mp c).1
      ((mem_filter.mp b).2.trans (mem_filter.mp c).2.symm) l (fun _ r e => inj l r e)
  change #E ≤ 2
  have inj : Set.InjOn (fun g : V → ℕ => g y) ↑E :=
    fun g b h c => determine s (mem_filter.mp b).1 (mem_filter.mp c).1 m l ne (fix g b h c)
  have sub : E.image (fun g => g y) ⊆ (range 3).erase (f x) := by
    intro t mt
    obtain ⟨g,b,rfl⟩ := mem_image.mp mt
    have hg := shape s (mem_filter.mp b).1
    have fx := fix g b f (mem_filter.mpr ⟨a,rfl⟩)
    exact mem_erase.mpr ⟨fun e => ne (hg.2.1 m l (fx.trans e.symm)),mem_range.mpr (hg.1 _ l)⟩
  have q := card_le_card sub
  rw [card_image_iff.mpr inj,card_erase_of_mem (mem_range.mpr ((shape s a).1 x m)),card_range] at q
  exact q

end Reopen.Door.Clear.Tri.Signed
