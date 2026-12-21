import HighSeven.InnerReduction

/-! ## ExactHall -/

section
open Finset
namespace BK9.F
variable {I : Type} [Fintype I] [DecidableEq I] {L : I → Finset ℕ}
  {f : I → ℕ} {D : I → Prop} {X : Finset ℕ} [DecidablePred D]

theorem exact_missed (inj : Function.Injective f)
    (legal : ∀ i, f i ∈ L i)
    (size : ∀ i, Fintype.card I ≤ (L i).card + if D i then 1 else 2)
    (no : ∀ t ∈ X, ¬ ∃ g : I → ℕ, Function.Injective g ∧ ∀ i, g i ∈ L i ∧ (D i → g i ≠ t))
    (x2 : X.card = 2) (many : ∀ i : I, ∃ j, ¬ D j ∧ j ≠ i) :
    (∀ i, ¬ D i → L i = univ.image f \ X) ∧
    (∀ i, D i → f i ∉ X → ∃ j, ¬ D j ∧ f j ∈ L i) := by
  obtain ⟨t,tx⟩ := card_pos.mp (show 0 < X.card by omega)
  have supply (u) (ux : u ∈ X) : ∃ i, D i ∧ f i = u := by
    by_contra! n
    exact no u ux ⟨f,inj,fun i => ⟨legal i,n i⟩⟩
  have all (u) (ux : u ∈ X) : u ∈ univ.image f := by
    obtain ⟨i,_,k⟩ := supply _ ux
    exact mem_image.mpr ⟨i,mem_univ i,k⟩
  have large (s : Finset I) (u : Fintype.card I ≤ s.card + 1) (v : I) (w : v ∉ s) :
      insert v s = univ := eq_univ_of_card _ (by
        have := card_le_univ (insert v s)
        rw [card_insert_of_notMem w] at this ⊢
        omega)
  have incl (S : Finset I) (hs : Fintype.card I ≤ S.card + 1)
      (sub : ∀ i ∈ S, L i ⊆ S.image f) (a) (ha : ¬ D a) : a ∈ S := by
    by_contra sa
    obtain ⟨b,hb,ba⟩ := many a
    have ss := large _ hs a sa
    have keep (i) (n : i ≠ a) : i ∈ S :=
      (mem_insert.mp (show i ∈ insert a S from ss.symm ▸ mem_univ i)).resolve_left n
    have bs := keep b ba
    have join : X ⊆ S.image f := by
      intro u ux
      obtain ⟨j,jd,e⟩ := supply _ ux
      exact mem_image.mpr ⟨j,keep j (fun k => ha (k ▸ jd)),e⟩
    have lt := card_le_univ (insert a S)
    rw [card_insert_of_notMem sa] at lt
    have big := size b
    rw [ite_eq_right hb] at big
    have hit : ¬ Disjoint (L b) X := by
      intro d
      have := card_le_card (union_subset (sub b bs) join)
      rw [card_union_of_disjoint d,x2,card_image_of_injective _ inj] at this
      omega
    obtain ⟨u,ul,ux⟩ := not_disjoint_iff.mp hit
    obtain ⟨T,ht,tub,avoid⟩ := trap inj legal D size (no u ux)
    have tb : b ∉ T := fun m => avoid b m hb ul
    obtain ⟨j,hj,_⟩ := supply t tx
    have js := keep j (fun k => ha (k ▸ hj))
    have jt := (mem_insert.mp (show j ∈ insert b T from (large _ ht b tb).symm ▸ mem_univ j)).resolve_left
      (fun k => hb (k ▸ hj))
    have h₁ := size j
    rw [ite_eq_left hj] at h₁
    have eq := eq_of_subset_of_card_le (sub j js) (by rw [card_image_of_injective _ inj]; omega)
    have bj : f b ∈ L j := by rw [eq]; exact mem_image_of_mem _ bs
    obtain ⟨k,hk,ek⟩ := mem_image.mp (tub j jt bj)
    exact tb (inj ek ▸ hk)
  obtain ⟨S,hs,sub,_⟩ := trap inj legal D size (no t tx)
  have xm := card_sdiff_add_card_eq_card (show X ⊆ univ.image f from fun i => all i)
  rw [x2,card_image_of_injective _ inj,card_univ] at xm
  constructor
  · intro i n
    have sz := size i
    rw [ite_eq_right n] at sz
    apply eq_of_subset_of_card_le _ (by omega)
    intro k km
    refine mem_sdiff.mpr ⟨image_mono f (subset_univ S) (sub _ (incl S hs sub _ n) km),?_⟩
    intro kx
    obtain ⟨T,h,u,w⟩ := trap inj legal D size (no k kx)
    exact w _ (incl T h u _ n) n km
  intro i di fi
  obtain ⟨a,ha,_⟩ := many i
  obtain ⟨b,hb,ba⟩ := many a
  have sz := size i
  rw [ite_eq_left di] at sz
  by_contra! n
  have z : L i ⊆ univ.image f := by
    have z : i ∈ S := by
      by_contra is
      have ai := incl S hs sub a ha
      have hsub : L a ∪ X ⊆ S.image f := by
        apply union_subset (sub _ ai)
        intro u ux
        obtain ⟨j,_,e⟩ := supply _ ux
        have ji : j ≠ i := fun h => fi (h ▸ e.symm ▸ ux)
        exact mem_image.mpr ⟨j,(mem_insert.mp (show j ∈ insert i S from
          (large _ hs i is).symm ▸ mem_univ _)).resolve_left ji,e⟩
      have dis : Disjoint (L a) X := by
        apply disjoint_left.mpr
        intro k m x
        obtain ⟨T,h,u,w⟩ := trap inj legal D size (no k x)
        exact w _ (incl T h u _ ha) ha m
      have sm := card_le_univ (insert i S)
      rw [card_insert_of_notMem is] at sm
      have y := card_le_card hsub
      rw [card_union_of_disjoint dis,x2,card_image_of_injective _ inj] at y
      have bnd := size a
      rw [ite_eq_right ha] at bnd
      omega
    exact (sub _ z).trans (image_mono f (subset_univ S))
  have u : insert (f a) (insert (f b) (L i)) ⊆ univ.image f :=
    insert_subset (mem_image_of_mem _ (mem_univ _)) (insert_subset (mem_image_of_mem _ (mem_univ _)) z)
  have k := card_le_card u
  rw [card_insert_of_notMem (by simp [n a ha,inj.ne ba.symm]),card_insert_of_notMem (n b hb),
    card_image_of_injective _ inj,card_univ] at k
  omega
end BK9.F

end

/-! ## Trip -/

section
open Finset
namespace BK9.F
open MuleLemmas MuleLists Reverse K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q A B : Finset V} {x a b v : V} {c : V → ℕ}

structure Trip (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (x : V) : Prop where
  six : G.IsNClique 6 Q
  out : x ∉ Q
  three : degIn G Q x = 3

def outside (Q : Finset V) (x : V) := (univ \ Q).erase x
def spare (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (Q : Finset V) (x v : V) :=
  range 8 \ seen G c (outside Q x) v

namespace Trip
omit [Fintype V] in
theorem missed (u : Trip G Q x) : (Q \ anchors G Q x).card = 3 := by
  have h := card_sdiff_add_card_eq_card (show anchors G Q x ⊆ Q from filter_subset ..)
  rw [u.six.card_eq] at h
  have : (anchors G Q x).card = 3 := u.three
  omega

omit [Fintype V] in
theorem miss (u : Trip G Q x) (a : V) : ∃ b ∈ Q, ¬ G.Adj x b ∧ b ≠ a := by
  obtain ⟨b,bm,ba⟩ := exists_mem_ne (show 1 < (Q \ anchors G Q x).card by rw [u.missed]; decide) a
  obtain ⟨k,n⟩ := mem_sdiff.mp bm
  exact ⟨_,k,fun h => n (mem_anchors.mpr ⟨k,h⟩),ba⟩

theorem count (u : Trip G Q x) (m : Minimum G) (hc : Good G c (univ.erase x)) :
    (spare G c Q x x).card = 2 ∧ Set.InjOn c ↑(anchors G (outside Q x) x) := by
  obtain ⟨a,qa,xa,_⟩ := u.miss x
  obtain ⟨b,qb,xb,ba⟩ := u.miss a
  have sm := two_colours m u.six u.out qb qa ba xb xa hc
  have b := le_card_sdiff (seen G c (outside Q x) x) (range 8)
  rw [card_range] at b
  have l := card_seen_le (G := G) c (outside Q x) x
  have j := deg_compl m.childMinimal Q x
  have := u.three
  change (spare G c Q x x).card ≤ 2 at sm
  change 8 - (seen G c (outside Q x) x).card ≤ (spare G c Q x x).card at b
  have d : degIn G (outside Q x) x = degIn G (univ \ Q) x := degIn_erase_self
  refine ⟨by omega,card_image_iff.mp ?_⟩
  change (seen G c (outside Q x) x).card = degIn G (outside Q x) x
  omega

theorem exact (u : Trip G Q x) (m : Minimum G) (hc : Good G c (univ.erase x)) :
    (∀ i ∈ Q, ¬ G.Adj x i → spare G c Q x i = Q.image c \ spare G c Q x x) ∧
    ∀ i ∈ Q, G.Adj x i → c i ∉ spare G c Q x x →
      ∃ j ∈ Q, ¬ G.Adj x j ∧ c j ∈ spare G c Q x i := by
  have hx := u.out
  have q := u.six
  let R : Finset V := (univ \ Q).erase x
  have ex : x ∈ univ \ Q := mem_sdiff.mpr ⟨mem_univ _,hx⟩
  have sub : R ⊆ univ.erase x := erase_subset_erase x (subset_univ _)
  have mem (i : Q) : i.val ∈ univ.erase x :=
    mem_erase.mpr ⟨fun e => hx (e ▸ i.property),mem_univ _⟩
  let L (i : Q) := range 8 \ seen G c R i.val
  let f (i : Q) := c i.val
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    exact by_contra fun ne => hc.2 _ (mem i) _ (mem j) (q.isClique i.property j.property ne) e
  have legal : ∀ i, f i ∈ L i := by
    intro i
    refine mem_sdiff.mpr ⟨mem_range.mpr (hc.1 _ (mem i)),?_⟩
    intro s
    obtain ⟨y,hy,e,h⟩ := mem_seen.mp s
    exact hc.2 _ (mem i) _ (sub hy) e h.symm
  let D (i : Q) := G.Adj x i.val
  have size : ∀ i, Fintype.card Q ≤ (L i).card + if D i then 1 else 2 := by
    intro i
    change Fintype.card Q ≤ (range 8 \ seen G c R i.val).card + _
    rw [Fintype.card_coe,q.card_eq]
    have d := outer q i.property
    have k := m.degree_le i.val
    have h := degIn_insert_of_notMem (G := G) (x := i.val) (notMem_erase x (univ \ Q))
    rw [insert_erase ex] at h
    have l := le_card_sdiff (seen G c R i.val) (range 8)
    rw [card_range] at l
    have r := card_seen_le (G := G) c R i.val
    change degIn G (univ \ Q) i.val = degIn G R i.val + _ at h
    unfold D
    split
    · rename_i e
      rw [ite_eq_left e.symm] at h
      omega
    · rename_i e
      rw [ite_eq_right (fun k => e k.symm)] at h
      omega
  have no : ∀ t ∈ range 8 \ seen G c R x, ¬ ∃ g : Q → ℕ, Function.Injective g ∧
      ∀ i, g i ∈ L i ∧ (D i → g i ≠ t) := by
    intro t ht
    rintro ⟨g,gi,gl⟩
    have d := extend_one (hc.mono sub) (notMem_erase x (univ \ Q))
      (mem_range.mp (mem_sdiff.mp ht).1) (mem_sdiff.mp ht).2
    rw [insert_erase ex] at d
    apply m.crit.1
    refine fill d gi ?_
    intro i
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp (gl i).1).1,?_⟩
    intro h
    obtain ⟨y,hy,e,ey⟩ := mem_seen.mp h
    by_cases eq : y = x
    · subst y
      rw [Function.update_self] at ey
      exact (gl i).2 e.symm ey.symm
    rw [Function.update_of_ne eq] at ey
    exact (mem_sdiff.mp (gl i).1).2 (mem_seen.mpr ⟨y,mem_erase.mpr ⟨eq,hy⟩,e,ey⟩)

  have many (i : Q) : ∃ j : Q, ¬ D j ∧ j ≠ i := by
    obtain ⟨b,bq,k,n⟩ := u.miss i.val
    exact ⟨⟨b,bq⟩,k,fun e => n (congrArg Subtype.val e)⟩
  obtain ⟨off,hit⟩ := exact_missed inj legal size no (u.count m hc).1 many
  have eq : univ.image f = Q.image c := by
    ext t
    simp [f]
  constructor
  · intro i im n
    have z := off ⟨i,im⟩ n
    rw [eq] at z
    exact z
  intro i im e n
  obtain ⟨j,d,l⟩ := hit ⟨i,im⟩ e n
  exact ⟨_,j.property,d,l⟩
end Trip
end BK9.F

end

/-! ## CycleColors -/

section
open Finset
namespace BK9.F.Trip
open MuleLemmas MuleLists Reverse K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q A B : Finset V} {x a b v : V} {c : V → ℕ}

theorem own (u : Trip G Q x) (hc : Good G c (univ.erase x)) (i : V) (im : i ∈ Q) :
    c i ∈ spare G c Q x i := by
  have io : i ∈ univ.erase x := mem_erase.mpr ⟨fun e => u.out (e ▸ im),mem_univ _⟩
  refine mem_sdiff.mpr ⟨mem_range.mpr (hc.1 i io),?_⟩
  intro k
  obtain ⟨j,jm,e,w⟩ := mem_seen.mp k
  exact hc.2 _ io _ (erase_subset_erase x (subset_univ _) jm) e w.symm

theorem recolor (u : Trip G Q x) (hc : Good G c (univ.erase x)) {f : V → V}
    (inj : Function.Injective f) (off : ∀ i ∉ Q, f i = i)
    (legal : ∀ i ∈ Q, c (f i) ∈ spare G c Q x i) :
    Good G (fun i => c (f i)) (univ.erase x) := by
  have out (i) (h : i ∈ univ.erase x) : f i ∈ univ.erase x :=
    mem_erase.mpr ⟨fun eq => (mem_erase.mp h).1 (inj (eq.trans (off x u.out).symm)),mem_univ _⟩
  have cross (i) (im : i ∈ Q) (j) (jm : j ∈ univ.erase x) (jn : j ∉ Q) (e : G.Adj i j) :
      c (f i) ≠ c (f j) := by
    rw [off j jn]
    intro h
    exact (mem_sdiff.mp (legal _ im)).2 (mem_seen.mpr
      ⟨j,mem_erase.mpr ⟨(mem_erase.mp jm).1,mem_sdiff.mpr ⟨mem_univ _,jn⟩⟩,e,h.symm⟩)
  have inQ (i) (im : i ∈ Q) : f i ∈ Q := by
    by_contra n
    exact n (by rw [inj (off _ n)]; exact im)
  refine ⟨fun i h => hc.1 _ (out i h),?_⟩
  intro i im j jm e
  by_cases iq : i ∈ Q
  · by_cases jq : j ∈ Q
    · exact hc.2 _ (out i im) _ (out j jm) (u.six.isClique (inQ i iq) (inQ j jq) (inj.ne e.ne))
    exact cross _ iq j jm jq e
  by_cases jq : j ∈ Q
  · exact (cross _ jq i im iq e.symm).symm
  change c (f i) ≠ c (f j)
  rw [off i iq,off j jq]
  exact hc.2 _ im _ jm e

/-- Move the duplicated colour to any missed position, using a cycle
of length two or three inside the clique. -/
theorem shift (u : Trip G Q x) (m : Minimum G) (hc : Good G c (univ.erase x))
    (aq : a ∈ Q) (xa : G.Adj x a) (dup : c a ∉ spare G c Q x x)
    (vq : v ∈ Q) (xv : ¬ G.Adj x v) :
    ∃ d, Good G d (univ.erase x) ∧
      ∀ i, d i = c a → i = v ∨ (i ∉ Q ∧ c i = c a) := by
  obtain ⟨missed,hit⟩ := u.exact m hc
  obtain ⟨j,jq,xj,list⟩ := hit _ aq xa dup
  have ja : j ≠ a := fun eq => xj (eq ▸ xa)
  have va : v ≠ a := fun eq => xv (eq ▸ xa)
  let f := (Equiv.swap j v).trans (Equiv.swap a j)
  have fv : f v = a := by simp [f]
  have off (i) (n : i ∉ Q) : f i = i := by
    have z (t) (tm : t ∈ Q) : i ≠ t := fun eq => n (eq ▸ tm)
    simp [f,Equiv.swap_apply_def,z _ jq,z _ aq,z _ vq]
  refine ⟨_,u.recolor hc f.injective off ?_,?_⟩
  · intro i im
    by_cases iv : i = v
    · subst i
      rw [fv,missed _ vq xv]
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ aq,dup⟩
    by_cases ia : i = a
    · subst i
      have eq : f a = j := by simp [f,Equiv.swap_apply_def,ja.symm,va.symm]
      rwa [eq]
    by_cases ij : i = j
    · subst i
      have eq : f j = v := by simp [f,Equiv.swap_apply_def,va,Ne.symm iv]
      rw [eq,missed _ jq xj,← missed _ vq xv]
      exact u.own hc _ vq
    have eq : f i = i := by simp [f,Equiv.swap_apply_def,ij,ia,iv]
    rw [eq]
    exact u.own hc i im
  intro i e
  by_cases iq : i ∈ Q
  · left
    have k : f i ∈ Q := by
      by_contra n
      exact n (by rw [f.injective (off _ n)]; exact iq)
    have h (i) (im : i ∈ Q) : i ∈ univ.erase x :=
      mem_erase.mpr ⟨fun e => u.out (e ▸ im),mem_univ _⟩
    apply f.injective
    rw [fv]
    exact by_contra fun ne => hc.2 _ (h _ k) _ (h _ aq) (u.six.isClique k aq ne) e
  exact .inr ⟨iq,by rwa [off i iq] at e⟩
end BK9.F.Trip

end

/-! ## NoDouble -/

section
open Finset
namespace BK9.F.Trip
open MuleLemmas MuleLists Reverse K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B : Finset V} {x a b : V} {c : V → ℕ}

theorem repeatColor (u : Trip G A x) (m : Minimum G) (hc : Good G c (univ.erase x)) :
    ∃ a ∈ A, G.Adj x a ∧ c a ∉ spare G c A x x := by
  by_contra! bad
  have inj : Set.InjOn c ↑(anchors G A x) := by
    intro i im j jm eq
    have h (t) (k : t ∈ anchors G A x) : t ∈ univ.erase x :=
      mem_erase.mpr ⟨(mem_anchors.mp k).2.ne.symm,mem_univ _⟩
    exact by_contra fun ne => hc.2 _ (h _ im) _ (h _ jm) (u.six.isClique
      (mem_anchors.mp im).1 (mem_anchors.mp jm).1 ne) eq
  have d := card_le_card_of_injOn (s := anchors G A x) (t := spare G c A x x) c
    (fun _ i => bad _ (mem_anchors.mp i).1 (mem_anchors.mp i).2) inj
  rw [(u.count m hc).1] at d
  have z : (anchors G A x).card = 3 := u.three
  omega

theorem pair (_u : Trip G A x) (w : Trip G B x) (m : Minimum G) (ds : Disjoint A B)
    (hc : Good G c (univ.erase x)) (aa : a ∈ A) (xa : G.Adj x a)
    (dup : c a ∉ spare G c A x x) : c a ∈ B.image c ∧ c a ∉ spare G c B x x := by
  have ax : a ∈ univ.erase x := mem_erase.mpr ⟨xa.ne.symm,mem_univ _⟩
  have aa' : a ∈ outside B x := mem_erase.mpr ⟨xa.ne.symm,mem_sdiff.mpr
    ⟨mem_univ _,disjoint_left.mp ds aa⟩⟩
  have seen : c a ∈ seen G c (outside A x) x :=
    by_contra fun no => dup (mem_sdiff.mpr ⟨mem_range.mpr (hc.1 _ ax),no⟩)
  obtain ⟨b,bm,xb,eq⟩ := mem_seen.mp seen
  have bb : b ∈ B := by
    by_contra no
    have b' : b ∈ outside B x := mem_erase.mpr ⟨xb.ne.symm,mem_sdiff.mpr ⟨mem_univ _,no⟩⟩
    have e := (w.count m hc).2 (show b ∈ anchors G (outside B x) x from mem_anchors.mpr ⟨b',xb⟩)
      (show a ∈ anchors G (outside B x) x from mem_anchors.mpr ⟨aa',xa⟩) eq
    exact (mem_sdiff.mp (mem_erase.mp bm).2).2 (e ▸ aa)
  exact ⟨mem_image.mpr ⟨b,bb,eq⟩,fun h => (mem_sdiff.mp h).2 (mem_seen.mpr ⟨a,aa',xa,rfl⟩)⟩

theorem join (u : Trip G A x) (w : Trip G B x) (m : Minimum G) (ds : Disjoint A B)
    (v) (vm : v ∈ A \ anchors G A x) (z) (zm : z ∈ B \ anchors G B x) : G.Adj v z := by
  obtain ⟨c,hc⟩ := m.crit.2 x (mem_univ _)
  have good : Good G c (univ.erase x) := hc
  obtain ⟨a,aa,xa,dup⟩ := u.repeatColor m good
  have co := u.pair w m ds good aa xa dup
  obtain ⟨va,vm⟩ := mem_sdiff.mp vm
  obtain ⟨zb,zm⟩ := mem_sdiff.mp zm
  have xv : ¬ G.Adj x v := fun e => vm (mem_anchors.mpr ⟨va,e⟩)
  have xz : ¬ G.Adj x z := fun e => zm (mem_anchors.mpr ⟨zb,e⟩)
  have old : c a ∈ spare G c B x z := by
    rw [(w.exact m good).1 z zb xz]; exact mem_sdiff.mpr co
  obtain ⟨d,k,f⟩ := u.shift m good aa xa dup va xv
  have ax : a ∈ outside B x := mem_erase.mpr ⟨xa.ne.symm,mem_sdiff.mpr
    ⟨mem_univ _,disjoint_left.mp ds aa⟩⟩
  have free : c a ∈ spare G d B x x := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp old).1,?_⟩
    intro n
    obtain ⟨i,im,e,q⟩ := mem_seen.mp n
    rcases f _ q with rfl|⟨off,h⟩
    · exact xv e
    have j := (w.count m good).2 (show i ∈ anchors G (outside B x) x from mem_anchors.mpr ⟨im,e⟩)
      (show a ∈ anchors G (outside B x) x from mem_anchors.mpr ⟨ax,xa⟩) h
    exact off (j ▸ aa)
  have hit : c a ∈ seen G d (outside B x) z := by
    by_contra no
    have avail : c a ∈ spare G d B x z := mem_sdiff.mpr ⟨(mem_sdiff.mp old).1,no⟩
    rw [(w.exact m k).1 z zb xz] at avail
    exact (mem_sdiff.mp avail).2 free
  obtain ⟨i,im,e,di⟩ := mem_seen.mp hit
  rcases f _ di with rfl|⟨_,h⟩
  · exact e.symm
  exact ((mem_sdiff.mp old).2 (mem_seen.mpr ⟨i,im,e,h⟩)).elim

theorem noDouble (u : Trip G A x) (w : Trip G B x) (m : Minimum G) (ds : Disjoint A B) :
    False := by
  let S := A \ anchors G A x
  let T := B \ anchors G B x
  have st : Disjoint S T := ds.mono sdiff_subset sdiff_subset
  have q : G.IsNClique 6 (S ∪ T) := by
    refine ⟨?_,by rw [card_union_of_disjoint st,show S.card = 3 from u.missed,show T.card = 3 from w.missed]⟩
    intro i im j jm ne
    rcases mem_union.mp im with h|h <;> rcases mem_union.mp jm with k|k
    · exact u.six.isClique (mem_sdiff.mp h).1 (mem_sdiff.mp k).1 ne
    · exact u.join w m ds i h j k
    · exact (u.join w m ds j k i h).symm
    exact w.six.isClique (mem_sdiff.mp h).1 (mem_sdiff.mp k).1 ne
  obtain ⟨a,am⟩ := card_pos.mp (show 0 < S.card by rw [show S.card = 3 from u.missed]; decide)
  obtain ⟨b,bm⟩ := card_pos.mp (show 0 < T.card by rw [show T.card = 3 from w.missed]; decide)
  exact Parts.connected m _ _ _ u.six q w.six
    (fun d => disjoint_left.mp d (mem_sdiff.mp am).1 (mem_union_left _ am))
    (fun d => disjoint_left.mp d (mem_union_right _ bm) (mem_sdiff.mp bm).1) ds
end BK9.F.Trip

end

/-! ## NodeTrip -/

section
open Finset
namespace BK9.F.Parts
open Reverse K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J D P R X A : Finset V} {x : V}

theorem trip_of_node (m : Minimum G) (n : Node G D P) (h : degIn G P x = 3) (xo : x ∉ P) :
    ∃ A, G.IsNClique 6 A ∧ P ⊆ A ∧ Trip G A x := by
  obtain ⟨_,p,A,a,s,_⟩ := n
  have d := card_sdiff_add_card_eq_card (show anchors G P x ⊆ P from filter_subset ..)
  have z : (anchors G P x).card = 3 := h
  have pc := p.card_eq
  obtain ⟨u,mu,v,mv,ne⟩ := one_lt_card.mp (show 1 < (P \ anchors G P x).card by omega)
  obtain ⟨up,nu⟩ := mem_sdiff.mp mu
  obtain ⟨vp,nv⟩ := mem_sdiff.mp mv
  have xu : ¬ G.Adj x u := fun e => nu (mem_anchors.mpr ⟨up,e⟩)
  have xv : ¬ G.Adj x v := fun e => nv (mem_anchors.mpr ⟨vp,e⟩)
  have xa : x ∉ A := fun t => xu (a.isClique t (s up) (fun e => xo (e ▸ up)))
  exact ⟨A,a,s,a,xa,le_antisymm (three m a xa (s up) (s vp) ne xu xv)
    (h.symm.le.trans (degIn_mono s x))⟩

theorem noDoubleNode (m : Minimum G) (n : Node G D P) (r : Node G D R) (out : x ∉ D)
    (h : degIn G P x = 3) (j : degIn G R x = 3) : P = R := by
  obtain ⟨A,a,s,u⟩ := trip_of_node m n h fun k => out (n.1 k)
  obtain ⟨B,b,t,v⟩ := trip_of_node m r j fun k => out (r.1 k)
  have eq := part_eq m a b (fun d => u.noDouble v m d)
  have identify {Q Y C : Finset V} (c : G.IsNClique 6 C) (sub : Q ⊆ C)
      (y : Piece G Y) (w : Y ∩ D = Q) (p : Node G D Q) : part G C = Y := by
    obtain ⟨i,im⟩ := card_pos.mp (show 0 < Q.card by rw [p.2.1.card_eq];decide)
    exact y.six_eq m c (fun d => disjoint_left.mp d (sub im) (mem_inter.mp (w.symm ▸ im)).1)
  obtain ⟨_,_,i,k⟩ := (node_iff m).mp n
  obtain ⟨_,_,z,l⟩ := (node_iff m).mp r
  rw [identify a s i k n,identify b t z l r] at eq
  exact k.symm.trans (by rw [eq,l])
end BK9.F.Parts

end

/-! ## Quota -/

section
open Finset
namespace BK9.F.Quota
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Finset (Finset V)} {Q A B : Finset V} {n i : ℕ} {v : V}
  {b : V → Finset ℕ} {c : V → ℕ}

/-- Boundary prohibitions may be repeated as actual incidences. Identical
colours at the same vertex need only be charged once. -/
def load (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Finset ℕ) (A : Finset V) :=
  e2 G A + 2 * ∑ v ∈ A, (b v).card

def Fits (G : SimpleGraph V) (b : V → Finset ℕ) (n : ℕ) (A : Finset V) (c : V → ℕ) :=
  (∀ i ∈ A, c i < n ∧ c i ∉ b i) ∧ ∀ i ∈ A, ∀ j ∈ A, G.Adj i j → c i ≠ c j

def rate (n : ℕ) := n * (n-1) + 2 * (n-1)

structure Groups (G : SimpleGraph V) (n : ℕ) (X : Finset (Finset V)) : Prop where
  dis : (X : Set (Finset V)).PairwiseDisjoint id
  cl : ∀ Q ∈ X, G.IsNClique n Q

structure Game (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Finset ℕ)
    (n : ℕ) (X : Finset (Finset V)) : Prop extends Groups G n X where
  ord : n = 4 ∨ n = 5
  cap : ∀ v ∈ cut X, degIn G (cut X) v + (b v).card ≤ n + 1
  budget : ∀ Y ⊆ X, load G b (cut Y) ≤ rate n * Y.card

def Tight (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Finset ℕ)
    (n : ℕ) (X : Finset (Finset V)) :=
  ∀ Y ⊂ X, Y.Nonempty → load G b (cut Y) + 2 ≤ rate n * Y.card

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Groups.mono (g : Groups G n X) (s : Y ⊆ X) : Groups G n Y :=
  ⟨fun _ h _ k n => g.dis (s h) (s k) n,fun _ m => g.cl _ (s m)⟩

omit [DecidableRel G.Adj] in
theorem Groups.apart (g : Groups G n X) (m : Q ∈ X) (s : Y ⊆ X) (k : Q ∉ Y) :
    Disjoint Q (cut Y) := by
  apply disjoint_left.mpr
  intro x xm xk
  obtain ⟨R,j,t⟩ := mem_cut.mp xk
  exact disjoint_left.mp (g.dis m (s j) (fun eq => k (eq ▸ j))) xm t

omit [DecidableRel G.Adj] in
theorem Groups.split (g : Groups G n X) (s : Y ⊆ X) : Disjoint (cut Y) (cut (X \ Y)) := by
  apply disjoint_left.mpr
  intro x i j
  obtain ⟨Q,m,h⟩ := mem_cut.mp j
  obtain ⟨k,v⟩ := mem_sdiff.mp m
  exact disjoint_left.mp (g.apart k s v) h i

omit [DecidableRel G.Adj] in
theorem cut_sub (s : Y ⊆ X) : cut Y ⊆ cut X := by
  intro x h
  obtain ⟨Q,m,k⟩ := mem_cut.mp h
  exact mem_cut.mpr ⟨_,s m,k⟩

theorem cut_mem (m : Q ∈ X) : Q ⊆ cut X := fun _ h => mem_cut.mpr ⟨Q,m,h⟩

theorem cut_add (Y Z : Finset (Finset V)) : cut (Y ∪ Z) = cut Y ∪ cut Z := by
  simp [cut,union_biUnion]

theorem cut_drop (m : Q ∈ X) : cut X = Q ∪ cut (X.erase Q) := by
  conv => lhs; rw [← insert_erase m]
  simp only [cut,biUnion_insert,id]

omit [DecidableRel G.Adj] in
theorem Groups.drop (g : Groups G n X) (m : Q ∈ X) : Disjoint Q (cut (X.erase Q)) :=
  g.apart m (erase_subset ..) (notMem_erase _ _)

theorem load_sum (d : Disjoint A B) :
    load G b (A ∪ B) = load G b A + load G b B + 2 * links G A B := by
  unfold load
  rw [edges_join G d,sum_union d]
  omega

theorem load_node (h : G.IsNClique n Q) :
    load G b Q = n * (n-1) + 2 * ∑ v ∈ Q, (b v).card := by
  have eq : e2 G Q = ∑ _v ∈ Q, (n-1) := sum_congr rfl fun _ m => by have := clique_deg h m;omega
  rw [load,eq,sum_const,smul_eq_mul,h.card_eq]

theorem even_edges (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∃ a, e2 G A = 2*a := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp [e2]⟩
  | insert x A xm ih =>
    obtain ⟨a,k⟩ := ih
    have e := e2_erase (G := G) (mem_insert_self x A)
    rw [erase_insert xm,k] at e
    exact ⟨a + degIn G (insert x A) x,by omega⟩

theorem Game.strict (g : Game G b n X)
    (k : ¬ ∃ Y ⊂ X, Y.Nonempty ∧ load G b (cut Y) = rate n * Y.card) : Tight G b n X := by
  intro Y s m
  have l := g.budget _ s.subset
  have z : load G b (cut Y) ≠ rate n * Y.card := fun e => k ⟨Y,s,m,e⟩
  obtain ⟨_,eq⟩ := even_edges G (cut Y)
  unfold load at *
  rcases g.ord with rfl|rfl
  · simp [rate] at *; omega
  simp [rate] at *; omega

theorem Game.sub (g : Game G b n X) (s : Y ⊆ X) : Game G b n Y :=
  ⟨g.toGroups.mono s,g.ord,fun v m => (Nat.add_le_add_right (degIn_mono (cut_sub s) v)
    _).trans (g.cap v (cut_sub s m)),fun _ t => g.budget _ (t.trans s)⟩

end BK9.F.Quota

end

/-! ## Break -/

section
open Finset
namespace BK9.F.Quota
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Finset (Finset V)} {Q A B : Finset V} {n i : ℕ} {v : V}
  {b : V → Finset ℕ} {c : V → ℕ}

def locked (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Finset ℕ)
    (A : Finset V) (c : V → ℕ) (v : V) := b v ∪ (anchors G A v).image c

omit [DecidableEq V] in
theorem lock_size (v : V) : (locked G b A c v).card ≤ (b v).card + degIn G A v :=
  (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

omit [DecidableEq V] in
theorem lock_sum : load G (locked G b A c) B ≤ load G b B + 2 * links G B A := by
  have h := sum_le_sum (s := B) fun i _ => lock_size (G := G) (b := b) (A := A) (c := c) i
  rw [sum_add_distrib] at h
  unfold load links
  omega

theorem cap_lock (g : Game G b n X) (s : Y ⊆ X) (v) (m : v ∈ cut (X \ Y)) :
    degIn G (cut (X \ Y)) v + (locked G b (cut Y) c v).card ≤ n + 1 := by
  have t := g.cap _ (cut_sub sdiff_subset m)
  have u := lock_size (G := G) (b := b) (A := cut Y) (c := c) v
  have eq := degIn_union (G := G) (g.split s) v
  rw [← cut_add,union_sdiff_of_subset s] at eq
  omega

theorem Game.rest (g : Game G b n X) (s : Y ⊆ X)
    (eq : rate n * Y.card ≤ load G b (cut Y)) (c : V → ℕ) :
    Game G (locked G b (cut Y) c) n (X \ Y) := by
  refine ⟨g.toGroups.mono sdiff_subset,g.ord,cap_lock g s,?_⟩
  intro Z t
  have d := disjoint_left.mpr (show ∀ ⦃Q⦄, Q ∈ Z → Q ∉ Y from fun _ h => (mem_sdiff.mp (t h)).2)
  have r := g.budget (Z ∪ Y) (union_subset (t.trans sdiff_subset) s)
  rw [cut_add,load_sum ((g.split s).symm.mono_left (cut_sub t)),card_union_of_disjoint d,Nat.mul_add] at r
  exact lock_sum.trans (by omega)

theorem Fits.lock {d : V → ℕ} (a : Fits G b n A c)
    (z : Fits G (locked G b A c) n B d) :
    Fits G b n (A ∪ B) (fun i => if i ∈ A then c i else d i) := by
  have cross (i) (im : i ∈ A) (j) (jm : j ∈ B) (e : G.Adj i j) : c i ≠ d j :=
    fun h => (z.1 _ jm).2 (mem_union_right _ (mem_image.mpr ⟨i,mem_anchors.mpr ⟨im,e.symm⟩,h⟩))
  constructor
  · intro i im
    by_cases k : i ∈ A
    · simpa [k] using a.1 _ k
    have t := z.1 i ((mem_union.mp im).resolve_left k)
    simp only [k,ite_false]
    exact ⟨t.1,fun h => t.2 (mem_union_left _ h)⟩
  intro i im j jm e
  by_cases h : i ∈ A <;> by_cases k : j ∈ A <;> simp only [h,k,ite_true,ite_false]
  · exact a.2 _ h _ k e
  · exact cross _ h _ ((mem_union.mp jm).resolve_left k) e
  · exact (cross _ k _ ((mem_union.mp im).resolve_left h) e.symm).symm
  exact z.2 _ ((mem_union.mp im).resolve_left h) _ ((mem_union.mp jm).resolve_left k) e

def Solve (V : Type) [DecidableEq V] (n k : ℕ) : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Finset ℕ) (X : Finset (Finset V)),
    X.card < k → Game G b n X → ∃ c, Fits G b n (cut X) c

theorem Game.breakAt (g : Game G b n X) (ih : Solve V n X.card)
    (s : Y ⊂ X) (m : Y.Nonempty) (eq : rate n * Y.card ≤ load G b (cut Y)) :
    ∃ c, Fits G b n (cut X) c := by
  obtain ⟨c,a⟩ := ih G b Y (card_lt_card s) (g.sub s.subset)
  obtain ⟨d,k⟩ := ih G _ _ (card_lt_card (sdiff_ssubset s.subset m)) (g.rest s.subset eq c)
  have z := a.lock k
  rw [← cut_add,union_sdiff_of_subset s.subset] at z
  exact ⟨_,z⟩

end BK9.F.Quota

end

/-! ## Incidence -/

section
open Finset
namespace BK9.F.Quota
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Finset (Finset V)} {Q A B : Finset V} {n i : ℕ} {v : V}
  {b : V → Finset ℕ} {c : V → ℕ}

def extra (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Finset ℕ)
    (X : Finset (Finset V)) (Q : Finset V) (i : V) :=
  (b i).card + degIn G (cut (X.erase Q)) i
def incident (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Finset ℕ)
    (X : Finset (Finset V)) (Q : Finset V) := ∑ i ∈ Q, extra G b X Q i

theorem inc (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Finset ℕ)
    (X : Finset (Finset V)) (Q : Finset V) :
    incident G b X Q = (∑ i ∈ Q, (b i).card) + links G Q (cut (X.erase Q)) := by
  simp [incident,extra,links,sum_add_distrib]

theorem ext_limit (c : V → ℕ) (x : V) :
    (locked G b (cut (X.erase Q)) c x).card ≤ extra G b X Q x := lock_size x

theorem Game.max (g : Game G b n X) (m : Q ∈ X) (h : v ∈ Q) : extra G b X Q v ≤ 2 := by
  have a := g.cap _ (cut_mem m h)
  have eq := degIn_union (G := G) (g.drop m) v
  rw [← cut_drop m] at eq
  have := clique_deg (g.cl _ m) h
  unfold extra
  omega

theorem Game.bound (g : Game G b n X) :
    (∑ Q ∈ X, incident G b X Q) + (∑ v ∈ cut X, (b v).card) + n * (n-1) * X.card =
      load G b (cut X) := by
  have each (Q) (m : Q ∈ X) :
      links G Q (cut X) = n * (n-1) + links G Q (cut (X.erase Q)) := by
    have a := links_union G Q (g.drop m)
    rw [← cut_drop m] at a
    have d : links G Q Q = n * (n-1) := by
      have k : links G Q Q = ∑ _v ∈ Q, (n-1) := sum_congr rfl
        fun i h => by have := clique_deg (g.cl _ m) h; omega
      rw [k,sum_const,smul_eq_mul,(g.cl _ m).card_eq]
    rwa [d] at a
  have total : e2 G (cut X) = ∑ Q ∈ X, links G Q (cut X) := sum_biUnion g.dis
  rw [sum_congr rfl each,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm] at total
  have split : (∑ v ∈ cut X, (b v).card) = ∑ Q ∈ X, ∑ i ∈ Q, (b i).card :=
    sum_biUnion g.dis
  simp only [inc,sum_add_distrib,load,total,split]
  omega

theorem Game.regular (g : Game G b n X)
    (hi : ∀ Q ∈ X, 2*(n-1) ≤ incident G b X Q) :
    (∀ Q ∈ X, incident G b X Q = 2*(n-1)) ∧ (∀ i ∈ cut X, b i = ∅) := by
  have h := g.budget X Subset.rfl
  rw [← g.bound,rate,Nat.add_mul] at h
  have lo := sum_le_sum hi
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at lo
  have e : (∑ i ∈ cut X, (b i).card) = 0 := by omega
  constructor
  · intro Q m
    by_contra k
    have l := sum_lt_sum hi ⟨Q,m,lt_of_le_of_ne (hi Q m) (Ne.symm k)⟩
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at l
    omega
  intro i im
  exact card_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e i im)

theorem Game.singleton (g : Game G b n X) (m : Q ∈ X) :
    (∑ i ∈ Q, (b i).card) ≤ n-1 := by
  have r := g.budget _ (singleton_subset_iff.mpr m)
  rw [card_singleton,show cut {Q} = Q by ext; simp,load_node (g.cl _ m),rate] at r
  omega

theorem Tight.single (h : Tight G b n X) (g : Game G b n X) (m : Q ∈ X) (e : {Q} ≠ X) :
    (∑ i ∈ Q, (b i).card) + 2 ≤ n := by
  have r := h _ (ssubset_of_subset_of_ne (singleton_subset_iff.mpr m) e) (singleton_nonempty _)
  rw [card_singleton,show cut {Q} = Q by ext; simp,load_node (g.cl _ m),rate] at r
  omega

theorem Game.singles (g : Game G b n X) (m : Q ∈ X)
    (pos : ∀ i ∈ Q, 1 ≤ extra G b X Q i) :
    (Q.filter fun i => extra G b X Q i = 1).card + incident G b X Q = 2*n := by
  have eq : (∑ i ∈ Q, ((if extra G b X Q i = 1 then 1 else 0) + extra G b X Q i)) =
      ∑ _i ∈ Q, 2 := by
    apply sum_congr rfl
    intro i im
    have := g.max m im
    have := pos i im
    split <;> omega
  simpa only [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,(g.cl _ m).card_eq,
    Nat.mul_comm,incident] using eq

end BK9.F.Quota

end

/-! ## Place -/

section
open Finset
namespace BK9.F.Quota
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Finset (Finset V)} {Q A : Finset V} {n i : ℕ} {v : V}
  {b : V → Finset ℕ} {c : V → ℕ}

omit [DecidableRel G.Adj] in
theorem hall {L : V → Finset ℕ} (h : ∀ U ⊆ Q, U.card ≤ (U.biUnion L).card)
    (sub : ∀ i ∈ Q, L i ⊆ range n \ b i) : ∃ d, Fits G b n Q d := by
  obtain ⟨d,m,k⟩ := Hyper.clique_sdr h
  refine ⟨d,fun i im => ?_,fun _ i _ j e eq => e.ne (k i j eq)⟩
  simpa only [mem_sdiff,mem_range] using sub i im (m i im)

theorem place (g : Game G b n X) (m : Q ∈ X)
    (k : Fits G b n (cut (X.erase Q)) c)
    (r : incident G b X Q < 2*(n-1) ∨
      (incident G b X Q = 2*(n-1) ∧ ∀ i ∈ Q, 1 ≤ extra G b X Q i))
    (free : ∀ t ∈ range n, ∃ i ∈ Q, t ∉ locked G b (cut (X.erase Q)) c i) :
    ∃ d, Fits G b n (cut X) d := by
  let L (i) := range n \ locked G b (cut (X.erase Q)) c i
  have fit : ∃ d, Fits G (locked G b (cut (X.erase Q)) c) n Q d := by
    refine hall (L := L) ?_ (fun _ _ => Subset.rfl)
    intro U us
    have sz := (g.cl _ m).card_eq
    by_cases eq : U = Q
    · subst U
      rw [sz,← card_range n]
      apply card_le_card
      intro t tm
      obtain ⟨i,im,h⟩ := free _ tm
      exact mem_biUnion.mpr ⟨i,im,mem_sdiff.mpr ⟨tm,h⟩⟩
    rcases U.eq_empty_or_nonempty with rfl|⟨i,im⟩
    · simp
    have lt := (card_lt_card (ssubset_of_subset_of_ne us eq)).trans_eq sz
    have one (j) (jm : j ∈ U) : n ≤ (U.biUnion L).card + extra G b X Q j := by
      have h := card_le_card (subset_biUnion_of_mem L jm)
      have w := le_card_sdiff (locked G b (cut (X.erase Q)) c j) (range n)
      rw [card_range] at w
      change n - _ ≤ (L j).card at w
      have t := ext_limit (G := G) (b := b) (X := X) (Q := Q) c j
      omega
    by_contra! bad
    have := one i im
    have := g.max m (us im)
    have e : n = U.card + 1 := by omega
    have bound := sum_le_sum (s := U) (f := fun _ => 2) (g := extra G b X Q)
      (fun j jm => by have := one _ jm; omega)
    rw [sum_const,smul_eq_mul] at bound
    obtain ⟨p,pm,pn⟩ := exists_mem_notMem_of_card_lt_card (show U.card < Q.card by omega)
    have last := sum_le_sum_of_subset (f := extra G b X Q) (insert_subset pm us)
    rw [sum_insert pn] at last
    change extra G b X Q p + _ ≤ incident G b X Q at last
    rcases r with h|⟨h,q⟩
    · omega
    have := q p pm; omega
  obtain ⟨d,z⟩ := fit
  have join := k.lock z
  rw [union_comm,← cut_drop m] at join
  exact ⟨_,join⟩

theorem Tight.rest (_g : Game G b n X) (t : Tight G b n X) (m : Q ∈ X)
    (s : Y ⊆ X.erase Q) (e : Y.Nonempty) :
    load G b (cut Y) + 2 ≤ rate n * Y.card :=
  t _ (Finset.ssubset_of_subset_of_ssubset s (erase_ssubset m)) e

theorem Game.ordinary (g : Game G b n X) (ih : Solve V n X.card) (m : Q ∈ X)
    (r : incident G b X Q < 2*(n-1)) (i) (im : i ∈ Q) (k : extra G b X Q i = 0) :
    ∃ d, Fits G b n (cut X) d := by
  obtain ⟨c,z⟩ := ih G b (X.erase Q) (card_lt_card (erase_ssubset m)) (g.sub (erase_subset ..))
  refine place g m z (.inl r) ?_
  intro t _
  refine ⟨i,im,?_⟩
  have h := ext_limit (G := G) (b := b) (X := X) (Q := Q) c i
  rw [k,nonpos_iff_eq_zero,card_eq_zero] at h
  rw [h]
  simp
end BK9.F.Quota

end

/-! ## Augment -/

section
open Finset
namespace BK9.F.Quota
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Finset (Finset V)} {Q A T : Finset V} {n : ℕ} {a : V}
  {b : V → Finset ℕ} {c : V → ℕ}

def star (G : SimpleGraph V) (a : V) (T : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∨ (i ≠ j ∧ (i = a ∧ j ∈ T ∨ j = a ∧ i ∈ T))
  symm := ⟨fun _ _ h => by
    rcases h with e|⟨n,e⟩
    · exact .inl e.symm
    exact .inr ⟨n.symm,e.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) (fun e => e.1 rfl)⟩

instance (a : V) (T : Finset V) : DecidableRel (star G a T).Adj :=
  fun i j => inferInstanceAs (Decidable (G.Adj i j ∨
    (i ≠ j ∧ (i = a ∧ j ∈ T ∨ j = a ∧ i ∈ T))))

theorem star_degree (G : SimpleGraph V) [DecidableRel G.Adj] (A T : Finset V) (a v : V) :
    degIn (star G a T) A v ≤ degIn G A v + (if v = a then (A ∩ T).card else 0) +
      (if v ∈ T ∧ a ∈ A then 1 else 0) := by
  let S := if v = a then A ∩ T else ∅
  let R : Finset V := if v ∈ T ∧ a ∈ A then {a} else ∅
  have sub : anchors (star G a T) A v ⊆ (anchors G A v ∪ S) ∪ R := by
    intro i m
    obtain ⟨k,e⟩ := mem_anchors.mp m
    rcases e with e|⟨_,⟨z,t⟩|⟨z,t⟩⟩
    · exact mem_union_left _ (mem_union_left _ (mem_anchors.mpr ⟨k,e⟩))
    · exact mem_union_left _ (mem_union_right _ (by simp [S,z,k,t]))
    subst i
    exact mem_union_right _ (by simp [R,t,k])
  have d := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  simpa only [degIn,S,R,apply_ite Finset.card,card_empty,card_singleton] using d

theorem star_cost (G : SimpleGraph V) [DecidableRel G.Adj] (A T : Finset V) (a : V)
    (b : V → Finset ℕ) : load (star G a T) b A ≤ load G b A +
      2 * (if a ∈ A then (A ∩ T).card else 0) := by
  have h := sum_le_sum (s := A) fun i _ => star_degree G A T a i
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',sum_boole] at h
  have eq : (A.filter fun v => v ∈ T ∧ a ∈ A).card = if a ∈ A then (A ∩ T).card else 0 := by
    by_cases k : a ∈ A
    · simp only [k,and_true,ite_true,filter_mem_eq_inter]
    simp [k]
  simp only [eq,Nat.cast_id] at h
  unfold load e2
  omega

def forbid (b : V → Finset ℕ) (T : Finset V) (z : ℕ) (i : V) :=
  if i ∈ T then insert z (b i) else b i

theorem forbid_size (b : V → Finset ℕ) (T : Finset V) (z : ℕ) (i : V) :
    (forbid b T z i).card ≤ (b i).card + if i ∈ T then 1 else 0 := by
  unfold forbid
  split
  · exact card_insert_le ..
  simp

theorem forbid_cost (G : SimpleGraph V) [DecidableRel G.Adj] (A T : Finset V)
    (b : V → Finset ℕ) (z : ℕ) : load G (forbid b T z) A ≤ load G b A + 2 * (A ∩ T).card := by
  have h := sum_le_sum (s := A) fun i _ => forbid_size b T z i
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter] at h
  simp only [Nat.cast_id] at h
  unfold load
  omega

theorem Game.lose (g : Game G b n X) (m : Q ∈ X) {v} (h : v ∈ cut (X.erase Q)) :
    degIn G (cut (X.erase Q)) v + (b v).card + degIn G Q v ≤ n + 1 := by
  have t := g.cap v (cut_sub (erase_subset ..) h)
  have e := degIn_union (G := G) (g.drop m) v
  rw [← cut_drop m] at e
  omega

theorem Game.fixColor (g : Game G b n X) (ih : Solve V n X.card) (m : Q ∈ X)
    (lose : ∀ i ∈ T, 1 ≤ degIn G Q i)
    (pay : ∀ Y ⊆ X.erase Q, load G b (cut Y) + 2 * (cut Y ∩ T).card ≤ rate n * Y.card)
    (z : ℕ) :
    ∃ c, Fits G b n (cut (X.erase Q)) c ∧ ∀ i ∈ T, i ∈ cut (X.erase Q) → c i ≠ z := by
  let S := X.erase Q
  have game : Game G (forbid b T z) n S := by
    refine ⟨g.toGroups.mono (erase_subset ..),g.ord,?_,fun Y s => (forbid_cost ..).trans (pay Y s)⟩
    intro i im
    have k := g.lose m im
    dsimp only [S] at *
    have f := forbid_size b T z i
    by_cases it : i ∈ T
    · have := lose i it; simp only [it,ite_true] at f; omega
    simp only [it,ite_false] at *; omega
  obtain ⟨c,k⟩ := ih G _ S (card_lt_card (erase_ssubset m)) game
  refine ⟨c,⟨?_,k.2⟩,?_⟩
  · intro i im
    refine ⟨(k.1 i im).1,fun h => (k.1 i im).2 ?_⟩
    unfold forbid; split
    · exact mem_insert_of_mem h
    exact h
  intro i it im eq
  exact (k.1 i im).2 (by simp [forbid,it,eq])

theorem Game.fixStar (g : Game G b n X) (ih : Solve V n X.card) (m : Q ∈ X)
    (am : a ∈ cut (X.erase Q)) (ao : a ∉ T)
    (loseA : T.card ≤ degIn G Q a) (lose : ∀ i ∈ T, 1 ≤ degIn G Q i)
    (pay : ∀ Y ⊆ X.erase Q, load G b (cut Y) +
      2 * (if a ∈ cut Y then (cut Y ∩ T).card else 0) ≤ rate n * Y.card) :
    ∃ c, Fits G b n (cut (X.erase Q)) c ∧ ∀ i ∈ T, i ∈ cut (X.erase Q) → c i ≠ c a := by
  let S := X.erase Q
  have game : Game (star G a T) b n S := by
    refine ⟨⟨(g.toGroups.mono (erase_subset ..)).dis,?_⟩,g.ord,?_,fun Y s => (star_cost ..).trans (pay Y s)⟩
    · intro B bm
      have k := g.cl _ (mem_erase.mp bm).2
      exact ⟨fun _ i _ j n => .inl (k.isClique i j n),k.card_eq⟩
    intro i im
    have k := g.lose m im
    have z := star_degree G (cut S) T a i
    have := card_le_card (show cut S ∩ T ⊆ T from inter_subset_right)
    dsimp only [S] at *
    by_cases ia : i = a
    · subst i; simp only [ao,false_and,ite_false,ite_true] at z; omega
    by_cases it : i ∈ T
    · have := lose i it; simp only [it,am,ia,true_and,ite_true,ite_false] at z; omega
    simp only [ia,it,false_and,ite_false] at z; omega
  obtain ⟨c,k⟩ := ih (star G a T) b S (card_lt_card (erase_ssubset m)) game
  refine ⟨c,⟨k.1,fun i h j t e => k.2 i h j t (.inl e)⟩,?_⟩
  intro i it im
  exact k.2 i im a am (.inr ⟨fun eq => ao (eq ▸ it),.inr ⟨rfl,it⟩⟩)
end BK9.F.Quota

end

/-! ## Foil -/

section
open Finset
namespace BK9.F.Quota
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Finset (Finset V)} {Q A T : Finset V} {n : ℕ} {a i j : V}
  {b : V → Finset ℕ} {c : V → ℕ}

def Sole (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Finset ℕ)
    (X : Finset (Finset V)) (Q : Finset V) (i a : V) :=
  extra G b X Q i = 1 ∧ a ∈ cut (X.erase Q) ∧ G.Adj i a

theorem Sole.lock (h : Sole G b X Q i a) (c : V → ℕ) :
    locked G b (cut (X.erase Q)) c i = {c a} := by
  have e := h.1
  unfold extra degIn at e
  have s : {a} ⊆ anchors G (cut (X.erase Q)) i :=
    singleton_subset_iff.mpr (mem_anchors.mpr h.2)
  have eq := eq_of_subset_of_card_le s (by rw [card_singleton];omega)
  rw [← eq,card_singleton] at e
  have t := card_eq_zero.mp (show (b i).card = 0 by omega)
  simp [locked,t,← eq]

theorem Sole.paid (h : Sole G b X Q i a) (im : i ∈ Q) : 1 ≤ degIn G Q a :=
  card_pos.mpr ⟨i,mem_anchors.mpr ⟨im,h.2.2.symm⟩⟩

theorem Tight.cheap (g : Game G b n X) (t : Tight G b n X) (m : Q ∈ X)
    (s : Y ⊆ X.erase Q) (v : V) :
    load G b (cut Y) + 2 * (cut Y ∩ {v}).card ≤ rate n * Y.card := by
  rcases Y.eq_empty_or_nonempty with rfl|h
  · simp [cut,load,e2]
  have := t.rest g m s h
  have := card_le_card (show cut Y ∩ {v} ⊆ {v} from inter_subset_right)
  rw [card_singleton] at this
  omega

theorem Game.foil (g : Game G b n X) (t : Tight G b n X) (ih : Solve V n X.card)
    (m : Q ∈ X) (im : i ∈ Q) (jm : j ∈ Q)
    (u : Sole G b X Q i a) (e : extra G b X Q j = 1) (no : ¬ G.Adj j a) :
    ∃ c, Fits G b n (cut (X.erase Q)) c ∧
      ∀ k, k ∈ locked G b (cut (X.erase Q)) c i → k ∉ locked G b (cut (X.erase Q)) c j := by
  by_cases y : (anchors G (cut (X.erase Q)) j).Nonempty
  · obtain ⟨z,zm⟩ := y
    have v : Sole G b X Q j z := ⟨e,mem_anchors.mp zm⟩
    have za : z ≠ a := fun k => no (k ▸ v.2.2)
    obtain ⟨c,f,d⟩ := g.fixStar (T := {z}) ih m u.2.1 (by simp [Ne.symm za])
      (by rw [card_singleton];exact u.paid im) (by
        intro i k; rw [mem_singleton.mp k]; exact v.paid jm) (by
        intro Y s
        have h := t.cheap g m s z
        split <;> omega)
    refine ⟨c,f,?_⟩
    rw [u.lock,v.lock]
    simpa using Ne.symm (d z (mem_singleton_self _) v.2.1)
  rw [not_nonempty_iff_eq_empty] at y
  unfold extra degIn at e
  rw [y,card_empty,add_zero] at e
  obtain ⟨z,bj⟩ := card_eq_one.mp e
  obtain ⟨c,f,d⟩ := g.fixColor (T := {a}) ih m (by
    intro i k; rw [mem_singleton.mp k]; exact u.paid im) (fun _ s => t.cheap g m s a) z
  refine ⟨c,f,?_⟩
  rw [u.lock]
  simpa [locked,y,bj] using d a (mem_singleton_self _) u.2.1

theorem Game.restore (g : Game G b n X) (m : Q ∈ X)
    (k : Fits G b n (cut (X.erase Q)) c) (p : ∀ i ∈ Q, 1 ≤ extra G b X Q i)
    (d : incident G b X Q ≤ 2*(n-1))
    (im : i ∈ Q) (jm : j ∈ Q)
    (split : ∀ t, t ∈ locked G b (cut (X.erase Q)) c i → t ∉ locked G b (cut (X.erase Q)) c j) :
    ∃ d, Fits G b n (cut X) d := by
  refine place g m k (d.lt_or_eq.imp_right fun h => ⟨h,p⟩) ?_
  intro t _
  by_cases h : t ∈ locked G b (cut (X.erase Q)) c i
  · exact ⟨j,jm,split t h⟩
  exact ⟨i,im,h⟩

theorem Game.used (g : Game G b n X) (m : Q ∈ X) (am : a ∈ cut (X.erase Q)) :
    degIn G Q a ≤ 2 := by
  obtain ⟨R,r,k⟩ := mem_cut.mp am
  obtain ⟨ne,t⟩ := mem_erase.mp r
  have l := g.max t k
  have z := degIn_mono (G := G) (cut_mem (show Q ∈ X.erase R from mem_erase.mpr ⟨ne.symm,m⟩)) a
  unfold extra at l
  omega

theorem Game.three (g : Game G b n X) (t : Tight G b n X) (ih : Solve V n X.card)
    (m : Q ∈ X) (p : ∀ i ∈ Q, 1 ≤ extra G b X Q i)
    (d : incident G b X Q < 2*(n-1)) (im : i ∈ Q) (h : Sole G b X Q i a) :
    ∃ d, Fits G b n (cut X) d := by
  have bound := g.singles m p
  have sz : 2 < (Q.filter fun i => extra G b X Q i = 1).card := by
    rcases g.ord with rfl|rfl <;> omega
  have k := g.used m h.2.1
  obtain ⟨j,jm,n⟩ := exists_mem_notMem_of_card_lt_card
    (show (anchors G Q a).card < _ from lt_of_le_of_lt k sz)
  obtain ⟨jq,f⟩ := mem_filter.mp jm
  obtain ⟨_,r,w⟩ := g.foil t ih m im jq h f (fun e => n (mem_anchors.mpr ⟨jq,e.symm⟩))
  exact g.restore m r p d.le im jq w
end BK9.F.Quota

end

/-! ## SparseNode -/

section
open Finset
namespace BK9.F.Quota
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Finset (Finset V)} {Q A T : Finset V} {n : ℕ} {a i j : V}
  {b : V → Finset ℕ} {c : V → ℕ}

theorem Game.room (g : Game G b n X) (t : Tight G b n X) (m : Q ∈ X)
    (s : Y ⊆ X.erase Q) (_e : Y.Nonempty)
    (wide : n ≤ (∑ i ∈ Q, (b i).card) + links G Q (cut Y))
    (full : n + 1 ≤ incident G b X Q) :
    load G b (cut Y) + 4 ≤ rate n * Y.card := by
  have hn := g.ord
  have sub := insert_subset m (s.trans (erase_subset ..))
  have qy : Q ∉ Y := fun h => (mem_erase.mp (s h)).1 rfl
  have d := g.apart m (s.trans (erase_subset ..)) qy
  have eq : cut (insert Q Y) = Q ∪ cut Y := by simp only [cut,biUnion_insert,id]
  by_cases k : insert Q Y = X
  · have z := g.budget (insert Q Y) sub
    rw [eq,load_sum d,load_node (g.cl _ m),card_insert_of_notMem qy,Nat.mul_add,mul_one] at z
    rw [inc,← k,erase_insert qy] at full
    have u : rate n = n * (n-1) + 2*(n-1) := rfl
    omega
  have z := t _ (ssubset_of_subset_of_ne sub k) (insert_nonempty ..)
  rw [eq,load_sum d,load_node (g.cl _ m),card_insert_of_notMem qy,Nat.mul_add,mul_one] at z
  have u : rate n = n * (n-1) + 2*(n-1) := rfl
  omega

theorem Game.sparseNode (g : Game G b n X) (t : Tight G b n X) (ih : Solve V n X.card)
    (m : Q ∈ X) (d : incident G b X Q < 2*(n-1)) :
    ∃ d, Fits G b n (cut X) d := by
  have sz := (g.cl _ m).card_eq
  by_cases zero : ∃ i ∈ Q, extra G b X Q i = 0
  · obtain ⟨i,im,k⟩ := zero
    exact g.ordinary ih m d i im k
  push Not at zero
  have pos (i) (im : i ∈ Q) : 1 ≤ extra G b X Q i := Nat.one_le_iff_ne_zero.mpr (zero _ im)
  let S := Q.filter fun i => extra G b X Q i = 1
  have ss : S ⊆ Q := filter_subset ..
  have count : S.card + incident G b X Q = 2*n := g.singles m pos
  by_cases link : ∃ i ∈ Q, ∃ a, Sole G b X Q i a
  · obtain ⟨i,im,a,h⟩ := link
    exact g.three t ih m pos d im h
  push Not at link
  have single (i) (im : i ∈ S) : (b i).card = 1 ∧ anchors G (cut (X.erase Q)) i = ∅ := by
    obtain ⟨q,e⟩ := mem_filter.mp im
    have no : anchors G (cut (X.erase Q)) i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z k
      exact link i q z ⟨e,mem_anchors.mp k⟩
    unfold extra degIn at e
    rw [no,card_empty,add_zero] at e
    exact ⟨e,no⟩
  have ne : {Q} ≠ X := by
    rintro rfl
    have r := g.singleton m
    rw [inc] at d count
    have h : n ≤ incident G b {Q} Q := by
      have l := sum_le_sum pos
      rwa [sum_const,smul_eq_mul,mul_one,sz] at l
    simp [inc,cut,links,degIn,anchors] at h
    omega
  have cap := t.single g m ne
  have add : (∑ i ∈ S, (b i).card) = S.card := by
    rw [sum_congr rfl (g := fun _ => 1) (fun i h => (single i h).1),sum_const,smul_eq_mul,mul_one]
  have le := sum_le_sum_of_subset (f := fun i => (b i).card) ss
  have e := g.ord
  have low : S.card = 3 := by omega
  have eq : (∑ i ∈ Q, (b i).card) = 3 := by omega
  obtain ⟨j,jq,js⟩ := exists_mem_notMem_of_card_lt_card (show S.card < Q.card by omega)
  have bj : b j = ∅ := by
    have u := sum_le_sum_of_subset (f := fun i => (b i).card) (insert_subset jq ss)
    rw [sum_insert js] at u
    exact card_eq_zero.mp (by omega)
  let T := anchors G (cut (X.erase Q)) j
  have two : T.card = 2 := by
    have x := pos _ jq
    have y := g.max m jq
    have k : extra G b X Q j ≠ 1 := fun h => js (mem_filter.mpr ⟨jq,h⟩)
    have dd : extra G b X Q j = T.card := by simp [extra,bj,T,degIn]
    omega
  have pay (Y) (s : Y ⊆ X.erase Q) : load G b (cut Y) + 2*(cut Y ∩ T).card ≤ rate n * Y.card := by
    rcases Y.eq_empty_or_nonempty with rfl|yn
    · simp [cut,load,e2]
    have budget := t.rest g m s yn
    have u := card_le_card (show cut Y ∩ T ⊆ T from inter_subset_right)
    by_cases small : (cut Y ∩ T).card ≤ 1
    · omega
    have bound : (cut Y ∩ T).card ≤ links G Q (cut Y) := by
      have sub : cut Y ∩ T ⊆ anchors G (cut Y) j := by
        intro v h
        obtain ⟨a,t⟩ := mem_inter.mp h
        exact mem_anchors.mpr ⟨a,(mem_anchors.mp t).2⟩
      exact (card_le_card sub).trans (single_le_sum (f := degIn G (cut Y))
        (fun _ _ => Nat.zero_le _) jq)
    have := g.room t m s yn (by omega) (by omega)
    omega
  obtain ⟨i,im⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨z,iz⟩ := card_eq_one.mp (single _ im).1
  have lose (v) (h : v ∈ T) : 1 ≤ degIn G Q v :=
    card_pos.mpr ⟨j,mem_anchors.mpr ⟨jq,(mem_anchors.mp h).2.symm⟩⟩
  obtain ⟨c,h,off⟩ := g.fixColor ih m lose pay z
  refine g.restore m h pos d.le (ss im) jq ?_
  intro k ki kj
  simp [locked,(single _ im).2,iz] at ki
  subst k
  obtain ⟨v,vm,eq⟩ := (show z ∈ T.image c by simpa [T,locked,bj] using kj) |> mem_image.mp
  exact off _ vm (mem_anchors.mp vm).1 eq
end BK9.F.Quota

end

/-! ## RegularEnd -/

section
open Finset
namespace BK9.F.Quota
open Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Finset (Finset V)} {Q A T : Finset V} {n : ℕ} {a i j : V}
  {b : V → Finset ℕ}

theorem Game.endgame (g : Game G b n X) (off : ∀ i ∈ cut X, b i = ∅)
    (free : ∀ Q ∈ X, ∃ i ∈ Q, extra G b X Q i = 0) :
    ∃ d, Fits G b n (cut X) d := by
  suffices ColOn G (cut X) n by
    obtain ⟨d,lt,e⟩ := this
    exact ⟨d,fun i m => ⟨lt _ m,by simp [off _ m]⟩,e⟩
  by_contra k
  obtain ⟨H,s,h⟩ := exists_crit _ k
  have drop (Q) (qm : Q ∈ X) : (H ∩ Q).card < n := by
    obtain ⟨v,vm,zero⟩ := free Q qm
    have vh : v ∉ H := by
      intro m
      have low := (h.le_degIn m).trans (degIn_mono s v)
      have eq := degIn_union (G := G) (g.drop qm) v
      rw [← cut_drop qm] at eq
      have := clique_deg (g.cl _ qm) vm
      unfold extra at zero
      omega
    exact (card_lt_card (ssubset_of_subset_of_ne inter_subset_right
      (fun e : H ∩ Q = Q => vh (mem_inter.mp (e.symm ▸ vm)).1))).trans_eq (g.cl _ qm).card_eq
  have cap (Q) (qm : Q ∈ X) (v) (vm : v ∈ H ∩ Q) :
      degIn G H v + 1 ≤ (H ∩ Q).card + 2 := by
    have out := g.max qm (mem_inter.mp vm).2
    have sub : anchors G H v ⊆ (H ∩ Q).erase v ∪ anchors G (cut (X.erase Q)) v := by
      intro i im
      obtain ⟨ih,e⟩ := mem_anchors.mp im
      by_cases iq : i ∈ Q
      · exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,mem_inter.mpr ⟨ih,iq⟩⟩)
      have ic := s ih
      rw [cut_drop qm] at ic
      exact mem_union_right _ (mem_anchors.mpr ⟨(mem_union.mp ic).resolve_left iq,e⟩)
    have u := (card_le_card sub).trans (card_union_le ..)
    rw [card_erase_of_mem vm] at u
    have d := card_pos.mpr (show (H ∩ Q).Nonempty from ⟨v,vm⟩)
    unfold extra degIn at out
    unfold degIn
    omega
  have e := g.ord
  have cl := h.clique_of_degIn_le (by omega) (by
    intro v vm
    obtain ⟨Q,q,i⟩ := mem_cut.mp (s vm)
    have := cap Q q v (mem_inter.mpr ⟨vm,i⟩)
    have := drop Q q
    omega)
  obtain ⟨i,im⟩ := h.nonempty
  obtain ⟨Q,q,iq⟩ := mem_cut.mp (s im)
  have z := drop Q q
  obtain ⟨j,jm,off⟩ := exists_mem_notMem_of_card_lt_card
    (show (H ∩ Q).card < H.card by rw [cl.card_eq];omega)
  obtain ⟨R,r,jr⟩ := mem_cut.mp (s jm)
  have ne : R ≠ Q := fun u => off (mem_inter.mpr ⟨jm,u ▸ jr⟩)
  have dis : Disjoint (H ∩ R) (H ∩ Q) := Disjoint.mono inter_subset_right inter_subset_right (g.dis r q ne)
  have bd := card_le_card (show H ∩ R ∪ (H ∩ Q) ⊆ H from union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint dis,cl.card_eq] at bd
  have := cap R r j (mem_inter.mpr ⟨jm,jr⟩)
  have := cap Q q i (mem_inter.mpr ⟨im,iq⟩)
  have := h.le_degIn jm
  have := h.le_degIn im
  omega
end BK9.F.Quota

end
