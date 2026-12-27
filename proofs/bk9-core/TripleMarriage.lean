import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

/-! A Hall criterion for choosing the fourth color.
See docs/TRIANGLE_MARRIAGE.md, sections 1 and 2. -/
namespace TripleMarriage
open Finset
abbrev C := Fin 3
variable {R G : Type*} [DecidableEq R] [DecidableEq G]

/-- Only the three indicated entries of each row are read. -/
structure Board (R G : Type*) where
  a : R → Finset G
  p : R → G → C
  three : ∀ r, (a r).card = 3

abbrev Paint (G : Type*) := G → Equiv.Perm C
namespace Board
variable (B : Board R G)

def read (f : Paint G) (r : R) (g : G) := f g (B.p r g)
def Bad (f : Paint G) (r : R) := Set.InjOn (B.read f r) ↑(B.a r)
def Block (f : Paint G) (r : R) (g : G) :=
  g ∈ B.a r ∧ ∃ h ∈ B.a r, h ≠ g ∧ B.read f r g = B.read f r h ∧
    Set.InjOn (B.read f r) ↑((B.a r).erase g)

def Only (T : Finset R) (f : Paint G) (r : R) :=
  r ∈ T ∧ B.Bad f r ∧ ∀ s ∈ T, s ≠ r → ¬ B.Bad f s

def turn (f : Paint G) (g : G) (x y : C) : Paint G :=
  Function.update f g ((f g).trans (Equiv.swap x y))

variable {B} {f : Paint G} {r s : R} {g : G} {x y : C}

omit [DecidableEq R] in
theorem off {h : G} (hne : h ≠ g) :
    B.read (turn f g x y) r h = B.read f r h := by
  simp [read, turn,hne]

omit [DecidableEq R] in
theorem on :
    B.read (turn f g x y) r g = Equiv.swap x y (B.read f r g) := by
  simp [read,turn]

omit [DecidableEq R] [DecidableEq G] in
theorem full (h : B.Bad f r) (c : C) :
    ∃ g ∈ B.a r, B.read f r g = c := by
  have e := eq_of_subset_of_card_le (subset_univ ((B.a r).image (B.read f r)))
    (by rw [card_image_of_injOn h,B.three]; decide)
  exact mem_image.mp (e.symm ▸ mem_univ c : c ∈ (B.a r).image (B.read f r))

omit [DecidableEq R] in
theorem repairs (h : B.Bad f r) (hg : g ∈ B.a r) (hx : B.read f r g = x)
    (ne : x ≠ y) : ¬ B.Bad (turn f g x y) r := by
  obtain ⟨k,hk,he⟩ := full h y
  have n : k ≠ g := fun e => ne (hx.symm.trans (e ▸ he))
  intro bad
  exact n (bad hk hg (by rw [off n,on,hx,he,Equiv.swap_apply_left]))

omit [DecidableEq R] in
theorem new_bad (old : ¬ B.Bad f s) (now : B.Bad (turn f g x y) s) :
    B.Block f s g ∧ (∀ h ∈ B.a s, B.read f s h ≠ B.read (turn f g x y) s g) ∧
      B.read (turn f g x y) s g ≠ B.read f s g := by
  have sub : Set.InjOn (B.read f s) ↑((B.a s).erase g) := by
    intro i hi j hj eq
    obtain ⟨ni,mi⟩ := mem_erase.mp hi
    obtain ⟨nj,mj⟩ := mem_erase.mp hj
    exact now mi mj (by rwa [off ni,off nj])
  have dup : g ∈ B.a s ∧ ∃ h ∈ B.a s, h ≠ g ∧ B.read f s g = B.read f s h := by
    by_contra hn
    apply old
    intro i hi j hj he
    by_cases a : i = g
    · subst i
      exact Classical.byContradiction fun n => hn ⟨hi,j,hj,Ne.symm n,he⟩
    by_cases b : j = g
    · subst j
      exact Classical.byContradiction fun n => hn ⟨hj,i,hi,n,he.symm⟩
    exact sub (mem_erase.mpr ⟨a,hi⟩) (mem_erase.mpr ⟨b,hj⟩) he
  obtain ⟨mg,k,mk,nk,eq⟩ := dup
  have changed : B.read (turn f g x y) s g ≠ B.read f s g :=
    fun h => nk (now mk mg (by rw [off nk, h,eq]))
  refine ⟨⟨mg,k,mk,nk,eq,sub⟩,?_,changed⟩
  intro i hi h
  by_cases a : i = g
  · subst i; exact changed h.symm
  exact a (now hi mg (by rwa [off a]))


omit [DecidableEq R] in
theorem separate {z : C} (old : ¬ B.Bad f s)
    (a : B.Bad (turn f g x y) s) (b : B.Bad (turn f g x z) s) (n : y ≠ z) :
    False := by
  obtain ⟨_,no,ha⟩ := new_bad old a
  have hb := (new_bad old b).2.2
  obtain ⟨k,hk,he⟩ := full b (B.read (turn f g x y) s g)
  by_cases e : k = g
  · subst k
    rw [on] at ha hb
    rw [on,on] at he
    by_cases h : B.read f s g = x
    · rw [h,Equiv.swap_apply_left,Equiv.swap_apply_left] at he
      exact n he.symm
    have u : B.read f s g = y := Classical.byContradiction fun l =>
      ha (Equiv.swap_apply_of_ne_of_ne h l)
    exact hb (Equiv.swap_apply_of_ne_of_ne h (u ▸ n))
  exact no k hk (by rwa [off e] at he)

def Critical (B : Board R G) (T : Finset R) :=
  (∀ f, ∃ r ∈ T, B.Bad f r) ∧ ∀ r ∈ T, ∃ f, B.Only T f r

def star (B : Board R G) (T : Finset R) (g : G) :=
  T.filter fun r => g ∈ B.a r

variable {T : Finset R}

omit [DecidableEq R] in
theorem moves (H : B.Critical T) (o : B.Only T f r) (hg : g ∈ B.a r) :
    ∃ s t, s ∈ B.star T g ∧ t ∈ B.star T g ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
      B.Block f s g ∧ B.Block f t g ∧
      (∃ y, B.Bad (turn f g (B.read f r g) y) s) ∧
      (∃ y, B.Bad (turn f g (B.read f r g) y) t) := by
  have opts : ∀ x : C, ∃ y z : C, x ≠ y ∧ x ≠ z ∧ y ≠ z := by decide
  obtain ⟨y,z,xy,xz,yz⟩ := opts (B.read f r g)
  obtain ⟨s,ms,bs⟩ := H.1 (turn f g (B.read f r g) y)
  obtain ⟨t,mt,bt⟩ := H.1 (turn f g (B.read f r g) z)
  have ns : r ≠ s := fun h => repairs o.2.1 hg rfl xy (h.symm ▸ bs)
  have nt : r ≠ t := fun h => repairs o.2.1 hg rfl xz (h.symm ▸ bt)
  have os := o.2.2 s ms ns.symm
  have a := (new_bad os bs).1
  have b := (new_bad (o.2.2 t mt nt.symm) bt).1
  exact ⟨s,t,mem_filter.mpr ⟨ms,a.1⟩,mem_filter.mpr ⟨mt,b.1⟩,ns,nt,
    fun h => separate os bs (h.symm ▸ bt) yz,a,b,⟨y,bs⟩,⟨z,bt⟩⟩

theorem cubic (H : B.Critical T) (le : (T.biUnion B.a).card ≥ T.card)
    {g : G} (mg : g ∈ T.biUnion B.a) : (B.star T g).card = 3 := by
  have lower : ∀ i ∈ T.biUnion B.a, 3 ≤ (B.star T i).card := by
    intro i hi
    obtain ⟨a,ma,ia⟩ := mem_biUnion.mp hi
    obtain ⟨u,hu⟩ := H.2 a ma
    obtain ⟨b,c,mb,mc,ab,ac,bc,_⟩ := moves H hu ia
    have sub : ({a,b,c} : Finset R) ⊆ B.star T i := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨ma,ia⟩,mb,mc⟩
    exact (card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩) ▸ card_le_card sub
  by_contra ne
  have strict := sum_lt_sum lower ⟨g,mg,lt_of_le_of_ne (lower g mg) (Ne.symm ne)⟩
  have bound : (∑ i ∈ T.biUnion B.a, (B.star T i).card) ≤ ∑ _r ∈ T, (3 : ℕ) := by
    rw [show (∑ i ∈ T.biUnion B.a, (B.star T i).card) = _ from
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T.biUnion B.a)
        (t := T) (fun i a => i ∈ B.a a)]
    refine sum_le_sum fun a _ => ?_
    rw [← B.three a]
    exact card_le_card fun i hi => (mem_filter.mp hi).2
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at strict bound
  omega

def Twice (B : Board R G) (T : Finset R) :=
  ∀ g c, ((B.star T g).filter fun a => B.p a g = c).card ≤ 2

theorem list3 {a b c : R} {D : Finset R}
    (d : D.card = 3) (ma : a ∈ D) (mb : b ∈ D) (mc : c ∈ D)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∀ i ∈ D, i = a ∨ i = b ∨ i = c := by
  have e : ({a,b,c} : Finset R) = D :=
    eq_of_subset_of_card_le (by simp only [insert_subset_iff,singleton_subset_iff]
                                exact ⟨ma,mb,mc⟩)
      (by rw [d,card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩])
  rw [← e]
  simp

variable (H : B.Critical T) (le : T.card ≤ (T.biUnion B.a).card)
include H le

theorem link (o : B.Only T f r) (hg : g ∈ B.a r) (ms : s ∈ B.star T g)
    (n : s ≠ r) : B.Block f s g ∧ ∃ y, B.Bad (turn f g (B.read f r g) y) s := by
  obtain ⟨a,b,ma,mb,ra,rb,ab,la,lb,ya,yb⟩ := moves H o hg
  have d := cubic H le (mem_biUnion.mpr ⟨r,o.1,hg⟩)
  rcases list3 d (mem_filter.mpr ⟨o.1,hg⟩) ma mb ra rb ab s ms with e|e|e
  · exact (n e).elim
  · subst s; exact ⟨la,ya⟩
  · subst s; exact ⟨lb,yb⟩

variable (tw : B.Twice T)
include tw

theorem ports (mr : r ∈ B.star T g) (ms : s ∈ B.star T g) (n : r ≠ s) :
    B.p r g ≠ B.p s g := by
  intro e
  have d := cubic H le (mem_biUnion.mpr ⟨r,mem_filter.mp mr⟩)
  obtain ⟨t,mt,nt⟩ : ∃ t ∈ B.star T g, B.p t g ≠ B.p r g := by
    by_contra! fail
    have bd := tw g (B.p r g)
    rw [filter_true_of_mem fail,d] at bd
    omega
  obtain ⟨u,o⟩ := H.2 t (mem_filter.mp mt).1
  have nt' : u g (B.p t g) ≠ u g (B.p r g) := (u g).injective.ne nt
  have third : ∀ x y : C, x ≠ y → ∃ z, x ≠ z ∧ y ≠ z := by decide
  obtain ⟨z,tz,rz⟩ := third _ _ nt'
  obtain ⟨a,ma,ba⟩ := H.1 (turn u g (B.read u t g) z)
  have tg := (mem_filter.mp mt).2
  have at' : a ≠ t := fun eq => repairs o.2.1 tg rfl tz (eq ▸ ba)
  obtain ⟨bl,_,chg⟩ := new_bad (o.2.2 a ma at') ba
  have ae : B.p a g = B.p r g := by
    rcases list3 d mr ms mt n (fun h => nt (h ▸ rfl))
      (fun h => nt (h ▸ e.symm)) a (mem_filter.mpr ⟨ma,bl.1⟩) with h|h|h
    · rw [h]
    · rw [h,e]
    · exact (at' h).elim
  rw [on] at chg
  simp only [read,ae] at chg
  exact chg (Equiv.swap_apply_of_ne_of_ne nt'.symm rz)

theorem pass (o : B.Only T f r) (hg : g ∈ B.a r)
    (ms : s ∈ B.star T g) (n : s ≠ r) :
    ∃ u, B.Only T u s ∧ ∀ t ∈ T, t ≠ r → t ≠ s →
      ∀ i ∈ B.a t, B.read u t i = B.read f t i := by
  obtain ⟨y,hy⟩ := (link H le o hg ms n).2
  have st := (mem_filter.mp ms).1
  have mr : r ∈ B.star T g := mem_filter.mpr ⟨o.1,hg⟩
  have ch := (new_bad (o.2.2 s st n) hy).2.2
  rw [on] at ch
  have xr : B.read f s g ≠ B.read f r g :=
    (f g).injective.ne (ports H le tw ms mr n)
  have sy : B.read f s g = y := Classical.byContradiction fun k =>
    ch (Equiv.swap_apply_of_ne_of_ne xr k)
  let u := turn f g (B.read f r g) y
  have same : ∀ t ∈ T, t ≠ r → t ≠ s →
      ∀ i ∈ B.a t, B.read u t i = B.read f t i := by
    intro t mt nr ns i mi
    by_cases e : i = g
    · subst i
      have m : t ∈ B.star T g := mem_filter.mpr ⟨mt,mi⟩
      unfold u
      rw [on,← sy]
      exact Equiv.swap_apply_of_ne_of_ne
        ((f g).injective.ne (ports H le tw m mr nr))
        ((f g).injective.ne (ports H le tw m ms ns))
    exact off e
  refine ⟨u,⟨st,hy,?_⟩,same⟩
  intro t mt ns bad
  by_cases nr : t = r
  · subst t
    exact repairs o.2.1 hg rfl (sy ▸ xr.symm) bad
  apply o.2.2 t mt nr
  intro i hi j hj e
  exact bad hi hj (by rw [same t mt nr ns i hi,same t mt nr ns j hj,e])

/-- A certificate for a set of visited rows. The colorings may differ
inside the set, but all readings outside it still agree with f. -/
def Visit (B : Board R G) (T : Finset R) (f : Paint G) (U : Finset R) :=
  (∀ a ∈ U, ∃ u, B.Only T u a ∧ ∀ b ∈ T, b ∉ U →
    ∀ i ∈ B.a b, B.read u b i = B.read f b i) ∧
  ∀ i ∈ U.biUnion B.a, ∃ a ∈ B.star T i, ∀ b ∈ B.star T i, b ≠ a → B.Block f b i

omit H le tw [DecidableEq R] in
theorem same_block {u : Paint G}
    (e : ∀ i ∈ B.a s, B.read u s i = B.read f s i) (b : B.Block u s g) :
    B.Block f s g := by
  obtain ⟨mg,k,mk,nk,he,inj⟩ := b
  refine ⟨mg,k,mk,nk,by rwa [← e g mg,← e k mk],?_⟩
  intro i hi j hj eq
  exact inj hi hj (by rw [e i (mem_erase.mp hi).2,e j (mem_erase.mp hj).2,eq])

theorem closed (o : B.Only T f r) :
    ∃ U ⊆ T, r ∈ U ∧ B.Visit T f U ∧ ∀ i ∈ U.biUnion B.a, B.star T i ⊆ U := by
  classical
  let A := T.powerset.filter fun U => r ∈ U ∧ B.Visit T f U
  have start : {r} ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr o.1),
      mem_singleton_self _,?_,?_⟩
    · intro a ma
      rw [mem_singleton.mp ma]
      exact ⟨f,o,fun _ _ _ _ _ => rfl⟩
    intro i hi
    rw [singleton_biUnion] at hi
    exact ⟨r,mem_filter.mpr ⟨o.1,hi⟩,fun _ mb n => (link H le o hi mb n).1⟩
  obtain ⟨U,mU,maxU⟩ := exists_max_image A card ⟨_,start⟩
  obtain ⟨sub,mr,v⟩ := mem_filter.mp mU
  refine ⟨U,mem_powerset.mp sub,mr,v,?_⟩
  intro i hi b mb
  by_contra n
  obtain ⟨a,ma,ia⟩ := mem_biUnion.mp hi
  obtain ⟨u,ou,eu⟩ := v.1 a ma
  obtain ⟨w,ow,ew⟩ := pass H le tw ou ia mb (fun h => n (h ▸ ma))
  have step : ∀ c ∈ T, c ∉ insert b U → ∀ j ∈ B.a c, B.read w c j = B.read f c j := by
    intro c mc nc j mj
    simp only [mem_insert,not_or] at nc
    exact (ew c mc (fun h => nc.2 (h ▸ ma)) nc.1 j mj).trans (eu c mc nc.2 j mj)
  have larger : insert b U ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨ow.1,mem_powerset.mp sub⟩),
      mem_insert_of_mem mr,?_,?_⟩
    · intro c mc
      rcases mem_insert.mp mc with h|h
      · subst c; exact ⟨w,ow,step⟩
      obtain ⟨l,ol,el⟩ := v.1 c h
      exact ⟨l,ol,fun d md nd => el d md (fun h => nd (mem_insert_of_mem h))⟩
    intro j mj
    by_cases old : j ∈ U.biUnion B.a
    · exact v.2 j old
    obtain ⟨d,md,jd⟩ := mem_biUnion.mp mj
    have db := (mem_insert.mp md).resolve_right fun h => old (mem_biUnion.mpr ⟨d,h,jd⟩)
    have jb : j ∈ B.a b := db ▸ jd
    refine ⟨b,mem_filter.mpr ⟨ow.1,jb⟩,?_⟩
    intro c mc cb
    obtain ⟨ct,jc⟩ := mem_filter.mp mc
    have out : c ∉ insert b U := by
      intro h
      exact old (mem_biUnion.mpr ⟨c,(mem_insert.mp h).resolve_left cb,jc⟩)
    exact same_block (step c ct out) (link H le ow jb mc cb).1
  have bad := maxU _ larger
  rw [card_insert_of_notMem n] at bad
  omega


omit H le tw [DecidableEq R] in
theorem blocker_bound (f : Paint G) (s : R) (D : Finset G)
    [DecidablePred (B.Block f s)] :
    (D.filter (B.Block f s)).card ≤ 2 := by
  by_cases h : ∃ i, B.Block f s i
  · obtain ⟨i,mi,k,mk,n,e,_⟩ := h
    apply le_trans _ (card_le_two (a := i) (b := k))
    apply card_le_card
    intro j mj
    by_cases ji : j = i
    · exact mem_insert.mpr (.inl ji)
    by_cases jk : j = k
    · exact mem_insert.mpr (.inr (mem_singleton.mpr jk))
    obtain ⟨_,_,_,_,_,inj⟩ := (mem_filter.mp mj).2
    exact (n (inj (mem_erase.mpr ⟨Ne.symm jk,mk⟩)
      (mem_erase.mpr ⟨Ne.symm ji,mi⟩) e.symm)).elim
  rw [filter_eq_empty_iff.mpr (fun i _ hi => h ⟨i,hi⟩)]
  simp

/-- The first visit to a group forces two blocks in the original coloring.
The root contributes no blocks at all. -/
theorem impossible (sparse : ∀ U ⊆ T, U.card ≤ (U.biUnion B.a).card) : False := by
  classical
  obtain ⟨r,mr,_⟩ := H.1 (fun _ => Equiv.refl _)
  obtain ⟨f,o⟩ := H.2 r mr
  obtain ⟨U,sub,mu,v,cl⟩ := closed H le tw o
  let D := U.biUnion B.a
  have lo : ∀ i ∈ D, 2 ≤ (bipartiteBelow (B.Block f) (U.erase r) i).card := by
    intro i mi
    obtain ⟨a,ma,h⟩ := v.2 i mi
    have d := cubic H le (show i ∈ T.biUnion B.a from by
      obtain ⟨j,mj,ij⟩ := mem_biUnion.mp mi
      exact mem_biUnion.mpr ⟨j,sub mj,ij⟩)
    have inc : (B.star T i).erase a ⊆ bipartiteBelow (B.Block f) (U.erase r) i := by
      intro b mb
      obtain ⟨ba,bt⟩ := mem_erase.mp mb
      have bl := h b bt ba
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,cl i mi bt⟩,bl⟩
      intro br
      subst b
      obtain ⟨m,k,mk,n,e,_⟩ := bl
      exact n (o.2.1 mk m e.symm)
    have count := card_le_card inc
    rwa [card_erase_of_mem ma,d] at count
  have count := card_mul_le_card_mul (t := U.erase r) (s := D)
    (fun i a => B.Block f a i) lo (fun b _ => blocker_bound (B := B) f b D)
  have cover : U.card ≤ D.card := sparse U sub
  rw [card_erase_of_mem mu] at count
  have pos := card_pos.mpr (show U.Nonempty from ⟨_,mu⟩)
  omega


omit H le tw in
theorem color (bound : B.Twice T) (sparse : ∀ U ⊆ T, U.card ≤ (U.biUnion B.a).card) :
    ∃ f, ∀ r ∈ T, ¬ B.Bad f r := by
  classical
  by_contra! fail
  let A := T.powerset.filter fun U => ∀ f, ∃ r ∈ U, B.Bad f r
  obtain ⟨W,mw,minW⟩ := exists_min_image A card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl T),fail⟩⟩
  obtain ⟨sub,unsat⟩ := mem_filter.mp mw
  have inc := mem_powerset.mp sub
  have crit : B.Critical W := by
    refine ⟨unsat,?_⟩
    intro a ma
    have small : W.erase a ∉ A := by
      intro m
      exact (Nat.not_lt_of_le (minW _ m)) (card_erase_lt_of_mem ma)
    have neg : ¬ ∀ u, ∃ r ∈ W.erase a, B.Bad u r :=
      fun h => small (mem_filter.mpr ⟨mem_powerset.mpr
        (Subset.trans (erase_subset _ _) inc), h⟩)
    push Not at neg
    obtain ⟨u,ok⟩ := neg
    obtain ⟨r,mr,bad⟩ := unsat u
    have e : r = a := Classical.byContradiction fun n => ok r (mem_erase.mpr ⟨n,mr⟩) bad
    subst r
    exact ⟨u,ma,bad,fun b mb n => ok b (mem_erase.mpr ⟨n,mb⟩)⟩
  refine impossible crit (sparse W inc) ?_ (fun U h => sparse U (Subset.trans h inc))
  intro i c
  refine le_trans (card_le_card ?_) (bound i c)
  exact filter_subset_filter _ (filter_subset_filter _ inc)
end Board


/-- The input after reserving color four at the compulsory vertices.
A row lists its three remaining neighbors. A movable mark is permitted
only at a port both of whose low neighbors are already covered. -/
abbrev P := Fin 4

structure Plan (R G : Type*) where
  a : R → Finset G
  three : ∀ r, (a r).card = 3
  p : R → G → P
  allow : G → Finset P
  available : ∀ i, (allow i).Nonempty

namespace Plan
variable (L : Plan R G)

def slots (r : R) : Finset (G × Bool) :=
  (L.a r).biUnion fun i =>
    if L.p r i ∈ L.allow i then {(i,false),(i,true)} else {(i,false)}

omit [DecidableEq R] in
theorem slot {r : R} {i : G} {b : Bool} :
    (i,b) ∈ L.slots r ↔ i ∈ L.a r ∧ (b = true → L.p r i ∈ L.allow i) := by
  rw [slots,mem_biUnion]
  constructor
  · rintro ⟨j,m,h⟩
    split at h
    · simp only [mem_insert,mem_singleton,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
    · simp only [mem_singleton,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [m]
  rintro ⟨m,h⟩
  exact ⟨i,m,by cases b <;> split <;> simp_all⟩

def load (U : Finset R) (i : G) (x : P) :=
  (U.filter fun r => i ∈ L.a r ∧ L.p r i = x).card

def fourth : P := 3
def hide (x y : P) : C := ⟨(Equiv.swap x fourth y).val % 3, Nat.mod_lt _ (by decide)⟩

theorem separate {x y z : P} (ny : y ≠ x) (nz : z ≠ x)
    (h : hide x y = hide x z) : y = z := by
  revert x y z
  decide

def dropMark (m : G → P) : Board R G :=
  ⟨L.a,fun r i => hide (m i) (L.p r i),L.three⟩

def active (m : G → P) (r : R) := ∀ i ∈ L.a r, L.p r i ≠ m i

def extend (x : P) (f : Equiv.Perm C) (y : P) : P :=
  if y = x then fourth else (f (hide x y)).castSucc

theorem marked (x : P) (f : Equiv.Perm C) (y : P) :
    extend x f y = fourth ↔ y = x := by
  unfold extend
  split
  · simp_all
  · have n : ∀ c : C, c.castSucc ≠ fourth := by decide
    simp_all

theorem proper (x : P) (f : Equiv.Perm C) : Function.Injective (extend x f) := by
  intro y z h
  by_cases ny : y = x
  · exact ny.trans (((marked x f z).mp (h ▸ (marked x f y).mpr ny)).symm)
  have nz : z ≠ x := fun e => ny ((marked x f y).mp (h.trans ((marked x f z).mpr e)))
  simp only [extend,ite_eq_right ny,ite_eq_right nz] at h
  exact separate ny nz (f.injective (Fin.castSucc_injective _ h))


def Solved : Prop :=
  ∃ c : G → P → P, (∀ i, Function.Injective (c i)) ∧
    (∀ i x, c i x = fourth → x ∈ L.allow i) ∧
    ∀ r, (∃ i ∈ L.a r, c i (L.p r i) = fourth) ∨
      ¬ Set.InjOn (fun i => c i (L.p r i)) ↑(L.a r)

variable [Fintype R]

theorem marriage (two : ∀ i x, L.load univ i x ≤ 2)
    (hall : ∀ U : Finset R, U.card ≤ (U.biUnion L.slots).card) : L.Solved := by
  classical
  obtain ⟨w,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' L.slots).mp hall
  have choose : ∀ i, ∃ x ∈ L.allow i, ∀ r, w r = (i,true) → L.p r i = x := by
    intro i
    by_cases e : ∃ r, w r = (i,true)
    · obtain ⟨r,hr⟩ := e
      exact ⟨L.p r i,(L.slot.mp (hr ▸ ok r)).2 rfl,fun s hs => by rw [inj (hs.trans hr.symm)]⟩
    obtain ⟨x,mx⟩ := L.available i
    exact ⟨x,mx,fun r h => (e ⟨r,h⟩).elim⟩
  choose m hm using choose
  let D := univ.filter (L.active m)
  have twin : (L.dropMark m).Twice D := by
    intro i c
    let F := ((L.dropMark m).star D i).filter fun r => (L.dropMark m).p r i = c
    change F.card ≤ 2
    by_cases h : F.Nonempty
    · obtain ⟨s,ms⟩ := h
      have entry : ∀ r ∈ F, i ∈ L.a r ∧ L.p r i ≠ m i ∧ hide (m i) (L.p r i) = c := by
        intro r mr
        obtain ⟨d,e⟩ := mem_filter.mp mr
        obtain ⟨u,a⟩ := mem_filter.mp d
        exact ⟨a,(mem_filter.mp u).2 i a,e⟩
      refine le_trans (card_le_card ?_) (two i (L.p s i))
      intro r mr
      obtain ⟨a,b,e⟩ := entry r mr
      exact mem_filter.mpr ⟨mem_univ _,a,
        separate b (entry s ms).2.1 (e.trans (entry s ms).2.2.symm)⟩
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    decide
  have sparse : ∀ U ⊆ D, U.card ≤ (U.biUnion L.a).card := by
    intro U sub
    have desc : ∀ r ∈ U, (w r).1 ∈ L.a r ∧ (w r).2 = false := by
      intro r mr
      have h := L.slot.mp (show ((w r).1,(w r).2) ∈ L.slots r from ok r)
      refine ⟨h.1,?_⟩
      by_contra! n
      have t : (w r).2 = true := by cases k : (w r).2 <;> simp_all
      exact (mem_filter.mp (sub mr)).2 _ h.1 ((hm _).2 r (by rw [← t]))
    exact card_le_card_of_injOn (fun r => (w r).1)
      (fun r mr => mem_biUnion.mpr ⟨r,mr,(desc r mr).1⟩)
      (fun r mr s ms e => inj (Prod.ext e ((desc r mr).2.trans (desc s ms).2.symm)))
  obtain ⟨f,good⟩ := Board.color twin sparse
  refine ⟨fun i => extend (m i) (f i),fun i => proper _ _,fun i x hx => ?_,?_⟩
  · rw [(marked _ _ _).mp hx]; exact (hm i).1
  intro r
  by_cases a : L.active m r
  · right
    intro bad
    apply good r (mem_filter.mpr ⟨mem_univ _,a⟩)
    intro i mi j mj e
    apply bad mi mj
    simp only [extend,ite_eq_right (a i mi),ite_eq_right (a j mj)]
    exact congrArg Fin.castSucc e
  left
  unfold active at a
  push Not at a
  obtain ⟨i,mi,e⟩ := a
  exact ⟨i,mi,(marked _ _ _).mpr e⟩


#print axioms marriage
end Plan
#print axioms Board.color
end TripleMarriage
