import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union

/-! Deleting a selector and moving its attachment points.
An edge is a row, so parallel edges keep their separate identities. -/
namespace TripleSaturated
open Finset
open scoped Classical
abbrev C := Fin 3
variable {V E U : Type}

structure Board (V E U : Type) where
  inc : V → Finset E
  far : V → E → V
  other : ∀ v e, e ∈ inc v → e ∈ inc (far v e) ∧ far v e ≠ v
  ends : ∀ v w e, e ∈ inc v → e ∈ inc w → w ≠ v → far v e = w
  label : E → U
  port : E → C
  degree : ∀ v, (inc v).card ≤ 4
  slot : U → C → Finset E
  uses : ∀ e g p, e ∈ slot g p ↔ label e = g ∧ port e = p
  cap : ∀ g p, (slot g p).card ≤ 2

namespace Board
variable (D : Board V E U) {S : Finset V} {K : Finset U} {x y : V} {g : U}

noncomputable def active (K : Finset U) (x : V) :=
  (D.inc x).filter (fun e => D.label e ∈ K)

def Clear (K : Finset U) (c : V → Bool) :=
  ∀ g ∈ K, ∃ p, ∀ e ∈ D.slot g p, ∀ u v, e ∈ D.inc u → e ∈ D.inc v → c u = c v

def Together (K : Finset U) (S : Finset V) :=
  ∀ c, D.Clear K c → ∀ x ∈ S, ∀ y ∈ S, c x = c y

structure Guard (K : Finset U) (x : V) (g : U) where
  live : g ∈ K
  row : C → E
  touch : ∀ p, row p ∈ D.inc x
  slot : ∀ p, row p ∈ D.slot g p
  all : D.active K x = univ.image row

theorem Guard.label {D : Board V E U} (a : D.Guard K x g) (p : C) :
    D.label (a.row p) = g := ((D.uses _ _ _).mp (a.slot p)).1

theorem Guard.inj {D : Board V E U} (a : D.Guard K x g) : Function.Injective a.row := by
  have e (p : C) : D.port (a.row p) = p := ((D.uses _ _ _).mp (a.slot p)).2
  exact Function.LeftInverse.injective (show Function.LeftInverse D.port a.row from e)

theorem Guard.only {D : Board V E U} (a : D.Guard K x g) {e : E}
    (hit : e ∈ D.inc x) (live : D.label e ∈ K) : D.label e = g := by
  have h : e ∈ D.active K x := mem_filter.mpr ⟨hit,live⟩
  rw [a.all] at h
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  exact a.label p

theorem Guard.count {D : Board V E U} (a : D.Guard K x g) : (D.active K x).card = 3 := by
  rw [a.all,card_image_of_injective _ a.inj,card_univ]
  rfl

theorem supply (group : D.Together K S) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    ∃ g ∈ K, ∀ p, ∃ e ∈ D.slot g p, e ∈ D.inc x := by
  classical
  by_contra! bad
  have c : D.Clear K (fun v => decide (v = x)) := by
    intro s hs
    obtain ⟨p,hp⟩ := bad s hs
    refine ⟨p,fun e he u v a b => ?_⟩
    have ux : u ≠ x := by rintro rfl; exact hp e he a
    have vx : v ≠ x := by rintro rfl; exact hp e he b
    simp [ux,vx]
  have := group _ c x hx y hy
  simp [Ne.symm ne] at this

theorem guarded (group : D.Together K S) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (low : (D.active K x).card ≤ 3) : ∃ g, Nonempty (D.Guard K x g) := by
  classical
  obtain ⟨u,h,b⟩ := D.supply group hx hy ne
  choose row slot touch using b
  have sub : univ.image row ⊆ D.active K x := by
    intro e he
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    have l := ((D.uses _ _ _).mp (slot p)).1
    exact mem_filter.mpr ⟨touch p,l.symm ▸ h⟩
  have inj : Function.Injective row := Function.LeftInverse.injective
    (show Function.LeftInverse D.port row from fun p => ((D.uses _ _ _).mp (slot p)).2)
  refine ⟨u,⟨h,row,touch,slot,(eq_of_subset_of_card_le sub ?_).symm⟩⟩
  rw [card_image_of_injective _ inj,card_univ]
  exact low

theorem min_three (group : D.Together K S) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    3 ≤ (D.active K x).card := by
  by_contra! low
  obtain ⟨_,⟨a⟩⟩ := D.guarded group hx hy ne (by omega)
  have := a.count
  omega

theorem Guard.unique {D : Board V E U} (a : D.Guard K x g) (p : C) {e : E}
    (h : e ∈ D.slot g p) (t : e ∈ D.inc x) : a.row p = e := by
  obtain ⟨l,v⟩ := (D.uses _ _ _).mp h
  have hit : e ∈ D.active K x := mem_filter.mpr ⟨t,l.symm ▸ a.live⟩
  rw [a.all] at hit
  obtain ⟨q,_,rfl⟩ := mem_image.mp hit
  have := ((D.uses _ _ _).mp (a.slot q)).2
  rw [← v,this]

def Low (K : Finset U) (S : Finset V) := ∀ v ∈ S, (D.active K v).card ≤ 3

def Outside (K : Finset U) (S : Finset V) :=
  ∀ v ∈ S, ∀ e ∈ D.active K v, D.far v e ∉ S

/-- A pair of demands cannot share an edge in a group of three or
more. Put them on one side. Their common port is now clear. -/
theorem outside (group : D.Together K S) (low : D.Low K S) (many : 3 ≤ S.card) :
    D.Outside K S := by
  classical
  intro u hu e he hv
  let v := D.far u e
  obtain ⟨tu,live⟩ := mem_filter.mp he
  obtain ⟨tv,ne⟩ := D.other _ _ tu
  have vn : v ≠ u := ne
  have vv : v ∈ S := hv
  obtain ⟨l,⟨a⟩⟩ := D.guarded group hu vv (Ne.symm vn) (low _ hu)
  obtain ⟨m,⟨b⟩⟩ := D.guarded group vv hu vn (low _ vv)
  have ll := a.only tu live
  have mm := b.only tv live
  subst l m
  let B : Finset V := {u,v}
  obtain ⟨w,hw,wo⟩ := show ∃ w ∈ S, w ∉ B from by
    by_contra! h
    have le := card_le_card (show S ⊆ B from h)
    have eq : B.card = 2 := card_pair (Ne.symm vn)
    omega
  have ok : D.Clear K (fun j => decide (j ∈ B)) := by
    intro t ht
    refine ⟨D.port e,fun f hf i j fi fj => ?_⟩
    have imp (z : V) (fz : f ∈ D.inc z) (hz : z ∈ B) : e = f := by
      obtain ⟨fl,fp⟩ := (D.uses _ _ _).mp hf
      have sl := (D.uses e (D.label e) (D.port e)).mpr ⟨rfl,rfl⟩
      rcases mem_insert.mp hz with rfl|h
      · have h := (a.only fz (fl.symm ▸ ht)).symm.trans fl
        rw [← h] at hf
        exact (a.unique _ sl tu).symm.trans (a.unique _ hf fz)
      · rw [mem_singleton.mp h] at fz
        have q := (b.only fz (fl.symm ▸ ht)).symm.trans fl
        rw [← q] at hf
        exact (b.unique _ sl tv).symm.trans (b.unique _ hf fz)
    have inside (z : V) (ez : e ∈ D.inc z) : z ∈ B := by
      by_cases zu : z = u
      · simp [B,zu]
      exact mem_insert_of_mem (mem_singleton.mpr (D.ends _ _ _ tu ez zu).symm)
    by_cases ef : e = f
    · subst f
      simp [inside i fi,inside j fj]
    simp [mt (imp i fi) ef,mt (imp j fj) ef]
  have h := group _ ok u hu w hw
  have ub : u ∈ B := mem_insert_self _ _
  simp [ub,wo] at h

variable (a : D.Guard K x g) (b : D.Guard K y g)

def Out (a : D.Guard K x g) (p : C) := D.far x (a.row p)
theorem out_ne (a : D.Guard K x g) (p : C) : Out D a p ≠ x :=
  (D.other _ _ (a.touch p)).2

theorem out_mem (a : D.Guard K x g) (p : C) : a.row p ∈ D.inc (Out D a p) :=
  (D.other _ _ (a.touch p)).1

theorem out_ext (a : D.Guard K x g) (ex : D.Outside K S) (hx : x ∈ S) (p : C) :
    Out D a p ∉ S :=
  ex x hx _ (mem_filter.mpr ⟨a.touch p,(a.label p).symm ▸ a.live⟩)

def Uses (a : D.Guard K x g) (b : D.Guard K y g) (p : C) :=
  ∀ e ∈ D.slot g p, e = a.row p ∨ e = b.row p

theorem double (a : D.Guard K x g) (b : D.Guard K y g) (ex : D.Outside K S)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (p : C) : D.Uses a b p := by
  classical
  have diff : a.row p ≠ b.row p := by
    intro e
    have hit : a.row p ∈ D.inc y := e.symm ▸ b.touch p
    have := D.ends x y _ (a.touch p) hit (Ne.symm ne)
    exact D.out_ext a ex hx p (by unfold Out; rw [this]; exact hy)
  have sub : ({a.row p,b.row p} : Finset E) ⊆ D.slot g p :=
    insert_subset (a.slot p) (singleton_subset_iff.mpr (b.slot p))
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair diff]; exact D.cap g p)
  intro e he
  simpa using (show e ∈ ({a.row p,b.row p} : Finset E) by rw [eq]; exact he)

theorem single (a : D.Guard K x g) (p : C) (c : (D.slot g p).card ≤ 1) :
    D.Uses a a p := by
  classical
  have eq := eq_of_subset_of_card_le (singleton_subset_iff.mpr (a.slot p))
    (by rw [card_singleton]; exact c)
  intro e he
  exact Or.inl (mem_singleton.mp (eq.symm ▸ he))

/-- Draw one or both demanded leaves onto their neighbors. A cut on
the remaining colors lifts by assigning the leaves the values there. -/
theorem lift (a : D.Guard K x g) (b : D.Guard K y g) (ex : D.Outside K S)
    (hx : x ∈ S) (hy : y ∈ S) (group : D.Together K S)
    (J : Finset C) (use : ∀ p ∈ J, D.Uses a b p) :
    ∀ c, D.Clear (K.erase g) c → ∀ p ∈ J, ∀ w ∈ S, w ≠ x → w ≠ y →
      c (D.Out a p) = c w := by
  classical
  intro c ok p hp w hw wx wy
  let h (v : V) := if v = x then c (D.Out a p) else if v = y then c (D.Out b p) else c v
  have fixed (u : V) (out : u ∉ S) : h u = c u := by
    have nx : u ≠ x := fun e => out (e.symm ▸ hx)
    have ny : u ≠ y := fun e => out (e.symm ▸ hy)
    simp [h,nx,ny]
  have xa : h x = h (D.Out a p) := by rw [fixed _ (D.out_ext a ex hx p)]; simp [h]
  have yb : h y = h (D.Out b p) := by
    rw [fixed _ (D.out_ext b ex hy p)]
    by_cases eq : y = x
    · subst y
      have e := a.unique p (b.slot p) (b.touch p)
      simp [h,Out,e]
    simp [h,eq]
  have same {v : V} (t : D.Guard K v g) (hv : h v = h (D.Out t p))
      (i : V) (hit : t.row p ∈ D.inc i) : h i = h v := by
    by_cases e : i = v
    · rw [e]
    exact (congrArg h (D.ends v i _ (t.touch p) hit e).symm).trans hv.symm
  have clear : D.Clear K h := by
    intro l hl
    by_cases eq : l = g
    · subst l
      refine ⟨p,fun e he i j ie je => ?_⟩
      rcases use p hp e he with rfl|rfl
      · exact (same a xa i ie).trans (same a xa j je).symm
      exact (same b yb i ie).trans (same b yb j je).symm
    obtain ⟨q,hq⟩ := ok l (mem_erase.mpr ⟨eq,hl⟩)
    refine ⟨q,fun e he i j ie je => ?_⟩
    have stay (v : V) (hit : e ∈ D.inc v) : h v = c v := by
      have lab := ((D.uses _ _ _).mp he).1
      have nx : v ≠ x := fun k => eq (lab.symm.trans (a.only (k ▸ hit) (lab.symm ▸ hl)))
      have ny : v ≠ y := fun k => eq (lab.symm.trans (b.only (k ▸ hit) (lab.symm ▸ hl)))
      simp [h,nx,ny]
    rw [stay i ie,stay j je]
    exact hq e he i j ie je
  simpa [h,wx,wy] using group h clear x hx w hw

/-- Include all far ends (from one or both leaves) reached via the
ports entirely accounted for at the leaves. -/
noncomputable def Back (S : Finset V) (x y : V) := (S.erase x).erase y
noncomputable def newSet (a : D.Guard K x g) (b : D.Guard K y g) (S : Finset V)
    (J : Finset C) :=
  Back S x y ∪ (J.image (D.Out a) ∪ J.image (D.Out b))

theorem move (a : D.Guard K x g) (b : D.Guard K y g) (ex : D.Outside K S)
    (hx : x ∈ S) (hy : y ∈ S) (group : D.Together K S)
    (rem : (Back S x y).Nonempty) (J : Finset C) (jn : J.Nonempty)
    (use : ∀ p ∈ J, D.Uses a b p) :
    D.Together (K.erase g) (D.newSet a b S J) := by
  classical
  obtain ⟨w,hw⟩ := rem
  obtain ⟨wy,h⟩ := mem_erase.mp hw
  obtain ⟨wx,ws⟩ := mem_erase.mp h
  intro c ok
  have first := D.lift a b ex hx hy group J use c ok
  have second := D.lift b a ex hy hx group J (fun p hp e he => (use p hp e he).symm) c ok
  have eq (v : V) (hv : v ∈ D.newSet a b S J) : c v = c w := by
    rcases mem_union.mp hv with old|new
    · obtain ⟨vy,h⟩ := mem_erase.mp old
      obtain ⟨vx,vs⟩ := mem_erase.mp h
      obtain ⟨p,hp⟩ := jn
      exact (first p hp v vs vx vy).symm.trans (first p hp w ws wx wy)
    rcases mem_union.mp new with l|r
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp l
      exact first p hp w ws wx wy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp r
    exact second p hp w ws wy wx
  exact fun i hi j hj => (eq i hi).trans (eq j hj).symm

theorem reduce (a : D.Guard K x g) (b : D.Guard K y g) (ex : D.Outside K S)
    (hx : x ∈ S) (hy : y ∈ S) (group : D.Together K S) (low : D.Low K S)
    (rem : (Back S x y).Nonempty) (J : Finset C) (jn : J.Nonempty)
    (use : ∀ p ∈ J, D.Uses a b p) :
    ∃ T, D.Together (K.erase g) T ∧ D.Low (K.erase g) T ∧
      Back S x y ⊆ T ∧ (Back S x y).card + J.card ≤ T.card := by
  classical
  let T := D.newSet a b S J
  let L := K.erase g
  have together := D.move a b ex hx hy group rem J jn use
  have base : Back S x y ⊆ T := subset_union_left
  have sub (v : V) : D.active L v ⊆ D.active K v := by
    intro e he
    obtain ⟨t,l⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨t,(mem_erase.mp l).2⟩
  have skipEdge {v : V} (t : D.Guard K v g) (p : C) :
      D.active L (D.Out t p) ⊆ (D.inc (D.Out t p)).erase (t.row p) := by
    intro e he
    obtain ⟨i,j⟩ := mem_filter.mp he
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp j).1 (h.symm ▸ t.label p),i⟩
  have lim {v : V} (t : D.Guard K v g) (p : C) :
      (D.active L (D.Out t p)).card ≤ 3 := by
    have := card_le_card (skipEdge t p)
    have := card_erase_add_one (D.out_mem t p)
    have := D.degree (D.Out t p)
    omega
  have fresh : Set.InjOn (D.Out a) J := by
    intro i hi j _ eq
    by_contra ne
    obtain ⟨w,hw⟩ := rem
    have ws : w ∈ S := (mem_erase.mp (mem_erase.mp hw).2).2
    have lo := D.min_three together (show D.Out a i ∈ T from
      mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨i,hi,rfl⟩)))
      (base hw) (fun e => D.out_ext a ex hx i (e.symm ▸ ws))
    have inside := D.out_mem a j
    rw [← eq] at inside
    have ej := mem_erase.mpr (show a.row j ≠ a.row i ∧ a.row j ∈ D.inc (D.Out a i)
      from ⟨a.inj.ne (Ne.symm ne),inside⟩)
    have sub' := skipEdge a j
    rw [← eq] at sub'
    have k := card_le_card (show D.active L (D.Out a i) ⊆
        ((D.inc (D.Out a i)).erase (a.row i)).erase (a.row j) from
      fun _ he => mem_erase.mpr ⟨(mem_erase.mp (sub' he)).1,skipEdge a i he⟩)
    have := card_erase_add_one ej
    have := card_erase_add_one (D.out_mem a i)
    have := D.degree (D.Out a i)
    unfold L at k
    omega
  refine ⟨T,together,?_,base,?_⟩
  · intro v hv
    rcases mem_union.mp hv with u|s
    · exact (card_le_card (sub _)).trans (low _ (mem_erase.mp (mem_erase.mp u).2).2)
    rcases mem_union.mp s with h|h
    · obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact lim a p
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact lim b p
  · have dis : Disjoint (Back S x y) (J.image (D.Out a)) := by
      refine disjoint_left.mpr ?_
      intro v hv h
      obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact D.out_ext a ex hx p (mem_erase.mp (mem_erase.mp hv).2).2
    have k := card_le_card (show Back S x y ∪ J.image (D.Out a) ⊆ T from
      union_subset base (fun _ h => mem_union_right _ (mem_union_left _ h)))
    rwa [card_union_of_disjoint dis,card_image_of_injOn fresh] at k

def Full (g : U) := ∀ p, (D.slot g p).card = 2

theorem delete_one (a : D.Guard K x g) (ex : D.Outside K S)
    (hx : x ∈ S) (group : D.Together K S) (low : D.Low K S)
    (many : 2 ≤ S.card) (J : Finset C) (jn : J.Nonempty)
    (use : ∀ p ∈ J, (D.slot g p).card ≤ 1) :
    ∃ T, D.Together (K.erase g) T ∧ D.Low (K.erase g) T ∧
      S.erase x ⊆ T ∧ S.card + J.card ≤ T.card + 1 := by
  classical
  have e : Back S x x = S.erase x := by simp [Back]
  have k := card_erase_add_one hx
  have ne : (Back S x x).Nonempty := by rw [e,← card_pos]; omega
  obtain ⟨T,h,l,s,c⟩ := D.reduce a a ex hx hx group low ne J jn
    (fun p hp => D.single a p (use p hp))
  rw [e] at c s
  exact ⟨T,h,l,s,by omega⟩

/-- For every port there is a separating cut which the other labels
can avoid and on which this port's edge at the demand stays internal.
Its second edge must therefore cross. -/
def Essential (S : Finset V) (a : D.Guard K x g) :=
  ∀ p, ∃ c : V → Bool, D.Clear (K.erase g) c ∧
    (∃ i ∈ S, ∃ j ∈ S, c i ≠ c j) ∧ c x = c (D.Out a p) ∧
    ∃ e ∈ D.slot g p, e ≠ a.row p ∧ ∃ i j, e ∈ D.inc i ∧ e ∈ D.inc j ∧ c i ≠ c j

theorem essential (a : D.Guard K x g) (ex : D.Outside K S)
    (hx : x ∈ S) (group : D.Together K S) (low : D.Low K S)
    (minimum : ∀ T, D.Together (K.erase g) T → D.Low (K.erase g) T →
       S.card ≤ T.card → False) : D.Essential S a := by
  classical
  intro p
  let u := D.Out a p
  have out : u ∉ S := D.out_ext a ex hx p
  let T := insert u (S.erase x)
  have size : S.card ≤ T.card := by
    have k := card_erase_add_one hx
    unfold T
    rw [card_insert_of_notMem (show u ∉ S.erase x from fun e => out (mem_erase.mp e).2)]
    exact k.ge
  have lim : D.Low (K.erase g) T := by
    intro v hv
    rcases mem_insert.mp hv with eq|h
    · subst v
      have sub : D.active (K.erase g) u ⊆ (D.inc u).erase (a.row p) := by
        intro e he
        obtain ⟨i,j⟩ := mem_filter.mp he
        exact mem_erase.mpr ⟨fun h => (mem_erase.mp j).1 (h.symm ▸ a.label p),i⟩
      have := card_le_card sub
      have m := card_erase_add_one (show a.row p ∈ D.inc u from D.out_mem a p)
      have := D.degree u
      omega
    apply le_trans _ (low v (mem_erase.mp h).2)
    apply card_le_card
    intro e he
    obtain ⟨i,j⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨i,(mem_erase.mp j).2⟩
  have split : ¬ D.Together (K.erase g) T := fun h => minimum T h lim size
  unfold Together at split
  push Not at split
  obtain ⟨h,clear,i,hi,j,hj,ne⟩ := split
  let c (v : V) := if v = x then h u else h v
  have cc : D.Clear (K.erase g) c := by
    intro t ht
    obtain ⟨q,ok⟩ := clear t ht
    refine ⟨q,fun e he v w ev ew => ?_⟩
    have same (z : V) (ez : e ∈ D.inc z) : c z = h z := by
      have l := ((D.uses _ _ _).mp he).1
      have n : z ≠ x := by
        rintro rfl
        exact (mem_erase.mp ht).1 (l.symm.trans (a.only ez (l.symm ▸ (mem_erase.mp ht).2)))
      simp [c,n]
    rw [same v ev,same w ew]
    exact ok _ he _ _ ev ew
  have back (v : V) (hv : v ∈ T) : ∃ w ∈ S, c w = h v := by
    rcases mem_insert.mp hv with rfl|t
    · exact ⟨x,hx,by simp [c]⟩
    exact ⟨v,(mem_erase.mp t).2,by simp [c,(mem_erase.mp t).1]⟩
  obtain ⟨v,vs,cv⟩ := back i hi
  obtain ⟨w,ws,cw⟩ := back j hj
  have diff : c v ≠ c w := by rwa [cv,cw]
  have stay : c x = c (D.Out a p) := by simp [c,u]
  refine ⟨c,cc,⟨v,vs,w,ws,diff⟩,stay,?_⟩
  by_contra! miss
  apply diff
  apply group c _ v vs w ws
  intro t ht
  by_cases eq : t = g
  · subst t
    refine ⟨p,fun e he b d eb ed => ?_⟩
    by_cases hit : e = a.row p
    · subst e
      have same (z : V) (ez : a.row p ∈ D.inc z) : c z = c x := by
        by_cases zx : z = x
        · rw [zx]
        exact (congrArg c (D.ends x z _ (a.touch p) ez zx).symm).trans stay.symm
      exact (same b eb).trans (same d ed).symm
    exact miss e he hit b d eb ed
  exact cc t (mem_erase.mpr ⟨eq,ht⟩)

/-- At least three demands allow descent. No minimum board can have
a shared guard or a guard with even one clean port. -/
theorem saturated (group : D.Together K S) (low : D.Low K S)
    (many : 3 ≤ S.card) :
    ∃ M ⊆ K, S.card ≤ M.card ∧ ∀ u ∈ M, D.Full u ∧
      ∃ v, ∃ L ⊆ K, ∃ a : D.Guard L v u, ∃ B, D.Together L B ∧ v ∈ B ∧ D.Essential B a := by
  classical
  let bags := K.powerset.filter (fun L => ∃ B, S.card ≤ B.card ∧ D.Together L B ∧ D.Low L B)
  have start : K ∈ bags := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,S,le_rfl,group,low⟩
  obtain ⟨L,hl,minimal⟩ := exists_min_image bags Finset.card ⟨_,start⟩
  obtain ⟨lk,B,size,tog,small⟩ := mem_filter.mp hl
  have sub := mem_powerset.mp lk
  have large := many.trans size
  have ex := D.outside tog small large
  have no {u : U} (uL : u ∈ L) {T} (t : D.Together (L.erase u) T)
      (l : D.Low (L.erase u) T) (c : B.card ≤ T.card) : False := by
    have mem : L.erase u ∈ bags := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),T,size.trans c,t,l⟩
    exact (card_erase_lt_of_mem uL).not_ge (minimal _ mem)
  have get (v : ↥B) : ∃ u, Nonempty (D.Guard L v.val u) := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (B.erase v.val).card by
      have := card_erase_add_one v.property
      omega)
    exact D.guarded tog v.property (mem_erase.mp hw).2 (Ne.symm (mem_erase.mp hw).1)
      (small _ v.property)
  choose tag h using get
  have inj : Function.Injective tag := by
    intro v w eq
    by_contra diff
    have ne : v.val ≠ w.val := fun e => diff (Subtype.ext e)
    obtain ⟨a⟩ := h v
    have hw := h w
    rw [← eq] at hw
    obtain ⟨b⟩ := hw
    have back : (Back B v.val w.val).card + 2 = B.card := by
      have t := card_erase_add_one v.property
      have r := card_erase_add_one (mem_erase.mpr ⟨Ne.symm ne,w.property⟩)
      unfold Back
      omega
    have rem : (Back B v.val w.val).Nonempty := card_pos.mp (by omega)
    obtain ⟨T,t,l,_,k⟩ := D.reduce a b ex v.property w.property tog small rem univ
      univ_nonempty (fun p _ => D.double a b ex v.property w.property ne p)
    rw [card_univ,show Fintype.card C = 3 from rfl] at k
    exact no a.live t l (by omega)
  refine ⟨univ.image tag,?_,?_,?_⟩
  · intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact sub (h v).some.live
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact size
  · intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    obtain ⟨a⟩ := h v
    have important := D.essential a ex v.property tog small
      (fun _ t l k => no a.live t l k)
    refine ⟨?_,v.val,L,sub,a,B,tog,v.property,important⟩
    intro p
    obtain ⟨_,_,_,_,e,he,ne,_⟩ := important p
    have lo := card_le_card (show ({e,a.row p} : Finset E) ⊆ D.slot (tag v) p from
      insert_subset he (singleton_subset_iff.mpr (a.slot p)))
    rw [card_pair ne] at lo
    exact le_antisymm (D.cap _ _) lo

/-- Start with the two different terminal selectors. Their two clean
ports apiece lead to at least four demands in the smaller board. -/
theorem many_guards {t : U}
    (a : D.Guard K x g) (b : D.Guard K y t) (ne : x ≠ y) (diff : g ≠ t)
    {J I : Finset C} (twoJ : 2 ≤ J.card) (twoI : 2 ≤ I.card)
    (c : ∀ p ∈ J, (D.slot g p).card ≤ 1) (d : ∀ p ∈ I, (D.slot t p).card ≤ 1)
    (group : D.Together K {x,y}) :
    ∃ M ⊆ (K.erase g).erase t, J.card + I.card ≤ M.card ∧ ∀ u ∈ M, D.Full u ∧
      ∃ v, ∃ L ⊆ (K.erase g).erase t, ∃ a : D.Guard L v u,
        ∃ B, D.Together L B ∧ v ∈ B ∧ D.Essential B a := by
  classical
  have hx : x ∈ ({x,y} : Finset V) := by simp
  have hy : y ∈ ({x,y} : Finset V) := by simp
  have low : D.Low K {x,y} := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact a.count.le
    rw [mem_singleton.mp h]
    exact b.count.le
  have out : D.Outside K {x,y} := by
    intro z hz e he hv
    obtain ⟨i,l⟩ := mem_filter.mp he
    obtain ⟨j,n⟩ := D.other _ _ i
    simp only [mem_insert,mem_singleton] at hz hv
    rcases hz with rfl|h <;> rcases hv with k|k <;>
      first | exact n k | exact n (k.trans h.symm) |
        exact diff ((a.only i l).symm.trans (b.only (k ▸ j) l)) |
        exact diff ((a.only (k ▸ j) l).symm.trans (b.only (h ▸ i) l))
  have two : ({x,y} : Finset V).card = 2 := card_pair ne
  obtain ⟨T,tt,tl,sub,ts⟩ := D.delete_one a out hx group low two.ge J (card_pos.mp (by omega)) c
  have yt := sub (mem_erase.mpr ⟨Ne.symm ne,hy⟩)
  have big : 3 ≤ T.card := by omega
  have b' : D.Guard (K.erase g) y t := by
    refine ⟨mem_erase.mpr ⟨Ne.symm diff,b.live⟩,b.row,b.touch,b.slot,?_⟩
    rw [← b.all]
    apply Subset.antisymm
    · intro e he
      obtain ⟨i,l⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨i,(mem_erase.mp l).2⟩
    intro e he
    obtain ⟨i,l⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨i,mem_erase.mpr ⟨(b.only i l).symm ▸ Ne.symm diff,l⟩⟩
  obtain ⟨W,wt,wl,_,ws⟩ := D.delete_one b' (D.outside tt tl big) yt tt tl (by omega)
    I (card_pos.mp (by omega)) d
  obtain ⟨M,m,k,p⟩ := D.saturated wt wl (by omega)
  exact ⟨M,m,by omega,p⟩

#print axioms outside
#print axioms reduce
#print axioms essential
#print axioms saturated
#print axioms many_guards
end Board
end TripleSaturated