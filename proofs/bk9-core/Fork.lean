import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max

/-! Recombining repairs at a clique. Index each color by the port
receiving it in a chosen legal coloring. -/
namespace Fork
open Finset Function
variable {P : Type*} [Fintype P] [DecidableEq P]

def Closed (L : P → Finset P) (W : Finset P) := ∀ i ∈ W, L i ⊆ W

/-- In a minimal nonempty closed set, each port can move.
Hall with its diagonal deleted would otherwise give a smaller closed set. -/
theorem mobile (L : P → Finset P) [Nonempty P] (diag : ∀ i, i ∈ L i)
    (width : ∀ i, 2 ≤ (L i).card) :
    ∃ W : Finset P, 2 ≤ W.card ∧ Closed L W ∧ ∀ i ∈ W,
      ∃ σ : P → P, Injective σ ∧ (∀ j, σ j ∈ L j) ∧ σ i ≠ i := by
  classical
  let F := univ.filter fun W : Finset P => W.Nonempty ∧ Closed L W
  obtain ⟨W,mw,best⟩ := exists_min_image F card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,univ_nonempty,fun _ _ => subset_univ _⟩⟩
  obtain ⟨⟨a,ma⟩,cl⟩ := (mem_filter.mp mw).2
  refine ⟨W,(width a).trans (card_le_card (cl _ ma)),cl,?_⟩
  intro i mi
  let A := fun j => (L j).filter fun k => j ≠ i ∨ k ≠ i
  suffices h : ∀ T : Finset P, T.card ≤ (T.biUnion A).card by
    obtain ⟨σ,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp h
    exact ⟨σ,inj,fun j => (mem_filter.mp (ok j)).1,
      (mem_filter.mp (ok i)).2.resolve_left (fun e => e rfl)⟩
  intro T
  have sub : T.erase i ⊆ T.biUnion A := by
    intro j mj
    obtain ⟨ne,m⟩ := mem_erase.mp mj
    exact mem_biUnion.mpr ⟨j,m,mem_filter.mpr ⟨diag _,Or.inl ne⟩⟩
  by_cases it : i ∈ T
  · by_contra! small
    have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem it]; omega)
    obtain ⟨k,mk,nk⟩ : ∃ k ∈ L i, k ≠ i := by
      by_contra! h
      have smallList : (L i).card ≤ 1 := card_le_one.mpr (fun x mx y my => (h x mx).trans (h y my).symm)
      have := width i
      omega
    have kt : k ∈ T.erase i := by
      rw [eq]
      exact mem_biUnion.mpr ⟨i,it,mem_filter.mpr ⟨mk,Or.inr nk⟩⟩
    have cc : Closed L (W ∩ T.erase i) := by
      intro j mj l ml
      obtain ⟨wj,tj⟩ := mem_inter.mp mj
      obtain ⟨ne,jt⟩ := mem_erase.mp tj
      refine mem_inter.mpr ⟨cl j wj ml,?_⟩
      rw [eq]
      exact mem_biUnion.mpr ⟨j,jt,mem_filter.mpr ⟨ml,Or.inl ne⟩⟩
    exact (best _ (mem_filter.mpr ⟨mem_univ _,⟨k,mem_inter.mpr ⟨cl i mi mk,kt⟩⟩,cc⟩)).not_gt
      (card_lt_card ⟨inter_subset_left,fun e => notMem_erase i T (mem_inter.mp (e mi)).2⟩)
  rw [erase_eq_of_notMem it] at sub
  exact card_le_card sub

abbrev C := Fin 4
variable {V : Type*} [DecidableEq V]

structure Clique (V : Type*) where
  rows : C → Finset V
  cap : ∀ i, (rows i).card ≤ 2
  unique : ∀ {v i j}, v ∈ rows i → v ∈ rows j → i = j

def mix (f g : V → C) (D : Finset V) (v : V) := if v ∈ D then g v else f v

namespace Clique
variable (q : Clique V)

def Fits (f : V → C) (π : C → C) := ∀ i, ∀ v ∈ q.rows i, f v ≠ π i

def Good (f : V → C) := ∃ π, Injective π ∧ q.Fits f π

/-- Every proper subfamily still fails, including the empty one. -/
def Least (f g : V → C) (D : Finset V) :=
  q.Good (mix f g D) ∧ ∀ E ⊂ D, ¬ q.Good (mix f g E)

variable {q} {f g h : V → C} {D : Finset V} {π : C → C} {i j : C}

omit [DecidableEq V] in
theorem flexible (inj : Injective π) (ok : q.Fits h π) :
    ∃ W : Finset C, 2 ≤ W.card ∧
      (∀ k ∈ W, ∀ a, a ∉ W → π a ∈ (q.rows k).image h) ∧
      ∀ k ∈ W, ∃ ρ, Injective ρ ∧ q.Fits h ρ ∧ ρ k ≠ π k := by
  let L := fun k => univ \ (univ.filter fun a => π a ∈ (q.rows k).image h)
  have mem (k a) : a ∈ L k ↔ π a ∉ (q.rows k).image h := by simp [L]
  have diag (k) : k ∈ L k := by
    apply (mem _ _).mpr
    intro m
    obtain ⟨v,mv,e⟩ := mem_image.mp m
    exact ok k v mv e
  have width (k) : 2 ≤ (L k).card := by
    have le := card_image_le (s := q.rows k) (f := h)
    have bd := q.cap k
    let T := univ.filter fun a => π a ∈ (q.rows k).image h
    have sub : T.image π ⊆ (q.rows k).image h :=
      image_subset_iff.mpr fun a m => (mem_filter.mp m).2
    have pre := card_le_card sub
    rw [card_image_of_injective _ inj] at pre
    unfold T at pre
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨W,w,cl,mov⟩ := mobile L diag width
  refine ⟨W,w,fun k mk a na => Classical.byContradiction fun no => na (cl k mk ((mem k a).mpr no)),?_⟩
  intro k mk
  obtain ⟨σ,d,s,n⟩ := mov _ mk
  exact ⟨π ∘ σ,inj.comp d,fun j v mv e => (mem _ _).mp (s j) (mem_image.mpr ⟨v,mv,e⟩),
    fun e => n (inj e)⟩

theorem Least.lock (least : q.Least f g D) (inj : Injective π)
    (ok : q.Fits (mix f g D) π) {v} (m : v ∈ D) :
    ∃ k, v ∈ q.rows k ∧ f v = π k := by
  by_contra! no
  apply least.2 _ (erase_ssubset m)
  refine ⟨π,inj,?_⟩
  intro k u mu
  by_cases e : u = v
  · subst u; simpa [mix] using no k mu
  simpa [mix,e] using ok k u mu

/-- All indispensable changes lie outside one flexible set. -/
theorem Least.support (least : q.Least f g D) (inj : Injective π)
    (ok : q.Fits (mix f g D) π) :
    ∃ U : Finset C, U.card ≤ 2 ∧
      (∀ v ∈ D, ∃ k ∈ U, v ∈ q.rows k ∧ f v = π k) ∧
      ∀ k ∉ U, ∀ a ∈ U, π a ∈ (q.rows k).image f := by
  obtain ⟨W,w,cl,mov⟩ := flexible inj ok
  have off (v) (m : v ∈ D) (k) (mv : v ∈ q.rows k) : k ∉ W := by
    intro mk
    obtain ⟨ρ,d,s,n⟩ := mov _ mk
    obtain ⟨a,ma,e⟩ := least.lock inj ok m
    obtain ⟨b,mb,r⟩ := least.lock d s m
    rw [q.unique ma mv] at e
    rw [q.unique mb mv] at r
    exact n (r.symm.trans e)
  refine ⟨univ \ W,?_,?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega
  · intro v m
    obtain ⟨a,ma,e⟩ := least.lock inj ok m
    exact ⟨a,mem_sdiff.mpr ⟨mem_univ _,off v m _ ma⟩,ma,e⟩
  intro k nk a ma
  have mk : k ∈ W := by simpa using nk
  obtain ⟨v,mv,e⟩ := mem_image.mp (cl k mk a (mem_sdiff.mp ma).2)
  exact mem_image.mpr ⟨v,mv,by simpa [mix,show v ∉ D from fun m => off v m k mv mk] using e⟩

/-- A genuine fork has one of two shapes. In the second, the row
blocking the swap is outside D. -/
inductive Shape (q : Clique V) (f : V → C) (D : Finset V) : Prop where
  | twins (i c : C) (full : D = q.rows i) (two : D.card = 2)
      (same : ∀ v ∈ D, f v = c) (all : ∀ k, c ∈ (q.rows k).image f)
  | pair (i j a b : C) (ne : i ≠ j) (diff : a ≠ b)
      (left : ∃ v ∈ D, v ∈ q.rows i ∧ f v = a)
      (right : ∃ v ∈ D, v ∈ q.rows j ∧ f v = b)
      (stop : ∃ v ∈ q.rows i, v ∉ D ∧ f v = b)
      (rest : ∀ k, k ≠ i → k ≠ j → a ∈ (q.rows k).image f ∧ b ∈ (q.rows k).image f)
      (cover : D ⊆ q.rows i ∪ q.rows j)
      (same : ∀ v ∈ D, (v ∈ q.rows i → f v = a) ∧ (v ∈ q.rows j → f v = b))

theorem Least.shape (least : q.Least f g D) (fork : 1 < D.card) : q.Shape f D := by
  obtain ⟨π,inj,ok⟩ := least.1
  obtain ⟨U,cap,sub,other⟩ := least.support inj ok
  have same (v) (m : v ∈ D) (k) (mv : v ∈ q.rows k) : f v = π k := by
    obtain ⟨a,ma,e⟩ := least.lock inj ok m
    exact e.trans (congrArg π (q.unique ma mv))
  have bad : ¬ q.Good f := by
    have em : mix f g ∅ = f := by ext; simp [mix]
    simpa [em] using least.2 ∅ (empty_ssubset.mpr (card_pos.mp (by omega)))
  by_cases one : ∃ i, D ⊆ q.rows i
  · obtain ⟨a,s⟩ := one
    have ca := q.cap a
    have le := card_le_card s
    have eq := eq_of_subset_of_card_le s (by omega)
    refine .twins a (π a) eq (by omega) (fun v m => same v m _ (s m)) ?_
    intro k
    by_cases e : k = a
    · subst k
      obtain ⟨v,m⟩ := card_pos.mp (show 0 < D.card by omega)
      exact mem_image.mpr ⟨v,s m,same v m _ (s m)⟩
    by_contra no
    apply bad
    refine ⟨π ∘ Equiv.swap a k,inj.comp (Equiv.swap a k).injective,?_⟩
    intro j v mv
    by_cases d : j = a
    · subst j
      rw [comp_apply,Equiv.swap_apply_left,same v (eq.symm ▸ mv) _ mv]
      exact inj.ne (Ne.symm e)
    by_cases t : j = k
    · subst j
      rw [comp_apply,Equiv.swap_apply_right]
      exact fun h => no (mem_image.mpr ⟨v,mv,h⟩)
    rw [comp_apply,Equiv.swap_apply_of_ne_of_ne d t]
    simpa [mix,show v ∉ D from fun m => d (q.unique mv (s m))] using ok j v mv
  push Not at one
  obtain ⟨v,m⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨a,ma,va,fa⟩ := sub v m
  obtain ⟨w,n,nw⟩ := not_subset.mp (one a)
  obtain ⟨b,mb,wb,fb⟩ := sub w n
  have ne : a ≠ b := by rintro rfl; contradiction
  have eq : U = {a,b} := (eq_of_subset_of_card_le
    (insert_subset ma (singleton_subset_iff.mpr mb)) (by simpa [ne] using cap)).symm
  have cov : D ⊆ q.rows a ∪ q.rows b := by
    intro u mu
    obtain ⟨k,mk,mv,_⟩ := sub u mu
    simp only [eq,mem_insert,mem_singleton] at mk
    rcases mk with rfl|rfl
    · exact mem_union_left _ mv
    · exact mem_union_right _ mv
  have rest (k) (ka : k ≠ a) (kb : k ≠ b) :=
    And.intro (other k (by simp [eq,ka,kb]) a ma) (other k (by simp [eq,ka,kb]) b mb)
  by_cases stop : π b ∈ (q.rows a).image f
  · obtain ⟨u,mu,e⟩ := mem_image.mp stop
    exact .pair a b _ _ ne (inj.ne ne) ⟨v,m,va,fa⟩ ⟨w,n,wb,fb⟩
      ⟨u,mu,fun h => inj.ne ne ((same u h a mu).symm.trans e),e⟩ rest cov
      (fun z l => ⟨same z l a,same z l b⟩)
  have stop' : π a ∈ (q.rows b).image f := by
    by_contra no
    apply bad
    refine ⟨π ∘ Equiv.swap a b,inj.comp (Equiv.swap a b).injective,?_⟩
    intro k u mu
    by_cases ka : k = a
    · subst k; rw [comp_apply,Equiv.swap_apply_left]
      exact fun h => stop (mem_image.mpr ⟨u,mu,h⟩)
    by_cases kb : k = b
    · subst k; rw [comp_apply,Equiv.swap_apply_right]
      exact fun h => no (mem_image.mpr ⟨u,mu,h⟩)
    rw [comp_apply,Equiv.swap_apply_of_ne_of_ne ka kb]
    have out : u ∉ D := fun l => (mem_union.mp (cov l)).elim
      (fun r => ka (q.unique mu r)) (fun r => kb (q.unique mu r))
    simpa [mix,out] using ok k u mu
  obtain ⟨u,mu,e⟩ := mem_image.mp stop'
  exact .pair b a _ _ ne.symm (inj.ne ne.symm) ⟨w,n,wb,fb⟩ ⟨v,m,va,fa⟩
    ⟨u,mu,fun h => inj.ne ne.symm ((same u h b mu).symm.trans e),e⟩
    (fun k kb ka => (rest k ka kb).symm) (by rwa [union_comm])
    (fun z l => ⟨same z l b,same z l a⟩)

theorem Shape.bound (s : q.Shape f D) :
    D.card ≤ 3 ∧ ∃ c, ∀ k, c ∈ (q.rows k).image f := by
  cases s with
  | twins _ c _ two _ all => exact ⟨by omega,c,all⟩
  | pair i j a b _ _ _ right stop _rest cover _ =>
    obtain ⟨v,mv,out,e⟩ := stop
    obtain ⟨w,_,mw,d⟩ := right
    have sub : insert v D ⊆ q.rows i ∪ q.rows j := insert_subset (mem_union_left _ mv) cover
    have le := (card_le_card sub).trans (card_union_le _ _)
    rw [card_insert_of_notMem out] at le
    have := q.cap i
    have := q.cap j
    refine ⟨by omega,b,?_⟩
    intro k
    by_cases ki : k = i
    · subst k; exact mem_image.mpr ⟨v,mv,e⟩
    by_cases kj : k = j
    · subst k; exact mem_image.mpr ⟨w,mw,d⟩
    exact (_rest k ki kj).2

theorem Least.bound (least : q.Least f g D) : D.card ≤ 3 := by
  by_cases h : 1 < D.card
  · exact (least.shape h).bound.1
  omega

/-- Freeze a witness. The choice at each erased row is now independent. -/
theorem Least.recombine (least : q.Least f g D) (inj : Injective π)
    (ok : q.Fits (mix f g D) π) (t : V → C) (diff : ∀ v ∈ D, t v ≠ f v) :
    q.Fits (mix f t D) π := by
  intro i v mv
  by_cases m : v ∈ D
  · obtain ⟨j,mj,e⟩ := least.lock inj ok m
    rw [q.unique mj mv] at e
    simpa [mix,m,e] using diff v m
  simpa [mix,m] using ok i v mv

theorem least_subset (ok : q.Good (mix f g D)) : ∃ E ⊆ D, q.Least f g E := by
  classical
  let F := D.powerset.filter fun E => q.Good (mix f g E)
  obtain ⟨E,m,best⟩ := exists_min_image F card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ok⟩⟩
  have s := mem_powerset.mp (mem_filter.mp m).1
  exact ⟨E,s,(mem_filter.mp m).2,fun T sub good =>
    (best T (mem_filter.mpr ⟨mem_powerset.mpr (sub.1.trans s),good⟩)).not_gt
      (card_lt_card sub)⟩

theorem Least.different (least : q.Least f g D) : ∀ v ∈ D, g v ≠ f v := by
  obtain ⟨π,inj,ok⟩ := least.1
  intro v m
  obtain ⟨k,mv,e⟩ := least.lock inj ok m
  simpa [mix,m,e] using ok k v mv

/-- Exact product, even for targets different from those used to find D. -/
theorem Least.product (least : q.Least f g D) (t : V → C) :
    q.Good (mix f t D) ↔ ∀ v ∈ D, t v ≠ f v := by
  obtain ⟨π,inj,ok⟩ := least.1
  refine ⟨?_,fun h => ⟨π,inj,least.recombine inj ok t h⟩⟩
  intro good
  obtain ⟨E,sub,small⟩ := least_subset good
  obtain ⟨ρ,d,r⟩ := small.1
  have eq : D ⊆ E := by
    by_contra no
    exact least.2 E ⟨sub,no⟩ ⟨ρ,d,small.recombine d r g (fun v m => least.different v (sub m))⟩
  exact fun v m => small.different v (eq m)

end Clique

namespace Clique
variable {q : Clique V} {f : V → C} {π : C → C} {x : V} {i : C}

/-- A blank, without requiring its old color to be in a palette. -/
def Hole (q : Clique V) (f : V → C) (x : V) :=
  ∃ π, Injective π ∧ ∀ k, ∀ v ∈ q.rows k, v ≠ x → f v ≠ π k

def Double (q : Clique V) (f : V → C) (c k : C) :=
  (q.rows k).card = 2 ∧ ∀ v ∈ q.rows k, f v = c

omit [DecidableEq V] in
theorem double_of_no_exit (mx : x ∈ q.rows i) (bad : ¬ q.Good f)
    (stuck : ∀ y, y ≠ x → ¬ q.Hole f y)
    (inj : Injective π) {j} (ne : j ≠ i)
    (safe : ∀ k, k ≠ j → ∀ v ∈ q.rows k, f v ≠ π k) : q.Double f (π j) j := by
  classical
  let A := (q.rows j).filter fun v => f v = π j
  have big : 1 < A.card := by
    by_contra! small
    by_cases h : A.Nonempty
    · obtain ⟨y,m⟩ := h
      have yx : y ≠ x := by
        rintro rfl
        exact ne (q.unique (mem_filter.mp m).1 mx)
      apply stuck y yx
      refine ⟨π,inj,?_⟩
      intro k v mv vy
      by_cases e : k = j
      · subst k
        exact fun d => vy (card_le_one.mp small v (mem_filter.mpr ⟨mv,d⟩) y m)
      exact safe k e v mv
    apply bad
    refine ⟨π,inj,?_⟩
    intro k v mv
    by_cases e : k = j
    · subst k; exact fun d => h ⟨v,mem_filter.mpr ⟨mv,d⟩⟩
    exact safe k e v mv
  have cap := q.cap j
  have sub : A ⊆ q.rows j := filter_subset _ _
  have le := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  exact ⟨by omega,fun v m => (mem_filter.mp (show v ∈ A by rwa [eq])).2⟩

omit [DecidableEq V] in
theorem no_exit (mx : x ∈ q.rows i) (bad : ¬ q.Good f) (hole : q.Hole f x) :
    (∀ y, y ≠ x → ¬ q.Hole f y) ↔ ∀ j, j ≠ i → q.Double f (f x) j := by
  classical
  obtain ⟨π,inj,ok⟩ := hole
  have col : f x = π i := by
    by_contra miss
    apply bad
    refine ⟨π,inj,?_⟩
    intro k v mv
    by_cases e : v = x
    · subst v; rwa [q.unique mv mx]
    exact ok k v mv e
  have off (k) (ki : k ≠ i) (v) (mv : v ∈ q.rows k) : f v ≠ π k :=
    ok k v mv (by rintro rfl; exact ki (q.unique mv mx))
  constructor
  · intro stuck
    have swap (j) (ji : j ≠ i) (free : π j ∉ (q.rows i).image f) :
        q.Double f (π i) j := by
      let σ := π ∘ Equiv.swap i j
      have e : σ j = π i := by simp [σ]
      rw [← e]
      apply double_of_no_exit mx bad stuck (inj.comp (Equiv.swap i j).injective) ji
      intro k kj v mv
      rw [comp_apply]
      by_cases ki : k = i
      · subst k; rw [Equiv.swap_apply_left]
        exact fun d => free (mem_image.mpr ⟨v,mv,d⟩)
      rw [Equiv.swap_apply_of_ne_of_ne ki kj]
      exact off k ki v mv
    intro j ji
    rw [col]
    by_cases free : π j ∉ (q.rows i).image f
    · exact swap j ji free
    have small := (card_image_le (s := q.rows i) (f := f)).trans (q.cap i)
    obtain ⟨a,_,na⟩ := exists_mem_notMem_of_card_lt_card
      (show ((q.rows i).image f).card < (univ : Finset C).card by
        rw [card_univ,Fintype.card_fin]; omega)
    obtain ⟨k,rfl⟩ := (Finite.surjective_of_injective inj) a
    have ki : k ≠ i := by rintro rfl; exact na (mem_image.mpr ⟨x,mx,col⟩)
    have kj : k ≠ j := by rintro rfl; exact free na
    have twin := swap k ki na
    let τ := (Equiv.swap i j).trans (Equiv.swap j k)
    have e : (π ∘ τ) j = π i := by
      simp [τ,Equiv.swap_apply_of_ne_of_ne (Ne.symm ji) (Ne.symm ki)]
    rw [← e]
    apply double_of_no_exit mx bad stuck (inj.comp τ.injective) ji
    intro l lj v mv
    simp only [comp_apply,τ,Equiv.trans_apply]
    by_cases li : l = i
    · subst l; rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
      exact fun d => na (mem_image.mpr ⟨v,mv,d⟩)
    rw [Equiv.swap_apply_of_ne_of_ne li lj]
    by_cases lk : l = k
    · subst l; rw [Equiv.swap_apply_right,twin.2 v mv]; exact inj.ne (Ne.symm ji)
    rw [Equiv.swap_apply_of_ne_of_ne lj lk]
    exact off _ li _ mv
  intro twins y yx exit
  obtain ⟨ρ,d,s⟩ := exit
  obtain ⟨k,hk⟩ := (Finite.surjective_of_injective d) (f x)
  by_cases ki : k = i
  · subst k; exact s i x mx (Ne.symm yx) hk.symm
  obtain ⟨two,same⟩ := twins k ki
  obtain ⟨v,mv,vy⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y} : Finset V).card < (q.rows k).card by simp [two])
  exact s k v mv (by simpa using vy) ((same v mv).trans hk.symm)
end Clique

variable {Q : Type*}

/-- After fixing the starting blank at its target, only the remaining
changes are counted. Every step repairs the selected failed clique,
though other cliques may fail during the schedule. -/
inductive Schedule (q : Q → Clique V) (g : V → C) : (V → C) → Finset V → Prop where
  | done : Schedule q g g ∅
  | step {f S} (i : Q) (E : Finset V) (bad : ¬ (q i).Good f)
      (sub : E ⊆ S) (used : E.Nonempty) (small : E.card ≤ 3)
      (least : (q i).Least f g E)
      (rest : Schedule q g (mix f g E) (S \ E)) : Schedule q g f S

theorem schedule (q : Q → Clique V) {S : Finset V} {f g : V → C}
    (goal : ∀ i, (q i).Good g) (out : ∀ v ∉ S, f v = g v)
    (need : ∀ T ⊂ S, ∃ i, ¬ (q i).Good (mix f g T)) :
    Schedule q g f S := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases non : S.Nonempty
    · obtain ⟨i,fail⟩ := need ∅ (empty_ssubset.mpr non)
      rw [show mix f g ∅ = f by ext; simp [mix]] at fail
      have all : mix f g S = g := by
        funext v
        by_cases m : v ∈ S
        · simp [mix,m]
        simp [mix,m,out v m]
      obtain ⟨E,sub,least⟩ := Clique.least_subset
        (show (q i).Good (mix f g S) by rw [all]; exact goal i)
      have used : E.Nonempty := by
        by_contra! empty
        have no : mix f g E = f := by ext; simp [mix,empty]
        exact fail (no ▸ least.1)
      refine .step i E fail sub used least.bound least
        (ih _ (sdiff_ssubset sub used) ?_ ?_)
      · intro v mv
        by_cases m : v ∈ E
        · simp [mix,m]
        have ns : v ∉ S := fun a => mv (mem_sdiff.mpr ⟨a,m⟩)
        simp [mix,m,out v ns]
      intro T lt
      have ss : E ∪ T ⊂ S := by
        refine ⟨union_subset sub (lt.1.trans sdiff_subset),?_⟩
        intro back
        apply lt.2
        intro v mv
        exact (mem_union.mp (back (mem_sdiff.mp mv).1)).resolve_left (mem_sdiff.mp mv).2
      have eq : mix (mix f g E) g T = mix f g (E ∪ T) := by
        funext v
        by_cases m : v ∈ T <;> simp [mix,m]
      rw [eq]
      exact need _ ss
    rw [not_nonempty_iff_eq_empty.mp non] at out ⊢
    rw [show f = g from funext fun v => out v (notMem_empty _)]
    exact .done
end Fork
