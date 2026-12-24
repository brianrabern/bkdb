import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-! Growing a cut on a board of two-edge paths. See TRIANGLE_GROWTH.md.
Delete the demand roots. A port has two coordinates. A background
edge gives weight 1 at both ends of its coordinate. A demand path
has a 2 at its middle in one coordinate and a 1 at its tip in the other.
A live demand is placed outside, a retired one inside. -/
namespace TripleGrowth
open Finset
open scoped Classical
abbrev C := Fin 3
variable {V L : Type} [Fintype L]

structure Board (V L : Type) [Fintype L] where
  demands : Finset L
  mark : L → C → V → Bool → ℕ
  degree : ∀ v, (∑ l, ∑ p, (mark l p v false + mark l p v true)) ≤ 4
  path : ∀ d ∈ demands, ∀ p, ∃ m t, m ≠ t ∧
    (∀ v, mark d p v false = if v = m then 2 else 0) ∧
    (∀ v, mark d p v true = if v = t then 1 else 0)

namespace Board
variable (B : Board V L) {l d : L} {K : Finset L} {S : Finset V} {q : V}
def wt (l : L) (p : C) (v : V) := B.mark l p v false + B.mark l p v true
noncomputable def useAt (l : L) (v : V) := ∑ p, B.wt l p v
noncomputable def used (l : L) (S : Finset V) := ∑ v ∈ S, B.useAt l v
noncomputable def room (K : Finset L) (S : Finset V) := ∑ l ∈ K, B.used l S
def Inside (l : L) (S : Finset V) := ∃ p, ∀ v, 0 < B.wt l p v → v ∈ S
def Clear (l : L) (S : Finset V) :=
  ∃ p, ∀ i v, v ∈ S → 0 < B.mark l p v i →
    ∃ w ∈ S, w ≠ v ∧ 0 < B.mark l p w i
def Fixed (K : Finset L) (S : Finset V) := ∀ l, l ∉ K → B.Inside l S
def Separates (K : Finset L) (S : Finset V) :=
  (∃ d ∈ B.demands, d ∉ K) ∧ (K ∩ B.demands).Nonempty ∧
    B.Fixed K S ∧ ∀ l ∈ K, B.Clear l S
def Trapped := ∀ K S, ¬ B.Separates K S

theorem touch (b : ¬ B.Clear l S) (p : C) : ∃ v ∈ S, 0 < B.wt l p v := by
  unfold Clear at b
  push Not at b
  obtain ⟨i,v,hv,hi,_⟩ := b p
  exact ⟨v,hv,by unfold wt; cases i <;> omega⟩

theorem port_le (l : L) (p : C) (v : V) : B.wt l p v ≤ B.useAt l v :=
  single_le_sum (f := fun i => B.wt l i v) (fun _ _ => Nat.zero_le _) (mem_univ p)

theorem three (b : ¬ B.Clear l S) : 3 ≤ B.used l S := by
  unfold used useAt
  rw [sum_comm]
  have h (p : C) : 1 ≤ ∑ v ∈ S, B.wt l p v := by
    obtain ⟨v,hv,h⟩ := B.touch b p
    exact Nat.le_trans h (single_le_sum (f := B.wt l p) (fun _ _ => Nat.zero_le _) hv)
  have r := sum_le_sum (s := univ) (fun i _ => h i)
  simpa [C] using r

theorem degree_le (K : Finset L) (q : V) : (∑ l ∈ K, B.useAt l q) ≤ 4 :=
  (sum_le_sum_of_subset (f := fun l => B.useAt l q) (subset_univ K)).trans (B.degree q)

theorem erase_room (hl : l ∈ K) (S : Finset V) :
    B.used l S + B.room (K.erase l) S = B.room K S :=
  add_sum_erase K (fun k => B.used k S) hl

theorem erase_at (hl : l ∈ K) (v : V) :
    B.useAt l v + ∑ k ∈ K.erase l, B.useAt k v = ∑ k ∈ K, B.useAt k v :=
  add_sum_erase K (fun k => B.useAt k v) hl

theorem insert_room (K : Finset L) (hq : q ∉ S) :
    B.room K (insert q S) = (∑ k ∈ K, B.useAt k q) + B.room K S := by
  simp [room, used, sum_insert hq, sum_add_distrib]

theorem low_port {n : ℕ} (h : B.used l S < 3 * n) :
    ∃ p, (∑ v ∈ S, B.wt l p v) < n := by
  by_contra! hh
  have r := sum_le_sum (s := univ) (fun p _ => hh p)
  unfold used useAt at h
  rw [sum_comm] at h
  simp only [sum_const, card_univ, show Fintype.card C = 3 by decide] at r
  rw [show 3 • n = 3 * n by simp] at r
  exact Nat.not_le.mpr h r

theorem unit_port (b : ¬ B.Clear l S) (h : B.used l S ≤ 3) (p : C) :
    (∑ v ∈ S, B.wt l p v) = 1 := by
  let f := fun i => ∑ v ∈ S, B.wt l i v
  have a (i : C) : 1 ≤ f i := by
    obtain ⟨v,hv,hv'⟩ := B.touch b i
    exact Nat.le_trans hv' (single_le_sum (f := B.wt l i) (fun _ _ => Nat.zero_le _) hv)
  have e := add_sum_erase univ f (mem_univ p)
  have t := sum_le_sum (s := univ.erase p) (fun i _ => a i)
  have card : (univ.erase p).card = 2 := by simp [card_erase_of_mem, C]
  simp only [sum_const, card] at t
  have two : 2 • (1 : ℕ) = 2 := by decide
  rw [two] at t
  have u : ∑ i, f i ≤ 3 := by unfold used useAt at h; rw [sum_comm] at h; exact h
  change f p = 1
  have := a p
  omega

theorem block (trap : B.Trapped) (fix : B.Fixed K S)
    (near : ∃ d ∈ B.demands, d ∉ K) (far : (K ∩ B.demands).Nonempty) :
    ∃ k ∈ K, ¬ B.Clear k S := by
  by_contra! h
  exact trap K S ⟨near,far,fix,h⟩

theorem retire {T : Finset V} (fix : B.Fixed K S) (st : S ⊆ T)
    (hl : B.Inside l T) : B.Fixed (K.erase l) T := by
  intro k hk
  by_cases e : k = l
  · exact e.symm ▸ hl
  obtain ⟨p,hp⟩ := fix k (by simpa [e] using hk)
  exact ⟨p,fun v hv => st (hp v hv)⟩

theorem path_move (hd : d ∈ B.demands) (b : ¬ B.Clear d S) (p : C)
    (low : (∑ v ∈ S, B.wt d p v) < 2) :
    ∃ v ∉ S, 2 ≤ B.wt d p v ∧ B.Inside d (insert v S) := by
  obtain ⟨x,y,_,hx,hy⟩ := B.path d hd p
  have w : 2 ≤ B.wt d p x := by simp [wt,hx,hy]
  have out : x ∉ S := fun h =>
    Nat.not_le.mpr low (w.trans (single_le_sum (f := B.wt d p) (fun _ _ => Nat.zero_le _) h))
  obtain ⟨z,hz,h⟩ := B.touch b p
  have zx : z ≠ x := by rintro rfl; contradiction
  have zy : z = y := by by_contra ne; simp [wt,hx,hy,zx,ne] at h
  subst z
  refine ⟨x,out,w,p,?_⟩
  intro v hv
  by_cases e : v = x
  · simp [e]
  by_cases f : v = y
  · simp [f,hz]
  simp [wt,hx,hy,e,f] at hv

theorem tight (trap : B.Trapped) (hl : l ∈ K)
    (far : (K.erase l ∩ B.demands).Nonempty) (hd : l ∈ B.demands)
    (fix : B.Fixed (K.erase l) (insert q S)) (out : q ∉ S)
    (small : B.room (K.erase l) S ≤ 1) (w : 2 ≤ B.useAt l q) :
    ∃ k ∈ K.erase l, ¬ B.Clear k (insert q S) ∧
      B.used k S = 1 ∧ B.used k (insert q S) = 3 ∧
      B.room (K.erase l) S = 1 ∧ B.room ((K.erase l).erase k) S = 0 ∧
      (∑ r ∈ (K.erase l).erase k, B.useAt r q) = 0 ∧ B.useAt l q = 2 := by
  obtain ⟨k,hk,b⟩ := B.block trap fix ⟨l,hd,notMem_erase _ _⟩ far
  have a := B.three b
  have c := B.erase_room hk S
  have e := B.erase_at hk q
  have f := B.erase_at hl q
  have g := B.degree_le K q
  have u : B.used k (insert q S) = B.useAt k q + B.used k S := sum_insert out
  exact ⟨k,hk,b,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem different {i j : C} (ne : i ≠ j) (a : 2 ≤ B.wt l i q)
    (b : 2 ≤ B.wt l j q) (h : B.useAt l q = 2) : False := by
  let f := fun p => B.wt l p q
  have e := add_sum_erase univ f (mem_univ j)
  have t := single_le_sum (s := univ.erase j) (f := f) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ne,mem_univ i⟩)
  change 2 ≤ f i at a
  change 2 ≤ f j at b
  change ∑ p, f p = 2 at h
  omega

theorem pair_clear (m : C → V) (inj : Function.Injective m) (p : C)
    (miss : (∑ v ∈ S, B.wt l p v) = 0)
    (one : ∀ i, B.wt l p (m i) = 1) :
    ∃ i j, i ≠ j ∧ B.Clear l (insert (m i) (insert (m j) S)) := by
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a => decide (B.mark l p (m a) false = 1)) (by decide)
  have a := one i
  have b := one j
  unfold wt at a b
  simp at e
  have eq (c : Bool) : B.mark l p (m i) c = B.mark l p (m j) c := by cases c <;> omega
  refine ⟨i,j,ne,p,?_⟩
  intro c v hv h
  simp only [mem_insert] at hv
  rcases hv with rfl | rfl | hv
  · exact ⟨m j,by simp,(inj.ne ne).symm,by rwa [← eq]⟩
  · exact ⟨m i,by simp,inj.ne ne,by rwa [eq]⟩
  have u := single_le_sum (f := B.wt l p) (fun _ _ => Nat.zero_le _) hv
  rw [miss] at u
  unfold wt at u
  cases c <;> omega

/-- With four incidences left, the three enlargements must have the
same blocker. A port missing the old set clears two enlargements together. -/
theorem overlap (trap : B.Trapped) (hl : l ∈ K) (hd : l ∈ B.demands)
    (far : (K.erase l ∩ B.demands).Nonempty) (fix : B.Fixed K S)
    (cap : B.room K S ≤ 4) (b : ¬ B.Clear l S) : False := by
  have a := B.three b
  have e := B.erase_room hl S
  have small : B.room (K.erase l) S ≤ 1 := by omega
  obtain ⟨p,hp⟩ := B.low_port (n := 2) (l := l) (S := S) (by omega)
  obtain ⟨q,out,w,inside⟩ := B.path_move hd b p hp
  obtain ⟨k,hk,_,uk,_,old,zero,_,_⟩ := B.tight trap hl far hd
    (B.retire fix (subset_insert _ _) inside) out small (w.trans (B.port_le _ _ _))
  have moves (i : C) := B.path_move hd b i (by rw [B.unit_port b (by omega)]; decide)
  choose m outside heavy includePath using moves
  have data (i : C) : B.useAt l (m i) = 2 ∧ ¬ B.Clear k (insert (m i) S) ∧
      B.used k (insert (m i) S) = 3 ∧
      (∑ r ∈ (K.erase l).erase k, B.useAt r (m i)) = 0 := by
    obtain ⟨r,hr,br,ur,total,_,_,free,eq⟩ := B.tight trap hl far hd
      (B.retire fix (subset_insert _ _) (includePath i)) (outside i) small
      ((heavy i).trans (B.port_le _ _ _))
    have same : r = k := by
      by_contra ne
      have t := B.erase_room (mem_erase.mpr ⟨ne,hr⟩) S
      omega
    subst r
    exact ⟨eq,br,total,free⟩
  have inj : Function.Injective m := by
    intro i j eq
    by_contra ne
    exact B.different ne (heavy i) (by rw [eq]; exact heavy j) (data i).1
  obtain ⟨r,miss⟩ := B.low_port (n := 1) (l := k) (S := S) (by omega)
  have one (i : C) : B.wt k r (m i) = 1 := by
    obtain ⟨_,bi,ui,_⟩ := data i
    have t := B.unit_port bi ui.le r
    rw [sum_insert (outside i)] at t
    omega
  obtain ⟨i,j,ne,clear⟩ := B.pair_clear (S := S) m inj r (by omega) one
  have free : B.room ((K.erase l).erase k) (insert (m i) (insert (m j) S)) = 0 := by
    rw [B.insert_room _ (by simp [inj.ne ne,outside i]), B.insert_room _ (outside j),
      (data i).2.2.2, (data j).2.2.2, zero]
  apply trap (K.erase l) (insert (m i) (insert (m j) S))
  refine ⟨⟨l,hd,notMem_erase _ _⟩,far,?_,?_⟩
  · apply B.retire fix ((subset_insert _ _).trans (subset_insert _ _))
    obtain ⟨r,hr⟩ := includePath j
    exact ⟨r,fun v hv => mem_insert_of_mem (hr v hv)⟩
  · intro u hu
    by_cases eq : u = k
    · exact eq.symm ▸ clear
    by_contra bu
    have t := B.erase_room (mem_erase.mpr ⟨eq,hu⟩) (insert (m i) (insert (m j) S))
    have := B.three bu
    omega

def Light (l : L) := ∃ p, ∃ x y : V, ∀ v, 0 < B.wt l p v → v = x ∨ v = y

def LightBackground := ∀ l, l ∉ B.demands → B.Light l

theorem background (light : B.LightBackground) (hl : l ∈ K) (hd : l ∉ B.demands)
    (fix : B.Fixed K S) (b : ¬ B.Clear l S) :
    ∃ T, B.Fixed (K.erase l) T ∧ B.room (K.erase l) T ≤ B.room K S := by
  have a := B.three b
  have e := B.erase_room hl S
  by_cases inside : B.Inside l S
  · exact ⟨S,B.retire fix (Subset.refl _) inside,by omega⟩
  obtain ⟨p,x,y,h⟩ := light l hd
  obtain ⟨z,hz,wz⟩ := B.touch b p
  unfold Inside at inside
  push Not at inside
  obtain ⟨v,w,out⟩ := inside p
  have ne : z ≠ v := by rintro rfl; contradiction
  have cover : B.Inside l (insert v S) := by
    refine ⟨p,fun u wu => ?_⟩
    have ev : u = v ∨ u = z := by
      rcases h z wz with rfl | rfl <;> rcases h v w with rfl | rfl <;>
        rcases h u wu with rfl | rfl <;> simp_all
    rcases ev with rfl | rfl <;> simp [hz]
  refine ⟨insert v S,B.retire fix (subset_insert _ _) cover,?_⟩
  rw [B.insert_room _ out]
  have := B.erase_at hl v
  have := B.degree_le K v
  have := B.port_le l p v
  omega

theorem grow (light : B.LightBackground) (trap : B.Trapped) (K : Finset L) (S : Finset V)
    (near : ∃ d ∈ B.demands, d ∉ K) (fix : B.Fixed K S)
    (far : 2 ≤ (K ∩ B.demands).card) (cap : B.room K S ≤ 5)
    (last : (K ∩ B.demands).card = 2 → B.room K S ≤ 4) : False := by
  obtain ⟨l,hl,b⟩ := B.block trap fix near (card_pos.mp (by omega))
  have eq : K.erase l ∩ B.demands = (K ∩ B.demands).erase l := by
    ext; simp
  have near' : ∃ d ∈ B.demands, d ∉ K.erase l := by
    obtain ⟨d,hd,out⟩ := near
    exact ⟨d,hd,fun h => out (mem_of_mem_erase h)⟩
  by_cases hd : l ∈ B.demands
  · have count := card_erase_add_one (mem_inter.mpr ⟨hl,hd⟩)
    rw [← eq] at count
    by_cases small : B.room K S ≤ 4
    · exact B.overlap trap hl hd (card_pos.mp (by omega)) fix small b
    have a := B.three b
    have e := B.erase_room hl S
    obtain ⟨p,hp⟩ := B.low_port (n := 2) (l := l) (S := S) (by omega)
    obtain ⟨q,out,w,inside⟩ := B.path_move hd b p hp
    have less : B.room (K.erase l) (insert q S) ≤ 4 := by
      rw [B.insert_room _ out]
      have := B.erase_at hl q
      have := B.degree_le K q
      have := B.port_le l p q
      omega
    exact grow light trap (K.erase l) (insert q S) near'
      (B.retire fix (subset_insert _ _) inside) (by omega) (by omega) (fun _ => less)
  · obtain ⟨T,fix',le⟩ := B.background light hl hd fix b
    have out : l ∉ K ∩ B.demands := by simp [hd]
    rw [erase_eq_of_notMem out] at eq
    exact grow light trap (K.erase l) T near' fix' (by rw [eq]; exact far)
      (le.trans cap) (fun h => le.trans (last (eq ▸ h)))
termination_by K.card
decreasing_by all_goals exact card_erase_lt_of_mem (by assumption)

/-- Four distinct demands can always be separated on a path board. -/
theorem separate (light : B.LightBackground) (h : 4 ≤ B.demands.card) : ∃ K S, B.Separates K S := by
  by_contra! trap
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < B.demands.card by omega)
  obtain ⟨x,y,ne,hx,hy⟩ := B.path d hd 0
  let S : Finset V := {x,y}
  have inside : B.Inside d S := by
    refine ⟨0,fun v w => ?_⟩
    by_contra out
    simp [S] at out
    simp [wt,hx,hy,out] at w
  have fix : B.Fixed (univ.erase d) S := by
    intro l hl
    simp at hl
    exact hl.symm ▸ inside
  have count : 3 ≤ (univ.erase d ∩ B.demands).card := by
    have e : univ.erase d ∩ B.demands = B.demands.erase d := by ext; simp
    rw [e]
    have := card_erase_add_one hd
    omega
  have cap : B.room (univ.erase d) S ≤ 5 := by
    have a := B.erase_room (mem_univ d) S
    have c : B.room univ S ≤ 8 := by
      unfold room used
      rw [sum_comm]
      simp only [S,sum_pair ne]
      exact Nat.add_le_add (B.degree_le _ x) (B.degree_le _ y)
    have b : 3 ≤ B.used d S := by
      have u := B.port_le d 0 x
      have v := B.port_le d 0 y
      simp [wt,hx,hy,ne,ne.symm] at u v
      simp only [used,S,sum_pair ne]
      omega
    omega
  exact B.grow light trap _ S ⟨d,hd,notMem_erase _ _⟩ fix (by omega) cap (by omega)

end Board

/-- Every board needs a background label with no light port.
Such a label uses six slots and misses the target color. -/
structure Scene (V L : Type) [Fintype L] where
  board : C → Board V L
  many : ∀ z, 4 ≤ (board z).demands.card
  uses : L → ℕ
  palette : L → C → Prop
  present : ∀ l, uses l = 6 → ∃ z, palette l z
  capacity : ∀ l, uses l ≤ 6
  projection : ∀ z l, l ∉ (board z).demands →
    ∃ n : C → ℕ, (∑ p, n p) ≤ uses l ∧ (palette l z → (∑ p, n p) < uses l) ∧
      ∀ p, n p ≤ 1 → ∃ x y : V, ∀ v, 0 < (board z).wt l p v → v = x ∨ v = y
  guard : ∀ z l, l ∈ (board z).demands →
    uses l = 6 ∧ ∀ c, ¬ palette l c ↔ z = c

namespace Scene
variable (D : Scene V L)

/-- Count edges after projection. Fewer than six leave a short port. -/
theorem heavy (z : C) (l : L) (out : l ∉ (D.board z).demands)
    (hard : ¬ (D.board z).Light l) : D.uses l = 6 ∧ ¬ D.palette l z := by
  obtain ⟨n,le,lt,support⟩ := D.projection z l out
  have two (p : C) : 2 ≤ n p := by
    by_contra! h
    exact hard ⟨p,support p (by omega)⟩
  have six : 6 ≤ ∑ p, n p := by
    have h := sum_le_sum (s := univ) (fun p _ => two p)
    simpa [C] using h
  have cap := D.capacity l
  exact ⟨by omega,fun h => by have := lt h; omega⟩

def Extra (l : L) :=
  D.uses l = 6 ∧ (∀ z, l ∉ (D.board z).demands) ∧ ∃ z, ¬ D.palette l z

theorem reserve (trap : ∀ z, (D.board z).Trapped) (z : C) :
    ∃ l, D.Extra l ∧ ¬ D.palette l z := by
  by_cases h : (D.board z).LightBackground
  · obtain ⟨K,S,cut⟩ := (D.board z).separate h (D.many z)
    exact False.elim (trap z K S cut)
  unfold Board.LightBackground at h
  push Not at h
  obtain ⟨l,out,hard⟩ := h
  obtain ⟨six,miss⟩ := D.heavy z l out hard
  refine ⟨l,⟨six,(fun w hw => ?_),⟨z,miss⟩⟩,miss⟩
  exact out (((D.guard w l hw).2 z).mp miss ▸ hw)

theorem two (trap : ∀ z, (D.board z).Trapped) :
    ∃ x y, x ≠ y ∧ D.Extra x ∧ D.Extra y := by
  obtain ⟨x,hx,_⟩ := D.reserve trap 0
  obtain ⟨z,h⟩ := D.present x hx.1
  obtain ⟨y,hy,miss⟩ := D.reserve trap z
  exact ⟨x,y,fun eq => miss (eq ▸ h),hx,hy⟩

/-- A common color of all full extras is a successful target. -/
theorem common (z : C) (h : ∀ l, D.Extra l → D.palette l z) :
    ∃ K S, (D.board z).Separates K S := by
  apply (D.board z).separate _ (D.many z)
  intro l out
  by_contra hard
  obtain ⟨six,miss⟩ := D.heavy z l out hard
  apply miss (h l ⟨six,?_,⟨z,miss⟩⟩)
  intro w hw
  exact out (((D.guard w l hw).2 z).mp miss ▸ hw)

theorem one_extra (x : L) (only : ∀ l, D.Extra l → l = x) :
    ∃ z K S, (D.board z).Separates K S := by
  by_contra! h
  obtain ⟨a,b,ne,ha,hb⟩ := D.two h
  exact ne ((only _ ha).trans (only _ hb).symm)

/-- Terminal deletion gives one extra demand on some board if a terminal
selector has fewer than six rows. -/
theorem bounds (trap : ∀ z, (D.board z).Trapped)
    (t : C → L) (inj : Function.Injective t) (colors : ∀ i z, D.palette (t i) z)
    (five : ∀ i, 5 ≤ D.uses (t i))
    (bonus : ∀ i, D.uses (t i) < 6 → ∃ z, 5 ≤ (D.board z).demands.card)
    (v : ℕ) (slots : (∑ l, D.uses l) ≤ 3 * v - 3) :
    102 ≤ ∑ l, D.uses l ∧ 17 ≤ Fintype.card L ∧ 35 ≤ v := by
  let M := fun z => (D.board z).demands
  let A := M 0 ∪ M 1 ∪ M 2
  let T := univ.image t
  have dis {i j : C} (ne : i ≠ j) : Disjoint (M i) (M j) := by
    refine disjoint_left.mpr fun l hi hj => ne ?_
    exact ((D.guard i l hi).2 j).mp (((D.guard j l hj).2 j).mpr rfl)
  have ca : A.card = (M 0).card + (M 1).card + (M 2).card := by
    unfold A
    rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨dis (by decide),dis (by decide)⟩),card_union_of_disjoint (dis (by decide))]
  have ct : T.card = 3 := by
    unfold T
    rw [card_image_of_injective _ inj,card_univ]; rfl
  have sep : Disjoint A T := by
    refine disjoint_left.mpr ?_
    intro l hl ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have out (z) : t i ∉ M z := fun h => ((D.guard z _ h).2 z).mpr rfl (colors i z)
    simp [A,out] at hl
  obtain ⟨x,ex,mx⟩ := D.reserve trap 0
  obtain ⟨z,hz⟩ := D.present x ex.1
  obtain ⟨y,ey,my⟩ := D.reserve trap z
  have xy : x ≠ y := fun eq => my (eq ▸ hz)
  have out (l : L) (extra : D.Extra l) (c) (miss : ¬ D.palette l c) : l ∉ A ∪ T := by
    have notT : l ∉ T := by
      intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact miss (colors i c)
    simp [A,M,extra.2.1,notT]
  have ox := out x ex 0 mx
  have oy := out y ey z my
  let W := insert x (insert y (A ∪ T))
  have count := card_le_univ W
  have lower := sum_le_sum_of_subset (f := D.uses) (subset_univ W)
  have nx : x ∉ insert y (A ∪ T) := by simp [xy,ox]
  unfold W at lower count
  rw [card_insert_of_notMem nx,card_insert_of_notMem oy,card_union_of_disjoint sep] at count
  rw [sum_insert nx,sum_insert oy,sum_union sep,ex.1,ey.1] at lower
  have act : ∑ l ∈ A, D.uses l = A.card * 6 := by
    have eq (u) (hu : u ∈ A) : D.uses u = 6 := by
      simp only [A,mem_union] at hu
      rcases hu with (h|h)|h <;> exact (D.guard _ _ h).1
    rw [sum_congr (s₁ := A) rfl eq,sum_const]; simp
  have term (n : ℕ) (h : ∀ i, n ≤ D.uses (t i)) : 3*n ≤ ∑ u ∈ T, D.uses u := by
    have e := sum_le_sum (s := T) (f := fun _ => n) (g := D.uses) (fun u hu => by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact h i)
    simpa [ct] using e
  have a : 4 ≤ (M 0).card := D.many 0
  have b : 4 ≤ (M 1).card := D.many 1
  have c : 4 ≤ (M 2).card := D.many 2
  by_cases h : ∀ i, 6 ≤ D.uses (t i)
  · have := term 6 h
    omega
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨w,hw⟩ := bonus i hi
  have f : 5 ≤ (M w).card := hw
  have := term 5 five
  rcases (show ∀ j : C, j = 0 ∨ j = 1 ∨ j = 2 from by decide) w with rfl|rfl|rfl <;> omega

#print axioms Board.overlap
#print axioms Board.separate
#print axioms common
#print axioms one_extra
#print axioms bounds
end Scene
end TripleGrowth
