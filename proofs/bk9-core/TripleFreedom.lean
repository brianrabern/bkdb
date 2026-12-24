import TriplePins
import TripleKempe

/-! Slicing an exchange orbit by the local permutations of its triangles.
The argument works for any bipartite set of local values. -/
namespace TripleFreedom
open Finset TriplePins
variable {P I G : Type}
open scoped Classical

def Thin (side : P → Bool) (s : Finset P) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, side a = side b → a = b

/-- Select one value on the larger side, or a pair when the sides
balance. Each lost neighbor costs two and each kept value costs one. -/
theorem select (side : P → Bool) (s : Finset P) (h : s.Nonempty) :
    ∃ t : Finset P, t.Nonempty ∧ t ⊆ s ∧ Thin side t ∧
      ∀ a ∈ t, 2 * (s.filter fun b => b ∉ t ∧ side a ≠ side b).card + t.card ≤ s.card := by
  classical
  let A := s.filter fun a => side a = true
  let B := s.filter fun a => ¬ side a = true
  have n : A.card + B.card = s.card := card_filter_add_card_filter_not _
  have one (a : P) (ha : a ∈ s) (lim : 2*(s.filter fun b => side a ≠ side b).card < s.card) :
      ∃ t : Finset P, t.Nonempty ∧ t ⊆ s ∧ Thin side t ∧
        ∀ a ∈ t, 2 * (s.filter fun b => b ∉ t ∧ side a ≠ side b).card + t.card ≤ s.card := by
    refine ⟨{a},singleton_nonempty _,singleton_subset_iff.mpr ha,by simp [Thin],?_⟩
    intro c hc
    obtain rfl := mem_singleton.mp hc
    have sub := card_le_card (show (s.filter fun b => b ∉ ({c} : Finset P) ∧ side c ≠ side b)
        ⊆ (s.filter fun b => side c ≠ side b) from by
      intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.2⟩)
    rw [card_singleton]
    omega
  rcases lt_trichotomy B.card A.card with big|eq|small
  · obtain ⟨a,h⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨ha,sa⟩ := mem_filter.mp h
    apply one a ha
    rw [sa]
    simpa [B] using (show 2*B.card < s.card by omega)
  · have pos := card_pos.mpr h
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨as',sa⟩ := mem_filter.mp ha
    obtain ⟨bs,sb⟩ := mem_filter.mp hb
    have ab : a ≠ b := by rintro rfl; contradiction
    refine ⟨{a,b},by simp,insert_subset as' (singleton_subset_iff.mpr bs),?_,?_⟩
    · simp [Thin,sa,sb,ab,Ne.symm ab]
    rw [card_pair ab]
    intro c hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl
    · have sub := card_le_card (show (s.filter fun d => d ∉ ({c,b} : Finset P) ∧ side c ≠ side d)
          ⊆ B.erase b from by
        intro d hd
        simp [B,sa] at hd ⊢
        grind)
      have := card_erase_add_one hb
      omega
    · have sub := card_le_card (show (s.filter fun d => d ∉ ({a,c} : Finset P) ∧ side c ≠ side d)
          ⊆ A.erase a from by
        intro d hd
        simp [A] at hd ⊢
        grind)
      have := card_erase_add_one ha
      omega
  · obtain ⟨b,h⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨hb,sb⟩ := mem_filter.mp h
    apply one b hb
    have e : side b = false := by simp_all
    rw [e]
    simpa [A] using (show 2*A.card < s.card by omega)

structure Orbit (I G P : Type) where
  atSite : I → G → P
  side : P → Bool
  moves : I → Finset I
  across : ∀ i j, j ∈ moves i → ∀ g, atSite i g ≠ atSite j g →
    side (atSite i g) ≠ side (atSite j g)
  unique : ∀ i j, j ∈ moves i → ∀ k, k ∈ moves i → ∀ g,
    atSite i g ≠ atSite j g → atSite j g = atSite k g → j = k

namespace Orbit
variable (O : Orbit I G P)
noncomputable def supp (s : Finset I) (g : G) := s.image (fun i => O.atSite i g)
noncomputable def exits (s : Finset I) (i : I) := (O.moves i \ s).card
def Narrow (s : Finset I) (u : Finset G) := ∀ g ∈ u, Thin O.side (O.supp s g)


theorem mono {s t : Finset I} (h : t ⊆ s) (g : G) : O.supp t g ⊆ O.supp s g :=
  image_mono _ h

def Box (s : Finset I) := ∀ i, (∀ g, O.atSite i g ∈ O.supp s g) → i ∈ s

theorem step (s : Finset I) (hs : s.Nonempty) (box : O.Box s) (g : G) :
    ∃ t : Finset I, t.Nonempty ∧ t ⊆ s ∧ O.Box t ∧ Thin O.side (O.supp t g) ∧
      ∀ i ∈ t, 2*O.exits t i + (O.supp t g).card ≤ 2*O.exits s i + (O.supp s g).card := by
  classical
  obtain ⟨p,hp,ps,thin,lim⟩ := select O.side (O.supp s g) (hs.image _)
  let t := s.filter fun i => O.atSite i g ∈ p
  have te : t.Nonempty := by
    obtain ⟨a,ha⟩ := hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (ps ha)
    exact ⟨i,mem_filter.mpr ⟨hi,ha⟩⟩
  have sub : O.supp t g ⊆ p := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hi).2
  have box' : O.Box t := fun i h => mem_filter.mpr
    ⟨box i (fun v => O.mono (filter_subset _ _) v (h v)),sub (h g)⟩
  refine ⟨t,te,filter_subset _ _,box',fun a ha b hb => thin a (sub ha) b (sub hb),?_⟩
  intro i hi
  have a := lim (O.atSite i g) (mem_filter.mp hi).2
  let lost := (O.moves i \ t) ∩ s
  have moved (j : I) (hj : j ∈ lost) : j ∈ O.moves i ∧ j ∈ s ∧ O.atSite j g ∉ p := by
    simp [lost,t] at hj
    grind
  have diff (j : I) (hj : j ∈ lost) : O.atSite i g ≠ O.atSite j g := by
    intro h
    exact (moved j hj).2.2 (h ▸ (mem_filter.mp hi).2)
  have c : lost.card ≤ ((O.supp s g).filter fun b => b ∉ p ∧ O.side (O.atSite i g) ≠ O.side b).card := by
    apply card_le_card_of_injOn (fun j => O.atSite j g)
    · intro j hj
      obtain ⟨m,v,e⟩ := moved j hj
      exact mem_filter.mpr ⟨mem_image.mpr ⟨j,v,rfl⟩,e,O.across i j m g (diff j hj)⟩
    · intro j hj k hk eq
      exact O.unique i j (moved j hj).1 k (moved k hk).1 g (diff j hj) eq
  have b := card_le_card (show O.moves i \ t ⊆ (O.moves i \ s) ∪ lost from by
    intro j hj
    simp [lost] at hj ⊢
    tauto)
  have e := b.trans (card_union_le _ _)
  have d := card_le_card sub
  unfold exits
  omega


/-- Previously restricted coordinates can only shrink. This lets us
choose each parity slice after seeing all previous restrictions. -/
theorem slice (u : Finset G) (s : Finset I) (hs : s.Nonempty) (box : O.Box s) :
    ∃ t : Finset I, t.Nonempty ∧ t ⊆ s ∧ O.Box t ∧ O.Narrow t u ∧
      ∀ i ∈ t, 2*O.exits t i + ∑ g ∈ u, (O.supp t g).card ≤
        2*O.exits s i + ∑ g ∈ u, (O.supp s g).card := by
  classical
  induction u using Finset.induction_on generalizing s with
  | empty => exact ⟨s,hs,Subset.rfl,box,by simp [Narrow],by simp⟩
  | @insert g u out ih =>
    obtain ⟨v,hv,vs,bv,thin,a⟩ := O.step s hs box g
    obtain ⟨t,ht,tv,bt,nar,b⟩ := ih v hv bv
    refine ⟨t,ht,tv.trans vs,bt,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|h
      · exact fun x hx y hy => thin x (O.mono tv _ hx) y (O.mono tv _ hy)
      exact nar w h
    intro i hi
    rw [sum_insert out,sum_insert out]
    have e := a i (tv hi)
    have f := b i hi
    have c := card_le_card (O.mono tv g)
    have d := sum_le_sum (s := u) (fun w _ => card_le_card (O.mono vs w))
    omega

variable [Fintype G] [Fintype I]

/-- Bound on the total number of realized permutations, conditional
on the narrow-box boundary estimate below. -/
theorem spread [Nonempty I] (missing : ℕ)
    (boundary : ∀ s : Finset I, s.Nonempty → O.Box s → O.Narrow s univ →
      ∃ i ∈ s, 10*Fintype.card G + 6*missing ≤
        15 + 4*(2*O.exits s i + ∑ g, (O.supp s g).card)) :
    10*Fintype.card G + 6*missing ≤ 15 + 4*∑ g, (O.supp univ g).card := by
  classical
  obtain ⟨s,hs,_,b,n,k⟩ := O.slice univ univ univ_nonempty (fun i _ => mem_univ i)
  obtain ⟨i,hi,h⟩ := boundary s hs b n
  have lim := k i hi
  have e : O.exits univ i = 0 := by simp [exits]
  omega

end Orbit


variable {J R : Type} [Fintype J] [Fintype R]

/-- A certificate for one box. There is a root per reserved component,
one per exit from the box and one per unmarked hinge. The incidence
families record the two uses of each port, including in the defect. -/
structure Certificate (J G R : Type) [Fintype J] [Fintype G] [Fintype R]
    (width missing : ℕ) (exit : J → ℕ) where
  rigid : ℕ
  widths : width + rigid = 2 * Fintype.card G
  budget : Fintype.card R + 1 + missing = 2 * Fintype.card G
  row : R → Row J
  localMoves : ∀ s, Witness (row s)
  marks : J → Finset G
  roots : J → Finset (G × C)
  cap : ∀ i, (roots i).card + (marks i).card + rigid ≤ Fintype.card G + 3 + exit i
  a : J → R → G × C
  b : J → R → G × C
  cross : ∀ i (u : Finset (G × C)), roots i ⊆ u → u ≠ univ → ∃ j : R,
    ¬ (row j).M i ∧ ((a i j ∈ u ∧ b i j ∉ u) ∨ (b i j ∈ u ∧ a i j ∉ u))
  first : G → Finset R
  second : G → Finset R
  cap1 : ∀ g, (first g).card ≤ 2
  cap2 : ∀ g, (second g).card ≤ 2
  paid : ∀ i j, (row j).paid i → ∃ g ∈ marks i, j ∈ first g ∨ j ∈ second g
  static : ℕ
  used : Option R → Fin static → Prop
  twice : ∀ p, total (fun i => used i p) ≤ 2
  defect : total (used none) = 3
  count : ∀ s, total (used (some s)) + (row s).k = 3
  allowance : static ≤ Fintype.card G + 2*rigid

namespace Certificate
variable [Fintype G] {width missing : ℕ} {exit : J → ℕ}
    (D : Certificate J G R width missing exit)

theorem rank (i : J) :
    total (fun s => (D.row s).M i) + (D.marks i).card + D.rigid + missing ≤ 2 + exit i := by
  have h := rooted (D.roots i) (univ.filter fun j => ¬ (D.row j).M i) (D.a i) (D.b i) (by
    intro u hu ne
    obtain ⟨j,b,e⟩ := D.cross i u hu ne
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,b⟩,e⟩)
  rw [Fintype.card_prod,show Fintype.card C = 3 from rfl] at h
  have hn := card_filter_add_card_filter_not (s := univ) (fun j => (D.row j).M i)
  rw [card_univ] at hn
  have := D.cap i
  have := D.budget
  unfold total
  omega

theorem charged (i : J) :
    total (fun s => (D.row s).paid i) ≤ 4 * (D.marks i).card := by
  let F : Forest D.row i (exit i) D.rigid G :=
    ⟨D.marks i,D.roots i,(by have := D.cap i; omega),
      D.a i,D.b i,D.cross i,D.first,D.second,D.cap1,D.cap2,D.paid i⟩
  exact F.cost

include D in
/-- The conclusion is pointwise at some state. The proof averages over
the box, so the number of exchanges leaving it may vary by state. -/
theorem boundary [Nonempty J] :
    ∃ i : J, 10*Fintype.card G + 6*missing ≤ 15 + 4*(2*exit i + width) := by
  have a := sum_le_sum (s := univ) (fun s _ => local_count (D.row s) (D.localMoves s))
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_total (fun s => (D.row s).M), sum_total (fun s => (D.row s).paid)] at a
  have b := sum_le_sum (s := univ) (fun i _ => D.rank i)
  have c := sum_le_sum (s := univ) (fun i _ => D.charged i)
  have ports := inventory D.row D.used D.twice D.defect D.count
  have m := Nat.mul_le_mul_right (Fintype.card J) ports
  have n := congrArg (fun x => x * Fintype.card J) D.budget
  have w := congrArg (fun x => x * Fintype.card J) D.widths
  have v := Nat.mul_le_mul_right (Fintype.card J) D.allowance
  by_contra! h
  have e := sum_le_sum (s := univ) (fun i _ => Nat.succ_le_of_lt (h i))
  have NS (m n : ℕ) : m • n = m * n := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul,ih,Nat.succ_mul]
  simp only [sum_add_distrib,sum_const,card_univ,NS,← mul_sum,Fintype.card_fin,
    Nat.succ_eq_add_one] at a b c e m
  have := Fintype.card_pos (α := J)
  linarith
end Certificate


namespace Orbit
variable [Fintype G] [Fintype I] (O : Orbit I G P)
def Certified (R : Type) [Fintype R] (missing : ℕ) :=
  ∀ s : Finset I, s.Nonempty → O.Box s → O.Narrow s univ →
    Nonempty (Certificate s G R (∑ g, (O.supp s g).card) missing (fun i => O.exits s i))

omit [Fintype I] in
theorem any_box {missing : ℕ} (h : O.Certified R missing) (s : Finset I)
    (hs : s.Nonempty) (box : O.Box s) :
    ∃ i ∈ s, 10*Fintype.card G + 6*missing ≤
        15 + 4*(2*O.exits s i + ∑ g, (O.supp s g).card) := by
  obtain ⟨t,ht,ts,bt,nt,a⟩ := O.slice univ s hs box
  obtain ⟨c⟩ := h t ht bt nt
  let _ : Nonempty ↥t := ht.to_subtype
  obtain ⟨i,b⟩ := c.boundary
  exact ⟨i,ts i.property,b.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (a i i.property)) _)⟩

theorem obstruction [Nonempty I] {missing : ℕ} (h : O.Certified R missing) :
    10*Fintype.card G + 6*missing ≤ 15 + 4*∑ g, (O.supp univ g).card := by
  exact O.spread missing (fun s hs b _ => O.any_box h s hs b)


omit [Fintype I] in
/-- Once a set of triangles is fixed, each one can account for at
most one outgoing move per possible new local value. -/
theorem controllers [Fintype P] {missing : ℕ} (h : O.Certified R missing)
    (B : Finset G) (f : I)
    (bound : ∀ g, (univ.filter fun p : P => O.side (O.atSite f g) ≠ O.side p).card ≤ 3)
    (s : Finset I) (fiber : ∀ i, i ∈ s ↔ ∀ g ∈ B, O.atSite i g = O.atSite f g)
    (pair : ∀ g, (O.supp s g).card ≤ 2) :
    2*Fintype.card G + 6*missing ≤ 15 + 20*B.card := by
  classical
  have fixed {i} (hi : i ∈ s) {g} (hg : g ∈ B) := (fiber i).mp hi g hg
  have single {g} (hg : g ∈ B) : O.supp s g ⊆ {O.atSite f g} := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_singleton.mpr (fixed hi hg)
  have box : O.Box s := by
    intro i hi
    exact (fiber i).mpr (fun g hg => mem_singleton.mp (single hg (hi g)))
  obtain ⟨i,hi,q⟩ := O.any_box h s ⟨f,(fiber f).mpr (by simp)⟩ box
  let cut (g : G) := (O.moves i).filter fun j => O.atSite j g ≠ O.atSite i g
  have size (g : G) (hg : g ∈ B) : (cut g).card ≤ 3 := by
    apply le_trans _ (bound g)
    apply card_le_card_of_injOn (fun j => O.atSite j g)
    · intro j hj
      rw [← fixed hi hg]
      exact mem_filter.mpr ⟨mem_univ _,O.across i j (mem_filter.mp hj).1 g
        (Ne.symm (mem_filter.mp hj).2)⟩
    intro j hj k hk
    exact O.unique i j (mem_filter.mp hj).1 k (mem_filter.mp hk).1 g (Ne.symm (mem_filter.mp hj).2)
  have sub : O.moves i \ s ⊆ B.biUnion cut := by
    intro j hj
    obtain ⟨m,out⟩ := mem_sdiff.mp hj
    rw [fiber] at out
    push Not at out
    obtain ⟨g,hg,ne⟩ := out
    exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨m,by rw [fixed hi hg]; exact ne⟩⟩
  have e := ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum (s := B) (g := fun _ => 3) size)
  have w := sum_le_sum (s := univ) (f := fun g => (O.supp s g).card + if g ∈ B then 1 else 0)
    (g := fun _ => 2) (fun g _ => by
      split
      · rename_i hg
        have k := card_le_card (single hg)
        rw [card_singleton] at k
        omega
      · simpa using pair g)
  simp [sum_add_distrib] at w e
  unfold exits at q
  omega
end Orbit

namespace Actual
open TripleKempe Relation
abbrev Perm := Equiv.Perm (Fin 3)
def side (p : Perm) : Bool := decide ((p 1).val = ((p 0).val + 1) % 3)
def left (z : Fin 3) : Fin 3 := ⟨(z.val+1)%3,Nat.mod_lt _ (by decide)⟩
def right (z : Fin 3) : Fin 3 := ⟨(z.val+2)%3,Nat.mod_lt _ (by decide)⟩
def swap (z : Fin 3) := Equiv.swap (left z) (right z)
theorem opposite (p : Perm) (z : Fin 3) : side p ≠ side (p.trans (swap z)) := by
  have lemma1 (a b z : Fin 3) (ne : a ≠ b) :
      decide (b.val = (a.val+1)%3) ≠
      decide ((swap z b).val = ((swap z a).val+1)%3) := by
    revert a b z
    decide
  exact lemma1 (p 0) (p 1) z (p.injective.ne (by decide))

theorem axis (p : Perm) (z w : Fin 3) (h : p.trans (swap z) = p.trans (swap w)) : z = w := by
  have l (z w : Fin 3) (e : swap z z = swap w z) : z = w := by revert z w; decide
  apply l
  have := Equiv.congr_fun h (p.symm z)
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using this


variable {W : Type} (S : System G W)

def Single (f h : Coloring G) := ∃ z : Fin 3, ∃ v : G,
  h = change S f z (left z) (right z) v

theorem at_changed (f h : Coloring G) (move : Single S f h) (g : G) (diff : f g ≠ h g) :
    ∃ z, h g = (f g).trans (swap z) ∧ h = change S f z (left z) (right z) g := by
  classical
  obtain ⟨z,v,rfl⟩ := move
  have path : ReflTransGen (Step S f z) v g := by
    by_contra absent
    exact diff (by simp [change,absent])
  have rev : ReflTransGen (Step S f z) g v := by
    clear diff
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.head (TripleKempe.symm _ _ e)
  refine ⟨z,by simp [change,path,swap],?_⟩
  funext u
  have eq : ReflTransGen (Step S f z) v u ↔ ReflTransGen (Step S f z) g u :=
    ⟨fun h => rev.trans h,fun h => path.trans h⟩
  simp only [change,eq]

/-- All single-component exchanges staying within a specified family of
colorings. In applications the family is the normalized trapped orbit. -/
noncomputable def exchanges (A : Finset (Coloring G)) : Orbit A G Perm where
  atSite i g := i.val g
  side := side
  moves i := univ.filter fun j => Single S i.val j.val
  across i j m g h := by
    obtain ⟨z,e,_⟩ := at_changed S _ _ (mem_filter.mp m).2 g h
    rw [e]
    exact opposite _ _
  unique i j m k n g h eq := by
    obtain ⟨z,a,b⟩ := at_changed S _ _ (mem_filter.mp m).2 g h
    obtain ⟨w,c,d⟩ := at_changed S _ _ (mem_filter.mp n).2 g (by rw [← eq]; exact h)
    obtain rfl := axis _ _ _ (a.symm.trans (eq.trans c))
    exact Subtype.ext (b.trans d.symm)
end Actual

#print axioms Orbit.slice
#print axioms Orbit.obstruction
#print axioms Orbit.controllers
#print axioms Actual.exchanges
end TripleFreedom
