import SpareBrooks
import TwoBit
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A sparsity test for independent lows on disjoint four-cliques.
The second coordinate is the chosen half. Within each half we can swap
the two colors independently at every clique. -/
namespace Spare.Four
open Finset TwoBit

private theorem count {U : Type*} (W : Finset (U × Bool)) :
      (W.filter (fun e => e.2 = false)).card + (W.filter (fun e => e.2 = true)).card = W.card := by
    simpa [Fintype.sum_bool,add_comm] using
      sum_card_fiberwise_eq_card_filter W univ Prod.snd

variable {I L : Type*} [DecidableEq I] [Fintype I] [DecidableEq L] [Fintype L]

def Split (p : Fin 4 → Color) : Prop :=
  ∀ d : Bool, ∃ i j, i ≠ j ∧ (p i).2 = d ∧ (p j).2 = d

instance (p : Fin 4 → Color) : Decidable (Split p) := by unfold Split; infer_instance

def bit (x : Bool) : K := if x then 1 else 0

def flip (z : I × Bool → K) (i : I) (p : Color) : Color :=
  (p.1 ^^ decide (z (i,p.2) ≠ 0),p.2)

omit [DecidableEq I] [Fintype I] in
theorem perm (z : I × Bool → K) (i : I) : Function.Injective (flip z i) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have h : b = d := congrArg Prod.snd eq
  subst d
  simpa [flip] using eq

omit [DecidableEq I] [Fintype I] in
theorem matchPair (z : I × Bool → K) (i j : I) (p q : Color) (d : Bool)
    (hp : p.2 = d) (hq : q.2 = d)
    (eq : z (i,d) - z (j,d) = bit p.1 - bit q.1) :
    flip z i p = flip z j q := by
  have rule : ∀ (a b : Bool) (s t : K), s - t = bit a - bit b →
      (a ^^ decide (s ≠ 0)) = (b ^^ decide (t ≠ 0)) := by decide
  simp only [flip,hp,hq,rule _ _ _ _ eq]

/- A rainbow must have two of each half. -/
omit [DecidableEq I] [Fintype I] in
theorem split_of_full (z : I × Bool → K) (g : Fin 4 → I) (p : Fin 4 → Color)
    (full : Function.Surjective fun i => flip z (g i) (p i)) : Split p := by
  intro d
  obtain ⟨i,hi⟩ := full (false,d)
  obtain ⟨j,hj⟩ := full (true,d)
  refine ⟨i,j,?_,congrArg Prod.snd hi,congrArg Prod.snd hj⟩
  rintro rfl
  exact Bool.false_ne_true (congrArg Prod.fst (hi.symm.trans hj))

variable (cl : L → Fin 4 → I) (p : L → Fin 4 → Color)
  (i j : {r // Split (p r)} → Bool → Fin 4)

/-- One edge per split row in each half. Count parallel edges. -/
def edges (d : Bool) (S : Finset I) :=
  univ.filter fun r : {r // Split (p r)} =>
    cl r.val (i r d) ∈ S ∧ cl r.val (j r d) ∈ S

def Thin : Prop := ∀ d S, (S : Finset I).Nonempty →
  (edges cl p i j d S).card + 2 ≤ 2 * S.card

omit [DecidableEq L] in
theorem sparse (thin : Thin cl p i j) :
    Sparse (fun r d => (cl r.val (i r d), d)) (fun r d => (cl r.val (j r d), d)) := by
  classical
  intro S ne
  let A := inside (fun r d => (cl r.val (i r d), d)) (fun r d => (cl r.val (j r d), d)) S
  let T := fun d : Bool => univ.filter fun v : I => (v,d) ∈ S
  have ct (d : Bool) : (S.filter (fun e => e.2 = d)).card = (T d).card := by
    exact card_bij' (fun e _ => e.1) (fun v _ => (v,d))
      (by rintro ⟨v,b⟩ m; simp at m; simp [T,← m.2,m.1])
      (by intro v m; simpa [T] using m) (by intro e m; simp [(mem_filter.mp m).2.symm])
      (fun _ _ => rfl)
  have ca (d : Bool) :
      (A.filter (fun e => e.2 = d)).card = (edges cl p i j d (T d)).card := by
    exact card_bij' (fun e _ => e.1) (fun r _ => (r,d))
      (by rintro ⟨v,b⟩ m; simp [A,inside] at m; simp [edges,T,← m.2,m.1])
      (by intro v m; simpa [A,inside,edges,T] using m)
      (by intro e m; simp [(mem_filter.mp m).2.symm]) (fun _ _ => rfl)
  have bd (d : Bool) :
      (A.filter (fun e => e.2 = d)).card + (if (T d).Nonempty then 2 else 0) ≤
        2 * (S.filter (fun e => e.2 = d)).card := by
    rw [ct,ca]
    split
    · exact thin _ _ ‹_›
    · rw [not_nonempty_iff_eq_empty.mp ‹¬ (T d).Nonempty›]
      simp [edges]
  change A.card + Fintype.card Bool ≤ Fintype.card Bool * S.card
  have na : (T false).Nonempty ∨ (T true).Nonempty := by
    obtain ⟨⟨v,b⟩,m⟩ := ne
    cases b
    · exact .inl ⟨v,mem_filter.mpr ⟨mem_univ _,m⟩⟩
    · exact .inr ⟨v,mem_filter.mpr ⟨mem_univ _,m⟩⟩
  have f := bd false
  have t := bd true
  have m := count A
  have n := count S
  rw [Fintype.card_bool]
  rcases na with h|h <;> simp only [ite_eq_left h] at f t <;> omega

/-- No parity equations need to be preserved. The halves can be chosen
independently at each clique before testing sparsity. -/
theorem color (pair : ∀ r d, i r d ≠ j r d ∧
    (p r.val (i r d)).2 = d ∧ (p r.val (j r d)).2 = d)
    (thin : Thin cl p i j) : Colorable cl p := by
  classical
  let rhs := fun r d => bit (p r.val (i r d)).1 - bit (p r.val (j r d)).1
  let read := fun (z : I × Bool → K) (e : L × Fin 4) =>
    flip z (cl e.1 e.2) (p e.1 e.2)
  let N := fun r : {x // Split (p x)} => (univ : Finset (Fin 4)).image (Prod.mk r.val)
  obtain ⟨z,hz⟩ := save _ _ (sparse cl p i j thin) rhs read N (by
    intro r d z eq inj
    obtain ⟨ne,a,b⟩ := pair r d
    apply ne
    exact congrArg Prod.snd (inj (mem_image.mpr ⟨_,mem_univ (i r d),rfl⟩)
      (mem_image.mpr ⟨_,mem_univ (j r d),rfl⟩)
      (matchPair z _ _ _ _ d a b eq)))
  have miss (r : L) : ∃ c : Color, ∀ k, c ≠ flip z (cl r k) (p r k) := by
    by_contra! bad
    have full : Function.Surjective (fun k => flip z (cl r k) (p r k)) :=
      fun c => (bad c).imp fun _ e => e.symm
    have inj := ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨full,by decide⟩).1
    apply hz ⟨r,split_of_full z _ _ full⟩
    intro e he w hw eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    obtain ⟨b,_,rfl⟩ := mem_image.mp hw
    exact congrArg (Prod.mk r) (inj eq)
  exact ⟨flip z,fun r => (miss r).choose,perm z,fun r => (miss r).choose_spec⟩

#print axioms color

def internal (d : Bool) (S : Finset I) (v : I) :=
  (edges cl p i j d S).filter fun r => cl r.val (i r d) = v ∨ cl r.val (j r d) = v

omit [Fintype I] in
theorem ends (d : Bool) (S : Finset I) (different : ∀ r d,
    cl r.val (i r d) ≠ cl r.val (j r d)) :
    ∑ v ∈ S, (internal cl p i j d S v).card = 2 * (edges cl p i j d S).card := by
  let E := edges cl p i j d S
  let a := fun r : {r // Split (p r)} => cl r.val (i r d)
  let b := fun r : {r // Split (p r)} => cl r.val (j r d)
  have eq (v : I) : (internal cl p i j d S v).card =
      (E.filter fun r => a r = v).card + (E.filter fun r => b r = v).card := by
    have dis : Disjoint (E.filter fun r => a r = v) (E.filter fun r => b r = v) :=
      disjoint_left.mpr fun r h k => different r d (((mem_filter.mp h).2).trans (mem_filter.mp k).2.symm)
    rw [← card_union_of_disjoint dis]
    simp only [internal,E,a,b,filter_or]
  simp_rw [eq]
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter E S a,
    sum_card_fiberwise_eq_card_filter E S b,
    filter_true_of_mem (fun r m => (mem_filter.mp (show r ∈ E from m)).2.1),
    filter_true_of_mem (fun r m => (mem_filter.mp (show r ∈ E from m)).2.2),two_mul]

/-- A port is read by at most two distinct lows. -/
def TwoUse : Prop := ∀ v c, (univ.filter fun r : L =>
  ∃ k, cl r k = v ∧ p r k = c).card ≤ 2

omit [Fintype I] in
theorem capacity (pair : ∀ r d, i r d ≠ j r d ∧
    (p r.val (i r d)).2 = d ∧ (p r.val (j r d)).2 = d)
    (uses : TwoUse cl p) (d : Bool) (S : Finset I) (v : I) :
    (internal cl p i j d S v).card ≤ 4 := by
  let U := fun c : Color => univ.filter fun r : L =>
    ∃ k, cl r k = v ∧ p r k = c
  let A := internal cl p i j d S v
  have sub : A.image Subtype.val ⊆ U (false,d) ∪ U (true,d) := by
    intro r m
    obtain ⟨t,h,rfl⟩ := mem_image.mp m
    have go (k) (a : cl t.val k = v) (b : (p t.val k).2 = d) :
        t.val ∈ U (false,d) ∪ U (true,d) := by
      cases e : (p t.val k).1
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,k,a,Prod.ext e b⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,k,a,Prod.ext e b⟩)
    exact (mem_filter.mp h).2.elim
      (fun e => go _ e (pair t d).2.1) (fun e => go _ e (pair t d).2.2)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ Subtype.val_injective] at le
  exact le.trans (Nat.add_le_add (uses v (false,d)) (uses v (true,d)))

/-- A minimal overloaded set has internal minimum degree three and
all but at most two vertices have internal degree four under the use cap. -/
theorem obstruction (pair : ∀ r d, i r d ≠ j r d ∧
    (p r.val (i r d)).2 = d ∧ (p r.val (j r d)).2 = d)
    (distinct : ∀ r, Function.Injective (cl r))
    (uses : TwoUse cl p)
    (bad : ¬ Colorable cl p) :
    ∃ d S, 2 ≤ S.card ∧ 2*S.card ≤ (edges cl p i j d S).card + 1 ∧
      (∀ v ∈ S, 3 ≤ (internal cl p i j d S v).card) ∧
      (S.filter fun v => (internal cl p i j d S v).card ≠ 4).card ≤ 2 := by
  classical
  have diff : ∀ r d, cl r.val (i r d) ≠ cl r.val (j r d) :=
    fun r d e => (pair r d).1 (distinct _ e)
  have h : ¬ Thin cl p i j := fun t => bad (color cl p i j pair t)
  unfold Thin at h
  push Not at h
  obtain ⟨d,T,ne,over⟩ := h
  let A := univ.powerset.filter fun U : Finset I =>
    U.Nonempty ∧ 2*U.card < (edges cl p i j d U).card + 2
  obtain ⟨S,m,small⟩ := exists_min_image A card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),ne,over⟩⟩
  obtain ⟨_,ns,ov⟩ := mem_filter.mp m
  have two : 2 ≤ S.card := by
    by_contra! lt
    have emp : edges cl p i j d S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r mr
      obtain ⟨_,a,b⟩ := mem_filter.mp mr
      exact diff r d (card_le_one_iff.mp (by omega : S.card ≤ 1) a b)
    rw [emp,card_empty] at ov
    have := card_pos.mpr ns
    omega
  let deg := fun v => (internal cl p i j d S v).card
  have lo (v) (mv : v ∈ S) : 3 ≤ deg v := by
    have del := card_erase_add_one mv
    have le : (edges cl p i j d (S.erase v)).card + 2 ≤ 2*(S.erase v).card := by
      by_contra! gt
      have := small (S.erase v) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
        card_pos.mp (by omega),gt⟩)
      omega
    have sub : edges cl p i j d S ⊆ edges cl p i j d (S.erase v) ∪
        internal cl p i j d S v := by
      intro r mr
      obtain ⟨_,a,b⟩ := mem_filter.mp mr
      by_cases e : cl r.val (i r d) = v ∨ cl r.val (j r d) = v
      · exact mem_union_right _ (mem_filter.mpr ⟨mr,e⟩)
      push Not at e
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
        mem_erase.mpr ⟨e.1,a⟩,mem_erase.mpr ⟨e.2,b⟩⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    unfold deg
    omega
  refine ⟨d,S,two,by omega,lo,?_⟩
  have deficit : (∑ v ∈ S, (deg v + if deg v ≠ 4 then 1 else 0)) ≤ ∑ _v ∈ S, 4 := by
    apply sum_le_sum
    intro v _
    have c : deg v ≤ 4 := capacity cl p i j pair uses d S v
    split <;> omega
  rw [sum_add_distrib,sum_boole,sum_const,smul_eq_mul] at deficit
  unfold deg at deficit
  rw [ends cl p i j d S diff] at deficit
  simp only [Nat.cast_id] at deficit
  omega

#print axioms obstruction
end Spare.Four
