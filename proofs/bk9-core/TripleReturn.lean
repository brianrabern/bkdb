import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import TripleCascade

/-! Returning along a branch of terminal patterns. See TRIANGLE_RETURN.md. -/
namespace TripleReturn
open TripleCascade Finset
open scoped Classical
local notation "C" => Fin 3

/-- The transposition fixing z. -/
def flip (z c : C) : C :=
  if z = 0 then View.first c else if z = 2 then View.turn c
  else if c = 1 then 1 else if c = 0 then 2 else 0

theorem flip_spec (z : C) : Function.Bijective (flip z) ∧
    (∀ c, flip z c = c ↔ c = z) ∧ ∀ c, flip z (flip z c) = c := by
  unfold Function.Bijective Function.Injective Function.Surjective
  revert z
  decide

/-- An ancestor has incoming color 0 and turns to 1, fixing 2.
Its chosen child reads 1 and must move to 0 or 2. -/
theorem link (child : C) (n : child ≠ 1) :
    (child ≠ 0 → View.good 1 child 2) ∧ View.good 0 child 2 := by
  revert child
  decide

/-- A leaf can meet the ancestor's single port on its original
0 edge, the sixth edge, or both. Before and after give the colors
of this port. The selected port stays 2. -/
def Compatible (single sixth : Bool) (z b a : C) :=
  b ≠ 2 ∧ a ≠ 2 ∧
  View.good 0 (if single then flip z 0 else 0) b ∧
  View.good 1 (if single then flip z 0 else 0) a ∧
  (sixth → ∀ c, View.good c (flip z c) b ∧ View.good c (flip z c) a)

/-- Only a double contact can forbid a transposition, and even
then only the one sending the original 0 to the fixed 2. -/
theorem earlier (s q : Bool) (z : C) (ok : s → q → z ≠ 1) :
    ∃ b a : C, Compatible s q z b a ∧ (a = b ∨ a = flip 2 b) := by
  unfold Compatible
  cases s <;> cases q <;> fin_cases z <;> first | decide | exact (ok rfl rfl rfl).elim

theorem other_port (a : C) (n : a ≠ 2) :
    View.good (flip 2 1) 1 a ∧ View.good (flip 2 2) 2 a := by
  revert a
  decide

/-- A repeated guard. If the foreign edge belongs to an ancestor
it is on a doubled port. Put 0 at the unused doubled port and
choose a leaf transposition fixing 1 or 2, changing its owner's
incoming color. The paired edge of the selected port reads 2. -/
theorem sibling (incoming : C) :
    ∃ z : C, z ≠ incoming ∧ View.good 2 (flip z 2) 2 ∧
      ∀ c : C, c ≠ 0 →
        View.good c (flip z c) 0 ∧ View.good (flip 2 c) (flip z c) 0 := by
  revert incoming
  decide


variable {I V E L : Type}

/-- Only the four doubled rows and the first single row count
toward the forest balance. The sixth row is never a tree edge. -/
structure Forest (I V : Type) where
  owner : I → V
  root : I
  dst : I × Fin 4 → V
  single : I → V
  depth : I → ℕ
  noRoot : ∀ e, dst e ≠ owner root
  internal : ∀ e f i, dst e = owner i → dst f = owner i → e = f

namespace Forest
variable [Fintype I] (F : Forest I V)
noncomputable def branches (v : V) := univ.filter fun e => F.dst e = v
noncomputable def singles (v : V) := univ.filter fun i => F.single i = v
def Out (v : V) := ∀ i, v ≠ F.owner i
def First (e : I × Fin 4) := ∀ f, F.dst f = F.dst e → F.depth e.1 ≤ F.depth f.1

theorem pressure [Fintype V] :
    ∃ e, F.Out (F.dst e) ∧ F.First e ∧
      3 * (F.singles (F.dst e)).card < (F.branches (F.dst e)).card := by
  classical
  let U := univ.filter F.Out
  let R := (univ.image F.owner).erase (F.owner F.root)
  have r : R.card < Fintype.card I := by
    have := card_image_le (s := univ) (f := F.owner)
    rw [card_univ] at this
    exact lt_of_lt_of_le (card_lt_card (erase_ssubset (mem_image_of_mem _ (mem_univ F.root)))) this
  have internal : (univ.filter fun e => F.dst e ∉ U).card ≤ R.card := by
    apply card_le_card_of_injOn F.dst
    · intro e he
      have h := (mem_filter.mp he).2
      simp [U, Out] at h
      obtain ⟨i,hi⟩ := h
      exact mem_erase.mpr ⟨F.noRoot e,mem_image.mpr ⟨i,mem_univ _,hi.symm⟩⟩
    · intro e he f _ eq
      have h := (mem_filter.mp he).2
      simp [U, Out] at h
      obtain ⟨i,hi⟩ := h
      exact F.internal e f i hi (eq.symm.trans hi)
  have many : ∃ v ∈ U, 3 * (F.singles v).card < (F.branches v).card := by
    by_contra! h
    have a := sum_le_sum h
    unfold branches singles at a
    erw [← mul_sum, sum_card_fiberwise_eq_card_filter univ U F.dst,
      sum_card_fiberwise_eq_card_filter univ U F.single] at a
    have b := card_le_univ (univ.filter fun i => F.single i ∈ U)
    have c := card_filter_add_card_filter_not (s := univ) (fun e => F.dst e ∈ U)
    rw [card_univ,Fintype.card_prod,Fintype.card_fin] at c
    omega
  obtain ⟨v,hv,lt⟩ := many
  obtain ⟨e,he,min⟩ := exists_min_image (F.branches v) (fun a => F.depth a.1)
    (card_pos.mp (by omega))
  have eq := (mem_filter.mp he).2
  refine ⟨e,eq.symm ▸ (mem_filter.mp hv).2,?_,by rwa [eq]⟩
  exact fun f hf => min f (mem_filter.mpr ⟨mem_univ _,hf.trans eq⟩)
end Forest

/-- A local exit changes the incoming 0 at the parent, and moves
the leaf with a transposition fixing z. Equal fixed colors mean one
simultaneous step. Otherwise the leaf moves before the parent.
The parent guard is allowed to change with the parent. -/
def Exit (B : View E L) (z : C) : Prop :=
  ∃ (w : C) (s t : L → C → C), w ≠ 0 ∧
    (∀ h, Function.Bijective (s h)) ∧
    (∀ h, t h = s h ∨ (h = B.g ∧ t h = flip w ∘ s h)) ∧
    (w ≠ z → ∀ e, B.after e id (flip z) s) ∧
    ∀ e, B.after e (flip w) (flip z) t


namespace Exit
variable {B : View E L}

theorem sync {z : C} (nz : z ≠ 0) (no : ¬ Exit B z) : B.Stuck z := by
  classical
  intro pick
  by_contra! cut
  -- Use the transposition of the chosen port and z.
  let p (h : L) (i : C) := if i = pick h then z else if i = z then pick h else i
  have bij (h) : Function.Bijective (p h) := by
    have rule : ∀ q k : C, Function.Bijective
        (fun i : C => if i = q then k else if i = k then q else i) := by
      unfold Function.Bijective Function.Injective Function.Surjective
      decide
    exact rule _ _
  apply no
  refine ⟨z,p,p,nz,bij,fun _ => .inl rfl,fun n => (n rfl).elim,?_⟩
  intro e
  have eq (a : B.c e ≠ z) (x : B.t e ↔ ¬ B.d e) : p (B.l e) (B.p e) ≠ z := by
    have := cut e x a
    unfold p
    split
    · contradiction
    · split <;> grind
  have rule : ∀ c k a : C, c = k ∨ a ≠ k → View.good c (flip k c) a ∧
      View.good (flip k c) c a := by decide
  unfold View.after
  split <;> split
  · exact .inl rfl
  · exact (rule _ _ _ (or_iff_not_imp_left.mpr fun n => eq n (by tauto))).2
  · exact (rule _ _ _ (or_iff_not_imp_left.mpr fun n => eq n (by tauto))).1
  · exact .inl rfl

theorem lock (no : ∀ z, ¬ Exit B z) : B.Locked := by
  refine ⟨sync (by decide) (no 2),sync (by decide) (no 1),?_⟩
  rintro ⟨s,bij,a,b⟩
  exact no 0 ⟨2,s,s,by decide,bij,fun _ => .inl rfl,fun _ => a,b⟩

/-- The delayed turn at the last guard. The port 0 color changes
from 0 to 1 while port 2 changes from 1 to 0. This handles even
two parallel 1 edges from the parent to the leaf. -/
private theorem delayed (p c : C) (t d : Bool)
    (safe : d → p ≠ 0) (other : d → p = 2 → c ≠ 2)
    (dbl : p ≠ 0 → t ∧ c ≠ 0) (one : p = 1 → c = 1 → d) :
    View.good c (if d then flip 0 c else c) (flip 0 p) ∧
    View.good (if t then flip 2 c else c) (if d then flip 0 c else c)
      (flip 2 (flip 0 p)) := by
  revert p c t d
  decide

theorem flexible (B : View E L)
    (free : ∀ h, h ≠ B.g → ∃ p, ∀ e, B.d e → B.l e = h → B.p e ≠ p)
    (empty : ∀ e, B.d e → B.l e = B.g → B.p e ≠ 0) (bad : C) :
    ∃ z, z ≠ bad ∧ Exit B z := by
  classical
  by_contra! no
  have clear (z i : C) (n : z ≠ bad) (nz : z ≠ 0)
      (cl : ∀ e, B.l e = B.g → B.p e = i → B.c e ≠ z → (B.t e ↔ B.d e)) : False := by
    obtain ⟨h,n,hits⟩ := B.force (sync nz (no z n)) cl
    obtain ⟨p,miss⟩ := free h n
    obtain ⟨e,d,l,eq,_⟩ := hits p
    exact miss e d l eq
  have bad2 : bad = 2 := by
    by_contra n
    apply clear 2 1 (Ne.symm n) (by decide)
    intro e g p c
    have := (B.double e g (by omega)).2
    rw [B.unique e g p (by omega)]
    exact iff_of_true B.entry.2.1 B.entry.1
  subst bad
  have other (v) (dv : B.d v) (gv : B.l v = B.g) (pv : B.p v = 2) : B.c v ≠ 2 := by
    intro cv
    apply clear 1 2 (by decide) (by decide)
    intro e g p c
    obtain ⟨te,nz⟩ := B.double e g (by omega)
    have eq := B.second e v g p (by omega) gv pv cv
    exact iff_of_true te (eq.symm ▸ dv)
  have all (h : L) : ∃ p, h ≠ B.g → ∀ e, B.d e → B.l e = h → B.p e ≠ p := by
    by_cases n : h = B.g
    · exact ⟨0,fun k => (k n).elim⟩
    obtain ⟨p,hp⟩ := free h n
    exact ⟨p,fun _ => hp⟩
  choose p hp using all
  let s (h : L) := if h = B.g then flip 0 else View.put (p h)
  let u (h : L) := if h = B.g then flip 2 ∘ s h else s h
  have ok (e) : B.after e id (flip 0) s ∧ B.after e (flip 2) (flip 0) u := by
    by_cases g : B.l e = B.g
    · have chk := delayed (B.p e) (B.c e) (decide (B.t e)) (decide (B.d e))
      simp only [decide_eq_true_eq] at chk
      simp only [View.after,id,ite_self,u,s,g,ite_true,Function.comp_apply]
      exact chk (fun d => empty e d g) (fun d => other e d g)
        (fun a => B.double e g a) (fun a b => (B.unique e g a b).symm ▸ B.entry.1)
    · have nt : ¬ B.t e := fun t => g (B.root _ t)
      simp only [View.after,nt,ite_false,u,s,g]
      have rule : ∀ q c i : C, i ≠ q → View.good c (flip 0 c) (View.put q i) := by
        unfold View.put
        decide
      by_cases d : B.d e
      · simp only [d,ite_true]
        exact ⟨rule _ _ _ (hp _ g e d rfl),rule _ _ _ (hp _ g e d rfl)⟩
      · simp only [d,ite_false]
        exact ⟨.inl rfl,.inl rfl⟩
  apply no 0 (by decide)
  refine ⟨2,s,u,by decide,?_,?_,fun _ e => (ok e).1,fun e => (ok e).2⟩
  · intro h
    unfold s
    split
    · exact (flip_spec 0).1
    · have rule : ∀ q : C, Function.Bijective (View.put q) := by
        unfold Function.Bijective Function.Injective Function.Surjective
        decide
      exact rule _
  · intro h
    unfold u
    split
    · exact .inr ⟨by assumption,rfl⟩
    · exact .inl rfl
end Exit


/-- Normalized rows at a shortest exit from the forest. In the view
of a, g is its parent's guard. The single port of each old guard
is represented in these same port coordinates. -/
structure Tip [Fintype I] (F : Forest I V) (a : I × Fin 4) (E L : Type) where
  b : View E L
  inc : Finset E
  touch : ∀ e, e ∈ inc ↔ b.d e
  bound : inc.card ≤ 6
  guard : I → L
  distinct : Function.Injective guard
  parent : guard a.1 = b.g
  zero : I → C
  base : zero a.1 = 0
  row : I × Fin 4 → E
  inj : Function.Injective row
  label : ∀ f, b.l (row f) = guard f.1
  doubled : ∀ f, b.p (row f) ≠ zero f.1
  far : ∀ f, F.dst f = F.dst a → b.d (row f)
  earlier : Finset I
  lower : ∀ i ∈ earlier, F.depth i < F.depth a.1
  /-- Color renaming from the last view to the ancestor's coordinates. -/
  rename : I → C → C
  bij : ∀ i, Function.Bijective (rename i)

namespace Tip
variable [Fintype I] {F : Forest I V} {a : I × Fin 4} (T : Tip F a E L)

noncomputable def contact (i : I) :=
  T.inc.filter fun e => T.b.l e = T.guard i ∧ T.b.p e = T.zero i
noncomputable def single (i : I) := decide (F.single i = F.dst a)
noncomputable def sixth (i : I) := decide (F.single i ≠ F.dst a ∨ 2 ≤ (T.contact i).card)
def Pair (i : I) := F.single i = F.dst a ∧ 2 ≤ (T.contact i).card
def Lifts (z : C) := ∀ i ∈ T.earlier, ∃ b c : C,
    Compatible (single (F := F) (a := a) i) (T.sixth i) (T.rename i z) b c ∧
    (c = b ∨ c = flip 2 b)

theorem lift (z : C) (avoid : ∀ i ∈ T.earlier, T.Pair i → T.rename i z ≠ 1) :
    T.Lifts z := by
  intro i hi
  apply TripleReturn.earlier
  simp only [single,sixth,decide_eq_true_eq]
  exact fun s q => avoid i hi ⟨s,q.resolve_left (not_not.mpr s)⟩

noncomputable def taken := (F.branches (F.dst a)).image T.row

theorem packed (first : F.First a)
    (pressure : 3 * (F.singles (F.dst a)).card < (F.branches (F.dst a)).card)
    (i : I) (hi : i ∈ T.earlier) (pair : T.Pair i) :
    (∀ j, T.Pair j → j = i) ∧
    (∀ h, h ≠ T.b.g → ∃ p, ∀ e, T.b.d e → T.b.l e = h → T.b.p e ≠ p) ∧
    (∀ e, T.b.d e → T.b.l e = T.b.g → T.b.p e ≠ 0) := by
  classical
  have sub : T.taken ∪ T.contact i ⊆ T.inc := by
    intro e he
    rcases mem_union.mp he with ht|hc
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
      exact (T.touch _).mpr (T.far f (mem_filter.mp hf).2)
    · exact (mem_filter.mp hc).1
  have dis : Disjoint T.taken (T.contact i) := by
    apply disjoint_left.mpr
    intro e ht hc
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    have eq := (mem_filter.mp hc).2.1
    have k := T.distinct ((T.label f).symm.trans eq)
    exact T.doubled f ((mem_filter.mp hc).2.2.trans (congrArg T.zero k.symm))
  have len : T.taken.card = (F.branches (F.dst a)).card := card_image_of_injective _ T.inj
  have ct := card_union_of_disjoint dis
  have s : i ∈ F.singles (F.dst a) := mem_filter.mpr ⟨mem_univ _,pair.1⟩
  have pos := card_pos.mpr ⟨i,s⟩
  have := T.bound
  have := pair.2
  have le := card_le_card sub
  have all := eq_of_subset_of_card_le sub (by omega)
  have one : (F.singles (F.dst a)).card = 1 := by omega
  have shape (e) (d : T.b.d e) : (T.b.l e = T.guard i ∧ T.b.p e = T.zero i) ∨
      ∃ j, j ≠ i ∧ T.b.l e = T.guard j ∧ T.b.p e ≠ T.zero j := by
    have h := (T.touch e).mpr d
    rw [← all] at h
    rcases mem_union.mp h with ht|hc
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
      refine .inr ⟨f.1,?_,T.label f,T.doubled f⟩
      have low := first f (mem_filter.mp hf).2
      intro eq
      rw [eq] at low
      exact (T.lower i hi).not_ge low
    · exact .inl (mem_filter.mp hc).2
  have avoid (j) (n : j ≠ i) (e) (d : T.b.d e) (g : T.b.l e = T.guard j) :
      T.b.p e ≠ T.zero j := by
    rcases shape e d with ⟨h,_⟩|⟨k,_,h,p⟩
    · exact (n (T.distinct (g.symm.trans h))).elim
    · exact T.distinct (g.symm.trans h) ▸ p
  refine ⟨?_,?_,?_⟩
  · intro j pj
    obtain ⟨k,hk⟩ := card_eq_one.mp one
    have sj : j ∈ F.singles (F.dst a) := mem_filter.mpr ⟨mem_univ _,pj.1⟩
    rw [hk,mem_singleton] at sj s
    exact sj.trans s.symm
  · intro h _
    by_cases eq : h = T.guard i
    · obtain ⟨p,hp⟩ := (by decide : ∀ c : C, ∃ p, c ≠ p) (T.zero i)
      refine ⟨p,fun e d l => ?_⟩
      rcases shape e d with ⟨_,r⟩|⟨k,n,g,_⟩
      · exact r.symm ▸ hp
      · exact (n (T.distinct (g.symm.trans (l.trans eq)))).elim
    by_cases ex : ∃ j, h = T.guard j
    · obtain ⟨j,rfl⟩ := ex
      exact ⟨_,avoid j (fun n => eq (congrArg T.guard n))⟩
    refine ⟨0,fun e d l => ?_⟩
    rcases shape e d with ⟨r,_⟩|⟨k,_,r,_⟩
    · exact (eq (l.symm.trans r)).elim
    · exact (ex ⟨k,l.symm.trans r⟩).elim
  · rw [← T.parent,← T.base]
    have := T.lower i hi
    exact avoid a.1 (by intro eq; rw [eq] at this; omega)


/-- A new owner in the same normalized coordinates. Its incoming
edge reads 1, so the single position reads 1. -/
def Pattern (B : View E L) (h : L) (S : Finset E) :=
  h ≠ B.g ∧ S.card = 5 ∧ (∀ e ∈ S, B.d e ∧ B.l e = h) ∧
  (∀ e, B.d e → e ≠ B.a → B.l e = h) ∧
  ∃ q, (∃ e, B.At h 1 e ∧ B.p e = q) ∧
    ∀ p, p ≠ q → (∃ e, B.At h 0 e ∧ B.p e = p) ∧ (∃ e, B.At h 2 e ∧ B.p e = p)

theorem forced {B : View E L} (lock : B.Locked) : ∃ h S, Pattern B h S := by
  classical
  obtain ⟨h,n,only,all,S,size,rows⟩ := B.five lock
  obtain ⟨x,hx⟩ := all 1
  refine ⟨h,S,n,size,rows,only,B.p x,⟨x,hx,rfl⟩,?_⟩
  have hits (z : C) (ex : ∃ k, k ≠ B.g ∧ B.Hit z k)
      (p : C) (np : p ≠ B.p x) : ∃ e, B.d e ∧ B.l e = h ∧ B.p e = p ∧
        B.c e ≠ z ∧ B.c e ≠ 1 := by
    obtain ⟨k,nk,hit⟩ := ex
    obtain ⟨e,d,l,pe,c⟩ := hit p
    have na : e ≠ B.a := fun eq => nk
      (l.symm.trans (eq.symm ▸ B.root _ B.entry.2.1))
    have g := only e d na
    refine ⟨e,d,g,pe,c,?_⟩
    intro ce
    have ax := B.root _ B.entry.2.1
    have neq : x ≠ B.a := fun eq => n (hx.2.1.symm.trans (eq.symm ▸ ax))
    rcases B.cap x B.a e hx.1 B.entry.1 d (hx.2.2.trans B.entry.2.2.1.symm)
      (hx.2.2.trans ce.symm) neq with eq | eq
    · exact np (pe.symm.trans (congrArg B.p eq))
    · exact na eq
  have hit2 : ∃ k, k ≠ B.g ∧ B.Hit 2 k := by
    apply B.force (i := 1) lock.1
    intro e g p c
    have := (B.double e g (by omega)).2
    rw [B.unique e g p (by omega)]
    exact iff_of_true B.entry.2.1 B.entry.1
  intro p np
  obtain ⟨u,d,l,pe,c,a⟩ := hits 2 hit2 p np
  obtain ⟨v,d',l',pe',c',a'⟩ := hits 0 (B.alternate lock) p np
  exact ⟨⟨u,⟨d,l,by omega⟩,pe⟩,⟨v,⟨d',l',by omega⟩,pe'⟩⟩

/-- The choices at the end of a shortest branch either lift all
the way back or force a new five-edge pattern. -/
theorem advance (first : F.First a)
    (pressure : 3 * (F.singles (F.dst a)).card < (F.branches (F.dst a)).card) :
    (∃ z, Exit T.b z ∧ T.Lifts z) ∨ ∃ h S, Pattern T.b h S := by
  classical
  by_cases ex : ∃ i ∈ T.earlier, T.Pair i
  · obtain ⟨i,hi,p⟩ := ex
    obtain ⟨one,free,empty⟩ := T.packed first pressure i hi p
    obtain ⟨bad,hb⟩ := (T.bij i).2 1
    obtain ⟨z,n,exit⟩ := Exit.flexible T.b free empty bad
    refine .inl ⟨z,exit,T.lift z ?_⟩
    intro j _ pj
    rw [one j pj]
    exact fun eq => n ((T.bij i).1 (eq.trans hb.symm))
  by_cases e : ∃ z, Exit T.b z
  · obtain ⟨z,exit⟩ := e
    exact .inl ⟨z,exit,T.lift z (fun i hi p => (ex ⟨i,hi,p⟩).elim)⟩
  exact .inr (forced (Exit.lock (not_exists.mp e)))

/-- The data for the already occupied guards, in the same
coordinates as the tip. -/
structure Stock where
  own : I → Finset E
  size : ∀ i, (own i).card = 5
  label : ∀ i e, e ∈ own i → T.b.l e = T.guard i
  six : ∀ i (U : Finset E), (∀ e ∈ U, T.b.l e = T.guard i) → U.card ≤ 6
  cap : ∀ i e f k, T.b.l e = T.guard i → T.b.l f = T.guard i →
    T.b.l k = T.guard i → T.b.p e = T.b.p f → T.b.p e = T.b.p k → e ≠ f →
      k = e ∨ k = f

def Internal (A : T.Stock) (i : I) :=
  ∃ p, ∀ e, T.b.l e = T.guard i → T.b.p e = p → T.b.d e ∧ e ∈ A.own i

theorem shared (A : T.Stock) {i : I} {S : Finset E} (pat : Pattern T.b (T.guard i) S) :
    T.Internal A i := by
  classical
  obtain ⟨_,size,rows,_⟩ := pat
  have k := A.six i (S ∪ A.own i) fun e he => (mem_union.mp he).elim
    (fun s => (rows e s).2) (A.label i e)
  have u := card_union_add_card_inter S (A.own i)
  have n := A.size i
  let W := S ∩ A.own i
  have dup : ∃ e ∈ W, ∃ f ∈ W, e ≠ f ∧ T.b.p e = T.b.p f := by
    by_contra! no
    have small : W.card ≤ (univ : Finset C).card := by
      apply card_le_card_of_injOn T.b.p (fun _ _ => mem_univ _)
      exact fun e he f hf eq => by_contra fun ne => no e he f hf ne eq
    rw [card_univ,Fintype.card_fin] at small
    unfold W at small
    omega
  obtain ⟨e,he,f,hf,ne,eq⟩ := dup
  refine ⟨T.b.p e,?_⟩
  intro r g p
  have a := (mem_inter.mp he)
  have b := (mem_inter.mp hf)
  rcases A.cap i e f r (A.label _ _ a.2) (A.label _ _ b.2) g eq p.symm ne with rfl|rfl
  · exact ⟨(rows _ a.1).1,a.2⟩
  · exact ⟨(rows _ b.1).1,b.2⟩
end Tip


/-- A collision permits a joint turn at the old owner and the
outside vertex. The only foreign row of the outside vertex has
the parent's label. If the parent is on this new path the local
coordinates in sibling apply. -/
def Collision [Fintype I] {F : Forest I V} {a : I × Fin 4}
    (T : Tip F a E L) (A : T.Stock) :=
  ∃ i, T.guard i ≠ T.b.g ∧ T.Internal A i ∧
    ∀ e, T.b.d e → e ≠ T.b.a → T.b.l e = T.guard i

def Repair [Fintype I] {F : Forest I V} {a : I × Fin 4}
    (T : Tip F a E L) (A : T.Stock) :=
  (∃ z, Exit T.b z ∧ T.Lifts z) ∨ Collision T A

def Extend [Fintype I] {F : Forest I V} {a : I × Fin 4} (T : Tip F a E L) :=
  ∃ h S, Tip.Pattern T.b h S ∧ ∀ i, h ≠ T.guard i

/-- Every finite forest has a repair certificate or an outside
vertex with a fresh five-edge pattern, reached by a doubled row. -/
theorem step [Fintype I] [Fintype V] (F : Forest I V)
    (tips : ∀ a, F.Out (F.dst a) → F.First a → Tip F a E L)
    (stock : ∀ a o f, (tips a o f).Stock) :
    ∃ a o f, Repair (tips a o f) (stock a o f) ∨ Extend (tips a o f) := by
  classical
  obtain ⟨a,o,f,lt⟩ := F.pressure
  let T := tips a o f
  refine ⟨a,o,f,?_⟩
  rcases T.advance f lt with ok|⟨h,S,pat⟩
  · exact .inl (.inl ok)
  by_cases old : ∃ i, h = T.guard i
  · obtain ⟨i,rfl⟩ := old
    exact .inl (.inr ⟨i,pat.1,T.shared (stock a o f) pat,pat.2.2.2.1⟩)
  exact .inr ⟨h,S,pat,not_exists.mp old⟩

/-- A normalized forest on a subset of the stationary vertices. -/
structure Stage (V E L : Type) (K : Finset V) where
  forest : Forest (↥K) V
  owns : ∀ i, forest.owner i = i.val
  tips : ∀ a, forest.Out (forest.dst a) → forest.First a → Tip forest a E L
  stock : ∀ a o f, (tips a o f).Stock

/-- Iteration over a nonempty, extension-closed family of normalized
stages on the same finite vertex set. Representability of the stages
and realization of the returned local certificates are separate
from this theorem. -/
theorem iteration [Fintype V]
    (valid : ∀ K : Finset V, Stage V E L K → Prop)
    (seed : ∃ K S, valid K S)
    (grow : ∀ K S, valid K S → ∀ a o f, Extend (S.tips a o f) →
      ∃ U : Stage V E L (insert (S.forest.dst a) K), valid _ U) :
    ∃ K S, valid K S ∧ ∃ a o f, Repair (S.tips a o f) (S.stock a o f) := by
  classical
  let sets := univ.powerset.filter (fun K : Finset V => ∃ S, valid K S)
  have mem (K : Finset V) (S : Stage V E L K) (ok : valid K S) : K ∈ sets :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),S,ok⟩
  obtain ⟨K₀,S₀,v₀⟩ := seed
  obtain ⟨K,hk,maxK⟩ := exists_max_image sets card ⟨K₀,mem _ _ v₀⟩
  obtain ⟨S,ok⟩ := (mem_filter.mp hk).2
  obtain ⟨a,o,f,good|more⟩ := step S.forest S.tips S.stock
  · exact ⟨K,S,ok,a,o,f,good⟩
  have new : S.forest.dst a ∉ K := fun m => o ⟨_,m⟩ (S.owns ⟨_,m⟩).symm
  obtain ⟨U,u⟩ := grow K S ok a o f more
  have h := maxK _ (mem _ U u)
  rw [card_insert_of_notMem new] at h
  omega

end TripleReturn

#print axioms TripleReturn.iteration
#print axioms TripleReturn.sibling
#print axioms TripleReturn.link
#print axioms TripleReturn.other_port


namespace TripleReturn.Schedule
open Relation
local notation "C" => Fin 3
variable {G : Type}

abbrev Color (G : Type) := G → C → C
/-- One simultaneous exchange. Every row condition is included in
safe. The union of components interpretation is checked below. -/
def Exchange (safe : Color G → Prop) (x y : Color G) : Prop :=
  safe x ∧ safe y ∧ ∃ z, ∀ g, y g = x g ∨ y g = flip z ∘ x g

def state (x : Color G) (time : G → ℕ) (fixed : ℕ → C) (n : ℕ) : Color G :=
  fun g => if time g < n then flip (fixed (time g)) ∘ x g else x g

/-- The only intermediate states to test are breaks between runs.
Groups that never turn can be given time n. -/
theorem runs (safe : Color G → Prop) (x : Color G) (time : G → ℕ)
    (fixed : ℕ → C) (n : ℕ) (start : safe x) (finish : safe (state x time fixed n))
    (between : ∀ k, k + 1 < n → fixed k ≠ fixed (k+1) →
      safe (state x time fixed (k+1))) :
    ReflTransGen (Exchange safe) x (state x time fixed n) := by
  classical
  have base : state x time fixed 0 = x := by funext g; simp [state]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n
      rw [base]
    let cuts := (Finset.range n).filter (fun j => safe (state x time fixed j))
    have has : 0 ∈ cuts := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),by rwa [base]⟩
    obtain ⟨k,hk,last⟩ := Finset.exists_max_image cuts id ⟨_,has⟩
    obtain ⟨lt,ok⟩ := Finset.mem_filter.mp hk
    have kn := Finset.mem_range.mp lt
    have same (j) (a : k ≤ j) (b : j < n) : fixed j = fixed k := by
      induction j, a using Nat.le_induction with
      | base => rfl
      | succ j h prev =>
        rw [← prev (by omega)]
        by_contra ne
        have l : j+1 ≤ k := last (j+1) (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr b,between j b (Ne.symm ne)⟩)
        omega
    apply (ih k kn ok (fun j h => between j (by omega))).tail
    refine ⟨ok,finish,fixed k,?_⟩
    intro g
    by_cases old : time g < k
    · exact .inl (by simp [state,old,lt_trans old kn])
    by_cases act : time g < n
    · exact .inr (by simp [state,old,act,same _ (by omega : k ≤ time g) act])
    exact .inl (by simp [state,old,act])

/-- On a row with singleton z, changing just one of the agreeing
pair cannot preserve the row. Thus a legal simultaneous exchange
is constant on links, hence on each component. -/
theorem closed (z c : C) (n : c ≠ z) (a b : Bool)
    (ok : TripleCascade.View.good (if a then flip z c else c)
      (if b then flip z c else c) z) : a = b := by
  revert z c a b
  decide

end TripleReturn.Schedule

#print axioms TripleReturn.Schedule.runs
#print axioms TripleReturn.Schedule.closed
