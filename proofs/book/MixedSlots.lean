import OpenFives
import SwingHall

/-! # Single comparisons and paths in the same two places

A single request is a set that must see two colours. Only requests of
size two can force a five. A family of rows instead asks for a repeat
within a row or two different palettes.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3
open scoped Classical
variable {V E T : Type} [DecidableEq V] {n : ℕ} {H W : Finset V}
  {P : E → Finset V} {R : T → Fin (n+2) → Finset V} {f : Head V}

def RigidFree (H : Finset V) (P : E → Finset V) :=
  ∀ W ⊆ H, W.card = 5 → ∃ Q ∈ W.powersetCard 2, ∀ e, P e ≠ Q

/-- Changing a single head never makes a new five when the tail
was inside a five. -/
theorem redirect (w : W ∈ fives H f) {s : V × Bool} (a : s.1 ∈ W)
    {y : V} (n : y ≠ f s) :
    (fives H (Function.update f s y)).card < (fives H f).card := by
  classical
  let g := Function.update f s y
  have k := (in_fives.mp w).2
  have same (u) (ne : u ≠ s) : g u = f u := Function.update_of_ne ne _ _
  have bad : ¬Five g W := by
    intro l
    have m : link f s ∈ (places W).image (link g) := by
      rw [l.full.1,← k.full.1];exact mem_image_of_mem _ (used.mpr a)
    obtain ⟨u,h,e⟩ := mem_image.mp m
    by_cases eq : u = s
    · subst u
      have v := e.le (show y ∈ link g s by simp [link,g])
      have t := mem_insert.mp v
      exact n (mem_singleton.mp (t.resolve_left (fun d =>
        (l.inside a).2 (by simp [g,d]))))
    have j : link f u = link f s := by rw [← e,link,link,same u eq]
    exact eq (k.full.2 h (used.mpr a) j)
  have sub : fives H g ⊆ (fives H f).erase W := by
    intro B m
    obtain ⟨i,l⟩ := in_fives.mp m
    have ne : B ≠ W := by rintro rfl;contradiction
    refine mem_erase.mpr ⟨ne,in_fives.mpr ⟨i,unchanged l ?_⟩⟩
    intro u b
    apply same
    rintro rfl
    have inc := l.trapped (A := W) (e := u)
      (fun e r t => by rw [same _ t];exact (k.inside r).1) ⟨u.1,mem_inter.mpr ⟨b,a⟩⟩
    exact ne (eq_of_subset_of_card_le inc (k.1.trans l.1.symm).le)
  exact (card_le_card sub).trans_lt (card_erase_lt_of_mem w)

namespace Booking
variable (r : Booking P R)

def Points (f : Head V) :=
  (∀ e, f (r.old e) ∈ P e ∧ f (r.old e) ≠ (r.old e).1) ∧
  (∀ s, s ∉ Set.range r.old → f s = s.1)

theorem aim [Fintype V] (large : ∀ e, 2 ≤ (P e).card) (no : RigidFree H P) :
    ∃ f : Head V, r.Points f ∧ ∀ W ⊆ H, ¬ Five f W := by
  classical
  have pick (e) : ∃ y ∈ P e, y ≠ (r.old e).1 := by
    obtain ⟨y,u,z,v,n⟩ := one_lt_card.mp (large e)
    by_cases a : y = (r.old e).1
    · exact ⟨z,v,by rwa [← a,ne_comm]⟩
    exact ⟨y,u,a⟩
  choose y m d using pick
  let b : Head V := fun s => if h : ∃ e, r.old e = s then y h.choose else s.1
  have start : r.Points b := by
    refine ⟨fun e => ?_,fun s h => dite_eq_right h⟩
    have v : ∃ u, r.old u = r.old e := ⟨e,rfl⟩
    simp only [b,dite_eq_left v,r.old_inj v.choose_spec]
    exact ⟨m e,d e⟩
  obtain ⟨f,o,best⟩ := exists_min_image (univ.filter r.Points) (fun l => (fives H l).card)
    ⟨b,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  have p := (mem_filter.mp o).2
  refine ⟨f,p,fun W sub k => ?_⟩
  obtain ⟨Q,h,miss⟩ := no W sub k.1
  rw [← k.full.1] at h
  obtain ⟨s,l,rfl⟩ := mem_image.mp h
  have a := used.mp l
  obtain ⟨e,rfl⟩ : s ∈ Set.range r.old := by
    by_contra u
    exact (k.inside a).2 (p.2 s u).symm
  obtain ⟨z,t,free⟩ : ∃ z ∈ P e, z ∉ link f (r.old e) := by
    by_contra! all
    exact miss e (Subset.antisymm all (insert_subset (r.in_old e)
      (singleton_subset_iff.mpr (p.1 e).1)))
  let g := Function.update f (r.old e) z
  have ok : r.Points g := by
    constructor
    · intro j
      by_cases n : j = e
      · subst j; simp [g,t,show z ≠ (r.old e).1 from fun q => free (q ▸ mem_insert_self ..)]
      rw [show g (r.old j) = f (r.old j) from Function.update_of_ne (r.old_inj.ne n) _ _]
      exact p.1 j
    intro s hs
    exact (Function.update_of_ne (show s ≠ r.old e from fun q => hs ⟨_,q.symm⟩) _ _).trans (p.2 s hs)
  have ne : z ≠ f (r.old e) := fun q => free (q ▸ mem_insert_of_mem (mem_singleton_self _))
  exact (redirect (in_fives.mpr ⟨sub,k⟩) a ne).not_ge (best g (mem_filter.mpr ⟨mem_univ _,ok⟩))



theorem build (p : r.Points f) (z : T × Bool → V) (A : Finset V) :
    ∃ L : Layout (graph f) A T, L.tail = r.tail ∧ L.target = z ∧ L.fixed = f := by
  have use (s : V × Bool) (n : s.1 ≠ f s) : s ∉ Set.range r.tail := by
    intro a
    have u : s ∈ Set.range r.old := by by_contra b;exact n (p.2 s b).symm
    obtain ⟨e,rfl⟩ := u
    obtain ⟨i,m⟩ := a
    exact r.free e i m.symm
  refine ⟨⟨r.tail,r.inj,z,f,?_,?_⟩,rfl,rfl,rfl⟩
  · intro e _
    by_cases n : e.1 = f e
    · exact .inl n.symm
    exact .inr ⟨n,.inl ⟨e.2,rfl⟩⟩
  intro x _ y _ e
  rcases e.2 with ⟨i,l⟩|⟨i,l⟩
  · exact ⟨(x,i),use _ (by rw [l];exact e.1),.inl ⟨rfl,l⟩⟩
  exact ⟨(y,i),use _ (by rw [l];exact e.1.symm),.inr ⟨rfl,l⟩⟩

def Satisfies (P : E → Finset V) (R : T → Fin (n+2) → Finset V) (c : V → ℕ) :=
  (∀ e, ∃ x ∈ P e, ∃ y ∈ P e, c x ≠ c y) ∧
  ∀ t, (∀ i, Set.InjOn c ↑(R t i)) → ¬∀ i j, (R t i).image c = (R t j).image c

include r in
theorem colour [Fintype V] [Fintype T]
    (inc : ∀ e, P e ⊆ H) (large : ∀ e, 2 ≤ (P e).card) (no : RigidFree H P)
    (sub : ∀ t i, R t i ⊆ H) (size : ∀ t i, (R t i).card = 2)
    (dis : ∀ t i j, i ≠ j → Disjoint (R t i) (R t j)) :
    ∃ c : V → ℕ, (∀ x ∈ H, c x < 4) ∧ Satisfies P R c := by
  classical
  obtain ⟨f,p,h⟩ := r.aim large no
  let x (t) (i) := (r.tail (t,i)).1
  have hit (t i) : x t i ∈ R t (r.row t i) := r.hit (t,i)
  have mate (t i) : ∃ y, R t (r.row t i) = {x t i,y} := by
    obtain ⟨y,m⟩ := card_eq_one.mp (show ((R t (r.row t i)).erase (x t i)).card = 1 by
      rw [card_erase_of_mem (hit t i),size])
    exact ⟨y,by rw [← m,insert_erase (hit t i)]⟩
  choose y eq using mate
  obtain ⟨L,a,b,_⟩ := r.build p (fun q => y q.1 (!q.2)) H
  obtain ⟨c,bound,ok,u⟩ := L.split_paths (fun W s k j => h W s ⟨k,j⟩)
  refine ⟨c,bound,fun e => ?_,fun t inj same => ?_⟩
  · have m := r.in_old e
    obtain ⟨l,n⟩ := p.1 e
    exact ⟨_,m,_,l,ok _ (inc _ m) _ (inc _ l) ⟨n.symm,.inl ⟨(r.old e).2,rfl⟩⟩⟩
  obtain ⟨i,v⟩ := u t
  rw [a,b] at v
  have d := dis t (r.row t (!i)) (r.row t i)
    (fun n => (Bool.not_eq_self i).mp (r.diff t n))
  have outside : x t i ∉ R t (r.row t (!i)) :=
    fun m => Finset.disjoint_left.mp d m (hit t i)
  have yb : y t (!i) ∈ R t (r.row t (!i)) := by rw [eq];simp
  have left := hit t (!i)
  rcases v (sub _ _ (hit t i)) (sub _ _ left) (sub _ _ yb)
      (fun e : x t i = x t (!i) => outside (e.symm ▸ left))
      (fun e : x t i = y t (!i) => outside (e.symm ▸ yb)) with ⟨l,g⟩|e
  · have m := mem_image_of_mem c (hit t i)
    rw [same (r.row t i) (r.row t (!i)),eq] at m
    exact (show c (x t i) ≠ c (x t (!i)) from l)
      ((mem_insert.mp (by simpa only [image_insert,image_singleton] using m :
        c (x t i) ∈ ({c (x t (!i)),c (y t (!i))} : Finset ℕ))).resolve_right
          fun m => g (mem_singleton.mp m))
  have z : x t (!i) = y t (!i) := inj _ left yb e
  have two := size t (r.row t (!i))
  rw [eq,z] at two
  simp at two

end Booking
end ThreeEdges.Slots
