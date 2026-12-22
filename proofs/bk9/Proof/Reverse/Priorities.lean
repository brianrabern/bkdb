import Reverse.Entry

/-! Displacement priorities. Only three vertex counts precede the final
triangle comparison. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T E L : Finset V} {x y z p : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

noncomputable def count (P : V → Prop) (H : Finset V) : ℕ := by
  classical
  exact (H.filter P).card

omit [Fintype V] in
theorem count_swap (P : V → Prop) (h : y ∈ D) :
    count P D = count P (D.erase y) + (@decide (P y) (Classical.propDecidable _)).toNat := by
  classical
  have a (S : Finset V) (n : y ∉ S) :
      count P (insert y S) = count P S + (decide (P y)).toNat := by
    by_cases p : P y <;> simp [count,filter_insert,p,n]
  have k := a (D.erase y) (notMem_erase _ _)
  rwa [insert_erase h] at k

theorem Step.delta (s : Step G b c y z) (P : V → Prop) :
    count P b.H + (@decide (P z) (Classical.propDecidable _)).toNat =
    count P c.H + (@decide (P y) (Classical.propDecidable _)).toNat := by
  rw [count_swap P (mem_removable.mp s.fromH).1,count_swap P (mem_removable.mp s.toH).1,s.same]
  omega

theorem Step.tie (s : Step G b c y z) {P : V → Prop} (h : P y ↔ P z) :
    count P b.H = count P c.H := by
  have := s.delta P
  by_cases t : P y
  · simp [t,h.mp t] at this; exact this
  simp [t,mt h.mpr t] at this
  omega

theorem Step.up (s : Step G b c y z) {P : V → Prop} (h : ¬ P y) (t : P z) :
    count P b.H < count P c.H := by
  have := s.delta P
  simp [h,t] at this
  omega

theorem Step.down (s : Step G b c y z) {P : V → Prop} (h : P y) (t : ¬ P z) :
    count P c.H < count P b.H := by
  have := s.delta P
  simp [h,t] at this
  omega

structure Displaced (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) : Prop where
  reach : Reaches G a b
  orig : ∀ c, Reaches G a c → count (Original G a) c.H ≤ count (Original G a) b.H

structure Top (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) : Prop
    extends Displaced G a b where
  fresh : ∀ c, Displaced G a c → count (Fresh G a) c.H ≤ count (Fresh G a) b.H
  charge : ∀ c, Displaced G a c → count (Fresh G a) b.H ≤ count (Fresh G a) c.H →
    count (Charged G a) b.H ≤ count (Charged G a) c.H

theorem Ready.top (r : Ready G a) : ∃ b, Top G a b := by
  classical
  let B := univ.filter (Reaches G a)
  have d : a ∈ B := mem_filter.mpr ⟨mem_univ _,0,Walk.start r⟩
  obtain ⟨v,vb,o⟩ := exists_max_image B (fun b => count (Original G a) b.H) ⟨a,d⟩
  have u : Displaced G a v := ⟨(mem_filter.mp vb).2,
    fun c h => o _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  let C := univ.filter (Displaced G a)
  have vc : v ∈ C := mem_filter.mpr ⟨mem_univ _,u⟩
  obtain ⟨w,wc,f⟩ := exists_max_image C (fun b => count (Fresh G a) b.H) ⟨v,vc⟩
  let D := C.filter (fun b => count (Fresh G a) w.H ≤ count (Fresh G a) b.H)
  have wd : w ∈ D := mem_filter.mpr ⟨wc,le_rfl⟩
  obtain ⟨b,bd,i⟩ := exists_min_image D (fun b => count (Charged G a) b.H) ⟨w,wd⟩
  obtain ⟨bc,l⟩ := mem_filter.mp bd
  have high : ∀ c, Displaced G a c → count (Fresh G a) c.H ≤ count (Fresh G a) b.H :=
    fun c h => (f _ (mem_filter.mpr ⟨mem_univ _,h⟩)).trans l
  exact ⟨b,(mem_filter.mp bc).2,high,fun c h e => i _ (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,h⟩,l.trans e⟩)⟩

theorem Displaced.keep (t : Displaced G a b) (s : Step G b c y z)
    (h : ¬ Member G b.X y) : Displaced G a c := by
  have l : ¬ Original G a y := fun e => h (t.reach.agree.groups.member.mp e.2)
  have u : ¬ Original G a z := fun e =>
    h (s.kind.mpr ((t.reach.step s).agree.groups.member.mp e.2))
  exact ⟨t.reach.step s,fun d r => (t.orig d r).trans (s.tie (iff_of_false l u)).le⟩

theorem Top.keep (t : Top G a b) (s : Step G b c y z)
    (h : ¬ Member G b.X y) (fy : ¬ Fresh G a y) (cz : ¬ Charged G a z) :
    Top G a c := by
  have d := t.toDisplaced.keep s h
  have no : ¬ Fresh G a z := fun u => (s.up fy u).not_ge (t.fresh _ d)
  have e := s.tie (iff_of_false fy no)
  have n : ¬ Charged G a y := fun u => (s.down u cz).not_ge (t.charge _ d e.le)
  have k := s.tie (iff_of_false n cz)
  exact ⟨d,fun v w => (t.fresh _ w).trans e.le,fun v w l => k.ge.trans (t.charge v w (e.le.trans l))⟩

end BK9.Reverse
