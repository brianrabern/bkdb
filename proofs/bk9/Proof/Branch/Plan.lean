import Branch.Ends

/-! Remove any group with a position free of remaining links. The final rank is reserved for the groups that remain. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

variable {G : Finset (Finset V)} {r : V → ℕ} {N : ℕ}

structure Order (D : Base E) (G : Finset (Finset V)) (N : ℕ) (r : V → ℕ) : Prop where
  top : 0 < N
  bounds : ∀ g ∈ G, ∀ u ∈ g, 0 < r u ∧ r u ≤ N
  same : ∀ g ∈ G, ∀ u ∈ g, ∀ v ∈ g, r u = r v
  unique : ∀ g ∈ G, ∀ u ∈ g, ∀ e ∈ G, ∀ v ∈ e, r u < N → r u = r v → g = e
  core : ∀ g ∈ G, ∀ u ∈ g, r u = N → ∃ v, D.Link u v ∧ v ∈ G.biUnion id ∧ r v = N
  free : ∀ g ∈ G, ∀ u ∈ g, r u < N → ∃ s ∈ g, ∀ v, D.Link s v → v ∈ G.biUnion id → r v < r u

theorem order_exists (h : ∀ g ∈ G, D.Group g) : ∃ N r, D.Order G N r := by
  classical
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases stop : ∀ g ∈ G, ∀ u ∈ g, ∃ v, D.Link u v ∧ v ∈ G.biUnion id
    · refine ⟨1,fun _ => 1,by decide,fun _ _ _ _ => ⟨by decide,le_rfl⟩,
        fun _ _ _ _ _ _ => rfl,?_,?_,?_⟩
      · intro _ _ _ _ _ _ _ _ l
        contradiction
      · intro g m u n _
        obtain ⟨v,p,l⟩ := stop _ m _ n
        exact ⟨v,p,l,rfl⟩
      intro _ _ _ _ l
      contradiction
    push Not at stop
    obtain ⟨g,m,s,a,b⟩ := stop
    obtain ⟨N,r,o⟩ := ih (G.erase g) (erase_ssubset m) (fun i mi => h _ (mem_erase.mp mi).2)
    let t (u : V) := if u ∈ g then 1 else r u + 1
    have dis (e) (k : e ∈ G.erase g) (u) (n : u ∈ e) : u ∉ g :=
      fun l => (mem_erase.mp k).1 ((h _ (mem_erase.mp k).2).eq (h _ m) n l)
    have high (e) (k : e ∈ G.erase g) (u) (n : u ∈ e) : t u = r u + 1 := by
      simp [t,dis _ k _ n]
    have split (e) (me : e ∈ G) : e = g ∨ e ∈ G.erase g :=
      or_iff_not_imp_left.mpr fun l => mem_erase.mpr ⟨l,me⟩
    have hn := o.top
    refine ⟨N+1,t,by omega,?_,?_,?_,?_,?_⟩
    · intro e me u n
      rcases split _ me with rfl|k
      · simp [t,n]
      rw [high _ k _ n]
      have := o.bounds _ k _ n
      omega
    · intro e me u n v l
      rcases split _ me with rfl|k
      · simp [t,n,l]
      rw [high _ k _ n,high _ k _ l,o.same _ k _ n _ l]
    · intro e me u n z mz v l d eq
      rcases split _ me with rfl|k <;> rcases split _ mz with rfl|i
      · rfl
      · rw [high _ i _ l] at eq
        have := o.bounds _ i _ l
        simp [t,n] at eq
        omega
      · rw [high _ k _ n] at eq
        have := o.bounds _ k _ n
        simp [t,l] at eq
        omega
      rw [high _ k _ n,high _ i _ l] at eq
      rw [high _ k _ n] at d
      exact o.unique _ k _ n _ i _ l (by omega) (by omega)
    · intro e me u n d
      rcases split _ me with rfl|k
      · simp [t,n] at d
        omega
      rw [high _ k _ n] at d
      obtain ⟨v,p,l,y⟩ := o.core _ k _ n (by omega)
      obtain ⟨z,mz,vz⟩ := mem_biUnion.mp l
      exact ⟨v,p,mem_biUnion.mpr ⟨z,(mem_erase.mp mz).2,vz⟩,by rw [high _ mz _ vz,y]⟩
    · intro e me u n d
      rcases split _ me with rfl|k
      · exact ⟨s,a,fun v p l => False.elim (b v p l)⟩
      rw [high _ k _ n] at d
      obtain ⟨w,j,c⟩ := o.free _ k _ n (by omega)
      refine ⟨w,j,?_⟩
      intro v p l
      obtain ⟨z,mz,vz⟩ := mem_biUnion.mp l
      change v ∈ z at vz
      rw [high _ k _ n]
      rcases split _ mz with rfl|i
      · have := o.bounds _ k _ n
        simp [t,vz]
        omega
      rw [high _ i _ vz]
      have := c v p (mem_biUnion.mpr ⟨z,i,vz⟩)
      omega

open Classical in
noncomputable def groups (D : Base E) := D.active.filter D.Group

theorem group_iff : g ∈ D.groups ↔ D.Group g := by
  simp only [groups,mem_filter]
  exact ⟨And.right,fun h => ⟨h.mem,h⟩⟩

structure Plan (D : Base E) where
  N : ℕ
  r : V → ℕ
  order : D.Order D.groups N r

theorem plan (D : Base E) : Nonempty D.Plan := by
  obtain ⟨n,r,p⟩ := order_exists (D := D) (G := D.groups) (fun _ m => group_iff.mp m)
  exact ⟨n,r,p⟩

theorem Pos.mem (m : D.Pos u) : u ∈ D.groups.biUnion id := by
  obtain ⟨g,k,l⟩ := m
  exact mem_biUnion.mpr ⟨g,group_iff.mpr k,l⟩

namespace Plan
variable (p : D.Plan)

theorem bounds (l : D.Pos u) : 0 < p.r u ∧ p.r u ≤ p.N := by
  obtain ⟨g,h,i⟩ := l
  exact p.order.bounds _ (group_iff.mpr h) _ i

theorem different (l : D.Link u v) (d : p.r u < p.N) : p.r u ≠ p.r v := by
  obtain ⟨g,k,i⟩ := l.1
  obtain ⟨e,h,j⟩ := l.2.1
  intro eq
  have := p.order.unique _ (group_iff.mpr k) _ i _ (group_iff.mpr h) _ j d eq
  subst e
  exact l.separate k i j

end Plan
end Base
end BK9.Branch
