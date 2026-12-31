import CommonLinks
import BlankTrial

/-! # Every possible occupant needs a Kempe path in the same graph -/
namespace ThreeEdges.Boundary.Links
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest Relation
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S R : Finset V} {x : V} {c : V → ℕ} {a b : ℕ}

omit [DecidableRel G.Adj] in
theorem blocked_path {E : V → V → Prop} (out : x ∉ S)
    (bad : ¬ColOn G (insert x S) 4) (adj : ∀ z ∈ S, G.Adj x z → z ∈ R)
    (i : a < 4) (ne : a ≠ b)
    (extend : ∀ s : V → Bool, (∀ y z, E y z → s y = s z) →
      ∃ f, FourOn G S f ∧ ∀ z ∈ R, f z = shift (Equiv.swap a b) c s z)
    (sym : ∀ y z, E y z → E z y) :
    ∃ y ∈ R, G.Adj x y ∧ c y = a ∧ ∃ z ∈ R, G.Adj x z ∧ c z = b ∧ ReflTransGen E y z := by
  let U z := ∃ y ∈ R, G.Adj x y ∧ c y = a ∧ ReflTransGen E y z
  have next (y z) (e : E y z) (h : U y) : U z := by
    obtain ⟨w,m,g,l,p⟩ := h
    exact ⟨w,m,g,l,p.tail e⟩
  let s z := decide (U z)
  have eq (y z) (e : E y z) : s y = s z := by
    have r : U y ↔ U z := ⟨next y z e,next z y (sym y z e)⟩
    simp [s,r]
  obtain ⟨f,pc,off⟩ := extend s eq
  by_contra no
  have free (z) (m : z ∈ S) (g : G.Adj x z) : a ≠ f z := by
    have r := adj z m g
    rw [off z r]
    by_cases k : U z
    · have n : c z ≠ b := by
        obtain ⟨y,j,l,t,p⟩ := k
        exact fun e => no ⟨y,j,l,t,z,r,g,e,p⟩
      simp [shift,s,k,Equiv.swap_apply_def,n]
      split <;> grind
    have h : c z ≠ a := fun e => k ⟨z,r,g,e,.refl⟩
    simpa [shift,s,k] using Ne.symm h
  apply bad
  refine ⟨update f x a,fun z h => ?_,fun y m z n e => ?_⟩
  · rcases mem_insert.mp h with rfl|h
    · simpa
    simpa [show z ≠ x from fun l => out (l ▸ h)] using pc.bound _ h
  have nz (v) (h : v ∈ S) : update f x a v = f v :=
    update_of_ne (fun (l : v = x) => out (l ▸ h)) _ _
  rcases mem_insert.mp m with h|m <;> rcases mem_insert.mp n with k|n
  · exact (e.ne (h.trans k.symm)).elim
  · subst y; rw [update_self,nz z n]; exact free _ n e
  · subst z; rw [nz y m,update_self]; exact (free _ m e.symm).symm
  rw [nz y m,nz z n]; exact pc.valid _ m _ n e

open ThreeEdges.Support BK9.V3.Partition
variable [Fintype V] [Nonempty V] {P : Policy V} {r s : Sides V} {B : Bool} {K : Holds V}

/-- Choose the certificates before the pair, and the links before
the reachable position, the occupant or the endpoints of the path. -/
theorem sink_paths (p : P.BestPaint G r K s B S) (col : FourOn G S c)
    (sub : D ⊆ S) (cap : ∀ z ∈ D, degIn G S z ≤ 4) :
    ∃ t : Finset V → ℕ, (∀ C, Component G D C → t C < 4) ∧
      ∀ a < 4, ∀ b < 4, a ≠ b → ∃ u v : Finset V → V,
        (∀ C, Component G D C → Ends G (S \ D) C c a b (u C) (v C)) ∧
        ∀ T, ReflTransGen (P.Move G r K B) s T → S ⊆ T B →
        ∀ x ∈ T B \ S, (∀ z ∈ D, ¬ G.Adj x z) →
        ∃ y ∈ S \ D, G.Adj x y ∧ c y = a ∧
        ∃ z ∈ S \ D, G.Adj x z ∧ c z = b ∧
          ReflTransGen (Step G (S \ D) D c t a b u v) y z := by
  obtain ⟨t,small,h⟩ := simultaneous col sub cap
  refine ⟨t,small,fun a i b j ne => ?_⟩
  obtain ⟨u,v,ends,ok⟩ := h a i b j
  refine ⟨u,v,ends,fun T r m x n avoid => ?_⟩
  obtain ⟨k,l⟩ := mem_sdiff.mp n
  have bad : ¬ColOn G (insert x S) 4 := by
    intro g
    have bound := p.best T r _ (insert_subset k m) g
    rw [card_insert_of_notMem l] at bound
    omega
  refine blocked_path l bad (fun z q e => mem_sdiff.mpr ⟨q,fun w => avoid _ w e⟩) i ne ok ?_
  rintro y z (⟨d,f,e,q⟩|⟨C,o,g,yv,q⟩)
  · exact .inl ⟨f,d,e.symm,by grind⟩
  exact .inr ⟨C,o,g,yv,by grind⟩

#print axioms sink_paths
end ThreeEdges.Boundary.Links
