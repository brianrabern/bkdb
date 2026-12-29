import DeletionCut

/-! # The remaining numerical input can be restricted to 3-connected graphs

At a separating pair both children inherit the restrictions on high
vertices. The difference between the numbers of lows and highs loses
five on composition. A five-clique therefore contributes zero net change.
-/
namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3 TwoExits
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V}

def NoPair (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ConnOn G ((S.erase x).erase y)

/-- This statement mentions neither Ore constructions nor the shuffle. -/
def CoreBalance : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V), CriticalOn G S → 5 < S.card → (∀ v ∈ S, degIn G S v ≤ 5) →
      HighClusters G S → SparseFours G S → NoPair G S →
      (lowPart G 4 S).card ≤ (S.filter fun v => degIn G S v = 5).card + 2

omit [DecidableRel G.Adj] in
theorem NoPair.nonOre (p : NoPair G S) (big : 5 < S.card) : ¬ FiveOreOn G S := by
  intro o
  cases o with
  | five size _ => omega
  | @join _ _ F A K B x y j e _ =>
    have large := e.order.1
    have off : (A \ {x,y}).Nonempty := by
      apply sdiff_nonempty.mpr
      intro sub
      have := card_le_card sub
      rw [card_pair j.ne] at this
      omega
    obtain ⟨a,ha⟩ := off
    obtain ⟨b,hb,_⟩ := j.first
    have bs : B ⊆ S := j.support.symm ▸ subset_union_right
    have loc := mem_sdiff.mp ha
    have start : a ∈ (S.erase x).erase y := by
      have out := loc.2
      simp only [mem_insert,mem_singleton,not_or] at out
      exact mem_erase.mpr ⟨out.2,mem_erase.mpr ⟨out.1,j.edge_sub loc.1⟩⟩
    have stop : b ∈ (S.erase x).erase y :=
      mem_erase.mpr ⟨fun eq => j.y_out (eq ▸ hb),mem_erase.mpr ⟨fun eq => j.x_out (eq ▸ hb),bs hb⟩⟩
    have path := p _ (j.edge_sub j.hx) _ (j.edge_sub j.hy) j.ne a start b stop
    have stays (v) (walk : Relation.ReflTransGen
        (fun i k => G.Adj i k ∧ k ∈ (S.erase x).erase y) a v) : v ∈ A ∧ v ∈ (S.erase x).erase y := by
      induction walk with
      | refl => exact ⟨loc.1,start⟩
      | tail _ step ih =>
        refine ⟨(mem_union.mp (j.support.le (mem_erase.mp (mem_erase.mp step.2).2).2)).resolve_right ?_,step.2⟩
        intro out
        obtain ⟨ny,h⟩ := mem_erase.mp ih.2
        exact (j.boundary _ ih.1 _ out step.1).elim (mem_erase.mp h).1 ny
    exact disjoint_left.mp j.disjoint (stays b path).1 hb

/-- A separating pair can be undone before using the numerical input. -/
theorem CoreBalance.extend [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (bound : CoreBalance) (m : Example12 G S) :
    potential G S ≤ 2 := by
  classical
  by_cases p : NoPair G S
  · obtain ⟨a,ha⟩ := m.crit.crit.nonempty
    have big : 5 < S.card := by
      have := degIn_card (G := G) ha
      have := m.crit.min_degree ha
      have ne : S.card ≠ 5 := fun eq => m.non (.five eq (m.crit.five_clique eq))
      omega
    have := bound V G S m.crit big m.cap m.cl m.sp p
    rw [m.crit.potential_low_high m.cap]
    omega
  unfold NoPair at p
  push Not at p
  obtain ⟨x,hx,y,hy,ne,sep⟩ := p
  obtain ⟨F,A,K,B,j,l,r,lt,rt⟩ := m.crit.ore_split hx hy ne sep
  obtain ⟨left,right⟩ := m.join_children j l r
  have sum := j.potential_join
  by_cases o : FiveOreOn F A
  · have := o.potential_five
    have := bound.extend (right (fun k => m.non (.join j o k)))
    omega
  have := bound.extend (left o)
  by_cases k : FiveOreOn K (insert x B)
  · have := k.potential_five
    omega
  have := bound.extend (right k)
  omega
termination_by S.card
decreasing_by all_goals assumption

#print axioms CoreBalance.extend
end ThreeEdges
