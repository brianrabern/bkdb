import BoundaryEndTrials

/-! # Every terminal class needs two outside components, or there is an Ore separation -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection ThreeEdges.Cut
variable {I J W : Finset V}

theorem two_feeders (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (big : 3 ≤ (Hh).card) (pair : TwoPieces G S) (t : Terminal G S C)
    (j : P ∉ C) (send : ∀ D ∈ C, ∀ Q ∉ C, ∀ y, Passage G S D Q y → Q = P) : False := by
  have all (y) (a : y ∈ entering G S C) : ∃ D ∈ C, Passage G S D P y := by
    obtain ⟨D,i,h⟩ := mem_biUnion.mp a
    obtain ⟨Q,k,e,_⟩ := t.outside m tri pair i h
    exact ⟨D,i,send D i Q k y e ▸ e⟩
  obtain ⟨le,mate⟩ := arrival_bound m tri t j all
  have eq := le.antisymm (t.four m tri pair big)
  have many : 1 < C.card := by
    by_contra! h
    obtain ⟨D,s⟩ := card_eq_one.mp (h.antisymm (card_pos.mpr t.some))
    obtain ⟨y,Q,n,e⟩ := t.two_sources m tri (card_pos.mp (by omega)) pair s P
    exact n (send D (by simp [s]) Q (by rw [s,mem_singleton]; exact e.ne.symm) y e)
  obtain ⟨D,L,r⟩ := end_tree t m tri many
  have two := fun v i => (tri v i).le
  have d := t.members D r.mem
  have b : Base G S D := ⟨m.crit,d.sub,d.nonempty,two⟩
  have first := t.two_entries m tri pair big r.mem (fun _ i _ k => r.back two i k)
  obtain ⟨A,i,n⟩ := exists_mem_ne many D
  obtain ⟨W,o,ne,second⟩ := t.far m tri pair big r.mem i n.symm
  have sub : entry G S C D ∪ entry G S C W ⊆ entering G S C :=
    union_subset (fun _ a => mem_biUnion.mpr ⟨D,r.mem,a⟩) (fun _ a => mem_biUnion.mpr ⟨W,o,a⟩)
  have dis := t.distinct m tri pair r.mem o ne.symm
  have len := card_union_of_disjoint dis
  have count := card_le_card sub
  have size : (entry G S C D).card = 2 := by omega
  have cover := (eq_of_subset_of_card_le sub (by omega)).symm
  obtain ⟨v,h⟩ := card_pos.mp (show 0 < (entering G S C).card by omega)
  obtain ⟨_,_,e⟩ := all _ h
  obtain ⟨c,col⟩ := b.start
  have trial := end_trials t m tri r j e.right col all
  obtain ⟨y,k,f,diff,fixed,off,sol,ok⟩ := across trial (mate eq) dis cover size (by omega)
  apply end_lock t m tri pair r size k col diff
  intro x l
  apply end_reply t two r j e.right k sol _ l (ok x l)
  intro z a g
  by_cases u : z ∈ endsIn G S C D
  · apply off
    intro w
    obtain ⟨B,m',p⟩ := mem_biUnion.mp w
    by_cases same : B = D
    · subst B; exact (mem_sdiff.mp p).2 u
    obtain ⟨Q,i,f,_⟩ := t.outside m tri pair m' p
    obtain ⟨v,h,adj⟩ := degIn_pos_iff.mp (mem_filter.mp a).2
    rcases f.cover _ (d.sub h) adj with q|q
    · exact same (f.left.unique d q h)
    exact i ((d.unique f.right h q) ▸ r.mem)
  exact fixed _ (mem_sdiff.mpr ⟨a,u⟩) g

theorem single_feeder_ore (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hh).card) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (t : Terminal G S C) (j : P ∉ C)
    (send : ∀ D ∈ C, ∀ Q ∉ C, ∀ y, Passage G S D Q y → Q = P) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  have split : ¬NoPair G S := fun h => two_feeders ⟨crit,deg,cl,h⟩ tri big pair t j send
  unfold NoPair at split
  push Not at split
  obtain ⟨x,i,y,k,n,g⟩ := split
  exact ⟨x,i,y,k,n,g,crit.ore_split i k n g⟩

#print axioms two_feeders
#print axioms single_feeder_ore
end ReturnTree
end ThreeEdges.Boundary
