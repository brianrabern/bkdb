import Endgame
import Reverse.Minimum
import Hitting

/-!
# From the partition input to Borodin–Kostochka

This file deliberately does not import BK9Proof or AllDegrees.
The remaining construction is isolated in PartitionInput.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 Relation

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : Finset V}

variable {U : Type} {step : U → U → Prop} {home : U} {side : U → Finset V}

def Sink (step : U → U → Prop) (s : U) :=
  ∀ t, ReflTransGen step s t → ReflTransGen step t s

/-- A state with a smallest reachable set can be revisited from every
state reachable from it. -/
theorem reach_sink [Fintype U] (step : U → U → Prop) (start : U) :
    ∃ s, ReflTransGen step start s ∧ Sink step s := by
  classical
  let reach (a : U) := univ.filter (ReflTransGen step a)
  have mem (a b : U) : b ∈ reach a ↔ ReflTransGen step a b := by simp [reach]
  obtain ⟨s,hs,best⟩ := exists_min_image (reach start) (fun a => (reach a).card)
    ⟨start,(mem _ _).mpr .refl⟩
  have path := (mem _ _).mp hs
  refine ⟨s,path,?_⟩
  intro t st
  have sub : reach t ⊆ reach s := fun u hu => (mem _ _).mpr (st.trans ((mem _ _).mp hu))
  have eq := eq_of_subset_of_card_le sub (best t ((mem _ _).mpr (path.trans st)))
  apply (mem _ _).mp
  rw [eq]
  exact (mem _ _).mpr .refl

/-- One sink component for a side X. Places live on the decorated
positions. Walks back to the starting partition need no decoration. -/
structure Side (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : U → Finset V) (step : U → U → Prop) (home : U) where
  Place : Type
  Group : Type
  Position : Type
  Witness : Type
  finite : Fintype Place
  eq : DecidableEq Group
  inhabited : Nonempty Position
  board : Board Place Group Position Witness V
  localRules : board.Inputs G
  forget : Position → U
  reach : ∀ s, ReflTransGen step home (forget s)
  requires : ∀ s u, step (forget s) u → ∃ j, board.occurs s j
  detects : ∀ s, ¬ ColOn G (side (forget s)) 4 → ∃ j, board.occurs s j

omit [Fintype V] in
theorem Side.colour [Finite V] (p : Side G side step home) (sink : Sink step home) :
    ColOn G (side home) 4 := by
  cases isEmpty_or_nonempty V with
  | inl empty => exact ⟨fun _ => 0,fun v => isEmptyElim v,fun v => isEmptyElim v⟩
  | inr inhabited =>
    let : Fintype p.Place := p.finite
    let : DecidableEq p.Group := p.eq
    have : Nonempty p.Position := p.inhabited
    obtain ⟨s,clear⟩ := Board.clear p.localRules
    have no : ¬ ∃ j, p.board.occurs s j := not_exists.mpr clear
    rcases (sink _ (p.reach s)).cases_head with eq | ⟨u,step,_⟩
    · rw [← eq]
      exact of_not_not (fun bad => no (p.detects s bad))
    · exact (no (p.requires s u step)).elim

omit [DecidableRel G.Adj] in
theorem combine (left : ColOn G X 4) (right : ColOn G (univ \ X) 4) : G.Colorable 8 := by
  obtain ⟨c,hc,ok⟩ := left
  obtain ⟨d,hd,valid⟩ := right
  have other {v : V} (out : v ∉ X) : v ∈ univ \ X := mem_sdiff.mpr ⟨mem_univ _,out⟩
  apply (colOn_univ_iff G 8).mp
  refine ⟨fun v => if v ∈ X then c v else d v + 4,?_,?_⟩
  · intro v _
    dsimp only
    split
    · have := hc v (by assumption); omega
    · have := hd v (other (by assumption)); omega
  · intro u _ v _ e
    dsimp only
    split_ifs with a b b
    · exact ok u a v b e
    · have := hc u a; omega
    · have := hc v b; omega
    · have := valid u (other a) v (other b) e; omega

/-- The second search can change the first side. A homomorphism
back to the previous induced graph transports its four-colouring. -/
structure Family (G : SimpleGraph V) [DecidableRel G.Adj] where
  State : Type
  finite : Fintype State
  start : State
  left : State → Finset V
  first : State → State → Prop
  second : State → State → Prop
  preserve : ∀ s t, second s t →
    Nonempty (G.induce (left t : Set V) →g G.induce (left s : Set V))
  firstData : ∀ s, Sink first s → Nonempty (Side G left first s)
  secondData : ∀ s, Sink second s → Nonempty (Side G (fun t => univ \ left t) second s)

theorem Family.colour (F : Family G) : G.Colorable 8 := by
  let : Fintype F.State := F.finite
  obtain ⟨s,_,hs⟩ := reach_sink F.first F.start
  obtain ⟨p⟩ := F.firstData s hs
  have initial := (colOn_iff G (F.left s) 4).mp (p.colour hs)
  obtain ⟨t,path,ht⟩ := reach_sink F.second s
  obtain ⟨q⟩ := F.secondData t ht
  apply combine _ (q.colour ht)
  apply (colOn_iff G (F.left t) 4).mpr
  clear ht q
  induction path with
  | refl => exact initial
  | tail _ step ih =>
    obtain ⟨f⟩ := F.preserve _ _ step
    exact Colorable.of_hom f ih

/-- The outstanding partition construction, for a minimum counterexample.
In particular it must produce the local trial rules, suppression data
and returning walks of the same family. -/
def PartitionInput : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Reverse.Minimum G → Nonempty (Family G)

theorem nine (partition : PartitionInput) : BK9.Statement := by
  by_contra fail
  obtain ⟨V,ft,eq,G,adj,m⟩ := exists_mule fail
  obtain ⟨family⟩ := partition V G (Reverse.minimum_of_mule m)
  exact m.not_colorable family.colour

theorem borodin_kostochka (partition : PartitionInput) (k : ℕ) (hk : 9 ≤ k)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v ≤ k) (free : G.CliqueFree k) : G.Colorable (k - 1) :=
  Bridge.all_of_nine (nine partition) k hk V G degree free

#print axioms BK9.V3.CriticalOn.crossing_strict
#print axioms BK9.Transversal.independent_transversal
#print axioms Family.colour
#print axioms borodin_kostochka
#check @borodin_kostochka
end ThreeEdges
