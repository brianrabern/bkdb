import CanonicalRows
import CarrierLabels
import Construction

/-! # Constructing the labels before the partition walks

The label law and all free partner tests are conclusions. Only the
small free supply, exceptional nonfree exchanges, and the remaining
endgame data are inputs to this reduction.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3
namespace Support.Policy

variable {V : Type} [Fintype V] [DecidableEq V] (P : Policy V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V) (d : Division V)

/-- Only carriers of orders five and six need the arrow argument. -/
def SmallRoutes :=
  ∀ s, P.With G r s → ∀ b x y, Bare G x y → Release G (s b) x → P.mobile G s b x →
    let D := carrier G (anchors G (s (!b)) x)
    D.card ≤ 6 → (P.rows G r d).Routes G (P.frame G r d).keep s (b,D) x

/-- The remaining exchanges at two simultaneous releases. -/
def Exceptional :=
  ∀ s, P.With G r s → ∀ b x y, Bare G x y → Release G (s b) x → Release G (s b) y →
    ¬ P.mobile G s b x →
    let F := P.frame G r d
    F.test G s b x (F.members x (s (!b))) ∧
      (((F.members x (s b)).card = 1 ∧ (F.members x (s (!b))).card = 2) ∨
        (F.members x (s b)).card = (F.members x (s (!b))).card)

structure Remaining : Prop where
  routes : P.SmallRoutes G r d
  exceptional : P.Exceptional G r d
  actions : let S := (P.frame G r d).system G
            ∀ K, S.Separated G K → Clustered S G K → Nonempty (Actions G S K)

variable {P G r d} (m : Reverse.Minimum G) (br : P.Best G r) (a : P.Backed G r)
include m br a

theorem geometry (routes : P.SmallRoutes G r d) (exceptional : P.Exceptional G r d) :
    (P.frame G r d).Geometry G := by
  refine ⟨⟨r,br.1,rfl⟩,?_⟩
  intro s cs b x y bare rx test
  by_cases mob : P.mobile G s b x
  · let D := carrier G (anchors G (s (!b)) x)
    refine .inl ⟨(b,D),rfl,source d m br cs mob rx,direct d m br a cs mob rx,?_⟩
    by_cases small : D.card ≤ 6
    · left
      refine ⟨?_,routes s cs b x y bare rx mob small⟩
      change D.card + (codes (b,D)).card ≤ 8
      simp only [codes]
      split <;> simp <;> omega
    right
    have big : 7 ≤ D.card := by omega
    refine ⟨?_,.inr ⟨big,large_count d m br a cs mob rx big⟩⟩
    change (codes (b,D)).card = 1
    simp [codes,show D.card ≠ 6 by omega]
  exact .inr ⟨mob,exceptional s cs b x y bare rx (test.resolve_left mob) mob⟩

theorem assemble (work : P.Remaining G r d) : Nonempty (Geometry G) := by
  refine ⟨⟨Code V,Id V,inferInstance,inferInstance,inferInstance,P.frame G r d,
    geometry m br a work.routes work.exceptional,⟨?_,work.actions⟩⟩⟩
  intro K _ b
  exact ⟨_,labels (F := (P.frame G r d).system G) m br a (fun s cs => cs.1) (fun _ _ _ _ h _ => h) K b⟩

end Support.Policy

/-- The policy is computed from the given seed. A maximizing reference
state exists by Policy.choose. Neither labels nor the free pool are inputs. -/
def NamedInput : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Reverse.Minimum G → ∀ s : Sides V, Support.Complete G s →
    let P := Support.Policy.required G s
    ∀ r, P.Best G r → P.Backed G r → ∃ d, P.Remaining G r d

theorem geometry_of_named (next : NamedInput) : GeometryInput := by
  intro V ft eq G adj m s c
  obtain ⟨r,br,a⟩ := Support.Policy.choose (G := G) (s := s) c
  obtain ⟨d,work⟩ := next V G m s c r br a
  exact Support.Policy.assemble m br a work

theorem from_named (next : NamedInput) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k :=
  from_geometry (geometry_of_named next) k hk

#print axioms Support.Policy.geometry
#print axioms geometry_of_named
#print axioms from_named
#check @from_named
end ThreeEdges
