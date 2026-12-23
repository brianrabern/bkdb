import SmallSupply
import CarrierLabels
import Construction

/-! # The partition reduction with the free exchange supply proved -/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3
namespace Support.Policy

variable {V : Type} [Fintype V] [DecidableEq V] (P : Policy V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V) (d : Division V)

noncomputable def system : System V (Code V) where
  index := P.index G r d
  allowed := P.optimal G r d
  free := P.clear G

/-- Only simultaneous releases joined by a bare edge with a
recorded four through the first vertex require a separate argument.
A subset of the same-index partners is enough. -/
def Crossed :=
  ∀ s, P.optimal G r d s → ∀ b x y, Bare G x y → Release G (s b) x → Release G (s b) y →
    (∃ Q, Face G (s b) Q ∧ P b (carrier G Q) ∧ x ∈ Q) →
    let F := P.frame G r d
    ∃ R ⊆ F.members x (s (!b)), F.test G s b x R ∧ (F.members x (s b)).card ≤ R.card

structure Rest : Prop where
  crossed : P.Crossed G r d
  actions : let S := P.system G r d
            ∀ K, S.Separated G K → Clustered S G K → Nonempty (Actions G S K)

variable {P G r d} {s : Sides V} {b : Bool} {x y : V}
    (m : Reverse.Minimum G) (br : P.Best G r) (a : P.Backed G r)

include m in
theorem stays (cs : P.optimal G r d s) (rx : Release G (s b) x) {R : Finset V}
    (test : (P.frame G r d).test G s b x R) (hy : y ∈ R)
    (same : ∀ j, (P.rows G r d).index x ∈ (P.rows G r d).codes j ↔
      (P.rows G r d).index y ∈ (P.rows G r d).codes j) :
    P.optimal G r d (exchange s b x y) := by
  have hit := test.1 hy
  refine ⟨⟨(cs.1.1.swap_iff m.degree_le rx hit).mpr (test.2 y hy).1,(test.2 y hy).2⟩,?_⟩
  rw [Rows.shortfall_swap (cs.1.1 b).1.disj rx.1 (mem_anchors.mp hit).1 same]
  exact cs.2

include m br a

/-- All four orders satisfy the room inequality, before any holds. -/
theorem free_room (cs : P.optimal G r d s) (rx : Release G (s b) x)
    (off : P.clear G s b x) :
    let i := (b,carrier G (anchors G (s (!b)) x))
    let A := P.rows G r d
    Room A.index s b x (A.inside s i) (A.codes i) ∧
      ∀ w ∈ A.inside s i, P.optimal G r d (exchange s b x w) := by
  intro i A
  have mob := mobile_of_clear m br a cs.1 rx off
  have src : x ∈ A.outside s i := source d m br cs.1 mob rx
  have xi := (mem_filter.mp src).2
  refine ⟨⟨xi,fun _ h => (mem_filter.mp h).2,?_⟩,fun w hw =>
    stays m cs rx (direct d m br a cs.1 mob rx) hw (Rows.same xi (mem_filter.mp hw).2)⟩
  change (A.outside s i).card + (codes i).card ≤ (A.inside s i).card + 1
  by_cases small : i.2.card ≤ 6
  · have count : (A.outside s i).card + 1 ≤ (A.inside s i).card :=
      small_supply m br a cs rx mob small
    have le : (codes i).card ≤ 2 := by unfold codes; split <;> simp
    omega
  have big : 7 ≤ i.2.card := by omega
  have one : (codes i).card = 1 := by simp [codes,show i.2.card ≠ 6 by omega]
  obtain ⟨few,many⟩ := large_count d m br a cs.1 mob rx big
  rw [one]
  exact Nat.add_le_add_right (few.trans many) 1

theorem local_rules (cross : P.Crossed G r d) : (P.system G r d).Local G := by
  refine ⟨optimal_exists d br,fun _ c => c.1.1,?_⟩
  intro s cs b x y bare rx how
  by_cases off : P.clear G s b x
  · obtain ⟨room,keep⟩ := free_room m br a cs rx off
    exact ⟨_,_,(direct d m br a cs.1 (mobile_of_clear m br a cs.1 rx off) rx).1,room,keep⟩
  have hit : ∃ Q, Face G (s b) Q ∧ P b (carrier G Q) ∧ x ∈ Q := by
    unfold clear at off
    push Not at off
    exact off
  obtain ⟨R,sub,test,le⟩ := cross s cs b x y bare rx (how.resolve_left off) hit
  have eq (w) (hw : w ∈ R) : (P.rows G r d).index w = (P.rows G r d).index x :=
    (mem_filter.mp (sub hw)).2
  refine ⟨R,{(P.rows G r d).index x},test.1,⟨mem_singleton_self _,fun w h =>
    mem_singleton.mpr (eq w h),?_⟩,fun w h => stays m cs rx test h fun _ => by rw [eq w h]⟩
  simp only [system,mem_singleton,card_singleton]
  exact Nat.add_le_add_right le 1

theorem prepare (work : P.Rest G r d) : Nonempty (Preparation G) := by
  refine ⟨⟨Code V,inferInstance,P.system G r d,local_rules m br a work.crossed,⟨?_,work.actions⟩⟩⟩
  intro K _ b
  exact ⟨_,labels (F := P.system G r d) m br a (fun _ cs => cs.1)
    (fun _ cs _ _ off rx => mobile_of_clear m br a cs.1 rx off) K b⟩

omit m br a in
/-- Every seed and every division give a nonempty family with the
free supply. No choice of exceptional indices is required here. -/
theorem supply_family (m₀ : Reverse.Minimum G) (d₀ : Division V)
    (seed : Complete G s) :
    let A := required G s
    ∃ r, A.Best G r ∧ A.Backed G r ∧ (∃ u, A.optimal G r d₀ u) ∧
      ∀ u, A.optimal G r d₀ u → ∀ b x, Release G (u b) x → A.clear G u b x →
        let i := (b,carrier G (anchors G (u (!b)) x))
        let R := A.rows G r d₀
        (i.2.card ≤ 6 → (R.outside u i).card + 1 ≤ (R.inside u i).card) ∧
        Room R.index u b x (R.inside u i) (R.codes i) ∧
        ∀ y ∈ R.inside u i, A.trial G u b x y ∧ A.optimal G r d₀ (exchange u b x y) := by
  intro A
  obtain ⟨q,best,back⟩ := choose seed
  refine ⟨q,best,back,optimal_exists d₀ best,?_⟩
  intro u cu b x rel off i R
  have free := mobile_of_clear m₀ best back cu.1 rel off
  obtain ⟨room,stay⟩ := free_room m₀ best back cu rel off
  refine ⟨small_supply m₀ best back cu rel free,room,?_⟩
  intro y hy
  obtain ⟨hit,pl⟩ := (candidates d₀ m₀ best cu.1 free rel).mp hy
  exact ⟨partner m₀ best back cu.1 free rel pl hit,stay y hy⟩

end Support.Policy

/-- The only inputs after the full seed are the division, crossed
releases and the actions after separation. -/
def SuppliedInput : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Reverse.Minimum G → ∀ s : Sides V, Support.Complete G s →
    let P := Support.Policy.required G s
    ∃ r d, P.Best G r ∧ P.Backed G r ∧ P.Rest G r d

theorem from_supply (next : SuppliedInput) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k := by
  apply from_local _ k hk
  intro V ft eq G adj m s c
  obtain ⟨r,d,br,a,work⟩ := next V G m s c
  exact Support.Policy.prepare m br a work

#print axioms Support.Policy.supply_family
#print axioms Support.Policy.free_room
#print axioms Support.Policy.local_rules
#print axioms from_supply
#check @from_supply
end ThreeEdges
