import BlankTurn

/-! # Four alternatives on the very same coloured side -/
namespace ThreeEdges.OneBlank
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static GallaiForest
open ThreeEdges.Support.Policy
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {X Y U D S W A B Q T : Finset V} {x y u v z : V}
open ThreeEdges.SmallCuts

theorem Ranked.board (p : Ranked G X Y x D) (m : Reverse.Minimum G) :
    ∃ Q, ClosedFive G (insert x Y) Q ∧ x ∈ Q ∧
      ∀ y ∈ Q, Ranked G X ((insert x Y).erase y) y D ∧
        (Free G (insert y X) → Guard G (insert y X) D →
          degIn G X y = 5 ∧ Together G X y 1 ∧ Together G (X \ D) y 0 ∧
          ∃ v, Pivot G (insert y X) v ∧
            Ranked G ((insert y X).erase v) ((insert x Y).erase y) v D) := by
  refine ⟨_,p.toBest.flip.four_side m p.other,here p.toPair.flip,?_⟩
  intro y i
  have r := p.swing m p.other i
  refine ⟨r,fun free guard => ?_⟩
  obtain ⟨t,a,b⟩ := r.advance m free guard
  exact ⟨(r.toBest.clean_five m free).1,a,b,t⟩

/-- The four alternatives exist already at the initial minimum, after
orienting the two sides. The assertion does not assume a clean return. -/
theorem start (m : Reverse.Minimum G) :
    ∃ X Y x Q, Ranked G X Y x ∅ ∧ ClosedFive G (insert x Y) Q ∧ x ∈ Q ∧
      ∀ y ∈ Q, Ranked G X ((insert x Y).erase y) y ∅ := by
  obtain ⟨X,Y,x,r⟩ := ranked m
  obtain ⟨Q,c,k,h⟩ := r.board m
  exact ⟨X,Y,x,Q,r,c,k,fun y i => (h y i).1⟩

/-- Count distinct sources on the old side, not just the edges. -/
def exits (G : SimpleGraph V) [DecidableRel G.Adj] (X A : Finset V) :=
  A.filter fun z => 0 < degIn G (X \ A) z

theorem Best.exit_bound (p : Best G X Y x) (m : Reverse.Minimum G)
    (j : Witness G (insert x X) J W) (k : z ∈ W) :
    degIn J W z + degIn G (X \ W.erase x) z ≤ 5 := by
  have o := p.off
  have dis : Disjoint W (X \ W.erase x) := by
    apply Finset.disjoint_left.mpr
    intro a i l
    obtain ⟨b,n⟩ := mem_sdiff.mp l
    exact n (mem_erase.mpr ⟨fun e => o (e ▸ b),i⟩)
  have sub : W ∪ (X \ W.erase x) ⊆ insert x X := union_subset j.sub (sdiff_subset.trans (subset_insert x X))
  have cap := (degIn_mono (G := G) sub z).trans (p.cap m (j.sub k))
  rw [degIn_union dis] at cap
  exact le_trans (Nat.add_le_add (card_le_card (j.anchors_le z)) le_rfl) cap

theorem Ranked.two_exits (p : Ranked G X Y x D) (m : Reverse.Minimum G)
    (free : Free G (insert x X)) (j : Witness G (insert x X) J W)
    (i : y ∈ places G (insert x Y)) (clean : Free G (insert y X))
    (guard : Guard G (insert y X) D)
    (hit : 0 < degIn G (W.erase x) y) (leave : 0 < degIn G (X \ W.erase x) y) :
    2 ≤ (exits G X (W.erase x)).card ∧
    (∀ z ∈ exits G X (W.erase x), degIn J W z = 4 ∧ degIn G (X \ W.erase x) z = 1) := by
  have sub : W.erase x ⊆ X := fun v k =>
    (mem_insert.mp (j.sub (mem_of_mem_erase k))).resolve_left (mem_erase.mp k).1
  have r := p.swing m (p.toBest.clean_five m free).2 i
  have t := (r.advance m clean guard).2.1
  have big : 2 ≤ crossing G (W.erase x) (X \ W.erase x) := by
    by_contra! n
    have := t _ sub (Nat.le_of_lt_succ n)
    omega
  have low (z) (k : z ∈ exits G X (W.erase x)) :
      degIn J W z = 4 ∧ degIn G (X \ W.erase x) z = 1 := by
    obtain ⟨h,a⟩ := mem_filter.mp k
    have cap := p.toBest.exit_bound m j (mem_of_mem_erase h)
    have := j.critical.min_degree (mem_of_mem_erase h)
    omega
  refine ⟨?_,low⟩
  rw [crossing_comm,crossing] at big
  have eq : ∑ v ∈ W.erase x, degIn G (X \ W.erase x) v =
      ∑ v ∈ exits G X (W.erase x), degIn G (X \ W.erase x) v := by
    symm
    refine sum_subset (filter_subset ..) ?_
    intro z k n
    exact Nat.eq_zero_of_not_pos fun h => n (mem_filter.mpr ⟨k,h⟩)
  rw [eq,sum_congr rfl (fun v h => (low v h).2)] at big
  simpa using big

#print axioms Ranked.board
#print axioms start
#print axioms Ranked.two_exits
end ThreeEdges.OneBlank
