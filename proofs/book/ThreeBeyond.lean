import ProperFour
import ReturningSpares

/-! # When the two cuts force three edges -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

omit [Fintype V] in
theorem three_beyond (j : Witness G (p b) I Y) (no : ¬ ProperFour I Y)
    (cap : ∀ i ∈ Y, degIn I Y i ≤ 5) (qy : q ∈ Y)
    (hit : (A ∩ Y).Nonempty) (out : q ∉ A) (small : degIn G A q ≤ 3) :
    3 ≤ crossing I (A ∩ Y) ((Y \ A).erase q) := by
  have two := beyond_split j cap qy hit out small
  have sub : A ∩ Y ⊆ Y.erase q := fun i k =>
    mem_erase.mpr ⟨fun eq => out (eq ▸ (mem_inter.mp k).1),(mem_inter.mp k).2⟩
  have eq : Y.erase q \ (A ∩ Y) = (Y \ A).erase q := by ext; simp; tauto
  have pos : (Y.erase q \ (A ∩ Y)).Nonempty := by
    rw [eq]
    by_contra! emp
    simp [emp,crossing] at two
  have same := insert_erase qy
  have h := three_at_deleted (show CriticalOn I (insert q (Y.erase q)) by rw [same]; exact j.critical)
    (by rwa [same]) (notMem_erase _ _) ((degIn_mono (erase_subset q Y) q).trans (cap _ qy))
    sub hit pos
  rwa [eq] at h

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
    (other : P.Departure G r K s b x q J W)
    (after : (P.chosen G r).current K (exchange s b x q))
    (walk : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x q) p)
    (now : (P.chosen G r).current K p) (j : Witness G (p b) I Y)
    (hit : (W.erase x ∩ T).Nonempty) (touch : (W.erase x ∩ Y).Nonempty)
variable (o : P.Offer G r K s b w W) (rival : P.Offer G r K s b q W)
    (diff : w ≠ q)
    (steps : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange t b w q) p)

include m sel sink d next path cur f hit o in
/-- Every old vertex outside the first return must draw from what
remains after at least three exits have already been spent. -/
theorem Offer.three_spent (no : ¬ ProperFour F T) (wt : w ∈ T)
    (sub : S ⊆ W.erase x) :
    3 + exits G s b W (S \ (W.erase x ∩ T)) ≤ exits G s b W W := by
  have far : w ∉ W.erase x := fun k => d.outside (d.witness.sub (mem_of_mem_erase k))
  have lo := three_beyond f no (capJ m cur f) wt hit far (o.three_old m sel sink d next)
  have cost : crossing F (W.erase x ∩ T) ((T \ W.erase x).erase w) ≤
      exits G s b W (W.erase x ∩ T) := by
    rw [← card_cutEdges,exits,← card_cutEdges]
    apply card_le_card
    intro e k
    obtain ⟨i,z,a⟩ := mem_cutEdges.mp k
    obtain ⟨v,u,g⟩ := mem_cutEdges.mp ((d.cut_sub m sel sink next path cur f).1
      (mem_cutEdges.mpr ⟨i,z,f.edges a⟩))
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨i,(mem_sdiff.mp v).2⟩,u,g⟩
  exact (Nat.add_le_add_right (lo.trans cost) _).trans
    (exits_add (inter_subset_left.trans (erase_subset ..))
      (sdiff_subset.trans (sub.trans (erase_subset ..))) disjoint_sdiff)

#print axioms Offer.three_spent
end ThreeEdges.Support.Policy
