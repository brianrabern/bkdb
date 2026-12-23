import VacancyBalance

/-! # A shortage forces an opening with three spare places -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {s t u r : Sides V} {b : Bool} {x y z : V}
    {D : Finset V} {K : Key V}

namespace Start
variable (a : P.Start G r s x) (d : Division V) (m : Reverse.Minimum G)
    (cu : P.With G r u) (sub : ∀ i, s i ⊆ u i) (priv : ¬ P.Shared G s x)
include a m cu sub priv

/-- A net importer cannot be closed. At a private vacancy in this
class there are three departures, or four when all six places are
available. At least three more players are inside than outside. -/
theorem surplus (more : (P.piece G s x b K ∩ s b).card < (P.piece G s x b K \ s b).card) :
    ∃ j, (P.rows G r d).ExitAt (P.With G r) u x j ∧
      ((P.rows G r d).outside u j).card + 3 + extra G j ≤ ((P.rows G r d).inside u j).card := by
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.zero_lt_of_lt more)
  have vp := (mem_sdiff.mp hv).1
  obtain ⟨vg,sh⟩ := mem_piece.mp vp
  obtain ⟨live,vk⟩ := mem_filter.mp vg
  obtain ⟨_,wv⟩ := mem_holesAt.mp live
  obtain ⟨E,hit⟩ := ne_empty_iff_nonempty.mp (sh b)
  have ek : E ∈ K := vk ▸ hit
  have cap := (shared_bound m a.peak wv hit (sh (!b))).1
  have opening : ∃ y ∈ P.group G s x b K, ¬ P.Shared G s y := by
    by_contra! all
    have eq : P.piece G s x b K = P.group G s x b K := by
      ext v
      exact mem_piece.trans (and_iff_left_of_imp (all v))
    rw [eq] at more
    exact more.not_ge (closed_le m a.peak a.gap all)
  obtain ⟨y,yg,no⟩ := opening
  obtain ⟨l,k⟩ := mem_filter.mp yg
  obtain ⟨t,w⟩ := mem_holesAt.mp l
  have op := key_open k ek no
  obtain ⟨v',c,inc,hy⟩ := a.player d m w (k.symm ▸ ek : E ∈ P.key G s b y) op
  refine ⟨(!b,E),⟨v',y,c,hy,fun i => ?_⟩,?_⟩
  · rw [erase_fill d w.gap inc c.1,a.stationary d w,erase_fill d a.gap sub cu.1]
  have small := a.outside_bound m d cu sub ek k priv
  have large := a.inside_bound m d sub (b := b) ek
  obtain ⟨three,four⟩ := open_count m a.peak w k ek op
  specialize four ⟨v,vp⟩
  have ex := extra_spec (G := G) (!b,E)
  have bound := card_le_card (show core G E ⊆ E from fun _ h => (mem_core.mp h).1)
  simp only at ex
  clear * - ex bound cap more small large three four
  omega

/-- If a five or six lacks the extra partner, its shared vertices
strictly outnumber the shared vertices away. Count on the two sides
to find a net importer. -/
theorem export_class (k : D ∈ P.key G s b x) (size : D.card ≤ 6)
    (op : P.key G s (!b) x = ∅)
    (few : ((P.rows G r d).inside u (!b,D)).card ≤ ((P.rows G r d).outside u (!b,D)).card + extra G (!b,D)) :
    ∃ j, (P.rows G r d).ExitAt (P.With G r) u x j ∧
      ((P.rows G r d).outside u j).card + 3 + extra G j ≤ ((P.rows G r d).inside u j).card := by
  have cap := (card_le_card (show core G D ⊆ D from fun _ h => (mem_core.mp h).1)).trans size
  have small := a.outside_bound m d cu sub k rfl priv
  have large := a.inside_bound m d sub (b := b) k
  have three := (open_count m a.peak (.start a.gap) rfl k op).1
  by_contra no
  have bound (i) (L) :
      (P.piece G s x i L \ s i).card ≤ (P.piece G s x i L ∩ s i).card :=
    le_of_not_gt fun h => no (a.surplus d m cu sub priv h)
  have eq : (P.piece G s x b (P.key G s b x) \ s b).card =
      (P.piece G s x b (P.key G s b x) ∩ s b).card :=
    (tally a.gap (P.shared G s x) (P.key G s) bound).2 b _
  have ex := extra_spec (G := G) (!b,D)
  have bound' := card_le_card (show core G D ⊆ D from fun _ h => (mem_core.mp h).1)
  simp only at ex
  clear * - ex bound' cap small large three eq few
  omega

end Start

/-- The exchange alternative uses a different full partition only
when the original one has too few partners. -/
theorem improve_or_supply (d : Division V) (m : Reverse.Minimum G) (br : P.Best G r)
    (a : P.Backed G r) (cu : P.With G r u) (rx : Release G (u b) x)
    (mob : P.mobile G u b x) (size : (carrier G (anchors G (u (!b)) x)).card ≤ 6) :
    let A := P.rows G r d
    let i := (b,carrier G (anchors G (u (!b)) x))
    (A.outside u i).card + extra G i < (A.inside u i).card ∨
    ∃ j, A.ExitAt (P.With G r) u x j ∧ (A.outside u j).card + 3 + extra G j ≤ (A.inside u j).card := by
  intro A i
  apply or_iff_not_imp_left.mpr
  intro bad
  obtain ⟨s,c,_,_,sub⟩ := start m br a cu rx mob.1
  have src := source d m br cu mob rx
  have empty : P.key G s b x = ∅ := c.outside_empty d (i := i)
    (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp src).2⟩)
  have k : i.2 ∈ P.key G s (!b) x := mem_key.mpr
    ⟨transfer_record (cu.1 _).1.left (cu.2.trans c.eq.symm) (recorded m cu mob rx).1,
      mem_carrier.mpr (.inr fun _ hv => (mem_anchors.mp hv).2)⟩
  apply c.export_class d m cu sub (fun sh => sh b empty) k size
  · rwa [Bool.not_not]
  rw [Bool.not_not]
  exact le_of_not_gt bad

#print axioms improve_or_supply
end ThreeEdges.Support.Policy
