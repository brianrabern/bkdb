import Partition.ExitCut

/-!
# A353 v2 V §1. The two-contact property

A four-cut argument avoids a separate classification and colouring of the
order-nine configuration. If x used three contacts in R, there would be
a cut of size four, with two edges starting at x and two at distinct rows
of R. The side in R can be coloured injectively on those rows.
-/

namespace BK9.V3.Partition

open Finset

variable {V : Type} [DecidableEq V] {G J : SimpleGraph V}
  {A B H R W : Finset V} {x : V}

/-- The shore consisting of x and a subset of R permits a proper
four-colouring injective on the part in R. Give x the colour of a
nonneighbour in R, which exists since its own assigned side is five-free. -/
theorem colour_shore (free : Free G H) (hx : x ∈ H) (sub : R ⊆ H.erase x)
    (four : G.IsNClique 4 R) (inc : A ⊆ R) (le : J ≤ G) :
    ∃ c, FourOn J (insert x A) c ∧ Set.InjOn c (A : Set V) := by
  have miss : ∃ z ∈ R, ¬ G.Adj x z := by
    by_contra! hit
    exact free _ (insert_subset hx (sub.trans (erase_subset _ _))) (four.insert hit)
  obtain ⟨z, hz, no⟩ := miss
  let f := Finset.equivFinOfCardEq four.card_eq
  let c (v : V) := if h : v ∈ R then (f ⟨v,h⟩).val else (f ⟨z,hz⟩).val
  have inj : Set.InjOn c (R : Set V) := by
    intro u hu v hv eq
    have uR : u ∈ R := hu
    have vR : v ∈ R := hv
    simp only [c, dite_eq_left uR, dite_eq_left vR] at eq
    exact congrArg Subtype.val (f.injective (Fin.ext eq))
  have same : c x = c z := by
    have out : x ∉ R := fun h => notMem_erase _ _ (sub h)
    simp [c, out, hz]
  have valid (v : V) (hv : v ∈ A) (adj : J.Adj x v) : c x ≠ c v := by
    intro eq
    have zv := inj hz (inc hv) (same.symm.trans eq)
    exact no (zv.symm ▸ le adj)
  refine ⟨c, ⟨?_, ?_⟩, inj.mono (show (↑A : Set V) ⊆ ↑R from inc)⟩
  · intro v _
    unfold c
    split <;> exact Fin.isLt _
  intro u hu v hv adj
  rcases mem_insert.mp hu with rfl | ua
  · exact valid v ((mem_insert.mp hv).resolve_left adj.ne.symm) adj
  rcases mem_insert.mp hv with rfl | va
  · exact (valid _ ua adj.symm).symm
  exact fun eq => adj.ne (inj (inc ua) (inc va) eq)

variable [DecidableRel J.Adj]

theorem cut_with_vertex (critical : CriticalOn J W) (hx : x ∈ W)
    (cov : W.erase x = A ∪ B) (dis : Disjoint A B) (outside : B.Nonempty)
    (cut : crossing J A B = 2) : 2 ≤ degIn J B x := by
  have out : x ∉ A ∪ B := cov ▸ notMem_erase x W
  have xa : x ∉ A := fun h => out (mem_union_left _ h)
  have xb : x ∉ B := fun h => out (mem_union_right _ h)
  have full : W = insert x A ∪ B := by rw [insert_union, ← cov, insert_erase hx]
  have lower := critical.cut_lower (full.trans (union_comm ..))
    (disjoint_insert_left.mpr ⟨xb,dis⟩).symm outside (insert_nonempty ..)
  rw [crossing_comm] at cut
  unfold crossing at lower cut
  rw [sum_insert xa, cut] at lower
  omega

variable [DecidableRel G.Adj]

theorem ExitData.one_exit (data : ExitData G H R) (le : J ≤ G) (inR : A ⊆ R)
    (outR : B ⊆ H \ R) :
    Set.InjOn Prod.fst (cutEdges J A B : Set (V × V)) := by
  rintro ⟨u,v⟩ h ⟨u',v'⟩ h' eq
  change u = u' at eq
  subst u'
  obtain ⟨ua,vb,e⟩ := mem_cutEdges.mp h
  obtain ⟨_,vb',e'⟩ := mem_cutEdges.mp h'
  exact Prod.ext rfl (card_le_one.mp (data.exits u (inR ua))
    v (mem_anchors.mpr ⟨outR vb,le e⟩) v' (mem_anchors.mpr ⟨outR vb',le e'⟩))

theorem Witness.shore_two (w : Witness G H J W) (free : Free G H)
    (hx : x ∈ W) (cap : degIn J W x ≤ 5) (data : ExitData G (H.erase x) R)
    (inR : A ⊆ R) (outR : B ⊆ H.erase x \ R)
    (cov : W.erase x = A ∪ B) (dis : Disjoint A B)
    (left : A.Nonempty) (right : B.Nonempty) : degIn J A x = 2 := by
  have out : x ∉ A ∪ B := cov ▸ notMem_erase x W
  have xa : x ∉ A := fun h => out (mem_union_left _ h)
  have xb : x ∉ B := fun h => out (mem_union_right _ h)
  have full : W = insert x A ∪ B := by rw [insert_union, ← cov, insert_erase hx]
  have cut : crossing J A B = 2 := le_antisymm
    (w.links_bound hx cap data inR outR (by rw [cov]; exact subset_union_left)
      (by rw [cov]; exact subset_union_right))
    (w.critical.erase_cut hx cap cov dis left right)
  have lo := cut_with_vertex w.critical hx cov dis right cut
  have leftlo := cut_with_vertex w.critical hx (cov.trans (union_comm ..)) dis.symm left
    ((crossing_comm ..).trans cut)
  have sum := (degIn_mono (G := J) (erase_subset x W) x).trans cap
  rw [cov, degIn_union dis] at sum
  by_contra bad
  have two : degIn J B x = 2 := by omega
  have boundary : crossing J (insert x A) B = 4 := by
    rw [crossing_comm]
    unfold crossing
    rw [sum_insert xa, two]
    change 2 + crossing J B A = 4
    rw [crossing_comm,cut]
  have sep := disjoint_insert_left.mpr ⟨xb,dis⟩
  obtain ⟨c, proper, inj⟩ := colour_shore free (w.sub hx) data.sub data.four inR w.edges
  rcases w.critical.four_cut full boundary sep (insert_nonempty ..) right with mono | rainbow
  · have contain (e : V × V) (he : e ∈ cutEdges J A B) :
        e ∈ cutEdges J (insert x A) B := by
      obtain ⟨a,b,g⟩ := mem_cutEdges.mp he
      exact mem_cutEdges.mpr ⟨mem_insert_of_mem a,b,g⟩
    have small : (cutEdges J A B).card ≤ 1 := by
      apply card_le_one.mpr
      intro e he f hf
      have eq := mono.1 c proper _ (contain e he) _ (contain f hf)
      exact data.one_exit w.edges inR outR he hf
        (inj (mem_cutEdges.mp he).1 (mem_cutEdges.mp hf).1 eq)
    rw [card_cutEdges, cut] at small
    omega
  have small : (anchors J B x).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv z hz
    have edge (u : V) (hu : u ∈ anchors J B x) : (x,u) ∈ cutEdges J (insert x A) B :=
      mem_cutEdges.mpr ⟨mem_insert_self _ _,mem_anchors.mp hu⟩
    exact congrArg Prod.snd (rainbow.2 c proper (edge v hv) (edge z hz) rfl)
  unfold degIn at two
  omega

variable [Fintype V]

/-- If the remainder meets the ordinary four R, then x sees exactly two
of its rows. This is a count of ambient contacts by witness saturation. -/
theorem Witness.two_contacts (w : Witness G H J W) (h : Primary G H B)
    (bound : G.degree x ≤ 9) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (data : ExitData G (H.erase x) R) (meet : ¬ Disjoint W R) :
    degIn G R x = 2 := by
  let A := W.erase x ∩ R
  let D := W.erase x \ R
  have cov : W.erase x = A ∪ D := by ext v; simp [A,D]; tauto
  have dis : Disjoint A D := disjoint_left.mpr fun _ a d =>
    (mem_sdiff.mp d).2 (mem_inter.mp a).2
  have left : A.Nonempty := by
    obtain ⟨v,wv,vr⟩ := not_disjoint_iff.mp meet
    exact ⟨v, mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (data.sub vr)).1,wv⟩,vr⟩⟩
  have right : D.Nonempty := by
    have size := w.large h.left
    have count := card_erase_add_one hx
    have le := card_le_card (show A ⊆ R from inter_subset_right)
    rw [data.four.card_eq] at le
    have both := card_union_of_disjoint dis
    rw [← cov] at both
    exact card_pos.mp (by omega)
  obtain ⟨_, cap, same, _⟩ := w.saturated h bound hx high
  have sub : D ⊆ H.erase x \ R := fun _ hd =>
    mem_sdiff.mpr ⟨erase_subset_erase _ w.sub (mem_sdiff.mp hd).1,(mem_sdiff.mp hd).2⟩
  have two := w.shore_two h.left hx cap.le data inter_subset_right sub cov dis left right
  have eq : anchors G R x = anchors J A x := by
    ext v
    constructor
    · intro hit
      obtain ⟨vr, e⟩ := mem_anchors.mp hit
      have vw : v ∈ anchors J W x := by
        rw [same]
        exact mem_anchors.mpr ⟨(mem_erase.mp (data.sub vr)).2,e⟩
      obtain ⟨mem, adj⟩ := mem_anchors.mp vw
      exact mem_anchors.mpr ⟨mem_inter.mpr ⟨mem_erase.mpr ⟨e.ne.symm,mem⟩,vr⟩,adj⟩
    intro hit
    obtain ⟨vA, e⟩ := mem_anchors.mp hit
    exact mem_anchors.mpr ⟨(mem_inter.mp vA).2,w.edges e⟩
  unfold degIn
  rwa [eq]

end BK9.V3.Partition
