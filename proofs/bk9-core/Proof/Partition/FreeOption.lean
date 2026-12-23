import Partition.FilledState

/-! # A353 v2 VI §3. Options on a six belong to F. Permission is uniform on a clique. -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i x y : V} {p q : Position V} {Q R K : Finset V}

theorem Ordinary.contacts (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (b : Best G p q) : anchors G q.B x = R := by
  have label := a.record (b.stable m).toGood
  exact (eq_of_subset_of_card_le (fun _ hv =>
    mem_anchors.mpr ⟨label.sub hv,label.record _ hv⟩)
    ((a.degrees m b).1.trans label.four.card_eq.symm).le).symm

theorem OptionAt.free (o : OptionAt G p q x) (m : Reverse.Minimum G) (c : Chosen G p q)
    (mem : x ∈ actual G p i) (size : (actual G p i).card = 6) : x ∈ freeRows G p i := by
  refine mem_freeRows.mpr ⟨mem,size,(o.data m c).2.1,?_⟩
  obtain ⟨r,walk,j,R,a⟩ := o
  have b := c.reached walk
  obtain ⟨hit,_,sub⟩ := a.reference m b.toBest
  have same : i = j := by
    by_contra ne
    exact disjoint_left.mp (b.first.terminal.actual_apart m b.first.toReady ne) mem hit
  subst j
  intro Q five xq
  by_contra! small
  apply a.free_other m b Q _ five
  intro v hv
  by_cases eq : x = v
  · exact mem_insert.mpr (.inl eq.symm)
  apply mem_insert_of_mem
  by_contra out
  have e := five.isClique xq hv eq
  have own := (b.stable m).primary.flip.no_extra (m.degree_le _) a.hole.flip
    (a.degrees m b.toBest).2 e out
  have vr : v ∈ R := by
    rw [← a.contacts m b.toBest]
    exact mem_anchors.mpr ⟨own,e⟩
  exact Nat.not_le_of_lt small (one_lt_card.mpr
    ⟨x,mem_inter.mpr ⟨xq,mem⟩,v,mem_inter.mpr ⟨hv,sub vr⟩,eq⟩)

theorem OptionAt.cover (o : OptionAt G p q y) (m : Reverse.Minimum G) (c : Chosen G p q)
    (mem : y ∈ actual G p i) (selected : Selected G p i) : y ∈ freeRows G p i := by
  obtain ⟨v,vf⟩ := card_pos.mp (show 0 < (freeRows G p i).card by have := selected.2; omega)
  exact o.free m c mem (mem_freeRows.mp vf).2.1

/-- A witness at the new five would already see every member of the old
five except the same forbidden row, since it cannot miss two rows of K. -/
theorem Permitted.transfer (prior : Permitted G R y) (m : Reverse.Minimum G)
    (cl : G.IsClique (K : Set V)) (old : R ⊆ K) (sub : Q ⊆ K)
    (five : G.IsNClique 5 Q) (yq : y ∈ Q) : Permitted G Q y := by
  intro w out hit
  by_contra miss
  have off : w ∉ K := fun h => miss (cl h (sub yq) (fun e => out (e.symm ▸ yq)))
  refine miss (prior w (fun h => off (old h)) ?_)
  intro v hv
  obtain ⟨ne,vr⟩ := mem_erase.mp hv
  by_contra no
  have le := BK9.F.three m (show G.IsNClique K.card K from ⟨cl,rfl⟩) off
    (old vr) (sub yq) ne no miss
  have lower : (Q.erase y).card ≤ degIn G K w := card_le_card fun _ ha =>
    mem_anchors.mpr ⟨sub (mem_erase.mp ha).2,hit _ ha⟩
  rw [card_erase_of_mem yq,five.card_eq] at lower
  omega

end BK9.V3.Partition
