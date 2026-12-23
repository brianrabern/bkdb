import Partition.FirstDeparture

/-! # A353 v2 VI §3. Feasible omissions are invariant under true twins -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {x y : V} {Q L A : Finset V}

omit [DecidableEq V] in
theorem Twins.flip (e : Twins G x y) : Twins G y x :=
  ⟨e.1.symm,fun _ a b => (e.2 _ b a).symm⟩

theorem Twins.exchange_free (e : Twins G x y) (hy : y ∈ L) (free : Free G (L.erase x)) :
    Free G (L.erase y) := by
  intro R sub five
  by_cases mem : x ∈ R
  · have inc : R.erase x ⊆ L.erase x :=
      erase_subset_erase _ (sub.trans (erase_subset _ _))
    apply free _ (insert_subset (mem_erase.mpr ⟨e.1.ne.symm,hy⟩) inc)
    apply (five.erase_of_mem mem).insert
    intro u hu
    obtain ⟨ne,ur⟩ := mem_erase.mp hu
    exact (e.2 _ ne (mem_erase.mp (sub ur)).1).mp (five.isClique mem ur ne.symm)
  exact free R (fun _ hv => mem_erase.mpr
    ⟨fun eq => mem (eq ▸ hv),(mem_erase.mp (sub hv)).2⟩) five

variable [DecidableRel G.Adj]

theorem Twins.touched_le (e : Twins G x y) (hx : x ∈ Q) (dis : Disjoint Q A) :
    touched G A (links G A (Q.erase x)) ⊆ touched G A (links G A (Q.erase y)) := by
  intro C hc
  obtain ⟨old,⟨u,v⟩,mem,hit⟩ := mem_touched.mp hc
  obtain ⟨⟨uq,va⟩,adj⟩ := mem_links.mp mem
  change u ∈ Q.erase x at uq
  by_cases eq : u = y
  · subst u
    have vx := disjoint_right.mp dis va
    have edge := (e.2 v (fun h => vx (h.symm ▸ hx))
      (fun h => vx (h.symm ▸ (mem_erase.mp uq).2))).mpr adj
    exact mem_touched.mpr ⟨old,(x,v),
      mem_links.mpr ⟨⟨mem_erase.mpr ⟨e.1.ne,hx⟩,va⟩,edge⟩,hit⟩
  exact mem_touched.mpr ⟨old,(u,v),
    mem_links.mpr ⟨⟨mem_erase.mpr ⟨eq,(mem_erase.mp uq).2⟩,va⟩,adj⟩,hit⟩

theorem Twins.charge_eq (e : Twins G x y) (hx : x ∈ Q) (hy : y ∈ Q) (dis : Disjoint Q A) :
    excess G A (Q.erase x) = excess G A (Q.erase y) := by
  have same := Subset.antisymm (e.touched_le hx dis) (e.flip.touched_le hy dis)
  have key : anchors G A x = anchors G A y := by
    ext v
    rw [mem_anchors,mem_anchors]
    exact and_congr_right fun hv => e.2 v
      (fun h => disjoint_right.mp dis hv (h.symm ▸ hx))
      (fun h => disjoint_right.mp dis hv (h.symm ▸ hy))
  have deg : degIn G A x = degIn G A y := by rw [degIn,degIn,key]
  have a := sum_erase_add Q (fun v => degIn G A v) hx
  have b := sum_erase_add Q (fun v => degIn G A v) hy
  unfold excess charge
  rw [same,links_card,links_card]
  omega

noncomputable def omissions (G : SimpleGraph V) [DecidableRel G.Adj] (L Q : Finset V) :
    Finset V := by
  classical
  exact (releases G L Q).filter fun x => Free G (L.erase x)

@[simp] theorem mem_omissions : x ∈ omissions G L Q ↔ x ∈ Q ∧
    cost G L = cost G (L.erase x) + 5 ∧ Free G (L.erase x) := by
  classical
  simp [omissions,releases,and_assoc]

theorem Twins.omit (e : Twins G x y) (sub : Q ⊆ L) (five : G.IsNClique 5 Q)
    (hx : x ∈ omissions G L Q) (hy : y ∈ Q) : y ∈ omissions G L Q := by
  obtain ⟨mem,eq,free⟩ := mem_omissions.mp hx
  have left := charge_formula sub five mem
  have right := charge_formula sub five hy
  rw [e.charge_eq mem hy disjoint_sdiff] at left
  exact mem_omissions.mpr ⟨hy,by omega,e.exchange_free (sub hy) free⟩

end BK9.V3.Partition
