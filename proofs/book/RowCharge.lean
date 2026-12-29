import NestedCuts

/-! # A missing row mate spends one of the returning exits -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (o : P.Offer G r K s b w W) (rival : P.Offer G r K s b q W)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)

include m sel sink d next path cur f

omit sink in
theorem Departure.back_plus (E : Finset (V × V)) (sub : E ⊆ exitSet G t b T)
    (dis : Disjoint (cutEdges J (W.erase x ∩ T) (W.erase x \ T)) E) :
    crossing J (W.erase x ∩ T) (W.erase x \ T) + E.card ≤ exits G t b T T := by
  rw [← card_cutEdges,← card_union_of_disjoint dis,exits,← card_cutEdges]
  exact card_le_card (union_subset (d.back_set m sel next path cur f) sub)

theorem Departure.missing_bound (out : w ∉ T) :
    crossing J (W.erase x ∩ T) (W.erase x \ T) + degIn J (W.erase x ∩ T) x ≤
      exits G t b T T := by
  classical
  let A := W.erase x
  let S := A ∩ T
  let E := (anchors J S x).image fun v => (v,w)
  have far : w ∉ A := fun h => d.outside (d.witness.sub (mem_of_mem_erase h))
  have tr := d.reverse_at m sel sink next path cur
  have sub : E ⊆ exitSet G t b T := by
    intro e he
    obtain ⟨v,k,rfl⟩ := mem_image.mp he
    obtain ⟨vs,xv⟩ := mem_anchors.mp k
    have vt := (mem_inter.mp vs).2
    have wv := tr.sees m sel f vt (fun eq => out (eq ▸ vt)) (d.witness.edges xv)
    have no : v ∉ fixed G t b := fun fix => out (release_closed m cur f vt fix tr.rel wv.symm)
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨vt,no⟩,mem_sdiff.mpr ⟨tr.rel.1,out⟩,wv.symm⟩
  have dis : Disjoint (cutEdges J S (A \ T)) E := by
    apply Finset.disjoint_left.mpr
    intro e h k
    obtain ⟨v,_,rfl⟩ := mem_image.mp k
    exact far (mem_sdiff.mp (mem_cutEdges.mp h).2.1).1
  have bound := d.back_plus m sel next path cur f E sub dis
  have eq : E.card = degIn J S x := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
  rwa [eq] at bound

/-- If the replacement is missing, all four edges of the old cut
are exits, including the edges which used to end at x. -/
theorem Departure.small_includes (hit : (W.erase x ∩ T).Nonempty)
    (few : exits G t b T T ≤ 3) : w ∈ T := by
  classical
  by_contra out
  let A := W.erase x
  let S := A ∩ T
  have bound := (d.missing_bound m sel sink next path cur f out).trans few
  have crit : CriticalOn J (insert x A) := by
    unfold A; rw [insert_erase d.mem]; exact d.witness.critical
  have lo := cut_at_deleted crit (notMem_erase _ _) (show S ⊆ A from inter_subset_left) hit
  rw [show A \ S = A \ T by ext; simp [S]] at lo
  change crossing J S (A \ T) + degIn J S x ≤ 3 at bound
  omega

theorem Departure.row_bound {M : Finset V} (row : M ⊆ anchors G (W.erase x) w)
    (wt : w ∈ T) :
    let S := W.erase x ∩ T
    crossing J S (W.erase x \ S) + (M \ S).card ≤ exits G t b T T := by
  classical
  intro S
  have tr := d.reverse_at m sel sink next path cur
  have stay := (d.still_out m sel next path).2.2
  let E := (M \ S).image (Prod.mk w)
  have sub : E ⊆ exitSet G t b T := by
    intro e h
    obtain ⟨v,k,rfl⟩ := mem_image.mp h
    obtain ⟨vm,no⟩ := mem_sdiff.mp k
    obtain ⟨va,wv⟩ := mem_anchors.mp (row vm)
    exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨wt,fun fix => (mem_filter.mp fix).2 tr.rel⟩,
      mem_sdiff.mpr ⟨stay va,fun vt => no (mem_inter.mpr ⟨va,vt⟩)⟩,wv⟩
  have dis : Disjoint (cutEdges J S (W.erase x \ T)) E := by
    apply Finset.disjoint_left.mpr
    intro e h k
    obtain ⟨v,_,rfl⟩ := mem_image.mp k
    exact d.outside (d.witness.sub (mem_of_mem_erase (mem_inter.mp (mem_cutEdges.mp h).1).1))
  have eq : E.card = (M \ S).card := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  rw [show W.erase x \ S = W.erase x \ T by ext; simp [S]; tauto,← eq]
  exact d.back_plus m sel next path cur f E sub dis

theorem Departure.row_charge {M : Finset V} (row : M ⊆ anchors G (W.erase x) w)
    (hit : (W.erase x ∩ T).Nonempty) (few : exits G t b T T ≤ 3) :
    let S := W.erase x ∩ T
    crossing J S (W.erase x \ S) + (M \ S).card ≤ 3 := by
  exact (d.row_bound m sel sink next path cur f row
    (d.small_includes m sel sink next path cur f hit few)).trans few

#print axioms Departure.row_charge
end ThreeEdges.Support.Policy
