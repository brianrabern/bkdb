import UnseenOffers

/-! # All but the last return must finance any shortage of old exits -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

/-- An exterior release of return j used also in another chosen
return, with an exterior neighbour only the latter contains. -/
noncomputable def splitSources (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (W : Finset V) (L : V → Finset V) (Q : Finset V) (j : V) :=
  (((s b \ W) ∩ L j) \ fixed G s b).filter fun v =>
    ∃ k ∈ Q, v ∈ L k ∧ ∃ z ∈ s b \ W, G.Adj v z ∧ z ∈ L k ∧ z ∉ L j

variable (L : V → Finset V)

theorem settled_mem {H : V → Prop} {E : Finset V} (k : v ∈ settled G s b H C L E Q) :
    v ∈ bank G s b C ∧ ∃ j ∈ Q, v ∈ L j ∧ ∃ z ∈ C, G.Adj v z ∧ z ∈ L j ∧
      (H v ∨ ∃ p ∈ Q, p ∈ E ∧ v ∈ L p ∧ z ∉ L p) :=
  mem_filter.mp (mem_filter.mp k).1

theorem settled_split (i : V) :
    settled G s b (· ∈ W) (s b \ W) L (Q.erase i) Q ⊆
      (exitSet G s b W).image Prod.fst ∪ (Q.erase i).biUnion (splitSources G s b W L Q) := by
  intro v k
  obtain ⟨a,j,l,t,z,h,e,q,g⟩ := settled_mem L k
  obtain ⟨u,_⟩ := mem_filter.mp a
  obtain ⟨vs,n⟩ := mem_sdiff.mp u
  by_cases vw : v ∈ W
  · exact mem_union_left _ (mem_image.mpr
      ⟨(v,z),mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨vw,n⟩,h,e⟩,rfl⟩)
  obtain ⟨p,_,early,r,no⟩ := g.resolve_left vw
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,early,mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨vs,vw⟩,r⟩,n⟩,j,l,t,z,h,e,q,no⟩⟩)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)

include m sel sink

/-- There is no need for a common row or a common departing high.
The spare put last is arbitrary. Count distinct sources, even if
one of them contributes to several earlier returns. -/
theorem split_bound (n : V → ℕ)
    (h : ∀ j ∈ Q, ∃ (o : P.Offer G r K s b j W) (J : SimpleGraph V)
      (_ : DecidableRel J.Adj), Witness G (o.afterSwap j b) J (L j) ∧ j ∈ L j ∧ Price J (L j) (n j))
    (last : i ∈ Q) :
    ∑ j ∈ Q, n j ≤ exits G s b W W +
      ((Q.erase i).biUnion (splitSources G s b W L Q)).card := by
  have area : Region G (s b) (· ∈ W) (s b \ W) := by
    have eq : outside (s b) (· ∈ W) = s b \ W := by ext; simp [outside]
    exact ⟨eq.ge,fun _ _ _ h _ => eq.le h⟩
  have pay := last_free m sel sink area L n (Q := Q) (fun j l => by
    obtain ⟨o,J,d,f,t,c⟩ := h j l
    exact ⟨_,J,d,o.single_entry m sel sink f t,c⟩) last
  have le := pay.trans ((card_le_card (settled_split L i)).trans (card_union_le ..))
  apply le.trans
  apply Nat.add_le_add_right
  rw [exits, ← card_cutEdges]
  exact card_image_le

omit sink in
/-- These disagreements are genuine exits in the indicated return,
with both ends outside W. -/
theorem Offer.split_exits (o : P.Offer G r K s b i W) (f : Witness G (o.afterSwap i b) J (L i))
    (k : v ∈ splitSources G s b W L Q i) :
    degIn J (L i) v = 4 ∧ ∃ z ∈ s b \ W, (v,z) ∈ exitSet G (o.afterSwap i) b (L i) := by
  obtain ⟨u,j,_,_,z,l,e,_,n⟩ := mem_filter.mp k
  obtain ⟨a,nf⟩ := mem_sdiff.mp u
  have vt := (mem_inter.mp a).2
  have zt : z ∈ o.afterSwap i b := by
    have ne : z ≠ o.high := fun eq => (mem_sdiff.mp l).2 (eq.symm ▸ o.first.1)
    simp [Offer.afterSwap,exchange,ne,(mem_sdiff.mp l).1]
  have cur := (o.move_data m sel).2
  have nf' : v ∉ fixed G (o.afterSwap i) b :=
    fun g => nf (fixed_sub m sel (.single (o.choose_spare m sel o.spare)) g)
  refine ⟨?_,z,l,mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨vt,nf'⟩,mem_sdiff.mpr ⟨zt,n⟩,e⟩⟩
  have lo := f.critical.min_degree vt
  by_contra no
  have sat := (f.saturated (cur.1.1.1 b).1 (m.degree_le _) vt (by omega)).2.2.1
  exact n (mem_anchors.mp (sat.ge (mem_anchors.mpr ⟨zt,e⟩))).1

/-- On a minimal support at a local minimum we get this test
for every subset of the offered spares. -/
theorem minimum_splits (least : P.LeastSupports G r K s b) (bad : MinimalBad G W)
    (off : ∀ j ∈ Q, Nonempty (P.Offer G r K s b j W)) :
    ∃ R : V → Finset V, (∀ j ∈ Q, MinimalBad G (R j) ∧ j ∈ R j) ∧
      ∀ i ∈ Q, 2 * Q.card ≤ exits G s b W W +
        ((Q.erase i).biUnion (splitSources G s b W R Q)).card := by
  classical
  have pick (j) (k : j ∈ Q) :
      ∃ (T : Finset V) (o : P.Offer G r K s b j W) (J : SimpleGraph V)
        (_ : DecidableRel J.Adj), Witness G (o.afterSwap j b) J T ∧ MinimalBad G T ∧ j ∈ T := by
    obtain ⟨o⟩ := off j k
    obtain ⟨F,d,T,f,h,t,_⟩ := o.immediate m sel least bad
    exact ⟨T,o,F,d,f,h,t⟩
  choose! R p using pick
  refine ⟨R,?_,?_⟩
  · intro j k
    obtain ⟨_,_,_,_,u⟩ := p j k
    exact u
  intro i l
  have bnd := split_bound (Q := Q) R m sel sink (fun _ => 2) (fun j k => by
    obtain ⟨o,F,d,f,_,t⟩ := p j k
    exact ⟨o,F,d,f,t,.inl le_rfl⟩) l
  simpa [mul_comm] using bnd

#print axioms split_bound
#print axioms minimum_splits
end ThreeEdges.Support.Policy
