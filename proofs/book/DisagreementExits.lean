import DisagreementFamily

/-! # Two old exits force five or six on each immediate return -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable (o : P.Offer G r K s b i W) (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (few : exits G s b W W ≤ 2)

include o m sel sink few

/-- The two old exits are shared. The new exits they force are
in addition to the two pointing back into W. -/
theorem Offer.return_exits {L : V → Finset V} {j : V}
    (f : Witness G (o.afterSwap i b) J (L i)) (it : i ∈ L i)
    (ne : j ≠ i) (h : P.Returns G r K s b W L j o.row.card) :
    2 + o.row.card ≤ exits G (o.afterSwap i) b (L i) (L i) := by
  have both : ∀ k ∈ ({j,i} : Finset V), P.Returns G r K s b W L k o.row.card := by
    intro k p
    rcases mem_insert.mp p with rfl|l
    · exact h
    rw [mem_singleton.mp l]
    exact ⟨o,J,inferInstance,f,it,le_rfl⟩
  have many := row_splits m sel sink few both (mem_insert_self j {i})
  have cost : o.row.card ≤ (splitSources G s b W L {j,i} i).card := by
    simpa [ne,Ne.symm ne] using many
  let B := L i \ W
  let Y := o.afterSwap i
  have front : o.row.card ≤ exits G Y b (L i) B := by
    let edges := cutEdges G (B \ fixed G Y b) (Y b \ L i)
    have sub : splitSources G s b W L {j,i} i ⊆ edges.image Prod.fst := by
      intro v k
      obtain ⟨_,z,_,e⟩ := o.split_exits L m sel f k
      obtain ⟨u,w,a⟩ := mem_cutEdges.mp e
      have out := (mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp (mem_filter.mp k).1).1).1).2
      obtain ⟨vt,n⟩ := mem_sdiff.mp u
      exact mem_image.mpr ⟨(v,z),mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨vt,out⟩,n⟩,w,a⟩,rfl⟩
    rw [exits,← card_cutEdges]
    exact cost.trans ((card_le_card sub).trans card_image_le)
  obtain ⟨d,next⟩ := o.move_data m sel
  obtain ⟨v,k,l⟩ := (o.both m sel sink f it).1
  have here : v ∈ (s b).erase o.high := by
    have p := f.sub (mem_of_mem_erase k)
    simp only [afterSwap,exchange,↓reduceIte] at p
    exact (mem_insert.mp p).resolve_left (mem_erase.mp k).1
  have left : (W.erase o.high ∩ L i).Nonempty :=
    ⟨v,mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp here).1,l⟩,mem_of_mem_erase k⟩⟩
  have back := d.back_of_small m sel sink next .refl next f it left
    ((degIn_mono inter_subset_left _).trans (o.three_old m sel sink d next))
  exact (Nat.add_le_add back front).trans (exits_add inter_subset_right sdiff_subset
    (disjoint_sdiff.mono_left (inter_subset_left.trans (erase_subset ..))))

/-- At a local minimum every offered swap has this property for
every critical witness through the spare, even a nonminimal support. -/
theorem Offer.minimum_exits (least : P.LeastSupports G r K s b) (bad : MinimalBad G W)
    (f : Witness G (o.afterSwap i b) J T) (it : i ∈ T) :
    2 + o.row.card ≤ exits G (o.afterSwap i) b T T := by
  have size := o.ready.size
  have many := o.size
  obtain ⟨j,k⟩ := card_pos.mp (show 0 < (o.pool.erase i).card by
    rw [card_erase_of_mem o.spare]; omega)
  obtain ⟨ne,u⟩ := mem_erase.mp k
  let p := o.sibling j u
  obtain ⟨F,d,A,g,_,v,_⟩ := p.immediate m sel least bad
  let L (z : V) := if z = i then T else A
  have h : P.Returns G r K s b W L j o.row.card :=
    ⟨p,F,d,by simpa [L,ne,afterSwap] using g,by simpa [L,ne] using v,le_rfl⟩
  have f' : Witness G (o.afterSwap i b) J (L i) := by simpa [L] using f
  simpa [L] using o.return_exits m sel sink few f' (by simpa [L] using it) ne h

#print axioms Offer.minimum_exits
end ThreeEdges.Support.Policy
