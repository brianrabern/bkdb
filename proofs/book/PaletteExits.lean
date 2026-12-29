import PalettePieces

/-! # Read the pairs in the host, without knowing the returning support -/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static
variable {V : Type*} [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel F.Adj] {A B M C : Finset V}
    {x : V} {c d : V → ℕ}

omit [DecidableEq V] [DecidableRel G.Adj] [DecidableRel F.Adj] in
theorem larger_component (le : F ≤ G) (k : Component F B C) :
    ∃ D, Component G B D ∧ C ⊆ D := by
  obtain ⟨v,h⟩ := k.nonempty
  obtain ⟨D,l,vd⟩ := component_exists G (k.sub h)
  refine ⟨D,l,?_⟩
  intro u hu
  have q := k.conn _ h _ hu
  clear hu
  induction q with
  | refl => exact vd
  | tail _ e ih => exact l.closed _ ih _ (k.sub e.2) (le e.1)

omit [DecidableEq V] in
theorem available_mono (le : F ≤ G) (sub : C ⊆ B) :
    available G B 4 x d ⊆ available F C 4 x d := by
  intro a h
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun m => (mem_sdiff.mp h).2 ?_⟩
  obtain ⟨v,k,eq⟩ := mem_image.mp m
  obtain ⟨vc,e⟩ := mem_anchors.mp k
  exact mem_image.mpr ⟨v,mem_anchors.mpr ⟨sub vc,le e⟩,eq⟩

/-- All actual crossings start in M. Count types on the *permitted*
edges alone. The colourings on A and B need not agree across the cut. -/
theorem host (le : F ≤ G) (bad : ¬ ColOn F (insert x (A ∪ B)) 4)
    (out : x ∉ A ∪ B) (dis : Disjoint A B) (pc : Paint G A 4 c)
    (pd : Paint G B 4 d) (old : degIn G A x ≤ 3) (new : degIn G B x ≤ 3)
    (cap : degIn G A x + degIn G B x ≤ 5)
    (starts : ∀ u ∈ A, ∀ v ∈ B, F.Adj u v → u ∈ M)
    (few : ∀ C, Component G B C → Room 4 (types G C M d c)) :
    ∃ C, Component G B C ∧ anchors G B x = anchors G C x ∧
      available G B 4 x d ×ˢ available G A 4 x c ⊆ types G C M d c ∧
      (available G B 4 x d).card + (available G A 4 x c).card = 3 ∧ degIn G A x + degIn G B x = 5 := by
  classical
  have restrict {D : Finset V} {p : V → ℕ} (h : Paint G D 4 p) : Paint F D 4 p :=
    ⟨h.1,fun u hu v hv e => h.2 u hu v hv (le e)⟩
  have mono {C D : Finset V} (sub : C ⊆ D) (inside : C ⊆ B) :
      types F C A d c ⊆ types G D M d c := by
    apply image_mono
    intro e h
    obtain ⟨vc,ua,a⟩ := mem_cutEdges.mp h
    exact mem_cutEdges.mpr ⟨sub vc,starts _ ua _ (inside vc) a.symm,le a⟩
  have bound (Z : Finset V) : degIn F Z x ≤ degIn G Z x := by
    apply card_le_card
    intro v h
    exact mem_anchors.mpr ⟨(mem_anchors.mp h).1,le (mem_anchors.mp h).2⟩
  obtain ⟨C,k,same,rect,_,full⟩ := concentrate bad out dis (restrict pc) (restrict pd)
    ((bound A).trans old) ((bound B).trans new) ((Nat.add_le_add (bound A) (bound B)).trans cap)
    (fun C l _ => by
      obtain ⟨D,r,sub⟩ := larger_component le l
      exact (few _ r).mono (mono sub l.sub))
  obtain ⟨D,r,sub⟩ := larger_component le k
  have a := bound A
  have b := bound B
  have eq : degIn F B x = degIn F C x := congrArg card same
  have inc : available G B 4 x d ×ˢ available G A 4 x c ⊆ types G D M d c :=
    (product_subset_product (available_mono le k.sub) (available_mono le Subset.rfl)).trans
      (rect.trans (mono sub k.sub))
  have i : 4 ≤ (available G A 4 x c).card + degIn G A x := slots
  have j : 4 ≤ (available G B 4 x d).card + degIn G B x := slots
  have room := few D r _ _ (card_pos.mp (by omega)) (card_pos.mp (by omega)) inc
  refine ⟨D,r,?_,inc,by omega,by omega⟩
  have ub : degIn G B x ≤ degIn F B x := by omega
  have e : anchors G B x = anchors F B x := by
    refine (eq_of_subset_of_card_le ?_ ub).symm
    intro v h
    exact mem_anchors.mpr ⟨(mem_anchors.mp h).1,le (mem_anchors.mp h).2⟩
  refine Subset.antisymm ?_ (filter_subset_filter _ r.sub)
  rw [e,same]
  intro v h
  exact mem_anchors.mpr ⟨sub (mem_anchors.mp h).1,le (mem_anchors.mp h).2⟩

#print axioms host
end ThreeEdges.Palette
