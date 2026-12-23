import CycleContacts

/-! # IX §4. The pairs on a low cycle -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {S C A B Q : Finset V} {P : Finset (Finset V)}
variable {x y u v : V}

def pairs (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V) :=
  C.image (anchors G (S \ C))

theorem mem_pairs : A ∈ pairs G S C ↔ ∃ u ∈ C, anchors G (S \ C) u = A := mem_image

theorem pair_touches (a : A ∈ pairs G S C) : A ⊆ touching G (S \ C) C := by
  obtain ⟨u,hu,rfl⟩ := mem_pairs.mp a
  intro v hv
  obtain ⟨vs,e⟩ := mem_anchors.mp hv
  exact mem_touching.mpr ⟨vs,u,hu,e.symm⟩

theorem touching_pair (hx : x ∈ touching G (S \ C) C) :
    ∃ A ∈ pairs G S C, x ∈ A := by
  obtain ⟨xs,u,hu,e⟩ := mem_touching.mp hx
  exact ⟨_,mem_image_of_mem _ hu,mem_anchors.mpr ⟨xs,e.symm⟩⟩

namespace CycleData
variable [Finite V]
variable (p : CycleData G S P C)
include p

omit [Finite V] in
theorem pairs_ne : (pairs G S C).Nonempty := p.comp.nonempty.image _

omit [Finite V] in
theorem pair_size (a : A ∈ pairs G S C) : A.card = 2 := by
  obtain ⟨u,hu,rfl⟩ := mem_pairs.mp a
  exact p.row_size hu

omit [Finite V] in
theorem pair_colours (a : A ∈ pairs G S C) {c : V → ℕ} (col : FourOn G (S \ C) c) :
    Set.InjOn c ↑A ∧ ∀ y ∈ touching G (S \ C) C, c y ∈ A.image c := by
  obtain ⟨W,size,same⟩ := p.palette col
  obtain ⟨u,hu,rfl⟩ := mem_pairs.mp a
  refine ⟨card_image_iff.mp (by rw [same u hu,p.row_size hu,size]),?_⟩
  intro y hy
  obtain ⟨ys,v,hv,e⟩ := mem_touching.mp hy
  rw [same u hu,← same v hv]
  exact mem_image_of_mem _ (mem_anchors.mpr ⟨ys,e.symm⟩)

/-- A forced colour inequality places the other end in every row using x. -/
theorem partner (a : A ∈ pairs G S C) (hx : x ∈ A) (hy : y ∈ touching G (S \ C) C)
    (diff : ∀ c, FourOn G (S \ C) c → c x ≠ c y) : y ∈ A := by
  have one : (A.erase x).card = 1 := by rw [card_erase_of_mem hx,p.pair_size a]
  obtain ⟨b,eq⟩ := card_eq_one.mp one
  have ba := (mem_erase.mp (show b ∈ A.erase x by rw [eq];simp)).2
  by_contra no
  have ne : b ≠ y := by rintro rfl;exact no ba
  obtain ⟨c,hc,d⟩ := p.separate (pair_touches a ba) hy ne
  obtain ⟨w,wa,e⟩ := mem_image.mp ((p.pair_colours a hc).2 _ hy)
  have wx : w ≠ x := by rintro rfl;exact diff c hc e
  have wb := mem_erase.mpr ⟨wx,wa⟩
  rw [eq,mem_singleton] at wb
  exact d (wb ▸ e)

theorem disjoint_pairs (a : A ∈ pairs G S C) (b : B ∈ pairs G S C) (ne : A ≠ B) :
    Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro v va vb
  apply ne
  apply eq_of_subset_of_card_le _ (by rw [p.pair_size a,p.pair_size b])
  intro w wa
  by_cases vw : v = w
  · exact vw ▸ vb
  exact p.partner b vb (pair_touches a wa)
    (fun _ hc e => vw ((p.pair_colours a hc).1 va wa e))

theorem apart (a : A ∈ pairs G S C) (b : B ∈ pairs G S C) (ne : A ≠ B)
    (hx : x ∈ A) (hy : y ∈ B) : ¬ G.Adj x y := by
  intro e
  have tx := pair_touches a hx
  have ty := pair_touches b hy
  have ya := p.partner a hx ty (fun _ c => c.valid x (mem_touching.mp tx).1 y (mem_touching.mp ty).1 e)
  exact disjoint_left.mp (p.disjoint_pairs a b ne) ya hy

theorem one_per_eight (q : Q ∈ eights P)
    (hx : x ∈ touching G (S \ C) C) (hy : y ∈ touching G (S \ C) C)
    (xq : x ∈ Q) (yq : y ∈ Q) : x = y := by
  by_contra ne
  obtain ⟨A,a,xa⟩ := touching_pair hx
  have e := p.data.clique Q (mem_filter.mp q).1 x xq y yq ne
  have ya := p.partner a xa hy (fun _ c => c.valid _ (mem_touching.mp hx).1
    _ (mem_touching.mp hy).1 e)
  obtain ⟨w,hw,rfl⟩ := mem_pairs.mp a
  have one := p.data.single _ (mem_filter.mp q).1 (mem_filter.mp q).2 w
    (mem_sdiff.mpr ⟨p.sub hw,p.no_eight_low hw q⟩)
  exact ne (card_le_one.mp one x (mem_anchors.mpr ⟨xq,(mem_anchors.mp xa).2⟩)
    y (mem_anchors.mpr ⟨yq,(mem_anchors.mp ya).2⟩))

theorem same_rows (a : A ∈ pairs G S C) (hx : x ∈ A) (hy : y ∈ A) :
    anchors G C x = anchors G C y := by
  have eq (v) (hv : v ∈ C) (w) (wa : w ∈ A) : G.Adj w v ↔ anchors G (S \ C) v = A := by
    constructor
    · intro e
      have b : anchors G (S \ C) v ∈ pairs G S C := mem_image_of_mem _ hv
      have k := mem_anchors.mpr ⟨(mem_touching.mp (pair_touches a wa)).1,e.symm⟩
      by_contra no
      exact disjoint_left.mp (p.disjoint_pairs b a no) k wa
    · intro h
      have k : w ∈ anchors G (S \ C) v := by rw [h];exact wa
      exact (mem_anchors.mp k).2.symm
  ext v
  rw [mem_anchors,mem_anchors]
  exact and_congr_right (fun hv => (eq v hv x hx).trans (eq v hv y hy).symm)

end CycleData
end BK9.V3.Static
