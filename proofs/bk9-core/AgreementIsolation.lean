import AgreementReach

/-! Off two links, every connected set of residual degree at most four
that touches the links sees either both ends or neither. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest Function
open Reopen.Door.Clear.Tri
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T C : Finset V} {F : Finset (Finset V)} {x y z : V}

namespace Bundle
variable (p : Bundle G R T F x y) (size : F.card = 2)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (col : ColOn G R 4)
include p size dx dy a col

theorem fixedNeighbor (zm : z ∈ Common.off R T x y) (xz : G.Adj x z) (yz : ¬ G.Adj y z) :
    3 ≤ degIn G (Common.off R T x y) z := by
  let W := Common.off R T x y
  obtain ⟨c,h,g⟩ := col
  have hc : FourOn G W c := (show FourOn G R c from ⟨h,g⟩).restrict
    (sdiff_subset.trans sdiff_subset) (fun _ _ _ _ e => e)
  have inj : Set.InjOn c ↑(anchors G W x) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    have cap : 4 - #((anchors G W x).image c) ≤ 2 := by
      apply le_trans _ (p.twoFree size dx dy a hc)
      simpa only [card_range] using (le_card_sdiff (t := range 4) (s := (anchors G W x).image c))
    have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := R)) x
    rw [union_sdiff_of_subset p.sub,p.degree x p.first,size] at sum
    change degIn G W x ≤ _
    exact (degIn_mono sdiff_subset x).trans (by omega : degIn G (R \ T) x ≤ _)
  by_contra! bad
  have room : 2 ≤ #(Grid.free G W c z) := by
    have d : #((anchors G W z).image c) ≤ degIn G W z := card_image_le
    change degIn G W z < 3 at bad
    apply le_trans _ (le_card_sdiff ..)
    rw [card_range]
    omega
  obtain ⟨b,m,n⟩ := exists_mem_ne room (c z)
  have f := turn hc zm m
  have hit : z ∈ anchors G W x := mem_anchors.mpr ⟨zm,xz⟩
  have k : c z ∈ (anchors G W y).image c := by
    rw [← p.trace dx dy size.ge a hc]
    exact mem_image_of_mem c hit
  obtain ⟨i,l,r⟩ := mem_image.mp k
  have iz : i ≠ z := by rintro rfl; exact yz (mem_anchors.mp l).2
  have t : c z ∈ (anchors G W x).image (update c z b) := by
    rw [p.trace dx dy size.ge a f]
    exact mem_image.mpr ⟨i,l,by rwa [update_of_ne iz]⟩
  obtain ⟨j,u,v⟩ := mem_image.mp t
  by_cases e : j = z
  · exact n (by simpa [e] using v)
  rw [update_of_ne e] at v
  exact e (inj u hit v)

theorem isolation (cs : C ⊆ Common.off R T x y) (cn : ConnOn G C)
    (small : ∀ i ∈ C, degIn G R i ≤ 4) (m : z ∈ C) (hit : 0 < degIn G T z)
    (cx : 0 < degIn G C x) : 0 < degIn G C y := by
  by_contra! bad
  have yz : ¬ G.Adj y z := fun e => bad.not_gt (degIn_pos_iff.mpr ⟨z,m,e⟩)
  by_cases adj : G.Adj x z
  · have v := p.fixedNeighbor size dx dy a col (cs m) adj yz
    have dom : Common.off R T x y ⊆ R \ T := sdiff_subset
    have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := R)) z
    rw [union_sdiff_of_subset p.sub] at sum
    have bound := reserve dom
      (singleton_subset_iff.mpr (mem_anchors.mpr ⟨p.mx,adj.symm⟩)) (by simp [Common.off])
    rw [card_singleton] at bound
    have := small z m
    omega
  obtain ⟨u,n,e⟩ := degIn_pos_iff.mp cx
  have k : u ∈ C.erase z := mem_erase.mpr ⟨fun d => adj (d ▸ e),n⟩
  let A := region G (C.erase z) u
  have sub : A ⊆ C := (regionSub k).trans (erase_subset ..)
  have am : u ∈ A := inRegion.mpr .refl
  have o : z ∉ A := fun l => notMem_erase _ _ (regionSub k l)
  obtain ⟨i,t,j,w,r,g⟩ := exists_crossing cn sub ⟨u,am⟩ m o
  have eq : j = z := by
    by_contra ne
    exact r (inRegion.mpr ((inRegion.mp t).tail ⟨g,mem_erase.mpr ⟨ne,w⟩⟩))
  subst j
  have pos := p.noThird size dx dy a col (cs m) adj yz (small _ m) hit (sub.trans cs)
    o (linked k) (fun i l => small i (sub l)) (degIn_pos_iff.mpr ⟨u,am,e⟩)
    (degIn_pos_iff.mpr ⟨i,t,g.symm⟩)
  exact bad.not_gt (pos.trans_le (degIn_mono sub y))
end Bundle
end BK9.V3.Agreement
