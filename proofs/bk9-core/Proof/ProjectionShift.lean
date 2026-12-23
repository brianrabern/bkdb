import PaletteShift

/-! # IX §4. Permutation constraints from a fixed contact pair -/

namespace BK9.V3.Static
open Finset SimpleGraph Palette
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] {S C A B X : Finset V} {P : Finset (Finset V)}
variable {x y u v : V} {c : V → ℕ}

abbrev rest (S C X : Finset V) := (S \ C) \ X

namespace TwoProjection
variable (p : TwoProjection G S P C A B x H X)
include p

omit p [Finite V] in
theorem tail_touch (hv : v ∈ touching G (rest S C X) C) : v ∈ touching G (S \ C) C := by
  obtain ⟨k,h⟩ := mem_touching.mp hv
  exact mem_touching.mpr ⟨(mem_sdiff.mp k).1,h⟩

omit [Finite V] in
theorem same_palette (col : FourOn G (S \ C) c)
    {σ : Renaming} (ok : σ ∈ allowed (cells G X (rest S C X) c))
    {D : Finset V} (pair : D ∈ pairs G S C) :
    D.image (shift (rest S C X) σ c) = D.image c := by
  obtain ⟨W,_,same⟩ := p.cycle.palette col
  obtain ⟨U,_,new⟩ := p.cycle.palette (shifted col p.off ok)
  obtain ⟨w,hw,eq⟩ := mem_pairs.mp p.b
  have h : U = W := by
    rw [← new _ hw,← same _ hw,eq]
    exact image_congr (fun _ hv => shift_x σ (p.star.sub hv))
  obtain ⟨a,ha,rfl⟩ := mem_pairs.mp pair
  rw [new _ ha,same _ ha,h]

omit [Finite V] in
theorem fixed_split {D : Finset V} (pair : D ∈ pairs G S C) (uv : u ≠ v) (du : u ∈ D)
    (dv : v ∈ D) (ux : u ∈ X) (vt : v ∈ rest S C X) (col : FourOn G (S \ C) c)
    (σ : Renaming) (ok : σ ∈ allowed (cells G X (rest S C X) c)) : σ (ink c v) = ink c v := by
  have d : D = {u,v} := (eq_of_subset_of_card_le (insert_subset du (singleton_subset_iff.mpr dv))
    (by rw [p.cycle.pair_size pair,card_pair uv])).symm
  have sub := (p.cycle.pair_colours pair (shifted col p.off ok)).1
  have hit := mem_image_of_mem (shift (rest S C X) σ c) dv
  rw [p.same_palette col ok pair] at hit
  obtain ⟨w,hw,k⟩ := mem_image.mp hit
  rw [d,mem_insert,mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact (uv (sub du dv ((shift_x σ ux).trans k))).elim
  · apply Fin.ext
    rw [ink_val col (mem_sdiff.mp vt).1]
    exact ((shift_t σ vt).symm.trans k.symm)

omit [Finite V] in
theorem two_preserved (tu : u ∈ touching G (rest S C X) C)
    (tv : v ∈ touching G (rest S C X) C) (col : FourOn G (S \ C) c) (diff : c u ≠ c v)
    (σ : Renaming) (ok : σ ∈ allowed (cells G X (rest S C X) c)) :
    (σ (ink c u) = ink c u ∧ σ (ink c v) = ink c v) ∨
    (σ (ink c u) = ink c v ∧ σ (ink c v) = ink c u) := by
  have a := tail_touch tu
  have b := tail_touch tv
  have inj := (p.cycle.pair_colours p.b col)
  have eq : B.image c = {c u,c v} := by
    apply Eq.symm
    exact eq_of_subset_of_card_le
      (insert_subset (inj.2 _ a) (singleton_subset_iff.mpr (inj.2 _ b)))
      (by rw [card_image_of_injOn inj.1,p.cycle.pair_size p.b,card_pair diff])
  have possible (w) (tw : w ∈ touching G (rest S C X) C) :
      σ (ink c w) = ink c u ∨ σ (ink c w) = ink c v := by
    have hit := (p.cycle.pair_colours p.b (shifted col p.off ok)).2 w (tail_touch tw)
    rw [p.same_palette col ok p.b,eq,mem_insert,mem_singleton,
      shift_t σ (mem_touching.mp tw).1] at hit
    exact hit.imp (fun e => Fin.ext (e.trans (ink_val col (mem_touching.mp a).1).symm))
      (fun e => Fin.ext (e.trans (ink_val col (mem_touching.mp b).1).symm))
  have ne : ink c u ≠ ink c v := by
    intro e
    exact diff ((ink_val col (mem_touching.mp a).1).symm.trans
      ((congrArg Fin.val e).trans (ink_val col (mem_touching.mp b).1)))
  have := σ.injective.ne ne
  have := possible _ tu
  have := possible _ tv
  grind

/-- Two contacts in T require at least four links to X. If one contact has
its partner in X, five links are required. -/
theorem two_links (tu : u ∈ touching G (rest S C X) C)
    (tv : v ∈ touching G (rest S C X) C) (ne : u ≠ v) :
    4 ≤ crossing G X (rest S C X) ∧
    ((∀ c, FourOn G (S \ C) c → ∀ σ ∈ allowed (cells G X (rest S C X) c),
      σ (ink c u) = ink c u) → 5 ≤ crossing G X (rest S C X)) := by
  obtain ⟨c,col,diff⟩ := p.cycle.separate (tail_touch tu) (tail_touch tv) ne
  have h := survivors col p.off (show rest S C X ⊆ S \ C from sdiff_subset)
  have d : ink c u ≠ ink c v := by
    intro e
    exact diff ((ink_val col (mem_touching.mp (tail_touch tu)).1).symm.trans
      ((congrArg Fin.val e).trans (ink_val col (mem_touching.mp (tail_touch tv)).1)))
  have le := preserved_pair d (p.two_preserved tu tv col diff)
  refine ⟨by omega,fun f => ?_⟩
  by_contra! no
  have bound := h.2 (by omega)
  have upper := fixed_pair d (B := cells G X (rest S C X) c) (fun σ ok =>
    (p.two_preserved tu tv col diff σ ok).resolve_right (fun swap =>
      d ((f c col σ ok).symm.trans swap.1)))
  omega

/-- A single contact in T forces at least three links, since if its mate is
in T then the preceding stronger lower bound already applies. -/
theorem one_link (tu : u ∈ touching G (rest S C X) C) : 3 ≤ crossing G X (rest S C X) := by
  obtain ⟨D,pair,du⟩ := touching_pair (tail_touch tu)
  obtain ⟨v,dv,ne⟩ := exists_mem_ne (show 1 < D.card by rw [p.cycle.pair_size pair];decide) u
  have tv := pair_touches pair dv
  by_cases vx : v ∈ X
  · obtain ⟨c,bc,oc⟩ := p.cycle.data.critical.colour_proper
      (sdiff_ssubset p.cycle.sub p.cycle.comp.nonempty)
    have col := FourOn.mk bc oc
    have bound := fixed (p.fixed_split pair ne dv du vx (mem_touching.mp tu).1 col)
    have h := (survivors col p.off (show rest S C X ⊆ S \ C from sdiff_subset)).1
    omega
  · obtain ⟨k,w,hw,e⟩ := mem_touching.mp tv
    have hit : v ∈ touching G (rest S C X) C :=
      mem_touching.mpr ⟨mem_sdiff.mpr ⟨k,vx⟩,w,hw,e⟩
    exact le_trans (by decide) (p.two_links tu hit ne.symm).1

end TwoProjection
end BK9.V3.Static
