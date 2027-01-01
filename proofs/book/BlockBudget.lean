import BlockPivot

/-! # A split low block uses three places at the pivot -/
namespace ThreeEdges.LowShore
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B D H S T : Finset V} {x y u v z : V} {c : V → ℕ}
namespace BlockSide
variable (p : BlockSide G S D A x)
include p

/-- The A part of the palette is the same in every row. Move
the colour being tested away from the pivot colour to read it. -/
theorem transfer (col : FourOn G (S \ D) c) (i : u ∈ D) (l : y ∈ A)
    (e : G.Adj u y) (t : v ∈ D) : ∃ z ∈ A, G.Adj v z ∧ c z = c y := by
  obtain ⟨j,k,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({c x} : Finset ℕ).card < (range 4).card by simp)
  have ne : j ≠ c x := fun b => n (mem_singleton.mpr b)
  obtain ⟨d,h,s,f⟩ := rename_side col p.pivot p.sep p.few
    (col.bound _ (p.sub l)) (mem_range.mp k) (.inl ne)
  have r : j ∈ (anchors G (S \ D) v).image d := by
    rw [same_palette p.crit p.low p.cn h t i]
    exact mem_image.mpr ⟨y,mem_anchors.mpr ⟨p.sub l,e⟩,(f y l).mpr rfl⟩
  obtain ⟨z,a,b⟩ := mem_image.mp r
  obtain ⟨zH,vz⟩ := mem_anchors.mp a
  have za : z ∈ A := by_contra fun m =>
    ne (b.symm.trans ((p.locked h t zH m vz).trans (s _ p.pivot p.off)))
  exact ⟨z,za,vz,(f _ za).mp b⟩

variable (other : ∃ v ∈ D, ∃ z ∈ S \ D, z ∉ A ∧ z ≠ x ∧ G.Adj v z)
include other

theorem separate (col : FourOn G (S \ D) c) (i : u ∈ D)
    (l : y ∈ A) (e : G.Adj u y) : c y ≠ c x := by
  obtain ⟨v,t,z,h,o,_,g⟩ := other
  obtain ⟨a,k,b,m⟩ := p.transfer col i l e t
  intro eq
  have r := p.crit.no_repetition p.low p.cn.1 col t
    (mem_anchors.mpr ⟨p.sub k,b⟩) (mem_anchors.mpr ⟨h,g⟩)
    (m.trans (eq.trans (p.locked col t h o g).symm))
  exact o (r ▸ k)

theorem colouring : ∃ c, FourOn G (S \ D) c := by
  obtain ⟨v,t,_⟩ := other
  obtain ⟨c,h,g⟩ := p.crit.colour_proper (show S \ D ⊂ S from
    ⟨sdiff_subset,fun a => (mem_sdiff.mp (a (mem_filter.mp (p.low t)).1)).2 t⟩)
  exact ⟨c,h,g⟩

/-- Every vertex in the block has exactly one exterior contact
off A, and at least one on A. -/
theorem pattern (i : u ∈ D) :
    1 ≤ degIn G A u ∧ degIn G ((S \ D) \ A) u = 1 := by
  obtain ⟨c,h⟩ := p.colouring other
  obtain ⟨a,j,y,l,e⟩ := p.touch
  obtain ⟨r,k,b,_⟩ := p.transfer h j l e i
  refine ⟨degIn_pos_iff.mpr ⟨r,k,b⟩,?_⟩
  obtain ⟨v,t,z,m,o,n,g⟩ := other
  have s : c x ∈ (anchors G (S \ D) u).image c := by
    rw [same_palette p.crit p.low p.cn h i t]
    exact mem_image.mpr ⟨z,mem_anchors.mpr ⟨m,g⟩,p.locked h t m o g⟩
  obtain ⟨w,a,f⟩ := mem_image.mp s
  obtain ⟨q,r⟩ := mem_anchors.mp a
  have wa : w ∉ A := fun l => p.separate ⟨v,t,z,m,o,n,g⟩ h i l r f
  apply card_eq_one.mpr
  refine ⟨w,eq_singleton_iff_unique_mem.mpr
    ⟨mem_anchors.mpr ⟨mem_sdiff.mpr ⟨q,wa⟩,r⟩,?_⟩⟩
  intro b g
  obtain ⟨b',e⟩ := mem_anchors.mp g
  obtain ⟨u',o'⟩ := mem_sdiff.mp b'
  exact p.crit.no_repetition p.low p.cn.1 h i (mem_anchors.mpr ⟨u',e⟩) a
    ((p.locked h i u' o' e).trans f.symm)

theorem covered (col : FourOn G (S \ D) c) (i : u ∈ D) :
    (anchors G A u).image c ⊆ (anchors G A x).image c := by
  intro a k
  obtain ⟨v,l,rfl⟩ := mem_image.mp k
  obtain ⟨j,e⟩ := mem_anchors.mp l
  by_contra miss
  obtain ⟨d,h,s,f⟩ := rename_side col p.pivot p.sep p.few
    (col.bound _ (p.sub j)) (col.bound _ p.pivot) (.inr miss)
  exact p.separate other h i j e (((f _ j).mpr rfl).trans (s _ p.pivot p.off).symm)

theorem places (i : u ∈ D) : degIn G A u ≤ degIn G A x := by
  obtain ⟨c,h⟩ := p.colouring other
  have inj := (p.crit.no_repetition p.low p.cn.1 h i).mono
    (show (anchors G A u : Set V) ⊆ ↑(anchors G (S \ D) u) from
      fun _ k => filter_subset_filter _ p.sub k)
  have n := card_le_card (p.covered other h i)
  rw [card_image_of_injOn inj] at n
  exact n.trans card_image_le

/-- The rest of the exterior, excluding x itself, must supply
three neighbours of x. Otherwise we can rename either shore. -/
theorem heavy : 3 ≤ degIn G (((S \ D) \ A).erase x) x := by
  by_contra! few
  let B := ((S \ D) \ A).erase x
  obtain ⟨c,h⟩ := p.colouring other
  obtain ⟨v,t,z,m,o,n,g⟩ := other
  have bz : z ∈ B := mem_erase.mpr ⟨n,mem_sdiff.mpr ⟨m,o⟩⟩
  have rev : BlockSide G S D B x := by
    refine ⟨p.crit,p.low,p.cn,(erase_subset ..).trans sdiff_subset,p.pivot,notMem_erase _ _,
      ?_,by exact Nat.le_of_lt_succ few,v,t,z,bz,g⟩
    intro a k b l out e
    obtain ⟨r,u⟩ := mem_erase.mp k
    by_contra bx
    have ba : b ∈ A := by_contra fun j => out (mem_erase.mpr ⟨bx,mem_sdiff.mpr ⟨l,j⟩⟩)
    exact r (p.sep b ba a (mem_sdiff.mp u).1 (mem_sdiff.mp u).2 e.symm)
  obtain ⟨u,i,y,l,e⟩ := p.touch
  exact p.separate ⟨v,t,z,m,o,n,g⟩ h i l e
    (rev.locked h i (p.sub l) (fun j => (mem_sdiff.mp (mem_of_mem_erase j)).2 l) e)

end BlockSide
end ThreeEdges.LowShore
