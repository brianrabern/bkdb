import TrianglePalette

/-! # The highs of a non-Ore critical graph cannot induce a matching -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

variable {H I Z : Finset V}

namespace SparseLows

namespace Frame
local notation "H" => tops F X
local notation "U" => lowsOf F X \ T
variable (p : Frame F X T)
include p

theorem row [Finite V] (hu : u ∈ T) (xh : x ∈ H) (yh : y ∈ H) (xy : F.Adj x y)
    (ux : F.Adj u x) : F.Adj u y := by
  obtain ⟨a,ah,b,bh,ab,ua,ub⟩ := p.match_pair hu
  have card : (anchors F (X \ T) u).card = 2 := by
    change degIn F (X \ T) u = _
    have sum := degIn_union (G := F) (disjoint_sdiff (s := T) (t := X)) u
    rw [union_sdiff_of_subset (p.low.trans (filter_subset ..)),(mem_filter.mp (p.low hu)).2] at sum
    have := p.cl.degIn_add_one hu
    have := p.size
    omega
  have eq : ({a,b} : Finset V) = anchors F (X \ T) u := by
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_anchors.mpr ⟨p.out ah,ua⟩,mem_anchors.mpr ⟨p.out bh,ub⟩⟩
    simp [card,ab.ne]
  have k := eq.ge (mem_anchors.mpr ⟨p.out xh,ux⟩)
  simp only [mem_insert,mem_singleton] at k
  rcases k with rfl | rfl
  · exact (unique p.one xh bh yh ab xy) ▸ ub
  exact (unique p.one xh ah yh ab.symm xy) ▸ ua

theorem partial_row [Finite V] (xh : x ∈ H) (yh : y ∈ H) (xy : F.Adj x y)
    : ∃ v ∈ T, ¬ F.Adj v x := by
  by_contra! full
  have all : ∀ v ∈ T, F.Adj y v := fun v hv => (p.row hv xh yh xy (full v hv)).symm
  have sub : insert x (insert y T) ⊆ X :=
    insert_subset (mem_sdiff.mp xh).1 (insert_subset (mem_sdiff.mp yh).1
      (p.low.trans (filter_subset ..)))
  have five : (insert x (insert y T)).card = 5 := by
    simp [card_insert_of_notMem,xy.ne,(mem_sdiff.mp (p.out xh)).2,
      (mem_sdiff.mp (p.out yh)).2,p.size]
  refine p.crit.no_high_five sub five (extend_clique (extend_clique p.cl all) ?_)
    (mem_insert_self ..) (p.hi x xh).ge
  intro v hv
  rcases mem_insert.mp hv with rfl | k
  · exact xy
  exact (full _ k).symm

theorem impossible [Finite V] : False := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < T.card by rw [p.size]; decide)
  obtain ⟨x,xh,y,yh,xy,ux,uy⟩ := p.match_pair hu
  obtain ⟨v,hv,miss⟩ := p.partial_row xh yh xy
  have no : ¬ F.Adj v y := fun vy => miss (p.row hv yh xh xy.symm vy)
  obtain ⟨z,zh,w,wh,zw,vz,vw⟩ := p.match_pair hv
  obtain ⟨a,ha,b,hb,ab,_,_⟩ := p.blocked hu hv xh ux miss
  have sees {i j k} (ih : i ∈ H) (jh : j ∈ H) (ij : F.Adj i j)
      (hk : k ∈ T) (ki : F.Adj k i) : F.Adj a i := by
    obtain ⟨t,ht,mt⟩ := p.partial_row ih jh ij
    obtain ⟨c,hc,d,hd,cd,ic,id⟩ := p.blocked hk ht ih ki mt
    rcases edge_cover (by have := p.room; omega) ha hb ab c hc d hd cd with rfl | rfl
    · exact ic.symm
    exact id.symm
  have xz : x ≠ z := fun e => miss (e.symm ▸ vz)
  have xw : x ≠ w := fun e => miss (e.symm ▸ vw)
  have yz : y ≠ z := fun e => no (e.symm ▸ vz)
  have yw : y ≠ w := fun e => no (e.symm ▸ vw)
  have sub : ({x,y,z,w} : Finset V) ⊆ anchors F X a := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_anchors.mpr ⟨(mem_sdiff.mp xh).1,sees xh yh xy hu ux⟩,
      mem_anchors.mpr ⟨(mem_sdiff.mp yh).1,sees yh xh xy.symm hu uy⟩,
      mem_anchors.mpr ⟨(mem_sdiff.mp zh).1,sees zh wh zw hv vz⟩,
      mem_anchors.mpr ⟨(mem_sdiff.mp wh).1,sees wh zh zw.symm hv vw⟩⟩
  have bn : b ∉ ({x,y,z,w} : Finset V) := by
    intro k
    exact avoid hb ((show ({x,y,z,w} : Finset V) ⊆ H by
      simp [insert_subset_iff,xh,yh,zh,wh]) k)
  have big := card_le_card (insert_subset
    (mem_anchors.mpr ⟨(mem_filter.mp (mem_sdiff.mp hb).1).1,ab⟩) sub)
  have low : (anchors F X a).card = 4 := (mem_filter.mp (mem_sdiff.mp ha).1).2
  rw [low,card_insert_of_notMem bn] at big
  simp [xy.ne,xz,xw,yz,yw,zw.ne] at big

end Frame

theorem fork [Finite V] (crit : CriticalOn F X) (balance : potential F X ≤ 2)
    (hi : ∀ v ∈ tops F X, degIn F X v = 5) : Fork F X := by
  classical
  by_contra no
  have one : ∀ x ∈ tops F X, degIn F (tops F X) x ≤ 1 := by
    intro x hx
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨yh,xy⟩ := mem_anchors.mp hy
    obtain ⟨zh,xz⟩ := mem_anchors.mp hz
    exact Classical.byContradiction fun ne => no ⟨x,hx,y,yh,z,zh,ne,xy,xz⟩
  have small := sparse balance hi one
  have bad : ¬ ColOn F (lowsOf F X) 2 := by
    rintro ⟨d,k⟩
    obtain ⟨c,hc⟩ : ∃ c, Paint F (tops F X) c := two_of_matching one
    have sub : X ⊆ tops F X ∪ lowsOf F X := by
      rw [union_comm,union_sdiff_of_subset (show lowsOf F X ⊆ X from filter_subset _ _)]
    have col := palette hc (show Paint F (lowsOf F X) d from k) sub
    exact crit.bad ⟨_,col.bound,col.valid⟩
  obtain ⟨T,low,three,cl⟩ := triangle small bad
  exact Frame.impossible (F := F) (X := X) (T := T) ⟨crit,hi,one,small,low,three,cl⟩

#print axioms fork
end SparseLows
end ThreeEdges.Support.Policy
