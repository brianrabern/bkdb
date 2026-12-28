import AgreementOutside

/-! The two links account for every contact in the low components
that they meet. There is no third link even if it touches the first two. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open Reopen.Door.Clear.Tri
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T C : Finset V} {F : Finset (Finset V)} {x y z : V}

namespace Bundle
variable (p : Bundle G R T F x y) (h : Least G S) (sub : R ⊂ S)
    (hx : HighAt G S x) (hy : HighAt G S y)
    (dx : degIn G R x ≤ 4) (dy : degIn G R y ≤ 4)
    (a : ForcedPair G R x y) (size : F.card = 2) (tl : T ⊆ lowPart G 4 S)
    (zm : z ∈ Common.off R T x y) (pin : ForcedPair G R x z)
    (s : C ⊆ Common.off R T x y) (cn : ConnOn G C) (low : C ⊆ lowPart G 4 S)
    (cx : 0 < degIn G C x)
include p h sub hx hy dx dy a size tl zm pin s cn low cx

theorem remote : ∀ i ∈ C, ∀ j ∈ T, ¬ G.Adj i j := by
  let W := Common.off R T x y
  let B := C.filter fun i => degIn G T i = 0
  have col := h.crit.colour_proper sub
  have small (i) (m : i ∈ C) : degIn G R i ≤ 4 :=
    (degIn_mono sub.1 i).trans (mem_filter.mp (low m)).2.le
  have miss {i} (m : i ∈ C) (hit : 0 < degIn G T i) : ¬ G.Adj x i ∧ ¬ G.Adj y i := by
    have l : ({i} : Finset V) ⊆ W := singleton_subset_iff.mpr (s m)
    have k : ConnOn G {i} := by intro u n v t; rw [mem_singleton.mp n,mem_singleton.mp t]
    have g : ∀ j ∈ ({i} : Finset V), degIn G R j ≤ 4 := by simpa using small i m
    have no := p.noCommonOutside h sub hx hy dx dy a size tl zm pin (s m)
    have alt : Common.off R T x y = Common.off R T y x := by
      simp only [Common.off,Finset.pair_comm x y]
    constructor
    · intro e
      obtain ⟨j,n,f⟩ := degIn_pos_iff.mp (p.isolation size dx dy a col l k g
        (mem_singleton_self _) hit (degIn_pos_iff.mpr ⟨i,mem_singleton_self _,e⟩))
      exact no e ((mem_singleton.mp n) ▸ f)
    intro e
    have rev : ForcedPair G R y x :=
      ⟨a.2.1,a.1,a.2.2.1.symm,fun c t => (a.2.2.2 c t).symm⟩
    obtain ⟨j,n,f⟩ := degIn_pos_iff.mp (p.rev.isolation size dy dx rev col
      (by rw [← alt]; exact l) k g (mem_singleton_self _) hit
      (degIn_pos_iff.mpr ⟨i,mem_singleton_self _,e⟩))
    exact no ((mem_singleton.mp n) ▸ f) e
  obtain ⟨u,n,e⟩ := degIn_pos_iff.mp cx
  have um : u ∈ B := mem_filter.mpr ⟨n,Nat.eq_zero_of_not_pos (fun l => (miss n l).1 e)⟩
  let A := region G B u
  have inc : A ⊆ B := regionSub um
  have ac : A ⊆ C := inc.trans (filter_subset ..)
  have am : u ∈ A := inRegion.mpr .refl
  have ax : 0 < degIn G A x := degIn_pos_iff.mpr ⟨u,am,e⟩
  have away (i) (m : i ∈ A) (j) (t : j ∈ T) : ¬ G.Adj i j :=
    fun r => (degIn_pos_iff.mpr ⟨j,t,r⟩).ne' (mem_filter.mp (inc m)).2
  intro i m j t r
  have o : i ∉ A := fun n => away i n j t r
  obtain ⟨v,b,w,d,out,g⟩ := exists_crossing cn ac ⟨u,am⟩ m o
  have hit : 0 < degIn G T w := by
    by_contra! fail
    exact out (inRegion.mpr ((inRegion.mp b).tail ⟨g,mem_filter.mpr ⟨d,by omega⟩⟩))
  have f := miss d hit
  have ay := p.noThird size dx dy a col (s d) f.1 f.2 (small w d) hit (ac.trans s)
    out (linked um) (fun j t => small j (ac t)) ax (degIn_pos_iff.mpr ⟨v,b,g.symm⟩)
  exact p.noFurther h sub hx hy dx dy a size tl (ac.trans s) (linked um) (ac.trans low) ax ay away

theorem exhaust (cy : 0 < degIn G C y) : False :=
  p.noFurther h sub hx hy dx dy a size tl s cn low cx cy
    (p.remote h sub hx hy dx dy a size tl zm pin s cn low cx)
end Bundle
end BK9.V3.Agreement
