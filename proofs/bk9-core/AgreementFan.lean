import AgreementMatching

/-! The three other contacts of a low triangle with a common neighbor. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T : Finset V} {x y z : V}

omit [Fintype V] in
theorem forcedFloor (a : ForcedPair G R y z) (col : ColOn G R 4) :
    3 ≤ degIn G R y := by
  by_contra! few
  obtain ⟨c,l,r⟩ := col
  have hc : FourOn G R c := ⟨l,r⟩
  have k : #(insert (c z) ((anchors G R y).image c)) < #(range 4) := by
    rw [card_range]
    have := card_image_le (s := anchors G R y) (f := c)
    unfold degIn at few
    exact (card_insert_le ..).trans_lt (by omega)
  obtain ⟨t,m,o⟩ := exists_mem_notMem_of_card_lt_card k
  rw [mem_insert,not_or] at o
  have g : t ∈ Grid.free G (R.erase y) c y := by
    refine mem_sdiff.mpr ⟨m,fun n => ?_⟩
    obtain ⟨i,p,e⟩ := mem_image.mp n
    obtain ⟨d,b⟩ := mem_anchors.mp p
    exact o.2 (mem_image.mpr ⟨i,mem_anchors.mpr ⟨(mem_erase.mp d).2,b⟩,e⟩)
  have good := extendOne (hc.restrict (erase_subset y _) (fun _ _ _ _ e => e))
    (notMem_erase y _) g
  rw [insert_erase a.1] at good
  have eq := a.2.2.2 _ good
  rw [Function.update_self,Function.update_of_ne a.2.2.1.symm] at eq
  exact o.1 eq

structure Fan (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (x : V) : Prop where
  low : T ⊆ lowPart G 4 S
  size : T.card = 3
  cl : CliqueOn G T
  sx : x ∈ S \ T
  all : ∀ i ∈ T, G.Adj x i

def mates (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (x : V) :=
  ((T.biUnion (anchors G (S \ T))).erase x)

namespace Fan
variable (p : Fan G S T x) (h : Least G S)
include p

omit [Fintype V] in
theorem sub : T ⊆ S := p.low.trans (filter_subset ..)

omit p [Fintype V] in
theorem mem (m : y ∈ mates G S T x) :
    y ∈ S \ T ∧ y ≠ x ∧ 0 < degIn G T y := by
  obtain ⟨ne,k⟩ := mem_erase.mp m
  obtain ⟨i,n,a⟩ := mem_biUnion.mp k
  obtain ⟨l,e⟩ := mem_anchors.mp a
  exact ⟨l,ne,degIn_pos_iff.mpr ⟨i,n,e.symm⟩⟩

omit [Fintype V] in
theorem row (i) (m : i ∈ T) : ∃ y ∈ mates G S T x, G.Adj y i := by
  have deg := p.cl.degIn_add_one m
  have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) i
  rw [union_sdiff_of_subset p.sub,(mem_filter.mp (p.low m)).2] at sum
  have size : 1 < #(anchors G (S \ T) i) := by
    change 1 < degIn G (S \ T) i
    have := p.size
    omega
  obtain ⟨y,k,n⟩ := exists_mem_ne size x
  exact ⟨y,mem_erase.mpr ⟨n,mem_biUnion.mpr ⟨i,m,k⟩⟩,(mem_anchors.mp k).2.symm⟩

include h
omit [Fintype V] in
theorem agree (m : y ∈ mates G S T x) (n : z ∈ mates G S T x) (ne : y ≠ z) :
    ForcedPair G (S \ T) y z := by
  refine ⟨(Fan.mem m).1,(Fan.mem n).1,ne,fun c hc => ?_⟩
  have size := p.size
  obtain ⟨C,k,rows⟩ := h.crit.cycle_contacts p.low (clique_two_conn p.cl)
    (card_pos.mp (by omega)) (fun i a => by have := p.cl.degIn_add_one a; omega) hc
  have pair {v} (a : v ∈ mates G S T x) : c v ∈ C ∧ c v ≠ c x := by
    obtain ⟨u,d,t⟩ := Fan.mem a
    obtain ⟨i,b,e⟩ := degIn_pos_iff.mp t
    have l := mem_anchors.mpr (show v ∈ S \ T ∧ G.Adj i v from ⟨u,e.symm⟩)
    exact ⟨rows i b ▸ mem_image.mpr ⟨v,l,rfl⟩,fun eq => d (h.crit.no_repetition
      p.low (clique_two_conn p.cl).1 hc b l (mem_anchors.mpr ⟨p.sx,(p.all i b).symm⟩) eq)⟩
  obtain ⟨i,b⟩ := card_pos.mp (show 0 < T.card by omega)
  have hit : c x ∈ C := by
    rw [← rows i b]
    exact mem_image.mpr ⟨x,mem_anchors.mpr ⟨p.sx,(p.all i b).symm⟩,rfl⟩
  refine card_le_one.mp (show #(C.erase (c x)) ≤ 1 from ?_) _ (mem_erase.mpr ⟨(pair m).2,(pair m).1⟩)
    _ (mem_erase.mpr ⟨(pair n).2,(pair n).1⟩)
  rw [card_erase_of_mem hit,k]

omit [Fintype V] in
theorem away (m : y ∈ mates G S T x) (n : z ∈ mates G S T x) (ne : y ≠ z) :
    ForcedPair G ((S \ T) \ {x}) y z := by
  have l := (Fan.mem m).2.1
  have r := (Fan.mem n).2.1
  refine ⟨mem_sdiff.mpr ⟨(Fan.mem m).1,by simpa using l⟩,
    mem_sdiff.mpr ⟨(Fan.mem n).1,by simpa using r⟩,ne,fun c hc => ?_⟩
  have q := reserve (show (S \ T) \ {x} ⊆ S from sdiff_subset.trans sdiff_subset)
    (show T ⊆ anchors G S x from fun i a => mem_anchors.mpr ⟨p.sub a,p.all i a⟩)
    (disjoint_sdiff.symm.mono_left sdiff_subset)
  have := h.frame.cap x (mem_sdiff.mp p.sx).1
  have := p.size
  obtain ⟨d,u,keep,_⟩ := put hc (by simp) (by rw [singleton_biUnion]; change degIn G ((S \ T) \ {x}) x ≤ 3; omega)
  have eq := (p.agree h m n ne).2.2.2 d u
  rwa [keep y (by simpa using l),keep z (by simpa using r)] at eq


theorem once (m : y ∈ mates G S T x) : degIn G T y = 1 := by
  obtain ⟨ym,yx,d⟩ := Fan.mem m
  obtain ⟨sy,yt⟩ := mem_sdiff.mp ym
  have sum (v) := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) v
  simp only [union_sdiff_of_subset p.sub] at sum
  have small := sdiff_ssubset p.sub (card_pos.mp (show 0 < T.card by rw [p.size]; decide))
  by_contra no
  have all : ∀ i ∈ T, G.Adj y i := by
    intro i b
    obtain ⟨z,n,e⟩ := p.row _ b
    by_cases ne : y = z
    · exact ne.symm ▸ e
    have a := p.agree h m n ne
    have f := forcedFloor a (h.crit.colour_proper small)
    have := sum y
    have := h.frame.cap y sy
    have hy : HighAt G S y := ⟨sy,by omega⟩
    obtain ⟨zm,_,t⟩ := Fan.mem n
    have sz := (mem_sdiff.mp zm).1
    by_cases hz : HighAt G S z
    · exact (h.non (forced_ore h.crit h.frame h.ih small hy hz (by omega)
        (by have := sum z; have := hz.2; omega) a)).elim
    have nz : degIn G S z ≠ 5 := fun g => hz ⟨sz,g⟩
    obtain ⟨c,k,l⟩ := h.flexible small ym zm ne (by omega)
      (by have := sum z; have := h.frame.cap z sz; omega)
    exact (l (a.2.2.2 c k)).elim
  obtain ⟨sx,xt⟩ := mem_sdiff.mp p.sx
  by_cases xy : G.Adj y x
  · exact h.noFive (insert_subset sy (insert_subset sx p.sub))
      (by rw [card_insert_of_notMem (by simp [yx,yt]),card_insert_of_notMem xt,p.size])
      (extend_clique (extend_clique p.cl p.all) (by simpa using And.intro xy all))
  exact h.noDiamond ⟨p.sub,p.size,sy,sx,yx,xy,all,p.all⟩ p.cl

end Fan
end BK9.V3.Agreement
