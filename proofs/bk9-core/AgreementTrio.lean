import AgreementLowPort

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

theorem many : 3 ≤ #(mates G S T x) := by
  have inc : T ⊆ (mates G S T x).biUnion (anchors G T) := by
    intro i m
    obtain ⟨v,n,e⟩ := p.row i m
    exact mem_biUnion.mpr ⟨v,n,mem_anchors.mpr ⟨m,e⟩⟩
  have k := (card_le_card inc).trans (card_biUnion_le ..)
  rw [p.size] at k
  apply k.trans
  have eq : ∑ v ∈ mates G S T x, #(anchors G T v) = ∑ _v ∈ mates G S T x, 1 :=
    sum_congr rfl fun v n => p.once h n
  simp [eq]

theorem highPair : ∃ y ∈ mates G S T x, ∃ z ∈ mates G S T x, y ≠ z ∧
    HighAt G S y ∧ HighAt G S z := by
  have two {i j} (m : i ∈ mates G S T x) (n : j ∈ mates G S T x) (d : i ≠ j) :
      HighAt G S i ∨ HighAt G S j := by
    by_contra! k
    have sm {v} (a : v ∈ mates G S T x) (e : ¬ HighAt G S v) : degIn G (S \ T) v ≤ 3 := by
      obtain ⟨vm,_,l⟩ := Fan.mem a
      have s := (mem_sdiff.mp vm).1
      have ne : degIn G S v ≠ 5 := fun g => e ⟨s,g⟩
      have r := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) v
      rw [union_sdiff_of_subset p.sub] at r
      have := h.frame.cap _ s
      omega
    have a := p.agree h m n d
    obtain ⟨c,hc,f⟩ := h.flexible (sdiff_ssubset p.sub (card_pos.mp
      (by rw [p.size]; decide))) a.1 a.2.1 d (sm m k.1) (sm n k.2)
    exact f (a.2.2.2 c hc)
  have k := p.many h
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < #(mates G S T x) by omega)
  obtain ⟨j,n,d⟩ := exists_mem_ne (show 1 < #(mates G S T x) by omega) i
  obtain ⟨w,b,o⟩ := exists_mem_notMem_of_card_lt_card
    ((card_pair d).trans_lt (show 2 < #(mates G S T x) by omega))
  simp only [mem_insert,mem_singleton,not_or] at o
  rcases two n m d with hj|hi
  · rcases two b m o.2 with hw|hi
    · exact ⟨w,b,j,n,o.1,hw,hj⟩
    exact ⟨j,n,i,m,d,hj,hi⟩
  rcases two b n o.1 with hw|hj
  · exact ⟨w,b,i,m,o.2,hw,hi⟩
  exact ⟨j,n,i,m,d,hj,hi⟩
end Fan

omit [Fintype V] in
theorem Fan.cover (p : Fan G S T x) (h : Least G S) (m : y ∈ mates G S T x)
    {c : V → ℕ} (hc : FourOn G ((S \ T) \ {x}) c) :
    ∃ w ∈ anchors G ((S \ T) \ {x}) x, c w = c y := by
  obtain ⟨a,b,d⟩ := Fan.mem m
  obtain ⟨i,n,e⟩ := degIn_pos_iff.mp d
  by_contra no
  have l : c y ∈ Grid.free G ((S \ T) \ {x}) c x :=
    mem_sdiff.mpr ⟨mem_range.mpr (hc.bound _ (mem_sdiff.mpr ⟨a,by simpa using b⟩)),
      fun k => no (mem_image.mp k)⟩
  have good := extendOne hc (by simp) l
  rw [sdiff_singleton_eq_erase,insert_erase p.sx] at good
  exact b (h.crit.no_repetition p.low (clique_two_conn p.cl).1 good n
    (mem_anchors.mpr ⟨a,e.symm⟩) (mem_anchors.mpr ⟨p.sx,(p.all i n).symm⟩)
    (by rw [Function.update_self,Function.update_of_ne b]))

/-- A common pair in the exterior of the four-clique. Both ends lose
exactly one neighbor, even when the common neighbor is removed too. -/
theorem Least.trio (h : Least G S) (low : T ⊆ lowPart G 4 S)
    (cn : ConnOn G T) (sx : x ∈ S \ T) (d : 3 ≤ degIn G T x) :
    let Q := anchors G T x
    let R := (S \ Q) \ {x}
    Fan G S Q x ∧ ∃ y ∈ mates G S Q x, ∃ z ∈ mates G S Q x,
      HighAt G S y ∧ HighAt G S z ∧ ForcedPair G R y z ∧
      degIn G R y = 4 ∧ degIn G R z = 4 ∧
      (∀ w ∈ mates G S Q x, w ∈ lowPart G 4 S → DoubleAt G S w y ∧ DoubleAt G S w z) := by
  let Q := anchors G T x
  let R := (S \ Q) \ {x}
  obtain ⟨sz,cl⟩ := h.contactClique low cn sx d
  have qt : Q ⊆ T := filter_subset ..
  have p : Fan G S Q x := ⟨qt.trans low,sz,cl,mem_sdiff.mpr
    ⟨(mem_sdiff.mp sx).1,fun a => (mem_sdiff.mp sx).2 (qt a)⟩,fun _ a => (mem_anchors.mp a).2⟩
  obtain ⟨y,m,z,n,e,hy,hz⟩ := p.highPair h
  have a := p.away h m n e
  have small : R ⊂ S := Finset.ssubset_of_subset_of_ssubset sdiff_subset
    (sdiff_ssubset p.sub (card_pos.mp (by rw [p.size]; decide)))
  have cap {i} (k : i ∈ mates G S Q x) : degIn G R i ≤ 4 := by
    have l := degIn_mono (G := G) (show R ⊆ S \ Q from sdiff_subset) i
    have r := degIn_union (G := G) (disjoint_sdiff (s := Q) (t := S)) i
    rw [union_sdiff_of_subset p.sub] at r
    have := (Fan.mem k).2.2
    have := h.frame.cap i (mem_sdiff.mp (Fan.mem k).1).1
    omega
  refine ⟨p,y,m,z,n,hy,hz,a,(cap m).antisymm ?_,(cap n).antisymm ?_,?_⟩
  · by_contra! b
    exact h.non (forced_ore h.crit h.frame h.ih small hy hz (by omega) (cap n) a)
  · by_contra! b
    exact h.non (forced_ore h.crit h.frame h.ih small hz hy (by omega) (cap m) (p.away h n m e.symm))
  intro w k l
  have both {i} (u : i ∈ mates G S Q x) (hi : HighAt G S i) : DoubleAt G S w i := by
    have diff : w ≠ i := by
      rintro rfl
      have := (mem_filter.mp l).2
      have := hi.2
      omega
    exact h.lowPort p.low (clique_two_conn p.cl).1 l hi (Fan.mem k).2.2 (Fan.mem u).2.2
      (p.agree h k u diff)
  exact ⟨both m hy,both n hz⟩

end BK9.V3.Agreement
