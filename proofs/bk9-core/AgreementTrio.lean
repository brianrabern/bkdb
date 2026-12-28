import AgreementLowPort

/-! The three other contacts of a low triangle with a common neighbor. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R T : Finset V} {x y z : V}

namespace Fan
variable (p : Fan G S T x) (h : Least G S)
include p h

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
