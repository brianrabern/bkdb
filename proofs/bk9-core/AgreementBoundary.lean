import AgreementTest

/-! Boundary restrictions for a least counterexample. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {x y z u v : V}

structure Least (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop where
  crit : CriticalOn G S
  frame : Frame G S
  ih : Smaller V S.card
  non : ¬ FiveOreOn G S

def Port (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (x : V) :=
  HighAt G S x ∧ x ∉ T ∧ 0 < degIn G T x

namespace Least
variable (h : Least G S)
include h

theorem connected (sx : x ∈ S) (sy : y ∈ S) (ne : x ≠ y) :
    ConnOn G ((S.erase x).erase y) :=
  by_contra fun sep => h.non (ofTest h.crit h.frame h.ih (ofSeparator h.crit h.frame sx sy ne sep))

theorem separate (sub : T ⊆ S) (px : Port G S T x) (py : Port G S T y)
    (twice : 2 ≤ degIn G T x) (ne : x ≠ y) :
    ∃ c, FourOn G (S \ T) c ∧ c x ≠ c y := by
  by_contra! no
  have eq (i) (m : HighAt G S i) : degIn G T i + degIn G (S \ T) i = 5 := by
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset sub,m.2]
  have l := eq x px.1
  have r := eq y py.1
  have := py.2.2
  obtain ⟨a,am,_⟩ := degIn_pos_iff.mp px.2.2
  exact h.non (forced_ore h.crit h.frame h.ih (sdiff_ssubset sub ⟨a,am⟩) px.1 py.1
    (by omega) (by omega) ⟨mem_sdiff.mpr ⟨px.1.1,px.2.1⟩,
      mem_sdiff.mpr ⟨py.1.1,py.2.1⟩,ne,no⟩)

/-- A terminal used twice by a low four-clique cannot coexist with a
different high terminal. Attachments to lows outside the four are allowed. -/
theorem four (low : T ⊆ lowPart G 4 S) (size : T.card = 4) (cl : CliqueOn G T)
    (px : Port G S T x) (py : Port G S T y) (twice : 2 ≤ degIn G T x) : x = y := by
  by_contra ne
  have sub : T ⊆ S := low.trans (filter_subset ..)
  obtain ⟨c,hc,diff⟩ := h.separate sub px py twice ne
  obtain ⟨a,m,e⟩ := degIn_pos_iff.mp px.2.2
  obtain ⟨b,n,r⟩ := degIn_pos_iff.mp py.2.2
  obtain ⟨W,k⟩ := h.crit.common_list low (clique_two_conn cl) ⟨a,m⟩ hc
  have xm := mem_sdiff.mpr (show x ∈ S ∧ x ∉ T from ⟨px.1.1,px.2.1⟩)
  have ym := mem_sdiff.mpr (show y ∈ S ∧ y ∉ T from ⟨py.1.1,py.2.1⟩)
  have bs : anchors G (S \ T) b = {y} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_anchors.mpr ⟨ym,r.symm⟩))
    have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) b
    rw [union_sdiff_of_subset sub,(mem_filter.mp (low n)).2] at sum
    have := cl.degIn_add_one n
    rw [card_singleton]
    change degIn G (S \ T) b ≤ 1
    omega
  have w : c x ∈ residual G S T c b := mem_sdiff.mpr
    ⟨mem_range.mpr (hc.bound _ xm),by simp [bs,diff]⟩
  rw [(k b n).1,← (k a m).1] at w
  exact (mem_sdiff.mp w).2 (mem_image.mpr ⟨x,mem_anchors.mpr ⟨xm,e.symm⟩,rfl⟩)

/-- When all exterior neighbors are high, the four contacts are distinct. -/
theorem fourDistinct (low : T ⊆ lowPart G 4 S) (size : T.card = 4) (cl : CliqueOn G T)
    (only : ∀ i ∈ T, ∀ z ∈ anchors G (S \ T) i, HighAt G S z)
    (px : Port G S T x) : degIn G T x = 1 := by
  by_contra neq
  have twice : 2 ≤ degIn G T x := by have := px.2.2; omega
  have sub : T ⊆ S := low.trans (filter_subset ..)
  apply h.crit.no_high_five (insert_subset px.1.1 sub)
    (by rw [card_insert_of_notMem px.2.1,size]) _ (mem_insert_self ..) px.1.2.ge
  apply extend_clique cl
  intro i m
  have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) i
  rw [union_sdiff_of_subset sub,(mem_filter.mp (low m)).2] at sum
  have := cl.degIn_add_one m
  obtain ⟨z,k,e⟩ := degIn_pos_iff.mp (show 0 < degIn G (S \ T) i by omega)
  have pz : Port G S T z := ⟨only i m z (mem_anchors.mpr ⟨k,e⟩),
    (mem_sdiff.mp k).2,degIn_pos_iff.mpr ⟨i,m,e.symm⟩⟩
  rw [h.four low size cl px pz twice]
  exact e.symm

/-- Draw a link when two contacts meet a common cycle vertex or are
adjacent in the high graph. Both kinds of links force different colors. -/
def Link (G : SimpleGraph V) (T : Finset V) (x y : V) :=
  G.Adj x y ∨ (x ≠ y ∧ ∃ i ∈ T, G.Adj i x ∧ G.Adj i y)

/-- In this graph of contacts of a low cycle, every neighbor of a
repeated port is a leaf. Links are simple even when rows repeat. -/
theorem star (low : T ⊆ lowPart G 4 S) (conn : TwoConnOn G T)
    (cycle : ∀ i ∈ T, degIn G T i = 2)
    (px : Port G S T x) (py : Port G S T y) (pz : Port G S T z)
    (twice : 2 ≤ degIn G T x) (l : Link G T x y) (r : Link G T y z) : x = z := by
  by_contra ne
  obtain ⟨c,hc,diff⟩ := h.separate (low.trans (filter_subset ..)) px pz twice ne
  obtain ⟨i,m,_⟩ := degIn_pos_iff.mp px.2.2
  obtain ⟨C,sz,k⟩ := h.crit.cycle_contacts low conn ⟨i,m⟩ cycle hc
  have outside {a} (p : Port G S T a) : a ∈ S \ T := mem_sdiff.mpr ⟨p.1.1,p.2.1⟩
  have inside {a} (p : Port G S T a) : c a ∈ C := by
    obtain ⟨j,n,e⟩ := degIn_pos_iff.mp p.2.2
    rw [← k j n]
    exact mem_image.mpr ⟨a,mem_anchors.mpr ⟨outside p,e.symm⟩,rfl⟩
  have edge {a b} (pa : Port G S T a) (pb : Port G S T b) (e : Link G T a b) :
      c a ≠ c b := by
    rcases e with g|⟨d,j,n,u,w⟩
    · exact hc.valid _ (outside pa) _ (outside pb) g
    exact fun eq => d (h.crit.no_repetition low conn.1 hc n
      (mem_anchors.mpr ⟨outside pa,u⟩) (mem_anchors.mpr ⟨outside pb,w⟩) eq)
  have a := edge px py l
  have b := edge py pz r
  have up := card_le_card (insert_subset (inside px)
    (insert_subset (inside py) (singleton_subset_iff.mpr (inside pz))))
  rw [card_insert_of_notMem (by simp [a,diff]),card_pair b,sz] at up
  omega

end Least
end BK9.V3.Agreement
