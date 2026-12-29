import BitColour

/-! # A simultaneous colouring theorem for low edges and cycles -/
namespace ThreeEdges.Bits
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S L H D : Finset V}

def Piece (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  (D.card = 2 ∧ CliqueOn G D) ∨ ∀ i ∈ D, degIn G D i = 2

theorem exits (ls : L ⊆ lo G S) (comp : Component G L D) (type : Piece G D) :
    TwoConnOn G D ∧ 1 < D.card ∧ 6 ≤ crossing G (S \ L) D := by
  let U := S \ L
  have ext (v) (a : v ∈ D) : degIn G D v + degIn G U v = 4 := by
    rw [comp.degree a,degrees ls]
    exact (mem_filter.mp (ls (comp.sub a))).2
  rcases type with ⟨size,cl⟩|cycle
  · have count (v) (a : v ∈ D) : degIn G U v = 3 := by
      have := ext _ a
      have := cl.degIn_add_one a
      omega
    exact ⟨clique_two_conn cl,by omega,by rw [crossing,sum_congr rfl count,sum_const,size]; decide⟩
  obtain ⟨v,a⟩ := comp.nonempty
  have big := degIn_card (G := G) a
  rw [cycle _ a] at big
  have count (v) (a : v ∈ D) : degIn G U v = 2 := by
    have := ext _ a
    rw [cycle v a] at this
    omega
  exact ⟨two_regular comp.conn cycle,by omega,by
    rw [crossing,sum_congr rfl count,sum_const,smul_eq_mul]; omega⟩

variable [Fintype V]

/-- A repeated contact uses two units. The adjacent ports that might
share a second-bit switch have three units between them. -/
theorem edges_and_cycles (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (three : ∀ x ∈ S \ L, degIn G L x ≤ 3)
    (pieces : ∀ D, Component G L D → Piece G D)
    (miss : ∀ D, Component G L D → ∀ x ∈ S \ L, degIn G D x < D.card)
    (pair : ∀ x ∈ S \ L, ∀ y ∈ S \ L, G.Adj x y → ∀ D, Component G L D →
      ∀ E, Component G L E → degIn G D x + degIn G E y ≤ 3)
    (apart : ∀ i ∈ L, ∀ x ∈ anchors G (S \ L) i, ∀ y ∈ anchors G (S \ L) i, ¬G.Adj x y) :
    ColOn G S 4 := by
  classical
  let U := S \ L
  let w := fun D x => if x ∈ U then degIn G D x else 0
  have bound (D x) : w D x ≤ degIn G D x := by unfold w; split <;> omega
  apply weighted ls two join three w
  · intro D h x pos
    have a : x ∈ U := by by_contra n; simp [w,n] at pos
    have k := pos.trans_le (bound D x)
    obtain ⟨i,u,e⟩ := degIn_pos_iff.mp k
    have xh := mem_anchors.mpr (show x ∈ U ∧ G.Adj i x from ⟨a,e.symm⟩)
    have ex : ∃ j ∈ D, x ∉ anchors G U j := by
      by_contra! no
      have sub : D ⊆ anchors G D x :=
        fun j m => mem_anchors.mpr ⟨m,(mem_anchors.mp (no j m)).2.symm⟩
      exact (miss _ h x a).not_ge (card_le_card sub)
    obtain ⟨j,v,n⟩ := ex
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,k⟩,i,u,j,v,xh,n,apart _ (h.sub u) _ xh⟩
  · exact fun D _ x => bound D x
  · intro x a y b e D h E k
    exact (Nat.add_le_add (bound D x) (bound E y)).trans (pair x a y b e D h E k)
  intro D h
  obtain ⟨a,_,k⟩ := exits ls h (pieces D h)
  rw [crossing_comm] at k
  refine ⟨a,k.trans_eq ?_⟩
  exact sum_congr rfl (fun x i => (ite_eq_left (show x ∈ U from i)).symm)

local notation "Hh" => hi G S
local notation "Ll" => lo G S

/-- For triangles on both sides, there must be a low seeing
two adjacent highs, a high seeing a whole low triangle, or two
adjacent highs each seeing two vertices of a low triangle. -/
theorem triangle_contacts (m : Core G S) (tri : ∀ x ∈ Hh, degIn G Hh x = 2)
    (cycle : ∀ i ∈ Ll, degIn G Ll i = 2) :
    (∃ i ∈ Ll, ∃ x ∈ anchors G Hh i, ∃ y ∈ anchors G Hh i, G.Adj x y) ∨
    (∃ D, Component G Ll D ∧ ∃ x ∈ Hh, 3 ≤ degIn G D x) ∨
    (∃ x ∈ Hh, ∃ y ∈ Hh, G.Adj x y ∧ (∃ D, Component G Ll D ∧ 2 ≤ degIn G D x) ∧
      ∃ E, Component G Ll E ∧ 2 ≤ degIn G E y) := by
  classical
  by_contra! no
  have two (D) (h : Component G Ll D) (i) (a : i ∈ D) : degIn G D i = 2 := by
    rw [h.degree a,cycle i (h.sub a)]
  apply m.crit.bad
  refine edges_and_cycles (L := lo G S) Subset.rfl (fun x a => (tri x a).le)
    (fun x a y b z d => m.cluster x y z (high m a) (high m b) (high m d))
    ?_ (fun D h => .inr (two D h)) ?_ ?_ no.1
  · intro x a
    have h := part (G := G) (S := S) x
    rw [tri x a,(high m a).2] at h
    omega
  · intro D h x a
    obtain ⟨i,u⟩ := h.nonempty
    have := degIn_card (G := G) u
    have := two D h i u
    have := no.2.1 D h x a
    omega
  intro x a y b e D h E k
  have := no.2.1 D h x a
  have := no.2.1 E k y b
  by_cases l : 2 ≤ degIn G D x
  · have := no.2.2 x a y b e ⟨D,h,l⟩ E k
    omega
  omega

end ThreeEdges.Bits
