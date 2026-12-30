import BoundaryBridge

/-! # Parallel contacts in a critical graph -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c d : V → ℕ} {P R : Finset V} {z r : V}


def OddBridge (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (x : V) :=
  ∃ i j, i ≠ j ∧ anchors G D x = {i,j} ∧ Chain G D i j (-1)

/-- A link has neighbours in both sets and at most two neighbours outside
their union. -/
noncomputable def links (G : SimpleGraph V) [DecidableRel G.Adj] (S D P : Finset V) :=
  (S \ (D ∪ P)).filter fun x => degIn G (S \ (D ∪ P)) x ≤ 2 ∧
    0 < degIn G D x ∧ 0 < degIn G P x

theorem zero_link (cn : ConnOn G D) (i : 0 < degIn G D x) (s : degIn G D x ≤ 2)
    (n : ¬Responsive G D x) : OddBridge G D x := by
  have d : degIn G D x ≠ 1 := by
    intro q
    obtain ⟨r,h⟩ := card_eq_one.mp (show (anchors G D x).card = 1 from q)
    have m : r ∈ D := (mem_anchors.mp (by rw [h]; simp : r ∈ anchors G D x)).1
    obtain ⟨w,b,f,_⟩ := rooted cn ⟨r,m⟩ r m
    exact n ⟨w,b,by rw [one_weight h,f]; decide⟩
  obtain ⟨r,t,g,h⟩ := card_eq_two.mp
    (show (anchors G D x).card = 2 from (show degIn G D x = 2 by omega))
  exact ⟨r,t,g,h,two_bridges cn n h g⟩

theorem component_cover (crit : CriticalOn G S) (l : Component G (lo G S) D)
    (m : Component G (lo G S) P) (ne : D ≠ P) : Cover G (S \ (D ∪ P)) D P :=
  cover crit l.sub m.sub l.nonempty m.nonempty (fun _ i _ j e =>
    ne (l.unique m (l.closed _ i _ (m.sub j) e) j))

theorem parallel (crit : CriticalOn G S) (l : Component G (lo G S) D)
    (m : Component G (lo G S) P) (ne : D ≠ P)
    (three : ∀ x ∈ links G S D P, degIn G D x + degIn G P x ≤ 3) :
    (∀ x ∈ links G S D P, OddBridge G D x) ∨
    (∀ x ∈ links G S D P, OddBridge G P x) ∨
    ((links G S D P).card ≤ 2 ∧
      ∀ x ∈ links G S D P, ∀ y ∈ links G S D P, ¬G.Adj x y) := by
  let R := S \ (D ∪ P)
  have data (x) (h : x ∈ links G S D P) :
      FreeAt G R x ∧ 0 < degIn G D x ∧ 0 < degIn G P x ∧ degIn G D x + degIn G P x ≤ 3 := by
    obtain ⟨a,b,d,p⟩ := mem_filter.mp h
    exact ⟨⟨a,b⟩,d,p,three _ h⟩
  rcases (component_cover crit l m ne).dichotomy with z|z|⟨eq,t,k⟩
  · left
    intro x h
    obtain ⟨f,d,p,b⟩ := data x h
    exact zero_link l.conn d (by omega) fun a =>
      (notMem_empty x) (z ▸ (mem_ends.mpr ⟨f,a⟩ : x ∈ responsiveEnds G R D))
  · right; left
    intro x h
    obtain ⟨f,d,p,b⟩ := data x h
    exact zero_link m.conn p (by omega) fun a =>
      (notMem_empty x) (z ▸ (mem_ends.mpr ⟨f,a⟩ : x ∈ responsiveEnds G R P))
  have sub : links G S D P ⊆ responsiveEnds G R D := by
    intro x h
    obtain ⟨f,d,p,b⟩ := data x h
    by_contra v
    have no : ¬Responsive G D x := fun a => v (mem_ends.mpr ⟨f,a⟩)
    have miss : ¬Responsive G P x := fun a => v (by
      change x ∈ responsiveEnds G (S \ (D ∪ P)) D
      rw [eq]; exact mem_ends.mpr ⟨f,a⟩)
    obtain ⟨u,w,n,e,_⟩ := zero_link l.conn d (by omega) no
    obtain ⟨u',w',n',e',_⟩ := zero_link m.conn p (by omega) miss
    unfold degIn at b
    rw [e,e',card_pair n,card_pair n'] at b
    omega
  exact .inr (.inr ⟨(card_le_card sub).trans t,fun _ a _ b => k _ (sub a) _ (sub b)⟩)

end ThreeEdges.Boundary
