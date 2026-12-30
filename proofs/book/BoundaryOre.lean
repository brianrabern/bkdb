import BoundaryNetwork

/-! # An Ore separation from the two-component condition -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ}  {P R : Finset V} {z r : V}

open ThreeEdges.Cut
local notation "Hh" => hi G S
local notation "Ll" => lo G S

/-- Every high has low neighbours in two distinct components and nowhere else. -/
def TwoPieces (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∀ x ∈ hi G S, ∃ D P, Component G (lo G S) D ∧ Component G (lo G S) P ∧
    D ≠ P ∧ 0 < degIn G D x ∧ 0 < degIn G P x ∧
    ∀ v ∈ lo G S, G.Adj x v → v ∈ D ∨ v ∈ P

theorem two_link (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (pair : TwoPieces G S)
    (escape : ∀ D, Component G Ll D → ∀ x ∈ Hh, ¬OddBridge G D x)
    (i : x ∈ Hh) : ∃ D P, Link G S D P x := by
  obtain ⟨U,W,u,v,n,a,b,r⟩ := pair x i
  have cap : degIn G U x + degIn G W x ≤ 3 := by
    have h : Disjoint U W := Finset.disjoint_left.mpr fun _ l m => n (u.unique v l m)
    rw [← degIn_union h]
    have k := degIn_mono (G := G) (union_subset u.sub v.sub) x
    have t := part (G := G) (S := S) x
    have l := deg x (mem_sdiff.mp i).1
    rw [tri x i] at t
    omega
  exact ⟨U,W,u,v,n,mem_filter.mpr ⟨i,a⟩,mem_filter.mpr ⟨i,b⟩,r,
    by_contra fun t => escape U u x i (zero_link u.conn a (by omega) t),
    by_contra fun t => escape W v x i (zero_link v.conn b (by omega) t)⟩

/-- The graph of components can have parallel links. The conclusion counts
the actual ports, not the number of neighbouring components. -/
theorem end_ports (crit : CriticalOn G S) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (big : (Hh).Nonempty) (all : ∀ x ∈ Hh, ∃ D P, Link G S D P x) :
    ∃ U, Component G Ll U ∧ (ports G Hh U).card ≤ 2 ∧
      ∀ x ∈ ports G Hh U, ∀ y ∈ ports G Hh U, ¬G.Adj x y := by
  obtain ⟨v,i⟩ := big
  obtain ⟨B,C,e⟩ := all v i
  let A := (lo G S).powerset
  obtain ⟨U,_,d,k,h⟩ := sparse_network (A := A) crit two (mem_powerset.mpr e.left.sub)
    (mem_powerset.mpr e.right.sub) e
  have sub : ports G Hh U ⊆ endsIn G S A U := by
    intro x m
    obtain ⟨j,q⟩ := mem_filter.mp m
    obtain ⟨z,u,a⟩ := degIn_pos_iff.mp q
    obtain ⟨I,J,r⟩ := all x j
    refine mem_filter.mpr ⟨j,?_⟩
    rcases r.cover z (d.sub u) a with l|l
    · rw [d.unique r.left u l]
      exact ⟨J,mem_powerset.mpr r.right.sub,r⟩
    rw [d.unique r.right u l]
    exact ⟨I,mem_powerset.mpr r.left.sub,r.rev⟩
  exact ⟨U,d,(card_le_card sub).trans k,fun _ l _ m => h _ (sub l) _ (sub m)⟩

theorem two_piece_ore (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hh).card) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (escape : ∀ D, Component G Ll D → ∀ x ∈ Hh, ¬OddBridge G D x) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  obtain ⟨U,d,k,_⟩ := end_ports crit (fun v i => (tri v i).le)
    (card_pos.mp (by omega : 0 < (Hh).card)) (fun _ i => two_link deg tri pair escape i)
  have t : ¬NoPair G S := fun h =>
    (show ¬3 ≤ (2 : ℕ) by decide) ((Slots.many_ports ⟨crit,deg,cl,h⟩ big d).trans k)
  unfold NoPair at t
  push Not at t
  obtain ⟨x,i,y,j,n,g⟩ := t
  exact ⟨x,i,y,j,n,g,crit.ore_split i j n g⟩

#print axioms sparse_network
#print axioms two_piece_ore
end ThreeEdges.Boundary
