import BoundaryReserve

/-! # A free arrival suffices for a whole terminal class -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace ReturnTree
variable {C B : Finset (Finset V)}

open Projection ThreeEdges.Cut
variable {I J W : Finset V}

def Outer (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V) :=
  Component G (lo G S) P ∧ ∀ C, Terminal G S C → P ∉ C

theorem incident (e : Passage G S D P x) (q : Component G Ll Q)
    (h : x ∈ ports G Hh Q) : Q = D ∨ Q = P := by
  obtain ⟨v,i,a⟩ := degIn_pos_iff.mp (mem_filter.mp h).2
  exact (e.cover _ (q.sub i) a).imp (q.unique e.left i) (q.unique e.right i)

theorem origin (t : Terminal G S C) (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (j : x ∈ entering G S C) :
    ∃ D ∈ C, ∃ P, Outer G S P ∧ Passage G S D P x ∧ Responsive G D x := by
  obtain ⟨D,i,h⟩ := mem_biUnion.mp j
  obtain ⟨P,k,e,_⟩ := t.outside m tri pair i h
  have r := (t.cross m.degree tri i k e).2.2
  refine ⟨D,i,P,⟨e.right,?_⟩,e,r⟩
  intro A s l
  have d := s.closed _ l _ ⟨x,e.rev,r⟩
  rcases t.disjoint_or_eq s with a|a
  · exact disjoint_left.mp a i d
  exact k (a.symm ▸ l)

theorem unique_destination (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (t : Terminal G S C) (s : Terminal G S B)
    (i : x ∈ entering G S C) (j : x ∈ entering G S B) : C = B := by
  obtain ⟨D,a,P,p,e,_⟩ := origin t m tri pair i
  obtain ⟨Q,b,_,_,g,_⟩ := origin s m tri pair j
  rcases incident e g.left g.port with rfl|rfl
  · exact (t.disjoint_or_eq s).resolve_left fun h => disjoint_left.mp h a b
  exact (p.2 _ s b).elim

/-- Once the outer components are safe, a single free arrival
then suffices for each terminal class, whatever its order. -/
theorem flood (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (col : FourOn G Hh f)
    (pins : ∀ x ∈ T, ∃ P, Outer G S P ∧ x ∈ ports G Hh P)
    (safe : ∀ P, Outer G S P → ∀ c, FourOn G Hh c → (∀ v ∈ T, c v = f v) →
      ListCol G P (palette G Hh c))
    (free : ∀ C, Terminal G S C → ∃ x ∈ entering G S C, x ∉ T) : False := by
  obtain ⟨B,⟨D,i⟩,info,back⟩ := pinned m.crit (fun v a => (tri v a).le) col T
  have inside (P) (j : P ∈ B) : ∃ C, Terminal G S C ∧ P ∈ C := by
    by_contra! out
    obtain ⟨p,c,q,keep,fail⟩ := info _ j
    exact fail (safe _ ⟨p,out⟩ c q keep)
  obtain ⟨C,t,d⟩ := inside _ i
  have spread (U W) (path : CanReach G S U W) (a : U ∈ C) :
      W ∈ C ∧ (W ∈ B → U ∈ B) := by
    induction path with
    | refl => exact ⟨a,id⟩
    | @tail Y Z _ h ih =>
      obtain ⟨b,r⟩ := ih
      have l := t.closed _ b _ h
      obtain ⟨x,e,g⟩ := h
      refine ⟨l,fun z => r (back Z z Y x e g ?_)⟩
      intro j
      obtain ⟨P,p,k⟩ := pins x j
      exact p.2 C t ((incident e p.1 k).elim (fun n => n.symm ▸ b) (fun n => n.symm ▸ l))
  obtain ⟨x,j,n⟩ := free _ t
  obtain ⟨U,l,P,p,e,h⟩ := origin t m tri pair j
  have u := (spread U D (t.paths U l D d) l).2 i
  obtain ⟨A,s,k⟩ := inside P (back _ u _ _ e.rev h n)
  exact p.2 _ s k

end ReturnTree
end ThreeEdges.Boundary
