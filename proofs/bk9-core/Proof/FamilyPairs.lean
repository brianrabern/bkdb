import FamilyPositions

/-! # The moving pairs and the two tests are defined over the full family -/

namespace BK9.V3.Slots.MovingFamily
open Finset SimpleGraph HighLabels BK9.V3.Partition
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V}
    [DecidableRel G.Adj] {s : A} {S T : Finset V} {P : Finset (Finset V)}
    {x y : V} {n : N} (M : MovingFamily G F)

theorem reverse (pair : M.pair s x y) : M.pair s y x := by
  obtain ⟨J,inst,S,P,T,occ,d⟩ := pair
  exact ⟨J,inst,S,P,T,occ,d.swap⟩

theorem apart (pair : M.pair s x y) : x ≠ y ∧ ¬ G.Adj x y := by
  obtain ⟨J,inst,S,P,T,occ,d⟩ := pair
  refine ⟨d.ne,fun e => ?_⟩
  have mem := (mem_anchors.mpr ⟨(M.inputs occ).witness.sub d.hy,e⟩ :
    y ∈ anchors G (F.H s) x)
  rw [← M.high_contacts occ (M.tips occ d).1] at mem
  exact d.missing (mem_anchors.mp mem).2

include M in
theorem saturated (moving : F.moving s x) :
    (contacts G (F.H s) x).card ≤ 5 := by
  obtain ⟨J,inst,S,P,occ,hx⟩ := M.source _ _ moving
  have eq : contacts G (F.H s) x = anchors G (F.H s) x := by
    ext v
    simp only [contacts,mem_filter,mem_anchors]
  rw [eq,← M.high_contacts occ hx]
  exact hx.2.le

theorem tip (xn : x ∈ F.family.pool n) (pair : M.pair s x y) :
    F.moving s x ∧ ∃ T ⊆ contacts G (F.H s) x, G.IsNClique 3 T ∧
      Disjoint T (F.family.pool n) := by
  obtain ⟨J,inst,S,P,T,occ,d⟩ := pair
  have q := M.positions occ
  have w := (M.inputs occ).witness
  have ox : OffHigh J S P x := ⟨(M.tips occ d).1,fun Q hQ xQ => q.fixed hQ xQ xn⟩
  obtain ⟨_,hi⟩ := q.moving ox
  refine ⟨hi.1,T,?_,⟨?_,d.size⟩,M.no_candidate_rows occ d xn⟩
  · intro u hu
    simp only [contacts,mem_filter]
    exact ⟨q.inside (mem_filter.mp (d.low hu)).1,w.edges (d.first _ hu)⟩
  · exact fun a ha b hb ne => w.edges (d.clique _ ha _ hb ne)

def plain (n : N) (h : V) :=
  ∃ (s : A) (J : SimpleGraph V) (_ : DecidableRel J.Adj) (S : Finset V)
    (P : Finset (Finset V)) (t : V → Finset V) (m : V → V)
    (K : SimpleGraph V) (_ : DecidableRel K.Adj) (R T : Finset V) (x j : V),
    M.occurs s J S P ∧ ProtectedReduction J S P t m K R ∧
    LowTriangle K R T h j ∧ T ∩ protectedSet J S P = {x} ∧ J.Adj (m x) h ∧ h ∈ F.family.pool n

/-- Any protected display may witness strength, even if its contracted
mark does not lie on a terminal triangle in the reduced graph. -/
def strong (v : V) :=
  ∃ (s : A) (J : SimpleGraph V) (_ : DecidableRel J.Adj) (S : Finset V)
    (P : Finset (Finset V)) (T : Finset V) (x j : V),
    M.occurs s J S P ∧ LowTriangle J S T x v ∧
    x ∈ protectedSet J S P ∧ OffHigh J S P j ∧ J.Adj x j

theorem plain_valid (h : M.plain n x) : PlainRows G F n x := by
  obtain ⟨s,J,inst,S,P,t,m,K,dK,R,T,z,j,occ,p,d,eq,e,xn⟩ := h
  obtain ⟨B,mn⟩ := M.primary s
  have w := (M.inputs occ).witness
  exact (M.positions occ).plain_rows p w.edges (fun _ hu => w.upper mn (M.bound _) hu) d eq e xn

end BK9.V3.Slots.MovingFamily
