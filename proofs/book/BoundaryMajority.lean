import BoundaryInstall

/-! # Different feeder certificates suffice for a matching of terminal classes -/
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

theorem majority_ore [Finite V] (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hh).card) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S)
    (F T : {C // Terminal G S C} → Finset V) (own : Injective F)
    (send : ∀ i, Supplies G S (F i) i.val (T i)) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  by_cases sep : NoPair G S
  · exfalso
    have m : Core G S := ⟨crit,deg,cl,sep⟩
    obtain ⟨v,h⟩ := card_pos.mp (by omega : 0 < (Hh).card)
    obtain ⟨_,_,p,_⟩ := pair v h
    obtain ⟨C,t,_⟩ := terminal_class p
    obtain ⟨D,j⟩ := t.some
    have d := t.members _ j
    have b : Base G S D := ⟨crit,d.sub,d.nonempty,fun x i => (tri x i).le⟩
    obtain ⟨c,col⟩ := b.start
    have start : FourOn G Hh c := ⟨fun _ i => col.bound _ (b.outside i),
      fun _ i _ k => col.valid _ (b.outside i) _ (b.outside k)⟩
    have ready (P) (q : Outer G S P) : ListCol G P (palette G Hh c) :=
      boundary_sol d q.1 (fun e => q.2 C t (e ▸ j)) col
    let _ := Fintype.ofFinite {A // Terminal G S A}
    obtain ⟨f,W,r,_,met,safe⟩ := install (A := Subtype.val) tri deg pair start ready own send univ
    let L := (Hh).filter fun x => x ∉ W ∧ ∃ P, Outer G S P ∧ x ∈ ports G Hh P
    apply flood (T := L) m tri pair r (fun _ i => (mem_filter.mp i).2.2)
    · intro Q q g k e
      exact safe Q q g k (fun x a n => e x (mem_filter.mpr ⟨(mem_filter.mp a).1,n,Q,q,a⟩))
    intro A s
    obtain ⟨x,l,n⟩ := met ⟨A,s⟩ (mem_univ _)
    exact ⟨x,l,fun a => (mem_filter.mp a).2.1 n⟩
  unfold NoPair at sep
  push Not at sep
  obtain ⟨x,i,y,k,n,g⟩ := sep
  exact ⟨x,i,y,k,n,g,crit.ore_split i k n g⟩

#print axioms face_switch
#print axioms majority_ore

end ReturnTree
end ThreeEdges.Boundary
