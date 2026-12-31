import BoundaryFlood

/-! # Choose the agreements at all outside components simultaneously -/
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

/-- A candidate agreement. Both highs have their double contact in P. -/
def Offer (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V) (x y : V) :=
  x ≠ y ∧ ¬G.Adj x y ∧ degIn G P x = 2 ∧ degIn G P y = 2 ∧
    ∃ v ∈ P, x ∈ anchors G (hi G S) v ∧ y ∈ anchors G (hi G S) v

theorem offer_owner (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (p : Outer G S P) (q : Outer G S Q) (e : Offer G S P x y) {u v : V}
    (g : Offer G S Q u v) (same : x = u ∨ x = v ∨ y = u ∨ y = v) : P = Q := by
  obtain ⟨_,_,dx,dy,w,_,i,j⟩ := e
  obtain ⟨_,_,du,dv,_⟩ := g
  by_contra n
  have ds : Disjoint P Q := disjoint_left.mpr fun _ a b => n (p.1.unique q.1 a b)
  have bound (z) (l : z ∈ Hh) : degIn G P z + degIn G Q z ≤ 3 := by
    rw [← degIn_union ds]
    have k := degIn_mono (G := G) (union_subset p.1.sub q.1.sub) z
    have r := part (G := G) (S := S) z
    have s := m.degree z (mem_sdiff.mp l).1
    rw [tri z l] at r
    omega
  have a := bound _ (mem_anchors.mp i).1
  have b := bound _ (mem_anchors.mp j).1
  rcases same with rfl|rfl|rfl|rfl <;> omega

/-- In the absence of an Ore cut, either some outer component has
no offer at all or at least four distinct highs are compulsory. -/
theorem many_feeders [Finite V] (m : Core G S) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (big : 3 ≤ (Hh).card) (pair : TwoPieces G S)
    (has : ∀ P, Outer G S P → ∃ x y, Offer G S P x y)
    (cost : I.card ≤ 3)
    (skip : ∀ P, Outer G S P → ∀ z ∉ I, ∃ x y, Offer G S P x y ∧ x ≠ z ∧ y ≠ z) :
    False := by
  let ι := {P // Outer G S P}
  let κ := {C // Terminal G S C}
  let E (i : ι) := Offer G S i.val
  let A (k : κ) := entering G S k.val
  have own (i j : ι) (x y u v) (e : E i x y) (g : E j u v)
      (h : x = u ∨ x = v ∨ y = u ∨ y = v) : i = j :=
    Subtype.ext (offer_owner m tri i.property j.property e g h)
  obtain ⟨u,v,r,free⟩ := reserve E A
    (fun k => k.property.four m tri pair big)
    (fun k l _ a b => Subtype.ext (unique_destination m tri pair k.property l.property a b))
    own (fun i => has _ i.property) cost (fun i => skip _ i.property)
  have iu : Injective u := fun i j n => own i j _ _ _ _ (r i) (r j) (.inl n)
  have iv : Injective v := fun i j n => own i j _ _ _ _ (r i) (r j) (.inr (.inr (.inr n)))
  have sep (i j : ι) : u i ≠ v j := by
    intro n
    have eq := own i j _ _ _ _ (r i) (r j) (.inr (.inl n))
    subst j
    exact (r i).1 n
  obtain ⟨f,col,agree⟩ := paint m (fun z l => (tri z l).le) u v iu iv sep (fun i => (r i).2.1)
  let _ := Fintype.ofFinite ι
  let T := univ.biUnion (fun i => ({u i,v i} : Finset V))
  apply flood (T := T) m tri pair col
  · intro x h
    obtain ⟨i,_,a⟩ := mem_biUnion.mp h
    obtain ⟨w,l,b,c⟩ := (r i).2.2.2.2
    have k : x ∈ anchors G Hh w :=
      (mem_insert.mp a).elim (fun g => g.symm ▸ b) (fun g => (mem_singleton.mp g).symm ▸ c)
    exact ⟨_,i.property,mem_filter.mpr ⟨(mem_anchors.mp k).1,
      degIn_pos_iff.mpr ⟨w,l,(mem_anchors.mp k).2.symm⟩⟩⟩
  · intro P p c _ keep
    by_contra fail
    let i : ι := ⟨P,p⟩
    obtain ⟨w,l,a,b⟩ := (r i).2.2.2.2
    have left : u i ∈ T := mem_biUnion.mpr ⟨i,mem_univ _,by simp⟩
    have right : v i ∈ T := mem_biUnion.mpr ⟨i,mem_univ _,by simp⟩
    exact (r i).1 ((tight_lists (low_piece p.1) fail l).2 a b
      (by rw [keep _ left,keep _ right,agree i]))
  intro C t
  obtain ⟨z,l,n⟩ := free ⟨C,t⟩
  refine ⟨z,l,fun h => ?_⟩
  obtain ⟨i,_,a⟩ := mem_biUnion.mp h
  exact (mem_insert.mp a).elim (fun g => (n i).1 g.symm) (fun g => (n i).2 (mem_singleton.mp g).symm)

theorem many_feeders_ore [Finite V] (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hh).card) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S)
    (has : ∀ P, Outer G S P → ∃ x y, Offer G S P x y)
    (cost : I.card ≤ 3)
    (skip : ∀ P, Outer G S P → ∀ z ∉ I, ∃ x y, Offer G S P x y ∧ x ≠ z ∧ y ≠ z) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  have split : ¬NoPair G S :=
    fun h => many_feeders ⟨crit,deg,cl,h⟩ tri big pair has cost skip
  unfold NoPair at split
  push Not at split
  obtain ⟨x,i,y,k,n,g⟩ := split
  exact ⟨x,i,y,k,n,g,crit.ore_split i k n g⟩

#print axioms many_feeders_ore

end ReturnTree
end ThreeEdges.Boundary
