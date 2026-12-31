import BoundaryEntries

/-! # Four distinct one-way contacts across the same cut -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

open ThreeEdges.Cut
variable {A : Finset (Finset V)}

noncomputable def entering (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (A : Finset (Finset V)) :=
  A.biUnion (entry G S A)

theorem Terminal.distinct (t : Terminal G S A) (m : Core G S)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (pair : TwoPieces G S)
    (i : D ∈ A) (j : P ∈ A) (n : D ≠ P) :
    Disjoint (entry G S A D) (entry G S A P) := by
  refine Finset.disjoint_left.mpr (fun x a b => ?_)
  obtain ⟨U,k,e,_⟩ := t.outside m tri pair i a
  obtain ⟨v,l,h⟩ := degIn_pos_iff.mp (mem_filter.mp (mem_sdiff.mp b).1).2
  have p := t.members _ j
  rcases e.cover _ (p.sub l) h with u|u
  · exact n (e.left.unique p u l)
  exact k ((p.unique e.right l u) ▸ j)

theorem Terminal.four (t : Terminal G S A) (m : Core G S)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (pair : TwoPieces G S)
    (big : 3 ≤ (Hh).card) : 4 ≤ (entering G S A).card := by
  obtain ⟨U,i⟩ := t.some
  have sub (B) (b : B ∈ A) : entry G S A B ⊆ entering G S A :=
    fun _ a => mem_biUnion.mpr ⟨B,b,a⟩
  by_cases many : ∃ P ∈ A, U ≠ P
  · obtain ⟨B,j,n⟩ := many
    obtain ⟨C,c,g,a⟩ := t.far m tri pair big i j n
    obtain ⟨W,w,k,b⟩ := t.far m tri pair big c i g
    have h := card_le_card (union_subset (sub W w) (sub C c))
    rw [card_union_of_disjoint (t.distinct m tri pair w c k)] at h
    omega
  have all (x) (p : x ∈ ports G Hh U) : x ∈ entry G S A U := by
    refine mem_sdiff.mpr ⟨p,fun h => ?_⟩
    obtain ⟨_,B,j,e⟩ := mem_filter.mp h
    exact many ⟨B,j,e.ne⟩
  apply le_trans _ (card_le_card ((show ports G Hh U ⊆ entry G S A U from fun _ => all _).trans (sub U i)))
  apply cut_once m.crit (L := Ll) low_sub (card_pos.mp (by omega : 0 < (Hh).card)) (t.members _ i)
  intro x p
  obtain ⟨_,_,_,_,k⟩ := t.outside m tri pair i (all x p)
  obtain ⟨v,q⟩ := card_eq_one.mp (show (anchors G U x).card = 1 from k)
  obtain ⟨l,e⟩ := mem_anchors.mp (by rw [q]; simp : v ∈ anchors G U x)
  refine ⟨v,l,mem_anchors.mpr ⟨(mem_filter.mp p).1,e.symm⟩,fun r h n a => ?_⟩
  have r' := mem_anchors.mpr ⟨h,(mem_anchors.mp a).2.symm⟩
  rw [q,mem_singleton] at r'
  exact n r'

noncomputable def crossings (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (A : Finset (Finset V)) :=
  (hi G S).filter fun x => ∃ D ∈ A, ∃ P ∉ A, Passage G S D P x

def OneWayCut (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (A : Finset (Finset V)) : Prop :=
  A.Nonempty ∧ (∀ D ∈ A, Component G (lo G S) D) ∧
    4 ≤ (crossings G S A).card ∧
    ∀ D ∈ A, ∀ P ∉ A, ∀ x, Passage G S D P x → OddBridge G P x ∧ degIn G D x = 1

theorem terminal_cut (m : Core G S) (big : 3 ≤ (Hh).card)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (pair : TwoPieces G S) :
    ∃ A, Terminal G S A ∧ OneWayCut G S A := by
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (Hh).card by omega)
  obtain ⟨_,_,d,_⟩ := pair x i
  obtain ⟨B,t,_⟩ := terminal_class d
  have sub : entering G S B ⊆ crossings G S B := by
    intro v l
    obtain ⟨U,j,r⟩ := mem_biUnion.mp l
    obtain ⟨W,k,e,_⟩ := t.outside m tri pair j r
    exact mem_filter.mpr ⟨(mem_filter.mp e.port).1,U,j,W,k,e⟩
  exact ⟨B,t,t.some,t.members,(t.four m tri pair big).trans (card_le_card sub),fun _ j _ k _ e =>
    ⟨(t.cross m.degree tri j k e).1,(t.cross m.degree tri j k e).2.1⟩⟩

theorem incoming_ore (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hh).card) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S) (escape : ∀ A, ¬OneWayCut G S A) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  have t : ¬NoPair G S := by
    intro h
    obtain ⟨_,_,k⟩ := terminal_cut ⟨crit,deg,cl,h⟩ big tri pair
    exact escape _ k
  unfold NoPair at t
  push Not at t
  obtain ⟨x,i,y,j,n,g⟩ := t
  exact ⟨x,i,y,j,n,g,crit.ore_split i j n g⟩

theorem few_odd_ore (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (cl : HighClusters G S) (big : 3 ≤ (Hh).card) (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (pair : TwoPieces G S)
    (few : ((hi G S).filter fun x => ∃ P, Component G (lo G S) P ∧ OddBridge G P x).card ≤ 3) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ConnOn G ((S.erase x).erase y) ∧
      ∃ (F : SimpleGraph V) (A : Finset V) (K : SimpleGraph V) (B : Finset V),
        OreJoin G S F A K B x y ∧ CriticalOn F A ∧ CriticalOn K (insert x B) ∧
        A.card < S.card ∧ (insert x B).card < S.card := by
  apply incoming_ore crit deg cl big tri pair
  intro A cut
  have sub : crossings G S A ⊆
      (hi G S).filter fun x => ∃ P, Component G (lo G S) P ∧ OddBridge G P x := by
    intro x i
    obtain ⟨l,D,j,P,k,e⟩ := mem_filter.mp i
    exact mem_filter.mpr ⟨l,P,e.right,(cut.2.2.2 D j P k x e).1⟩
  exact absurd ((cut.2.2.1.trans (card_le_card sub)).trans few) (by decide)

#print axioms few_odd_ore
#print axioms terminal_cut
#print axioms incoming_ore
end ThreeEdges.Boundary
