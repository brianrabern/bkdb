import BoundaryJump

/-! # Three independent arrivals cannot enter one two-way network -/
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

open Projection

/-- Once the colour is available at an arrival, its gain cannot be
hidden by changes of that colour confined to the tree. -/
theorem Tree.no_gain (t : Tree G S D C L) (crit : CriticalOn G S)
    (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (j : P ∉ C) (m : A ∈ C) (e : Passage G S A P y) (resp : Responsive G A y) :
    ¬Gained G S A L y := by
  intro gain
  obtain ⟨B,k,l,_,maxi,v,i,far,apart,⟨x,inside,adj⟩,w,law,ny,nv⟩ :=
    bypass t crit two j m e resp gain
  obtain ⟨U,u,W,o,r⟩ := t.internal i
  have outside' (M) (a : M ∈ C) (h : v ∈ ports G Hh M) : M ∉ B := by
    obtain ⟨J,b,K,d,f⟩ := far
    obtain ⟨z,m,g⟩ := degIn_pos_iff.mp (mem_filter.mp h).2
    have q := t.members a
    rcases f.cover _ (q.sub m) g with h'|h'
    · exact fun n => (mem_sdiff.mp b).2 ((q.unique f.left m h') ▸ n)
    exact fun n => (mem_sdiff.mp d).2 ((q.unique f.right m h') ▸ n)
  have a := outside' U u r.port
  have b := outside' W o r.other
  have miss (M) (g : M ∈ C) (n : M ∉ B) (z) (m : z ∈ M) : ¬G.Adj z y := by
    intro h
    have q := t.members g
    rcases e.cover _ (q.sub m) h.symm with p|p
    · exact n ((e.left.unique q p m) ▸ l)
    exact j ((q.unique e.right m p) ▸ g)
  have off (z) (m : z ∈ U ∪ W) : ¬G.Adj z y :=
    (mem_union.mp m).elim (miss U u a z) (miss W o b z)
  have diff : v ≠ y := by
    obtain ⟨z,m,g⟩ := degIn_pos_iff.mp (mem_filter.mp r.port).2
    rintro rfl
    exact miss U u a _ m g.symm
  have base : Base G S A := ⟨crit,e.left.sub,e.left.nonempty,two⟩
  obtain ⟨c,p⟩ := base.start
  have sub : outside S B ⊆ S \ A := fun _ m => mem_sdiff.mpr
    ⟨(out_iff.mp m).1,(out_iff.mp m).2 _ l⟩
  obtain ⟨f,h,n⟩ := jump (fun _ m => t.members (k.1 m)) two (smaller p sub)
    law inside r a b adj nv ny diff apart off
  have inc : B ⊆ insert U (insert W B) := fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
  have size := maxi _ (insert_subset u (insert_subset o k.1)) inc f h n
  exact a (eq_of_subset_of_card_le inc size ▸ mem_insert_self ..)

theorem Tree.excludes (t : Tree G S D C L) (crit : CriticalOn G S)
    (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (j : P ∉ C) (s : T.card = 3) (sep : ∀ u ∈ T, ∀ v ∈ T, ¬G.Adj u v)
    (send : ∀ y ∈ T, ∃ W ∈ C, Passage G S W P y ∧ Responsive G W y) : False := by
  obtain ⟨_,_,_,m,e,r,g⟩ := t.gained crit two j s sep send
  exact t.no_gain crit two j m e r g

theorem no_three_arrivals (crit : CriticalOn G S) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (t : Terminal G S C) (j : P ∉ C)
    (size : T.card = 3) (ind : ∀ i ∈ T, ∀ j ∈ T, ¬G.Adj i j)
    (send : ∀ y ∈ T, ∃ D ∈ C, Passage G S D P y) : False := by
  obtain ⟨_,_,r⟩ := spanning t crit deg tri
  apply r.excludes crit (fun v i => (tri v i).le) j size ind
  intro y i
  obtain ⟨D,h,e⟩ := send y i
  exact ⟨D,h,e,(t.cross deg tri h j e).2.2⟩

#print axioms Tree.no_gain
#print axioms Tree.excludes
#print axioms no_three_arrivals
end ReturnTree
end ThreeEdges.Boundary
