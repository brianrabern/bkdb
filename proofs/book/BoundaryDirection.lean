import BoundaryOre

/-! # A cancelled double contact cannot be on a directed circuit -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

structure Passage (G : SimpleGraph V) [DecidableRel G.Adj] (S D P : Finset V) (x : V) : Prop where
  left : Component G (lo G S) D
  right : Component G (lo G S) P
  ne : D ≠ P
  port : x ∈ ports G (hi G S) D
  other : x ∈ ports G (hi G S) P
  cover : ∀ v ∈ lo G S, G.Adj x v → v ∈ D ∨ v ∈ P

theorem Passage.rev (e : Passage G S D P x) : Passage G S P D x :=
  ⟨e.right,e.left,e.ne.symm,e.other,e.port,fun _ i h => (e.cover _ i h).symm⟩

def StepTo (G : SimpleGraph V) [DecidableRel G.Adj] (S D P : Finset V) : Prop :=
  ∃ x, Passage G S D P x ∧ Responsive G P x

abbrev CanReach (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  Relation.ReflTransGen (StepTo G S)

theorem Passage.forward (e : Passage G S D P x) (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2)
    (t : Trace G S L y D) (b : Responsive G P x)
    (start : x = y ∨ (Component G Ll L ∧ L ≠ D ∧ L ≠ P)) : Trace G S L y P := by
  have h := (mem_filter.mp e.port).1
  refine .step t e.right h ?_ ?_ b
  · rcases start with k|⟨d,i,j⟩
    · exact .inl k
    right
    rintro ⟨v,m,a⟩
    rcases e.cover v (d.sub m) a.symm with n|n
    · exact i (d.unique e.left m n)
    exact j (d.unique e.right m n)
  apply le_trans _ (two x h)
  apply card_le_card
  intro v m
  obtain ⟨i,a⟩ := mem_anchors.mp m
  obtain ⟨b,l⟩ := mem_sdiff.mp i
  exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨b,fun u => l (mem_union.mpr (e.cover v u a))⟩,a⟩

theorem Passage.reverse_response (e : Passage G S D P x) (crit : CriticalOn G S)
    (two : ∀ v ∈ Hh, degIn G Hh v ≤ 2) (b : Responsive G P x)
    (path : CanReach G S P D) : Responsive G D x := by
  by_contra no
  have a : Base G S D := ⟨crit,e.left.sub,e.left.nonempty,two⟩
  have walk (U) (p : CanReach G S P U) : D ≠ U ∧ Trace G S D x U := by
    induction p with
    | refl => exact ⟨e.ne,e.forward two .start b (.inl rfl)⟩
    | @tail A B _ h t =>
      obtain ⟨v,f,r⟩ := h
      have n : D ≠ B := by
        rintro rfl
        have k : v ≠ x := by rintro rfl; exact no r
        have back : Back G S D v x := by
          intro u i g
          rcases f.cover u i g with l|l
          · exact ⟨_,t.2,l⟩
          exact ⟨_,.start,l⟩
        exact no (a.transfer (mem_filter.mp f.other).1 (mem_filter.mp e.port).1
          (back.via e.left f.other k) r).1
      exact ⟨n,f.forward two t.2 r (.inr ⟨e.left,t.1,n⟩)⟩
  exact (walk D path).1 rfl

theorem Passage.budget (e : Passage G S D P x) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) : degIn G D x + degIn G P x ≤ 3 := by
  have i := (mem_filter.mp e.port).1
  have h : Disjoint D P := Finset.disjoint_left.mpr fun _ l m => e.ne (e.left.unique e.right l m)
  rw [← degIn_union h]
  have k := degIn_mono (G := G) (union_subset e.left.sub e.right.sub) x
  have t := part (G := G) (S := S) x
  have l := deg x (mem_sdiff.mp i).1
  rw [tri x i] at t
  omega

theorem Passage.asymmetric (e : Passage G S D P x) (deg : ∀ v ∈ S, degIn G S v ≤ 5)
    (tri : ∀ v ∈ Hh, degIn G Hh v = 2) (no : ¬Responsive G D x) :
    OddBridge G D x ∧ degIn G P x = 1 ∧ Responsive G P x := by
  have a := (mem_filter.mp e.port).2
  have b := (mem_filter.mp e.other).2
  have c := e.budget deg tri
  have odd := zero_link e.left.conn a (by omega) no
  have count : degIn G D x = 2 := by
    obtain ⟨i,j,n,k,_⟩ := odd
    unfold degIn; rw [k,card_pair n]
  refine ⟨odd,by omega,?_⟩
  by_contra t
  obtain ⟨i,j,n,k,_⟩ := zero_link e.right.conn b (by omega) t
  unfold degIn at c count
  rw [k,card_pair n] at c
  omega

end ThreeEdges.Boundary
