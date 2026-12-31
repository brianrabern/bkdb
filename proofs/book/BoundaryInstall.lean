import BoundaryFace

/-! # Install the free arrivals without disturbing earlier feeders -/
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

omit [DecidableEq V] in
theorem same_ports (p : ListCol G P (palette G H f))
    (eq : ∀ v ∈ ports G H P, d v = f v) : ListCol G P (palette G H d) := by
  obtain ⟨g,r,s⟩ := p
  refine ⟨g,fun v i => ?_,s⟩
  have h : (anchors G H v).image d = (anchors G H v).image f := by
    apply image_congr
    intro y j
    exact eq y (mem_filter.mpr ⟨(mem_anchors.mp j).1,
      degIn_pos_iff.mpr ⟨v,i,(mem_anchors.mp j).2.symm⟩⟩)
  unfold palette
  rw [h]
  exact r _ i

/-- A private high triangle at P has no other outside component.
At least two of its links enter C. -/
structure Supplies (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V)
    (C : Finset (Finset V)) (T : Finset V) : Prop where
  outer : Outer G S P
  face : Face G (hi G S) T
  portsAt : T ⊆ ports G (hi G S) P
  privateAt : ∀ Q, Outer G S Q → ∀ v ∈ T, v ∈ ports G (hi G S) Q → P = Q
  majority : 2 ≤ (T ∩ entering G S C).card

theorem install {ι : Type} (tri : ∀ v ∈ Hh, degIn G Hh v = 2)
    (deg : ∀ v ∈ S, degIn G S v ≤ 5) (pair : TwoPieces G S)
    (start : FourOn G Hh c) (ok : ∀ P, Outer G S P → ListCol G P (palette G Hh c))
    {A : ι → Finset (Finset V)} {F T : ι → Finset V}
    (own : Injective F) (send : ∀ i, Supplies G S (F i) (A i) (T i)) (B : Finset ι) :
    ∃ f, ∃ W : Finset V, FourOn G Hh f ∧
      (∀ y ∈ W, ∃ i ∈ B, y ∈ T i) ∧
      (∀ i ∈ B, ∃ y ∈ entering G S (A i), y ∈ W) ∧
      ∀ Q, Outer G S Q → ∀ d, FourOn G Hh d →
        (∀ v ∈ ports G Hh Q, v ∉ W → d v = f v) → ListCol G Q (palette G Hh d) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨c,∅,start,by simp,by simp,fun Q q _ _ h =>
      same_ports (ok _ q) (fun v i => h v i (notMem_empty _))⟩
  | @insert i B new ih =>
    obtain ⟨g,W,r,used,met,keep⟩ := ih
    have t := send i
    have p := t.outer.1
    have cap (v) (j : v ∈ T i) : degIn G (F i) v ≤ 2 := by
      obtain ⟨D,e⟩ := pair.at_port p (t.portsAt j)
      have := e.budget deg tri
      have := (mem_filter.mp e.other).2
      omega
    obtain ⟨f,col,off,x,m,move⟩ := face_switch (low_piece p) t.face cap
      inter_subset_left t.majority r (keep _ t.outer g r (fun _ _ _ => rfl))
    obtain ⟨l,k⟩ := mem_inter.mp m
    refine ⟨f,insert x W,col,?_,?_,?_⟩
    · intro y h
      rcases mem_insert.mp h with e|e
      · exact ⟨i,mem_insert_self ..,e.symm ▸ l⟩
      obtain ⟨j,a,b⟩ := used _ e
      exact ⟨j,mem_insert_of_mem a,b⟩
    · intro j h
      rcases mem_insert.mp h with e|e
      · subst j; exact ⟨x,k,mem_insert_self ..⟩
      obtain ⟨y,a,b⟩ := met _ e
      exact ⟨y,a,mem_insert_of_mem b⟩
    intro Q q d s fixed
    by_cases e : F i = Q
    · subst Q
      have clear (v) (a : v ∈ ports G Hh (F i)) : v ∉ W := by
        intro b
        obtain ⟨j,u,w⟩ := used v b
        exact new ((own ((send j).privateAt _ t.outer _ w a)) ▸ u)
      have same (v) (a : v ∈ ports G Hh (F i)) (n : v ≠ x) : d v = f v :=
        fixed v a (by simp [n,clear v a])
      have good : FourOn G Hh (update f x (d x)) := by
        apply repaint col (s.bound _ (t.face.sub l))
        intro v a b
        rw [← same v (t.portsAt (t.face.closed _ l _ a b)) b.ne.symm]
        exact (s.valid _ (t.face.sub l) _ a b).symm
      apply same_ports (move _ good (fun _ n => update_of_ne n ..))
      intro v a
      by_cases n : v = x
      · subst v; simp
      rw [update_of_ne n,← same v a n]
    apply keep _ q d s
    intro v a n
    have h : v ∉ T i := fun b => e (t.privateAt _ q v b a)
    exact (fixed v a (fun j => (mem_insert.mp j).elim
      (fun eq => h (eq.symm ▸ l)) n)).trans (off v h)

end ReturnTree
end ThreeEdges.Boundary
