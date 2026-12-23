import ProtectedTerminal

/-! # Disjoint displays at all the protected highs of one witness -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T U Z : Finset V} {P : Finset (Finset V)} {x y u v : V}

/-- A terminal support includes both tips and the low triangle. -/
abbrev display (T : Finset V) (x y : V) := insert x (insert y T)

/-- Index each display by its first tip. This tip also names the mark after
identification. -/
structure TerminalFamily (G : SimpleGraph V) [DecidableRel G.Adj] (S Z : Finset V)
    (triangle : V → Finset V) (mate : V → V) : Prop where
  terminal : ∀ x ∈ Z, LowTriangle G S (triangle x) x (mate x)
  disjoint : ∀ x ∈ Z, ∀ u ∈ Z, x ≠ u →
    Disjoint (display (triangle x) x (mate x)) (display (triangle u) u (mate u))

namespace HighLabels

noncomputable def protectedSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finset (Finset V)) := by
  classical
  exact S.filter fun x => degIn G S x = 5 ∧ ∃ Q ∈ P, x ∈ Q

theorem mem_protected : x ∈ protectedSet G S P ↔ HighAt G S x ∧ ∃ Q ∈ P, x ∈ Q := by
  classical
  simp only [protectedSet,mem_filter,HighAt,and_assoc]

variable (lab : HighLabels G S P)
include lab

theorem terminal (l : LowSplitOn G S) (hx : x ∈ protectedSet G S P) :
    ∃ T y, insert x T ∈ P ∧ HighAt G S y ∧ LowTriangle G S T x y := by
  obtain ⟨hi,Q,hq,xq⟩ := mem_protected.mp hx
  obtain ⟨sub,size,cl⟩ := lab.fours _ hq
  obtain ⟨y,hy,d⟩ := l.terminal_of_four Q sub size cl x xq hi
  exact ⟨_,_,by rwa [insert_erase xq],hy,d⟩

theorem mate_outside (d : LowTriangle G S T x y) (hx : insert x T ∈ P)
    (cap : degIn G S y ≤ 5) : ∀ Q ∈ P, y ∉ Q := by
  intro Q hq yq
  obtain ⟨sub,size,cl⟩ := lab.fours _ hq
  have eq := d.swap.four_tip sub size cl yq cap
  have diff : insert x T ≠ Q := fun same => d.swap.x_not (same.symm ▸ yq)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by rw [d.size]; decide)
  exact Finset.disjoint_left.mp (lab.disjoint _ hx _ hq diff)
    (mem_insert_of_mem hw) (eq.symm ▸ mem_insert_of_mem hw)

theorem displays_disjoint (d : LowTriangle G S T x y) (e : LowTriangle G S U u v)
    (hx : insert x T ∈ P) (hu : insert u U ∈ P)
    (dx : HighAt G S x) (du : HighAt G S u) (ne : x ≠ u)
    (cap : ∀ w ∈ S, degIn G S w ≤ 5) :
    Disjoint (display T x y) (display U u v) := by
  have distinct : insert x T ≠ insert u U := by
    intro eq
    obtain ⟨a,_,_,only⟩ := lab.single _ hx
    exact ne ((only _ (mem_insert_self ..) dx).trans
      (only _ (eq.symm ▸ mem_insert_self ..) du).symm)
  have dis := lab.disjoint _ hx _ hu distinct
  have yout := lab.mate_outside d hx (cap _ d.hy) _ hu
  have vout := lab.mate_outside e hu (cap _ e.hy) _ hx
  have yv : y ≠ v := by
    intro eq
    subst v
    exact ne (d.swap.unique_display e.swap (cap _ d.hy)).2
  rw [display,display,insert_comm x,insert_comm u]
  exact disjoint_insert_left.mpr ⟨by simp [yv,yout],disjoint_insert_right.mpr ⟨vout,dis⟩⟩

theorem family (l : LowSplitOn G S) (cap : ∀ w ∈ S, degIn G S w ≤ 5) :
    ∃ triangle mate, TerminalFamily G S (protectedSet G S P) triangle mate ∧
      (∀ x ∈ protectedSet G S P, insert x (triangle x) ∈ P ∧ HighAt G S (mate x) ∧
        ∀ Q ∈ P, mate x ∉ Q) ∧
      ∀ Q ∈ P, ∃ x ∈ protectedSet G S P, Q = insert x (triangle x) := by
  classical
  have pick (x : V) : ∃ T y, x ∈ protectedSet G S P →
      insert x T ∈ P ∧ HighAt G S y ∧ LowTriangle G S T x y := by
    by_cases hx : x ∈ protectedSet G S P
    · obtain ⟨T,y,hy⟩ := lab.terminal l hx
      exact ⟨T,y,fun _ => hy⟩
    · exact ⟨∅,x,fun h => (hx h).elim⟩
  choose triangle mate good using pick
  refine ⟨triangle,mate,⟨fun x hx => (good x hx).2.2,?_⟩,?_,?_⟩
  · intro x hx u hu ne
    exact lab.displays_disjoint (good _ hx).2.2 (good _ hu).2.2 (good _ hx).1 (good _ hu).1
      (mem_protected.mp hx).1 (mem_protected.mp hu).1 ne cap
  · intro x hx
    obtain ⟨p,hi,d⟩ := good x hx
    exact ⟨p,hi,lab.mate_outside d p hi.2.le⟩
  · intro Q hq
    obtain ⟨x,xq,dx,_⟩ := lab.single _ hq
    have hx := mem_protected.mpr (show HighAt G S x ∧ ∃ R ∈ P, x ∈ R from ⟨dx,Q,hq,xq⟩)
    refine ⟨x,hx,?_⟩
    by_contra ne
    exact Finset.disjoint_left.mp (lab.disjoint _ hq _ (good _ hx).1 ne) xq (mem_insert_self ..)

end HighLabels
end BK9.V3
