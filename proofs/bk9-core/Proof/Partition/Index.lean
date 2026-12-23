import Partition.Excluded

/-! # A353 v2 VI §1. Excluded indices and the special rows -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i j x w s t : V} {p q r : Position V} {R : Finset V}

/-- A case-two pair seen from its six side, somewhere in the orbit. -/
def AtSix (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i j : V) : Prop :=
  ∃ q, ReflTransGen (Move G) p q ∧ ∃ x w s R z,
    CaseTwo G q i x w s R ∧ q.right j = some (anchors G q.H x,z)

/-- A permanent mark or an observed pair of the second type, in either orientation. -/
def Excluded (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i : V) : Prop :=
  ∃ j, (i,j) ∈ p.marks ∨ AtSix G p i j ∨ AtSix G p.flip j i

def Special (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (i t : V) : Prop :=
  ∃ q, ReflTransGen (Move G) p q ∧ ∃ x w s R,
    CaseTwo G q i x w s R ∧ (¬ ∃ j z, q.right j = some (anchors G q.H x,z)) ∧
      t ∈ insert x (anchors G q.H x) ∩ insert s (insert w R)

theorem Stable.actual_eq (g : Stable G p) (walk : ReflTransGen (Move G) p q) (i : V) :
    actual G p i = actual G q i := by
  ext x
  simp only [mem_actual]
  constructor
  · rintro ⟨r,up,rest⟩; exact ⟨r,(g.terminal _ walk).trans up,rest⟩
  rintro ⟨r,up,rest⟩; exact ⟨r,walk.trans up,rest⟩

theorem AtSix.prepend (a : AtSix G q i j) (walk : ReflTransGen (Move G) p q) :
    AtSix G p i j := by
  obtain ⟨r,up,rest⟩ := a
  exact ⟨r,walk.trans up,rest⟩

theorem Stable.excluded_eq (g : Stable G p) (walk : ReflTransGen (Move G) p q) :
    Excluded G p i ↔ Excluded G q i := by
  have back := g.terminal _ walk
  unfold Excluded
  rw [g.terminal.marks walk]
  exact exists_congr fun _ => or_congr Iff.rfl (or_congr
    ⟨fun a => a.prepend back,fun a => a.prepend walk⟩
    ⟨fun a => a.prepend (walk_flip back),fun a => a.prepend (walk_flip walk)⟩)

theorem Excluded.locked (e : Excluded G p i) (m : Reverse.Minimum G) (g : Stable G p) :
    ∃ j A K, Locked G p i j A K := by
  obtain ⟨j,mark | six | other⟩ := e
  · obtain ⟨A,K,l,_⟩ := g.marked i j mark
    exact ⟨j,A,K,l⟩
  · obtain ⟨q,walk,x,w,s,R,z,c,lab⟩ := six
    have h := g.reached m walk
    exact ⟨j,_,_,(c.locked m h.toGood lab).recurrent m h.toReady (g.terminal _ walk) walk⟩
  obtain ⟨q,walk,x,w,s,R,z,c,lab⟩ := other
  have h := g.flip.reached m walk
  have l := (c.locked m h.toGood lab).recurrent m h.toReady (g.flip.terminal _ walk) walk
  exact ⟨j,_,_,by simpa using l.flip⟩

theorem Stable.active_at_hole (g : Stable G p) (m : Reverse.Minimum G)
    (mem : x ∈ actual G p i) (hole : Hole p.B p.H x) : ¬ Excluded G p i := by
  intro e
  obtain ⟨j,A,K,l⟩ := e.locked m g
  obtain ⟨R,z,lab,_⟩ := l.first
  have hit := g.terminal.actual_support m g.toReady .refl lab mem
  exact l.no_hole g.toGood lab hole (hit.resolve_left (fun h => hole.1 ((g.left.label _ _ _ lab).sub h)))

theorem Special.data (sp : Special G p i t) (m : Reverse.Minimum G) (g : Stable G p) :
    (∃ A, Triangle G A (actual G p i) ∧ t ∈ A ∩ actual G p i) ∧
      ∀ j, t ∉ actual G p.flip j := by
  obtain ⟨q,up,x,w,s,R,c,miss,mem⟩ := sp
  have h := g.reached m up
  constructor
  · rw [g.actual_eq up,c.actual_eq m h]
    exact ⟨_,c.triangle m h.toGood,mem⟩
  intro j
  rw [g.flip.actual_eq (walk_flip up)]
  exact c.no_opposite m h miss mem j

end BK9.V3.Partition
