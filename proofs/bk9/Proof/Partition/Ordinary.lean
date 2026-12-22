import Partition.Reference

/-! # A353 v2 VI §2. Ordinary holes lie on an unexcluded actual support -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {i j x y : V} {p q r : Position V} {Q R T : Finset V}

structure Ordinary (G : SimpleGraph V) [DecidableRel G.Adj] (q : Position V)
    (i x : V) (R : Finset V) : Prop where
  hole : Hole q.B q.H x
  label : ∃ z, q.left i = some (R,z)
  unique : Unique G (insert x q.B) (insert x R)
  small : cost G (insert x q.B) ≤ cost G q.B + 4

theorem Ready.ordinary (g : Ready G q) (hole : Hole q.B q.H x)
    (uniq : Unique G (insert x q.B) Q)
    (small : cost G (insert x q.B) ≤ cost G q.B + 4) :
    ∃ i, Ordinary G q i x (Q.erase x) := by
  have xq := five_mem g.primary.left uniq.sub uniq.five
  have sub : Q.erase x ⊆ q.B := fun _ hv =>
    (mem_insert.mp (uniq.sub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
  have u : Unique G (insert x q.B) (insert x (Q.erase x)) := by rwa [insert_erase xq]
  obtain ⟨i,z,lab⟩ := g.left_complete _ _
    ⟨hole,g.small x hole,sub,u,Or.inl small⟩
  exact ⟨i,hole,⟨z,lab⟩,u,small⟩

theorem Ready.ordinary_four (g : Ready G q) (m : Reverse.Minimum G)
    (hole : Hole q.B q.H x) (four : degIn G q.B x = 4) :
    ∃ i R, Ordinary G q i x R := by
  obtain ⟨Q,u,small⟩ := g.primary.four_ordinary hole (m.degree_le x) four
  obtain ⟨i,ord⟩ := g.ordinary hole u small
  exact ⟨i,Q.erase x,ord⟩

theorem Ordinary.record (a : Ordinary G q i x R) (g : Good G q) : Recorded G q.B R x := by
  obtain ⟨z,lab⟩ := a.label
  have old := g.left.label _ _ _ lab
  refine ⟨old.sub,old.four,?_,g.small _ a.hole⟩
  exact fun _ hv => a.unique.five.isClique (mem_insert_self _ _) (mem_insert_of_mem hv)
    (fun e => a.hole.1 (e.symm ▸ old.sub hv))

theorem Ordinary.release (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (g : Good G q) (yr : y ∈ R) (ok : Permitted G (insert x R) y) :
    ∃ r, Move G q r ∧ r.B = (insert x q.B).erase y ∧ r.H = q.H ∧
      r.left i = some ((insert x R).erase y,y) := by
  have yq := (a.record g).sub yr
  have ym : y ∈ insert x R := mem_insert_of_mem yr
  have localStep : Local G q {q with B := (insert x q.B).erase y,left := revise q.left x y} :=
    .release x y a.hole yq a.unique.no (a.unique.release ym)
      (g.primary.ordinary_exchange a.hole a.unique a.small ym).1
      (fun A sub five => (a.unique.only _ sub five).symm ▸ ok)
  obtain ⟨r,reg⟩ := (localStep.good m g).register m
  obtain ⟨z,lab⟩ := a.label
  refine ⟨r,.inl ⟨_,.inl localStep,reg⟩,reg.1.symm,reg.2.1.symm,reg.2.2.2.1.keep i _ _ ?_⟩
  simp [revise,lab,yr]

theorem permission_in (m : Reverse.Minimum G) (q : G.IsNClique 5 Q) (sub : T ⊆ Q)
    (size : 2 ≤ T.card) : ∃ y ∈ T, Permitted G Q y := by
  by_contra! bad
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp size
  exact ne (permission_unique m q (sub hu) (sub hv) (bad _ hu) (bad _ hv))

theorem Ordinary.actual_mem (a : Ordinary G q i x R) (m : Reverse.Minimum G)
    (g : Good G q) : x ∈ actual G q i := by
  have label := a.record g
  obtain ⟨y,yr,ok⟩ := permission_in m a.unique.five (subset_insert _ _)
    (by rw [label.four.card_eq]; decide)
  obtain ⟨r,step,_,_,lab⟩ := a.release m g yr ok
  exact actual_in (.single step) lab (mem_erase.mpr ⟨(label.record _ yr).ne,mem_insert_self _ _⟩)

theorem Ordinary.reference (a : Ordinary G q i x R) (m : Reverse.Minimum G) (b : Best G p q) :
    x ∈ actual G p i ∧ ¬ Excluded G p i ∧ R ⊆ actual G p i := by
  have g := b.stable m
  have mem := a.actual_mem m g.toGood
  obtain ⟨z,lab⟩ := a.label
  rw [b.first.toStable.actual_eq b.path,b.first.toStable.excluded_eq b.path]
  exact ⟨mem,g.active_at_hole m mem a.hole,actual_in .refl lab⟩

end BK9.V3.Partition
