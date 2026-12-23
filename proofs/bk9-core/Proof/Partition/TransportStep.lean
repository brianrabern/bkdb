import Partition.DeletionSquare

/-! # A353 v2 VII §2. Each of the four wider rules survives an opposite step -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r s : Position V} {x y u v i : V} {R : Finset V}

namespace Wide

theorem keeps_protected (a : Wide G p q x u r) (b : Wide G p.flip q.flip y v s.flip)
    (m : Reverse.Minimum G) (old : Protected G q.flip.flip i y R) :
    Protected G r.flip.flip i y R := by
  rw [Position.flip_flip] at old ⊢
  obtain ⟨z,lab⟩ := old.labelled
  have away := a.avoids b m
  exact ⟨(a.target m).filled,a.high m old.high away.2.1,
    ⟨z,a.keeps_label m lab old.xr away.1⟩,old.xr⟩

theorem after (a : Wide G p q x u r) (b : Wide G p.flip q.flip y v s.flip)
    (m : Reverse.Minimum G) : Wide G p.flip r.flip y v (r.flip.turn y v) := by
  have own : y ∈ r.B := by
    rw [a.left]
    exact mem_erase.mpr ⟨(a.avoids b m).2.1,mem_insert_of_mem (b.effect m).own⟩
  have same : anchors G r.flip.B y = anchors G q.flip.B y := a.unchanged b m
  have hit : v ∈ anchors G r.flip.B y := by rw [same]; exact (b.effect m).hit
  refine ⟨(a.target m).flip,?_,rfl⟩
  cases b.use with
  | ordinary d _ o =>
    exact .ordinary ⟨own,d.small,a.keeps_off m d.own d.off,a.saves_after b m⟩ hit
      (o.reached a.source.toChosen.flip (restricted_flip (a.transport m).1))
  | large c xx =>
    exact .large c xx own (a.saves_after b m) hit
  | paired active only one =>
    exact .paired (a.keeps_protected b m active) only (same.symm ▸ one)
  | @two i z R c =>
    have eq : anchors G r.flip.flip.H y = anchors G q.flip.flip.H y := same
    exact .two (i := i) (z := z) (R := R) ⟨a.keeps_protected b m c.active,by
      rw [eq]; exact c.double⟩

theorem apart (a : Wide G p q x u r) (b : Wide G p.flip q.flip y v s.flip)
    (m : Reverse.Minimum G) :
    ∀ j ∈ ({x,u} : Finset V), ∀ k ∈ ({y,v} : Finset V), j ≠ k ∧ ¬ G.Adj j k := by
  have a' : Wide G p.flip.flip q.flip.flip x u r.flip.flip := by simpa
  obtain ⟨_,yu,xy,uy⟩ := a.avoids b m
  obtain ⟨_,xv,_,vx⟩ := b.avoids a' m
  have dis := (a.source.stable m).primary.disj
  have xh := (a.effect m).own
  have yb : y ∈ q.B := (b.effect m).own
  have ub := (mem_anchors.mp (a.effect m).hit).1
  have vh : v ∈ q.H := (mem_anchors.mp (b.effect m).hit).1
  have uv : ¬ G.Adj u v := by
    have uh : u ∈ r.H := by rw [a.right]; exact mem_insert_self _ _
    have off : u ∉ anchors G r.H y := by
      rw [a.unchanged b m]
      exact fun h => disjoint_left.mp dis ub (mem_anchors.mp h).1
    exact fun e => (a.after b m).no_exit m uh off e.symm
  intro j hj k hk
  simp only [mem_insert,mem_singleton] at hj hk
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · exact ⟨fun e => disjoint_left.mp dis yb (e ▸ xh),xy⟩
  · exact ⟨xv,fun e => vx e.symm⟩
  · exact ⟨yu.symm,uy⟩
  · exact ⟨fun e => disjoint_left.mp dis ub (e.symm ▸ vh),uv⟩

end Wide
end BK9.V3.Partition
