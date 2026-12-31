import LowComplement
import PairDegrees

/-! # An all-low shore of a separating pair is a clique -/
namespace ThreeEdges.LowShore
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]
  {T B A : Finset V} {i u : V}

/-- Restoring the edge or identifying the terminals makes an all-low
critical child. Brooks makes that child a five. -/
theorem low_child (crit : CriticalOn J T) (cap : ∀ v ∈ T, degIn J T v ≤ 5)
    (pair : PairShores J T A B i u) (low : B ⊆ lowPart J 4 T) :
    CliqueOn J B ∧ 2 ≤ degIn J B i ∧ 2 ≤ degIn J B u := by
  classical
  rcases pair.order crit with p|p
  · have q := p.ore_join crit
    have f := p.split_critical crit
    obtain ⟨_,_,_,_,a,b,_,_,d⟩ :=
      q.critical_degrees (p.edge_critical crit) f (cap _ p.hx) (cap _ p.hy)
    have cl := f.crit.clique_of_degIn_le (by decide) (by
      intro v h
      rcases mem_insert.mp h with rfl|l
      · exact d.le
      rw [← q.deg_split_interior l,(mem_filter.mp (low l)).2])
    exact ⟨fun x k y l n => (q.interior _ k _ l).mp
      (cl.1 (mem_insert_of_mem k) (mem_insert_of_mem l) n),a.ge,b.ge⟩
  have q := p.ore_join crit
  have f := p.edge_critical crit
  obtain ⟨_,_,a,b,_,_,c,d,_⟩ :=
    q.critical_degrees f (p.split_critical crit) (cap _ p.hx) (cap _ p.hy)
  have cl := f.crit.clique_of_degIn_le (by decide) (by
    intro v h
    by_cases e : v = i
    · rw [e,c]
    by_cases g : v = u
    · rw [g,d]
    have vb := (mem_insert.mp ((mem_insert.mp h).resolve_left e)).resolve_left g
    rw [← q.deg_edge_interior h e g,(mem_filter.mp (low vb)).2])
  have hit (v) (k : v ∈ B) : v ∈ insert i (insert u B) := mem_insert_of_mem (mem_insert_of_mem k)
  have shrink (v : V) (l : degIn J (insert i (insert u B)) v = 3) (n : ¬J.Adj v i)
      (m : ¬J.Adj v u) : 2 ≤ degIn J B v := by
    have same : anchors J (insert i (insert u B)) v ⊆ anchors J B v := by
      intro z t
      obtain ⟨h,e⟩ := mem_anchors.mp t
      exact mem_anchors.mpr ⟨(mem_insert.mp ((mem_insert.mp h).resolve_left
        (fun eq => n (eq ▸ e)))).resolve_left (fun eq => m (eq ▸ e)),e⟩
    exact le_trans (by omega : 2 ≤ degIn J (insert i (insert u B)) v) (card_le_card same)
  refine ⟨?_,shrink i a (by simp) q.missing,shrink u b (fun e => q.missing e.symm) (by simp)⟩
  intro x k y l n
  have e := (q.edge_child x (hit _ k) y (hit _ l)).mp (cl.1 (hit _ k) (hit _ l) n)
  exact e.resolve_right fun r => r.elim (fun t => pair.x_not (t.1 ▸ k))
    (fun t => pair.y_not (t.1 ▸ k))

#print axioms low_child
end ThreeEdges.LowShore
