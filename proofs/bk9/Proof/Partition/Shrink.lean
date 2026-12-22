import Partition.TipComparison

/-! # A353 v2 V §3. The two-tip registration and strict shrink as state transitions -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {P B H Q : Finset V} {a b u x i z : V} {K : Book V} {p q : Position V}

theorem TwoTips.strict (d : TwoTips G P x a b) (m : Reverse.Minimum G) (hu : u ∈ P) :
    support G (insert a (P.erase u)) ⊂ support G P := by
  rw [d.old_support m,d.new_support m hu]
  have sub : insert a (insert x P) ⊆ insert x P ∪ {a,b} :=
    insert_subset (by simp) subset_union_left
  refine ⟨sub,fun inc => ?_⟩
  have mem : b ∈ insert a (insert x P) := inc (show b ∈ insert x P ∪ {a,b} by simp)
  exact d.display.out.2 ((mem_insert.mp mem).resolve_left d.display.ne.symm)

omit [Fintype V] [DecidableRel G.Adj] in
theorem Well.overwrite (w : Well G B K)
    (label : Recorded G H Q x)
    (keep : ∀ j A t, K j = some (A,t) → i ≠ j → A ⊆ H ∧ Disjoint Q A) :
    Well G H (Function.update K i (some (Q,x))) := by
  have rest : Well G H (Function.update K i none) := by
    apply (w.remove i).retain
    intro j A t mem
    by_cases eq : j = i
    · simp [eq] at mem
    rw [Function.update_of_ne eq] at mem
    exact (keep j A t mem (Ne.symm eq)).1
  rw [← Function.update_idem (f := K) (a := i) (v := none)]
  apply rest.add i label
  intro j A t mem
  by_cases eq : j = i
  · simp [eq] at mem
  rw [Function.update_of_ne eq] at mem
  exact (keep j A t mem (Ne.symm eq)).2

omit [Fintype V] [DecidableRel G.Adj] in
theorem TwoTips.replace (d : TwoTips G P x a b) (small : ¬ Large G x)
    (well : Well G B K) (old : K i = some (P,z)) (hu : u ∈ P)
    (fresh : a ∉ B) :
    Well G (receive B u a b) (Function.update K i (some (insert a (P.erase u),x))) := by
  have label := well.label _ _ _ old
  have sub : insert a (P.erase u) ⊆ receive B u a b :=
    insert_subset_insert a ((erase_subset_erase _ label.sub).trans (subset_insert _ _))
  have four : G.IsNClique 4 (insert a (P.erase u)) :=
    (d.four.erase_of_mem hu).insert (fun _ hv => d.left _ (mem_erase.mp hv).2)
  have hit : Completes G (insert a (P.erase u)) x := by
    intro v hv
    rcases mem_insert.mp hv with rfl | vp
    · exact d.ax.symm
    exact d.xp _ (mem_erase.mp vp).2
  apply well.overwrite (i := i) ⟨sub,four,hit,small⟩
  intro j A t mem ne
  have sep := well.apart _ _ _ _ _ _ old mem ne
  have inc := (well.label _ _ _ mem).sub
  refine ⟨?_,disjoint_insert_left.mpr ⟨fun h => fresh (inc h),sep.mono_left (erase_subset _ _)⟩⟩
  exact fun _ hv => mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
    ⟨fun eq => disjoint_left.mp sep hu (eq ▸ hv),inc hv⟩))

def Position.shrink (p : Position V) (P : Finset V) (x a b u i : V) : Position V :=
  { p with
    B := insert u (p.B \ {a,b})
    H := receive p.H u a b
    right := Function.update p.right i (some (insert a (P.erase u),x)) }

structure Candidate (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) (x a b : V) :
    Prop where
  high : High G p.B x
  fill : Filled p.B p.H
  off : Off p.left x
  small : ¬ Large G x
  tips : TwoTips G (anchors G p.H x) x a b

/-- Registration is allowed even when a tip is on a label. The actual
replacement uses an installed index and requires both tips off labels. -/
inductive Shrink (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) :
    Position V → Prop where
  | register {x a b i : V} {K : Book V}
      (c : Candidate G p x a b) (reg : Install p.right (anchors G p.H x) x i K) :
      Shrink G p {p with right := K}
  | change {x a b i u z : V}
      (c : Candidate G p x a b) (old : p.right i = some (anchors G p.H x,z))
      (ha : Off p.left a) (hb : Off p.left b) (hu : u ∈ anchors G p.H x)
      (safe : ∀ v ∈ Tips.exterior (insert x (anchors G p.H x)) a b,
        G.Adj x v → ¬ G.Adj u v) :
      Shrink G p (p.shrink (anchors G p.H x) x a b u i)

theorem Shrink.ready (step : Shrink G p q) (m : Reverse.Minimum G) (h : Ready G p) :
    Ready G q := by
  cases step with
  | register c reg =>
    exact Filled.ready c.fill h.primary h.left
      (c.high.install m h.primary c.small h.right reg)
  | @change x a b i u z c old ha hb hu safe =>
    obtain ⟨J,W,w,hx,dJ,high⟩ := c.high
    obtain ⟨result,aw,_,_,_⟩ := w.compare_tips h.primary c.fill m hx high c.tips hu safe
    refine Filled.ready c.fill.send_tips result.primary ?_
      (c.tips.replace c.small h.right old hu (disjoint_left.mp h.primary.disj (w.sub aw)))
    apply h.left.retain
    intro j A t mem v hv
    have ne : v ≠ a := fun e => ha j A t mem (e ▸ hv)
    have ne' : v ≠ b := fun e => hb j A t mem (e ▸ hv)
    exact mem_insert_of_mem (mem_sdiff.mpr
      ⟨(h.left.label _ _ _ mem).sub hv,by simp [ne,ne']⟩)

theorem Candidate.can_register (c : Candidate G p x a b) (h : Good G p) :
    ∃ i K, Install p.right (anchors G p.H x) x i K ∧ Shrink G p {p with right := K} := by
  obtain ⟨i,K,reg⟩ := h.right.install (Q := anchors G p.H x)
    (disjoint_left.mp h.primary.disj c.high.mem)
  exact ⟨i,K,reg,.register c reg⟩

theorem Candidate.can_shrink (c : Candidate G p x a b) (m : Reverse.Minimum G)
    (old : p.right i = some (anchors G p.H x,z)) (ha : Off p.left a) (hb : Off p.left b) :
    ∃ u ∈ anchors G p.H x, Shrink G p (p.shrink (anchors G p.H x) x a b u i) ∧
      support G (insert a ((anchors G p.H x).erase u)) ⊂ support G (anchors G p.H x) := by
  obtain ⟨u,hu,safe⟩ := c.tips.choose m
  exact ⟨u,hu,.change c old ha hb hu safe,c.tips.strict m hu⟩

end BK9.V3.Partition
