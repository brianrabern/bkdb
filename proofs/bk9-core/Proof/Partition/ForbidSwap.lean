import Partition.ForbidExtra

/-! # A353 v2 V §4. Tracing a forbidden four backwards across exchanges -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K R : Finset V} {i j t z x w : V}
  {F L : Book V} {p q : Position V}

/-- A forbidden four created by replacing t with w already had to be
another such four. Indeed t has to enter the permanent opposite label,
so w was on that label before the exchange. -/
theorem swap_backward (m : Reverse.Minimum G) (h : Good G p) (g : Good G q)
    (a : Triangle G A K) (before : SixAt G p.right j K) (after : SixAt G q.right j K)
    (wb : w ∈ p.H) (left : q.left = revise p.left w x) (right : q.right = revise p.right x w)
    (present : Occurs q.left A K) : Occurs p.left A K := by
  obtain ⟨i,t,z,ht,mem⟩ := present
  have eq := a.record m ht g mem
  have seat := a.has_seat after g mem
  rw [left] at mem
  rcases revised_source mem with old | ⟨U,u,old,xu,change,zx⟩
  · exact ⟨i,t,z,ht,old⟩
  subst z
  subst x
  have oldLabel := h.left.label _ _ _ old
  obtain ⟨P,v,lab,_⟩ := after.data
  have tp := after.contains g.right g.primary.right lab seat (mem_inter.mp ht).2
  rw [right] at lab
  have wk : w ∈ K := by
    rcases revised_source lab with same | ⟨D,d,prior,wd,_⟩
    · exact (disjoint_left.mp h.primary.disj (oldLabel.sub xu)
        ((h.right.label _ _ _ same).sub tp)).elim
    have key := before.eq prior
    have inside : w ∈ support G D := Or.inl wd
    rwa [key] at inside
  have full : A = insert w U := by
    rw [← insert_erase (mem_inter.mp ht).1,change,insert_erase (mem_insert_of_mem xu)]
  have out : w ∉ U := fun hit => disjoint_right.mp h.primary.disj wb (oldLabel.sub hit)
  refine ⟨i,w,u,mem_inter.mpr ⟨by rw [full]; simp,wk⟩,?_⟩
  rw [full,erase_insert out]
  exact old

theorem Exchange.backward_left (step : Exchange G p q) (m : Reverse.Minimum G)
    (h : Good G p) (g : Good G q)
    (a : Triangle G A K) (before : SixAt G p.right j K) (after : SixAt G q.right j K)
    (present : Occurs q.left A K) : Occurs p.left A K := by
  cases step with
  | @transfer k x w s R l N c d sr reg =>
    obtain ⟨i,t,z,ht,mem⟩ := present
    change Function.update p.left k none i = _ at mem
    by_cases same : i = k
    · simp [same] at mem
    exact ⟨i,t,z,ht,(Function.update_of_ne same _ _).symm.trans mem⟩
  | mark => exact present
  | single c only _ _ _ =>
    exact swap_backward m h g a before after (mem_anchors.mp (c.opposite h only.1)).1
      rfl rfl present
  | double c d _ =>
    exact swap_backward m h g a before after (mem_anchors.mp d.xr).1 rfl rfl present

theorem Exchange.backward_right (step : Exchange G p.flip q.flip) (m : Reverse.Minimum G)
    (h : Good G p) (g : Good G q)
    (a : Triangle G A K) (before : SixAt G p.right j K) (after : SixAt G q.right j K)
    (present : Occurs q.left A K) : Occurs p.left A K := by
  generalize hp : p.flip = l at step
  generalize hq : q.flip = r at step
  have first : Good G l := hp ▸ h.flip
  have last : Good G r := hq ▸ g.flip
  have old : SixAt G l.left j K := by rw [← hp]; exact before
  have new : SixAt G r.left j K := by rw [← hq]; exact after
  have occ : Occurs r.right A K := by rw [← hq]; exact present
  change Occurs p.flip.right A K
  rw [hp]
  cases step with
  | transfer c d sr reg =>
    obtain ⟨i,t,z,ht,mem⟩ := occ
    rcases reg.prior mem with prior | ⟨eq,_⟩
    · exact ⟨i,t,z,ht,prior⟩
    exact (a.not_double m ht d.diff d.sp d.xp eq).elim
  | mark c only one reg =>
    obtain ⟨i,t,z,ht,mem⟩ := occ
    rcases reg.prior mem with prior | ⟨eq,eq'⟩
    · exact ⟨i,t,z,ht,prior⟩
    obtain ⟨u,lab⟩ := c.labelled
    have hit := one.1
    rw [← eq] at hit
    have tk := a.only_completion m ht hit
    have fixed := old.label_eq first.left first.primary.left lab c.xr (tk.symm ▸ (mem_inter.mp ht).2)
    exact (only.not_six (first.left.label _ _ _ lab).four old.six fixed).elim
  | single c _ _ _ _ | double c _ _ =>
    exact swap_backward m first.flip last.flip a old new c.high.mem rfl rfl occ

end BK9.V3.Partition
