import Partition.Forbidden

/-! # A353 v2 V §4. The extra registrations cannot restore any forbidden label -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A K R : Finset V} {i j t z x w : V}
  {p q : Position V}

theorem High.six_opposite (a : High G p.B x) (m : Reverse.Minimum G)
    (h : Good G p) (k : SixAt G p.right j K) (wp : w ∈ anchors G p.H x)
    (wk : w ∈ K) : support G (anchors G p.H x) = (K : Set V) := by
  obtain ⟨Q,z,old,eq⟩ := k.data
  have wq := k.contains h.right h.primary.right old (mem_anchors.mp wp).1 wk
  have label := h.right.label _ _ _ old
  have same := h.primary.opp_coincide m.degree_le a.mem (a.saves m h.primary)
    label.sub label.four wq (mem_anchors.mp wp).2
  rw [← same]
  exact eq

theorem High.exit_not_six (a : High G p.B x) (m : Reverse.Minimum G)
    (h : Good G p) (fill : Filled p.B p.H) (k : SixAt G p.right j K)
    (wp : w ∈ anchors G p.H x) (out : 0 < degIn G (p.H \ anchors G p.H x) w) :
    w ∉ K := by
  intro wk
  have eq := a.six_opposite m h k wp wk
  have four := a.four m h.primary
  obtain ⟨J,W,crit,hx,d,high⟩ := a
  have only : Sole G (anchors G p.H x) x :=
    ⟨fun _ hv => (mem_anchors.mp hv).2,
      fun _ hit => crit.exit_unique h.primary fill m hx high wp out hit⟩
  exact only.not_six four k.six eq

theorem Extra.backward (step : Extra G p q) (m : Reverse.Minimum G)
    (h : Good G p) (a : Triangle G A K) (k : SixAt G p.right j K)
    (present : Occurs q.left A K) : Occurs p.left A K := by
  obtain ⟨i,t,z,ht,mem⟩ := present
  refine ⟨i,t,z,ht,?_⟩
  cases step with
  | compare => exact mem
  | @exit x y j L fill high small off yp out reg =>
    rcases reg.prior mem with old | ⟨eq,rfl⟩
    · exact old
    have hit : Completes G (A.erase t) z := by
      rw [eq]
      exact fun _ hv => (mem_anchors.mp hv).2
    have yt := a.only_completion m ht hit
    exact (high.exit_not_six m h fill k yp out (yt.symm ▸ (mem_inter.mp ht).2)).elim
  | @three x y j L Q fill lab row hits dis reg =>
    rcases reg.prior mem with old | ⟨eq,rfl⟩
    · exact old
    subst Q
    have yt : y ≠ t := fun e => h.primary.left _ (insert_subset
      (e ▸ (mem_sdiff.mp row).1) lab.sub) (lab.four.insert (a.only m ht).1)
    have outside : y ∉ A := fun ya => (mem_sdiff.mp row).2 (mem_erase.mpr ⟨yt,ya⟩)
    have := a.no_three m ht outside
    omega

theorem Extra.other_book (step : Extra G p q) : q.right = p.right := by cases step <;> rfl

theorem Shrink.first_book (step : Shrink G p q) : q.left = p.left := by cases step <;> rfl

theorem Shrink.backward (step : Shrink G p q) (m : Reverse.Minimum G)
    (a : Triangle G A K) (present : Occurs q.right A K) : Occurs p.right A K := by
  obtain ⟨i,t,z,ht,mem⟩ := present
  refine ⟨i,t,z,ht,?_⟩
  cases step with
  | register c reg =>
    rcases reg.prior mem with old | ⟨eq,_⟩
    · exact old
    exact (a.not_double m ht c.tips.display.ne c.tips.left c.tips.right eq).elim
  | @change x u b j y v c old _ _ hy _ =>
    by_cases eq : i = j
    · subst j
      let P := anchors G p.H x
      have hit : Completes G (insert u (P.erase y)) x := by
        intro r hr
        rcases mem_insert.mp hr with rfl | rp
        · exact c.tips.ax.symm
        exact c.tips.xp _ (mem_erase.mp rp).2
      have other : Completes G (insert u (P.erase y)) y := by
        intro r hr
        rcases mem_insert.mp hr with rfl | rp
        · exact (c.tips.left _ hy).symm
        exact c.tips.four.isClique hy (mem_erase.mp rp).2 (mem_erase.mp rp).1.symm
      change Function.update _ i _ i = _ at mem
      rw [Function.update_self] at mem
      have no := a.not_double m ht (c.tips.xp _ hy).ne hit other
      exact (no (congrArg Prod.fst (Option.some.inj mem).symm)).elim
    exact (Function.update_of_ne eq _ _).symm.trans mem

end BK9.V3.Partition
