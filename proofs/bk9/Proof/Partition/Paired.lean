import Partition.ProtectedSwap
import TriangleWings
import WingNeighbor

/-! # A353 v2 V §2. The two opposite fours and a second completion -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {R P : Finset V} {x w s : V}

structure Paired (G : SimpleGraph V) (R P : Finset V) (x w : V) : Prop where
  left : G.IsNClique 4 R
  right : G.IsNClique 4 P
  sep : Disjoint R P
  xr : x ∈ R
  wp : w ∈ P
  xp : Completes G P x
  wr : Completes G R w
  small : ¬ Large G x

structure Double (G : SimpleGraph V) (R P : Finset V) (x w s : V) : Prop
    extends Paired G R P x w where
  sp : Completes G P s
  diff : s ≠ x

variable [Fintype V] [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem Paired.flip (d : Paired G R P x w) (m : Reverse.Minimum G) :
    Paired G P R w x := by
  classical
  refine ⟨d.right,d.left,d.sep.symm,d.wp,d.xr,d.wr,d.xp,?_⟩
  exact fun big => d.small (big.five m (d.left.insert d.wr)
    (mem_insert_self _ _) (mem_insert_of_mem d.xr))

theorem Double.sees (d : Double G R P x w s) (m : Reverse.Minimum G) : G.Adj s x := by
  by_cases sr : s ∈ R
  · exact d.left.isClique sr d.xr d.diff
  by_contra miss
  have sep : Disjoint (R.erase x) (P ∪ {x,s}) := by
    apply disjoint_left.mpr
    intro v hv hit
    obtain ⟨ne,vr⟩ := mem_erase.mp hv
    rcases mem_union.mp hit with vp | pair
    · exact disjoint_left.mp d.sep vr vp
    exact sr ((mem_singleton.mp ((mem_insert.mp pair).resolve_left ne)) ▸ vr)
  apply Tips.no_second_five m d.right d.diff.symm (fun e => miss e.symm)
    d.xp d.sp d.wp sep
  rw [insert_erase d.xr]
  exact d.left.insert d.wr

theorem Double.six (d : Double G R P x w s) (m : Reverse.Minimum G) :
    G.IsNClique 6 (insert s (insert x P)) := by
  apply (d.right.insert d.xp).insert
  intro v hv
  rcases mem_insert.mp hv with rfl | vp
  · exact d.sees m
  exact d.sp _ vp

omit [Fintype V] [DecidableRel G.Adj] in
theorem Double.inter (d : Double G R P x w s) :
    insert w R ∩ insert s (insert x P) = if s ∈ R then {w,x,s} else {w,x} := by
  have xr := d.xr
  have wp := d.wp
  have sw := (d.sp _ wp).ne
  split <;> ext v <;> simp only [mem_inter,mem_insert,mem_singleton] <;>
    have far : v ∈ R → v ∉ P := fun vr => disjoint_left.mp d.sep vr <;> grind

theorem Double.no_seven (d : Double G R P x w s) (m : Reverse.Minimum G) :
    ¬ Tips.HasSeven G (insert w R ∪ insert s (insert x P)) := by
  rintro ⟨Q,sub,seven⟩
  have hit : ¬ Disjoint Q (insert w R) := by
    intro dis
    have inc : Q ⊆ insert s (insert x P) :=
      fun _ hv => (mem_union.mp (sub hv)).resolve_left (disjoint_left.mp dis hv)
    have le := card_le_card inc
    rw [seven.card_eq,(d.six m).card_eq] at le
    omega
  obtain ⟨v,vq,va⟩ := not_disjoint_iff.mp hit
  exact d.small (Large.five ⟨_,seven,vq⟩ m (d.left.insert d.wr) va (mem_insert_of_mem d.xr))

end BK9.V3.Partition
