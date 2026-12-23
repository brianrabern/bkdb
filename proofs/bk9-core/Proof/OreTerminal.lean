import HighSquares

/-! # A terminal display in a bounded 5-Ore graph

Induct on the edge child. A child display persists unless a restored
endpoint lies in its triangle. Then the other endpoint lies there too.
Together with the two tips these vertices form a high four-cycle in the
parent which cannot meet a four-clique.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G F K : SimpleGraph V} {S A B T : Finset V}
    {x y u v : V} [dec : DecidableRel G.Adj] [DecidableRel F.Adj]

def HasTerminal (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  ∃ T x y, LowTriangle G S T x y ∧ degIn G S x = 5 ∧ degIn G S y = 5

namespace OreJoin
variable (j : OreJoin G S F A K B x y)
include j

theorem five_terminal (size : A.card = 5) (cl : CliqueOn F A)
    (dx : degIn G S x = 5) (dy : degIn G S y = 5) : HasTerminal G S := by
  let T := (A.erase x).erase y
  have sizeT : T.card = 3 := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨j.ne.symm,j.hy⟩),card_erase_of_mem j.hx,size]
  have data {w : V} (hw : w ∈ T) : w ∈ A ∧ w ≠ x ∧ w ≠ y := by
    obtain ⟨ny,h⟩ := mem_erase.mp hw
    exact ⟨(mem_erase.mp h).2,(mem_erase.mp h).1,ny⟩
  have edge {w z : V} (hw : w ∈ T) (hz : z ∈ A) (ne : w ≠ z) : G.Adj w z := by
    obtain ⟨wa,wx,wy⟩ := data hw
    exact (j.edge_adj wa hz wx wy).mpr (cl _ wa _ hz ne)
  refine ⟨T,x,y,⟨sizeT,?_,fun _ hw _ hz n => edge hw (data hz).1 n,
    j.edge_sub j.hx,j.edge_sub j.hy,j.ne,j.missing,
    fun _ hw => (edge hw j.hx (data hw).2.1).symm,
    fun _ hw => (edge hw j.hy (data hw).2.2).symm⟩,dx,dy⟩
  intro w hw
  obtain ⟨wa,wx,wy⟩ := data hw
  refine mem_filter.mpr ⟨j.edge_sub wa,?_⟩
  rw [j.deg_edge_interior wa wx wy]
  have := cl.degIn_add_one wa
  omega

variable (d : LowTriangle F A T u v)
    (fx : degIn F A x = 4) (fy : degIn F A y = 4)
    (du : degIn F A u = 5) (dv : degIn F A v = 5)
include d fx fy du dv

omit [DecidableRel G.Adj] in
theorem restored_both : x ∈ T ↔ y ∈ T := by
  have edge : F.Adj x y := (j.edge_child _ j.hx _ j.hy).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have inside (z) (hz : z ∈ A) (dz : degIn F A z = 4)
      {w : V} (hw : w ∈ T) (e : F.Adj w z) : z ∈ T := by
    have mem : z ∈ anchors F A w := mem_anchors.mpr ⟨hz,e⟩
    rw [d.neighbors hw] at mem
    have inc := (mem_erase.mp mem).2
    simp only [mem_insert] at inc
    rcases inc with rfl | rfl | h
    · omega
    · omega
    · exact h
  exact ⟨fun xt => inside _ j.hy fy xt edge,fun yt => inside _ j.hx fx yt edge.symm⟩

theorem keep_terminal (out : x ∉ T) : HasTerminal G S := by
  have oy := mt (j.restored_both d fx fy du dv).mpr out
  obtain ⟨hu,ux,uy⟩ := j.transfer_high fx fy (show HighAt F A u from ⟨d.hx,du⟩)
  obtain ⟨hv,vx,vy⟩ := j.transfer_high fx fy (show HighAt F A v from ⟨d.hy,dv⟩)
  have mem {w : V} (hw : w ∈ T) : w ∈ A := (mem_filter.mp (d.low hw)).1
  have safe {w : V} (hw : w ∈ T) : w ≠ x ∧ w ≠ y :=
    ⟨fun eq => out (eq ▸ hw),fun eq => oy (eq ▸ hw)⟩
  refine ⟨T,u,v,⟨d.size,?_,?_,hu.1,hv.1,d.ne,
    mt (j.edge_adj d.hx d.hy ux uy).mp d.missing,?_,?_⟩,hu.2,hv.2⟩
  · intro w hw
    exact mem_filter.mpr ⟨j.edge_sub (mem hw),
      (j.deg_edge_interior (mem hw) (safe hw).1 (safe hw).2).trans (mem_filter.mp (d.low hw)).2⟩
  · intro w hw z hz ne
    exact (j.edge_adj (mem hw) (mem hz) (safe hw).1 (safe hw).2).mpr (d.clique _ hw _ hz ne)
  · exact fun w hw => (j.edge_adj d.hx (mem hw) ux uy).mpr (d.first _ hw)
  · exact fun w hw => (j.edge_adj d.hy (mem hw) vx vy).mpr (d.second _ hw)

theorem blocked_terminal (xt : x ∈ T) (dx : degIn G S x = 5) (dy : degIn G S y = 5)
    (cx : degIn G B x = 2) (cy : degIn G B y = 2) (cov : SquareCovered G S) : False := by
  have yt := (j.restored_both d fx fy du dv).mp xt
  obtain ⟨hu,ux,uy⟩ := j.transfer_high fx fy (show HighAt F A u from ⟨d.hx,du⟩)
  obtain ⟨hv,vx,vy⟩ := j.transfer_high fx fy (show HighAt F A v from ⟨d.hy,dv⟩)
  obtain ⟨Q,sub,size,cl,meet⟩ := cov u v x y
    ⟨hu,hv,⟨j.edge_sub j.hx,dx⟩,⟨j.edge_sub j.hy,dy⟩,d.ne,j.ne,
      mt (j.edge_adj d.hx d.hy ux uy).mp d.missing,j.missing,
      (j.edge_adj d.hx j.hx ux uy).mpr (d.first _ xt),
      (j.edge_adj d.hx j.hy ux uy).mpr (d.first _ yt),
      (j.edge_adj d.hy j.hx vx vy).mpr (d.second _ xt),
      (j.edge_adj d.hy j.hy vx vy).mpr (d.second _ yt)⟩
  have all : Q ⊆ A := by
    rcases meet with m | m | m | m
    · exact j.four_edge_sub cx cy sub size cl m d.hx
    · exact j.four_edge_sub cx cy sub size cl m d.hy
    · exact j.four_edge_sub cx cy sub size cl m j.hx
    · exact j.four_edge_sub cx cy sub size cl m j.hy
  have fc := j.edge_projection cl all
  have inc : T ⊆ Q := by
    have eq : Q = insert u T ∨ Q = insert v T := by
      rcases meet with m | m | m | m
      · exact .inl (d.four_tip all size fc m du.le)
      · exact .inr (d.swap.four_tip all size fc m dv.le)
      · exact d.four_meets all size fc xt m
      · exact d.four_meets all size fc yt m
    rcases eq with rfl | rfl <;> exact subset_insert ..
  exact j.missing (cl _ (inc xt) _ (inc yt) j.ne)

end OreJoin

omit [DecidableRel F.Adj] in
theorem FiveOreOn.has_terminal (ore : FiveOreOn G S) (cap : ∀ v ∈ S, degIn G S v ≤ 5)
    (cov : SquareCovered G S) : (S.card = 5 ∧ CliqueOn G S) ∨ HasTerminal G S := by
  classical
  revert dec
  induction ore with
  | five size clique => exact fun _ _ => .inl ⟨size,clique⟩
  | @join G S F A K B x y j e s ih _ =>
    intro dec cap cov
    have zero := zero_budget_iff.mpr cap
    have le := j.budget_monotone e s
    have eq : budget G S = budget F A + budget K (insert x B) := by omega
    obtain ⟨fx,fy,_,cx,cy,dx,dy⟩ := j.zero_growth e s eq
    have small : budget F A = 0 := by omega
    have safe := j.covered_edge fx fy cx cy cov
    right
    rcases ih (zero_budget_iff.mp small) safe with ⟨size,cl⟩ | ⟨T,u,v,d,du,dv⟩
    · exact j.five_terminal size cl dx dy
    by_cases xt : x ∈ T
    · exact (j.blocked_terminal d fx fy du dv xt dx dy cx cy cov).elim
    · exact j.keep_terminal d fx fy du dv xt

end BK9.V3
