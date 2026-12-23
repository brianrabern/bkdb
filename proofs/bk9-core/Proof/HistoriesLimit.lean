import HistoriesLabels
import Partition.ThreeExternal

/-! VIII §3 and XIII §2. The cap holds at every Joint state, including
new contacts that are low or outside the current witness. -/

namespace BK9.V3.Histories
open Finset Relation BK9.V3.Partition

variable {V : Type} [DecidableEq V] [Fintype V] {G M : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D W N I J R : Finset V}
  {L K : Lift V} {u v a b c : V}

theorem entered_index (m : Reverse.Minimum G) (j : Joint G p D L K)
    (f : FourIndex G L I) (row : u ∈ L.rows I) (now : u ∈ K.state.H) :
    Changing G p D K I := by
  obtain ⟨A,chg,hit⟩ := j.base.mobile_index m (f.sub row) ⟨K,j.path,now⟩
  have eq : A = I := by
    by_contra diff
    exact disjoint_left.mp (chg.separate m f diff) hit row
  exact eq ▸ chg.reached j.base j.path

theorem external_of_row (m : Reverse.Minimum G) (j : Joint G p D L K)
    (f : FourIndex G L I) (row : u ∈ L.rows I) (now : u ∈ K.state.H)
    (e : G.Adj v u) (no : ¬ Completes G (K.rows I) v) :
    External G p D L K v u :=
  ⟨f.sub row,now,e,I,entered_index m j f row now,actualRows_in j.back I row,no⟩

variable [DecidableRel M.Adj]

theorem external_cap (m : Reverse.Minimum G) (j : Joint G p D L K)
    (w : Witness G (K.state.H \ D) M W) (hv : v ∈ W)
    (ext : ∀ u ∈ N, External G p D L K v u) : N.card ≤ 2 := by
  by_contra! big
  obtain ⟨T,sub,three⟩ := exists_subset_card_eq (show 3 ≤ N.card from big)
  exact j.three_external m w hv three (fun u hu => ext u (sub hu)) fun i S z lab _ =>
    new_label_limit m j.base j.path
      (fun x hx => ⟨(ext x (sub hx)).old,(ext x (sub hx)).now⟩) i S z lab

theorem three_complete (m : Reverse.Minimum G) (j : Joint G p D L K)
    (w : Witness G (K.state.H \ D) M W) (hv : v ∈ W)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (fi : FourIndex G L I) (fj : FourIndex G L J) (fr : FourIndex G L R)
    (ai : a ∈ L.rows I) (bj : b ∈ L.rows J) (cr : c ∈ L.rows R)
    (ah : a ∈ K.state.H) (bh : b ∈ K.state.H) (ch : c ∈ K.state.H)
    (ea : G.Adj v a) (eb : G.Adj v b) (ec : G.Adj v c) :
    Completes G (K.rows I) v ∨ Completes G (K.rows J) v ∨ Completes G (K.rows R) v := by
  by_contra! bad
  have many : ({a,b,c} : Finset V).card = 3 :=
    card_eq_three.mpr ⟨_,_,_,ab,ac,bc,rfl⟩
  have ext : ∀ x ∈ ({a,b,c} : Finset V), External G p D L K v x := by
    simp only [mem_insert,mem_singleton]
    rintro _ (rfl|rfl|rfl)
    · exact external_of_row m j fi ai ah ea bad.1
    · exact external_of_row m j fj bj bh eb bad.2.1
    exact external_of_row m j fr cr ch ec bad.2.2
  have := external_cap m j w hv ext
  omega

end BK9.V3.Histories
