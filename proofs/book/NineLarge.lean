import NineSeat

/-! # A failed unsplit row would extend a four through the tip -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (rx : Release G (s b) x)
    (mob : P.mobile G s b x)
include m sel cur rx mob
local notation "opp" => anchors G (s (!b)) x
local notation "row" => P.rows G r (P.splitSix G r)
local notation "site" => (b,carrier G opp)

omit m sel mob in
theorem exposed_limit {n : ℕ} (large : 5 ≤ n) (k : G.IsNClique n D)
    (xd : x ∈ D) (off : ∀ R, Face G (s b) R → x ∉ R) : n ≤ 3 + (D ∩ opp).card := by
  have own : (D ∩ s b).card < 4 := by
    by_contra! more
    obtain ⟨R,xr,inc,size⟩ := exists_subsuperset_card_eq
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨xd,rx.1⟩)) (by simp) more
    obtain ⟨w,wd,wo⟩ := exists_mem_notMem_of_card_lt_card
      (show R.card < D.card by rw [size,k.card_eq]; omega)
    exact off R ⟨inc.trans inter_subset_right,⟨fun _ h _ l =>
      k.isClique (mem_inter.mp (inc h)).1 (mem_inter.mp (inc l)).1,size⟩,
      w,fun _ hv => k.isClique wd (mem_inter.mp (inc hv)).1 (fun e => wo (e.symm ▸ hv))⟩
      (singleton_subset_iff.mp xr)
  have sub : D ⊆ (D ∩ s b) ∪ (D ∩ opp) := by
    intro v hv
    rcases (cur.1.1.1 b).2 v with i | i
    · exact mem_union_left _ (mem_inter.mpr ⟨hv,i⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hv,mem_anchors.mpr ⟨i,k.isClique xd hv
      (fun e => Finset.disjoint_left.mp (cur.1.1.1 b).1.disj rx.1 (e.symm ▸ i))⟩⟩)
  have le := (card_le_card sub).trans (card_union_le ..)
  rw [k.card_eq] at le
  omega

theorem unsplit_trial (size : (carrier G opp).card ≠ 6)
    (off : ∀ R, Face G (s b) R → x ∉ R) : ∃ w, P.Trial G r K s b x w := by
  by_contra stuck
  obtain ⟨big,_,few,cl⟩ := full_seats m sel cur rx mob size stuck
  have q := rx.face m cur.1.1.1
  have cx : Completes G opp x := fun _ i => (mem_anchors.mp i).2
  have xd : x ∈ carrier G opp := mem_carrier.mpr (.inr cx)
  have bound := exposed_limit cur rx (by omega) cl xd off
  rw [inter_eq_right.mpr (contained G _),q.four.card_eq] at bound
  have seven : G.IsNClique 7 (carrier G opp) := ⟨cl.isClique,by omega⟩
  obtain ⟨w,wq,no⟩ := exists_mem_notMem_of_card_lt_card
    (show ((row).inside s site).card < (opp).card by rw [q.four.card_eq]; omega)
  apply no
  apply seat_of_allowed m sel cur rx mob wq (seven_free m cur.1.1 mob rx big wq)
  intro z out hit
  by_contra miss
  have xw := (mem_anchors.mp wq).2.ne
  have h := (q.four.insert cx).erase_of_mem (mem_insert_of_mem wq)
  have f := h.insert hit
  have xf : x ∈ insert z ((insert x opp).erase w) := mem_insert_of_mem (mem_erase.mpr ⟨xw,mem_insert_self x opp⟩)
  obtain ⟨E,e,sub⟩ := Tips.five_in_seven m seven f (not_disjoint_iff.mpr ⟨x,xd,xf⟩)
  have low := exposed_limit cur rx (by decide) e (sub xf) off
  have we : w ∉ E := fun i => miss (e.isClique (sub (mem_insert_self ..)) i
    (fun a => out (mem_insert_of_mem (a.symm ▸ wq))))
  have le := card_le_card (show E ∩ opp ⊆ (opp).erase w from fun _ i =>
    mem_erase.mpr ⟨fun a => we (a ▸ (mem_inter.mp i).1),(mem_inter.mp i).2⟩)
  rw [card_erase_of_mem wq,q.four.card_eq] at le
  omega

#print axioms unsplit_trial
end ThreeEdges.Support.Policy
