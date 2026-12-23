import Partition.Exchanges

/-! # A353 v2 V §3. Filled comparisons and the two extra registration rules -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B H Q : Finset V} {F K : Book V} {x y i : V} {p q : Position V}

/-- No label currently contains the row. -/
def Off (F : Book V) (x : V) : Prop := ∀ i Q z, F i = some (Q,z) → x ∉ Q

def Keeps (F : Book V) (S : Finset V) : Prop := ∀ i Q z, F i = some (Q,z) → Q ⊆ S

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem Well.retain (w : Well G B F) (keep : Keeps F H) : Well G H F :=
  ⟨fun _ _ _ mem => {w.label _ _ _ mem with sub := keep _ _ _ mem},w.apart⟩

theorem High.exit_install (a : High G H x) (m : Reverse.Minimum G) (h : Primary G H B)
    (small : ¬ Large G x) (off : Off F x) (well : Well G H F)
    (yp : y ∈ anchors G B x) (exit : 0 < degIn G (B \ anchors G B x) y)
    (reg : Install F (anchors G (H.erase x) y) y i K) :
    Well G H K := by
  have eq := a.saves m h
  obtain ⟨_,_,data⟩ := h.exit_data m.degree_le a.mem eq yp exit
  have hp := a.four m h
  have ys : ¬ Large G y := fun large => small (large.five m
    (hp.insert (fun _ hv => (mem_anchors.mp hv).2)) (mem_insert_of_mem yp) (mem_insert_self _ _))
  apply reg.valid well ⟨data.sub.trans (erase_subset _ _),data.four,fun _ hv =>
    (mem_anchors.mp hv).2,ys⟩
  intro j A z mem meet
  have label := (well.erase off).label j A z mem
  have next := ((h.omit_vertex a.mem eq).flip.four_exits m.degree_le
    ⟨disjoint_left.mp h.disj a.mem,notMem_erase _ _⟩ hp.card_eq).2 y yp
  have vac : Hole (H.erase x) ((insert x B).erase y) y :=
    ⟨fun e => disjoint_right.mp h.disj (mem_anchors.mp yp).1 (mem_erase.mp e).2,
      notMem_erase _ _⟩
  obtain ⟨Q,u,ordinary⟩ := next.1.flip.four_ordinary vac (m.degree_le _) data.four.card_eq
  have key : insert y (anchors G (H.erase x) y) = Q :=
    u.only _ (insert_subset_insert y data.sub) (data.four.insert (fun _ hv => (mem_anchors.mp hv).2))
  have same : Q.erase y = anchors G (H.erase x) y := by
    rw [← key,erase_insert (by simp)]
  rw [← same] at meet ⊢
  exact next.1.flip.nonoverlap vac m.degree_le u (Or.inl ordinary) label.sub label.four meet

inductive Extra (G : SimpleGraph V) [DecidableRel G.Adj] (p : Position V) :
    Position V → Prop where
  | compare (B H : Finset V) (fill : Filled p.B p.H) (after : Filled B H)
      (primary : Primary G B H) (left : Keeps p.left B) (right : Keeps p.right H) :
      Extra G p {p with B := B, H := H}
  | exit {x y i : V} {K : Book V} (fill : Filled p.B p.H)
      (a : High G p.B x) (small : ¬ Large G x) (off : Off p.left x)
      (yp : y ∈ anchors G p.H x) (out : 0 < degIn G (p.H \ anchors G p.H x) y)
      (reg : Install p.left (anchors G (p.B.erase x) y) y i K) :
      Extra G p {p with left := K}
  | three {x y i : V} {K : Book V} {Q : Finset V} (fill : Filled p.B p.H)
      (label : Recorded G p.B Q x) (row : y ∈ p.B \ Q) (hits : 3 ≤ degIn G Q y)
      (dis : ∀ j A z, p.left j = some (A,z) → Disjoint A Q)
      (reg : Install p.left Q x i K) : Extra G p {p with left := K}

theorem Extra.ready (step : Extra G p q) (m : Reverse.Minimum G) (h : Ready G p) :
    Ready G q := by
  cases step with
  | compare _ _ _ after primary left right =>
    exact Filled.ready after primary (h.left.retain left) (h.right.retain right)
  | exit fill a small off yp out reg =>
    exact Filled.ready fill h.primary
      (a.exit_install m h.primary small off h.left yp out reg) h.right
  | three fill label _ _ dis reg =>
    exact Filled.ready fill h.primary (reg.valid h.left label
      (fun j A z mem hit => (hit (dis j A z mem)).elim)) h.right

theorem High.can_register_exit (a : High G p.B x) (h : Good G p) (fill : Filled p.B p.H)
    (small : ¬ Large G x) (off : Off p.left x)
    (yp : y ∈ anchors G p.H x) (out : 0 < degIn G (p.H \ anchors G p.H x) y) :
    ∃ i K, Install p.left (anchors G (p.B.erase x) y) y i K ∧ Extra G p {p with left := K} := by
  obtain ⟨i,K,reg⟩ := h.left.install (Q := anchors G (p.B.erase x) y)
    (disjoint_right.mp h.primary.disj (mem_anchors.mp yp).1)
  exact ⟨i,K,reg,.exit fill a small off yp out reg⟩

theorem Recorded.can_register_three (label : Recorded G p.B Q x) (h : Good G p)
    (fill : Filled p.B p.H) (row : y ∈ p.B \ Q) (hits : 3 ≤ degIn G Q y)
    (dis : ∀ j A z, p.left j = some (A,z) → Disjoint A Q) :
    ∃ i K, Install p.left Q x i K ∧ Extra G p {p with left := K} := by
  have out : x ∉ p.B := fun mem =>
    h.primary.left _ (insert_subset mem label.sub) (label.four.insert label.record)
  obtain ⟨i,K,reg⟩ := h.left.install (Q := Q) out
  exact ⟨i,K,reg,.three fill label row hits dis reg⟩

end BK9.V3.Partition
