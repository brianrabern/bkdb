import DensityFour
import Partition.Sparse
import LowComponents

/-! # A tree of low fours has just one forbidden boundary pattern

For lists contained in a four-colour palette and at least as large as the
internal degrees, failure implies that all omitted colours coincide.
The cliques need no fifth vertex in any ambient graph.
-/

namespace ThreeEdges.Fours
open Finset SimpleGraph BK9 BK9.V3 BK9.GallaiForest BK9.V3.Partition
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B D : Finset V} {p q : V}

inductive FourTree (G : SimpleGraph V) : Finset V → Prop where
  | node {Q} (cl : CliqueOn G Q) (size : Q.card = 4) : FourTree G Q
  | join {A B : Finset V} {p q : V} (a : FourTree G A) (b : FourTree G B) (e : Bridge G A B p q) : FourTree G (A ∪ B)

omit [DecidableRel G.Adj] in
theorem FourTree.connected (t : FourTree G D) : ConnOn G D := by
  induction t with
  | node cl _ => exact (clique_two_conn cl).1
  | @join A B p q _ _ e a b =>
    have root : p ∈ A ∪ B := mem_union_left _ e.left
    apply connOn_of_root root
    intro i hi
    rcases mem_union.mp hi with l|r
    · exact Reach.mono (a p e.left i l) subset_union_left
    exact Relation.ReflTransGen.head ⟨e.adj,mem_union_right _ e.right⟩
      (Reach.mono (b q e.right i r) subset_union_right)

theorem FourTree.boundary (t : FourTree G D) : incidences G D + 4 ≤ 4 * D.card := by
  induction t with
  | @node Q cl size =>
    have d (v) (h : v ∈ Q) : degIn G Q v = 3 := by have := cl.degIn_add_one h; omega
    rw [incidences,sum_congr rfl d,sum_const,smul_eq_mul,size]
  | join _ _ e l r =>
    have := e.incidence_bound Subset.rfl Subset.rfl
    rw [card_union_of_disjoint e.disj]
    omega

def Blocked (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (L : V → Finset ℕ) :=
  (∀ v ∈ D, L v ⊆ range 4) ∧ (∀ v ∈ D, degIn G D v ≤ (L v).card) ∧ ¬ ListCol G D L

def Constant (D : Finset V) (L : V → Finset ℕ) :=
  ∃ k ∈ range 4, ∀ v ∈ D, ∀ j ∈ range 4, j ∉ L v → j = k

private theorem split {L : V → Finset ℕ} (e : Bridge G A B p q)
    (h : Blocked G (A ∪ B) L) (conn : ConnOn G (A ∪ B)) :
    ∃ k ∈ range 4, (∃ c : V → ℕ, (∀ v ∈ B, c v ∈ L v) ∧
      (∀ u ∈ B, ∀ v ∈ B, G.Adj u v → c u ≠ c v) ∧ c q = k) ∧
      Blocked G A (fun v => if v = p then (L v).erase k else L v) := by
  have eq : (A ∪ B) \ A = B := union_sdiff_cancel_left e.disj
  have col := listCol_sdiff conn subset_union_left (show A.Nonempty from ⟨p,e.left⟩) h.2.1
  rw [eq] at col
  obtain ⟨c,mem,good⟩ := col
  refine ⟨c q,h.1 q (mem_union_right _ e.right) (mem q e.right),⟨c,mem,good,rfl⟩,?_,?_,?_⟩
  · intro v hv
    dsimp only; split
    · exact (erase_subset ..).trans (h.1 _ (mem_union_left _ hv))
    exact h.1 _ (mem_union_left _ hv)
  · intro v hv
    have d := h.2.1 v (mem_union_left _ hv)
    rw [degIn_union e.disj] at d
    dsimp only; split
    next hh =>
      subst v
      have pos : 0 < degIn G B p := degIn_pos_iff.mpr ⟨q,e.right,e.adj⟩
      have := pred_card_le_card_erase (s := L p) (a := c q)
      omega
    omega
  intro col
  apply h.2.2
  apply glue (E := A) (c := c) (by rw [eq]; exact mem) (by rw [eq]; exact good)
  obtain ⟨d,ld,gd⟩ := col
  refine ⟨d,?_,gd⟩
  intro v hv
  have z := ld v hv; dsimp only at z
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · split_ifs at z
    · exact (mem_erase.mp z).2
    exact z
  rw [eq]
  intro hit
  obtain ⟨w,hw,same⟩ := mem_image.mp hit
  obtain ⟨vp,wq⟩ := e.only _ hv _ (mem_anchors.mp hw).1 (mem_anchors.mp hw).2
  rw [ite_eq_left vp] at z
  exact (mem_erase.mp z).1 (same.symm.trans (congrArg c wq))

private theorem branch {L : V → Finset ℕ} {k : ℕ} (hp : p ∈ A) (hk : k ∈ range 4)
    (h : Constant A (fun v => if v = p then (L v).erase k else L v)) :
    ∀ v ∈ A, ∀ j ∈ range 4, j ∉ L v → j = k := by
  obtain ⟨i,_,all⟩ := h
  have ki := all p hp k hk (by simp)
  intro v hv j hj missing
  apply Eq.trans _ ki.symm
  apply all v hv j hj
  dsimp only; split <;> simp [missing]

theorem FourTree.constant (t : FourTree G D) (L : V → Finset ℕ) (h : Blocked G D L) : Constant D L := by
  induction t generalizing L with
  | @node D cl size =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨W,common⟩ := lists_equal (clique_two_conn cl) ⟨x,hx⟩ h.2.1 h.2.2
    have sub : W ⊆ range 4 := (common x hx).1 ▸ h.1 x hx
    have one : (range 4 \ W).card = 1 := by
      rw [card_sdiff_of_subset sub,card_range]
      have := cl.degIn_add_one hx
      have := (common x hx).2
      omega
    obtain ⟨i,eq⟩ := card_eq_one.mp one
    refine ⟨i,(mem_sdiff.mp (eq.ge (mem_singleton_self _))).1,?_⟩
    intro v hv j hj n
    rw [(common v hv).1] at n
    exact mem_singleton.mp (eq.le (mem_sdiff.mpr ⟨hj,n⟩))
  | @join A B p q a b e l r =>
    obtain ⟨k,hk,⟨c,cm,_,cq⟩,ha⟩ := split e h (FourTree.join a b e).connected
    have rev : Blocked G (B ∪ A) L := by rw [union_comm]; exact h
    obtain ⟨i,hi,⟨d,dm,dg,dp⟩,hb⟩ := split e.symm rev (FourTree.join b a e.symm).connected
    have same : i = k := by
      by_contra n
      apply ha.2.2
      refine ⟨d,?_,dg⟩
      intro v hv
      dsimp only; split
      next eq =>
        subst v
        exact mem_erase.mpr ⟨by rw [dp]; exact n,dm p hv⟩
      exact dm v hv
    rw [same] at hb
    refine ⟨k,hk,?_⟩
    intro v hv
    rcases mem_union.mp hv with va|vb
    · exact branch e.left hk (l _ ha) v va
    exact branch e.right hk (r _ hb) v vb

end ThreeEdges.Fours
