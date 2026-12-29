import RotatePairs

/-! # The contact budget for rotating pairs

Each high clique in a graph of maximum degree five sends at most
nine edges outside. Each request using it costs at least two.
-/
namespace ThreeEdges.Rotate
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Cut ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S H L D : Finset V}

def box (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (x : V) :=
  insert x (anchors G H x)

def Cluster (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :=
  ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y

theorem adj_of_box {x y} (e : box G H x = box G H y) (n : x ≠ y) : G.Adj x y := by
  have m : y ∈ box G H x := e.symm ▸ (show y ∈ box G H y from mem_insert_self ..)
  exact (mem_anchors.mp ((mem_insert.mp m).resolve_left n.symm)).2

theorem box_of_adj (cl : Cluster G H) {x y} (a : x ∈ H) (k : y ∈ H) (e : G.Adj x y) :
    box G H x = box G H y := by
  have step {u v} (p : u ∈ H) (q : v ∈ H) (g : G.Adj u v) : box G H u ⊆ box G H v := by
    intro w t
    rcases mem_insert.mp t with rfl|t
    · exact mem_insert_of_mem (mem_anchors.mpr ⟨p,g.symm⟩)
    obtain ⟨i,h⟩ := mem_anchors.mp t
    by_cases n : v = w
    · exact mem_insert.mpr (.inl n.symm)
    exact mem_insert_of_mem (mem_anchors.mpr ⟨i,cl v q w i u p n g.symm h.symm⟩)
  exact Subset.antisymm (step a k e) (step k a e.symm)

variable [Fintype V]

theorem contact_budget (ls : L ⊆ S) (cap : ∀ x ∈ S, degIn G S x ≤ 5)
    {J : Type} [Fintype J] {r : J → Row G L} (inj : Function.Injective r)
    (U : J → Finset V) (sub : ∀ t, U t ⊆ ports G (S \ L) (r t).val)
    (i : Finset V) : ∑ t, (slice (box G (S \ L)) (U t) i).card ≤ 9 := by
  classical
  let H := S \ L
  let b := box G H
  let A : Finset J := univ
  let K := slice b H i
  have cl : CliqueOn G K := fun x a y k =>
    adj_of_box ((mem_filter.mp a).2.trans (mem_filter.mp k).2.symm)
  have cost (x) (a : x ∈ K) : degIn G L x ≤ 6 - K.card := by
    have p := (mem_filter.mp a).1
    have k := cap x (mem_sdiff.mp p).1
    have l := cl.degIn_add_one a
    have e := degIn_union (G := G) (disjoint_sdiff (s := L) (t := S)) x
    rw [union_sdiff_of_subset ls] at e
    have d := degIn_mono (G := G) (show K ⊆ S \ L from filter_subset ..) x
    omega
  have count (t) (_h : t ∈ A) : (slice b (U t) i).card ≤ ∑ x ∈ K, degIn G (r t).val x := by
    let B := slice b (U t) i
    have inc : B ⊆ K := fun _ a => mem_filter.mpr
      ⟨(mem_filter.mp (sub _ (mem_filter.mp a).1)).1,(mem_filter.mp a).2⟩
    have pos (x) (a : x ∈ B) : 1 ≤ degIn G (r t).val x :=
      (mem_filter.mp (sub _ (mem_filter.mp a).1)).2
    have q := (sum_le_sum pos).trans (sum_le_sum_of_subset inc)
    simpa using q
  have total (x) (a : x ∈ K) : ∑ t ∈ A, degIn G (r t).val x ≤ 6 - K.card :=
    calc
      _ = ∑ t ∈ A.image r, degIn G t.val x := (sum_image inj.injOn).symm
      _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans ((contact_sum x).trans (cost x a))
  have m := sum_le_sum count
  rw [sum_comm] at m
  have k := m.trans (sum_le_sum total)
  rw [sum_const,smul_eq_mul] at k
  have bound : K.card * (6 - K.card) ≤ 9 := by
    by_cases h : K.card ≤ 6
    · interval_cases K.card <;> decide
    rw [Nat.sub_eq_zero_of_le (by omega),mul_zero];decide
  exact k.trans bound

omit [Fintype V] in
theorem pair_cost {J : Type} [Fintype J] {b : V → Finset V}
    {U : J → Finset V} (pairs : ∀ t i, touches b U i t → (slice b (U t) i).card = 2)
    (i : Finset V) :
    ∑ t, (slice b (U t) i).card = 2 * (univ.filter (touches b U i)).card := by
  classical
  rw [card_filter,mul_sum]
  apply sum_congr rfl
  intro t _
  split
  next h => simpa using pairs t i h
  next h =>
    have e : slice b (U t) i = ∅ := eq_empty_of_forall_notMem fun x hx =>
      h (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    simp [e]

theorem four_requests (ls : L ⊆ S) (cap : ∀ x ∈ S, degIn G S x ≤ 5)
    {J : Type} [Fintype J] {r : J → Row G L} (inj : Function.Injective r)
    (U : J → Finset V) (sub : ∀ t, U t ⊆ ports G (S \ L) (r t).val)
    (pairs : ∀ t i, touches (box G (S \ L)) U i t →
      (slice (box G (S \ L)) (U t) i).card = 2)
    (i : Finset V) : (univ.filter (touches (box G (S \ L)) U i)).card ≤ 4 := by
  have cost := contact_budget ls cap inj U sub i
  rw [pair_cost pairs] at cost
  omega

noncomputable def code : Ink ≃ Fin 4 := Fintype.equivOfCardEq (by decide)
noncomputable def num (c : V → Ink) (x : V) : ℕ := (code (c x)).val

omit [Fintype V] in
theorem ready (col : ColOn G H 4) : ∃ c, Proper H (box G H) c := by
  obtain ⟨f,a,h⟩ := col
  let d (x : V) : Fin 4 := ⟨f x % 4,Nat.mod_lt _ (by decide)⟩
  refine ⟨fun x => code.symm (d x),fun x p y q e n k => h _ p _ q (adj_of_box e n) ?_⟩
  have t := congrArg Fin.val (code.symm.injective k)
  simpa [d,Nat.mod_eq_of_lt (a x p),Nat.mod_eq_of_lt (a y q)] using t

/-- A demand is a collection of pairs, at most one in each high clique.
Its parity is a necessary condition for failure to extend. -/
def Demand (G : SimpleGraph V) [DecidableRel G.Adj] (S L D U : Finset V) :=
  U ⊆ ports G (S \ L) D ∧ U.Nonempty ∧
  (∀ i ∈ U.image (box G (S \ L)), (slice (box G (S \ L)) U i).card = 2) ∧
  ∀ c, Proper (S \ L) (box G (S \ L)) c → ¬ ListCol G D (residual G S L (num c)) → ¬OddAt U c

theorem colour (ls : L ⊆ S) (cap : ∀ x ∈ S, degIn G S x ≤ 5)
    (cl : Cluster G (S \ L)) (col : ColOn G (S \ L) 4)
    (all : ∀ D, Component G L D → ∃ U, Demand G S L D U) :
    ColOn G S 4 := by
  classical
  choose U h using (fun t : Row G L => all _ t.property)
  obtain ⟨c,proper,_,odd⟩ := odd_colouring (ready col)
    (U := U) (fun t => (h t).1.trans (filter_subset ..)) (fun t => (h t).2.1)
    (fun t => (h t).2.2.1) (fun i =>
      (four_requests ls cap (r := id) Function.injective_id U (fun t => (h t).1) (fun t => (h t).2.2.1) i).trans (by decide))
  have valid (x) (a : x ∈ S \ L) (y) (p : y ∈ S \ L) (e : G.Adj x y) :
      num c x ≠ num c y := fun eq =>
    proper _ a _ p (box_of_adj cl a p e) e.ne (code.injective (Fin.ext eq))
  have finish : ListCol G L (residual G S L (num c)) := by
    apply list_components
    intro D d
    let t : Row G L := ⟨D,d⟩
    exact Classical.byContradiction fun no => (h t).2.2.2 c proper no (odd t)
  obtain ⟨f,hf,v⟩ := glue (fun x _ => mem_range.mpr (code (c x)).isLt) valid finish
  exact ⟨f,fun x a => mem_range.mp (hf _ a),v⟩

end ThreeEdges.Rotate
