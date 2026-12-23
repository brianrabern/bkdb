import OreProjection

/-! # A353 v2 IX §1. Exterior contacts of a four in a 5-Ore graph -/

namespace BK9.V3
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

def Sees (G : SimpleGraph V) [DecidableRel G.Adj] (S Q : Finset V) (n : ℕ) (v : V) : Prop :=
  v ∈ S ∧ v ∉ Q ∧ 5 ≤ degIn G S v ∧ n ≤ degIn G Q v

def StrongFour (G : SimpleGraph V) [DecidableRel G.Adj] (S Q : Finset V) : Prop :=
  (∃ v, Sees G S Q 3 v) ∨
  ∃ u v, u ≠ v ∧ Sees G S Q 2 u ∧ Sees G S Q 2 v ∧ Disjoint (anchors G Q u) (anchors G Q v)

def WeakFour (G : SimpleGraph V) [DecidableRel G.Adj] (S Q : Finset V) : Prop :=
  (∃ v, Sees G S Q 2 v) ∨ ∃ v ∈ S, v ∉ Q ∧ 3 ≤ degIn G Q v

def FourConclusion (G : SimpleGraph V) [DecidableRel G.Adj] (S Q : Finset V) : Prop :=
  (budget G S = 0 → S.card = 5 ∨ StrongFour G S Q) ∧
  (budget G S = 1 → WeakFour G S Q)

variable {G F K : SimpleGraph V} {A B S Q : Finset V} {x y : V}
variable [DecidableRel G.Adj] [DecidableRel F.Adj] [DecidableRel K.Adj]

private theorem five_neighbours (s : FiveOreOn G S) (size : S.card = 5)
    (four : Q.card = 4) (sub : Q ⊆ S) {v : V} (hv : v ∈ S) (out : v ∉ Q) :
    degIn G Q v = 4 ∧ Q = S.erase v := by
  have eq : Q = S.erase v := eq_of_subset_of_card_le
    (fun u hu => mem_erase.mpr ⟨fun e => out (e ▸ hu), sub hu⟩) (by
      rw [card_erase_of_mem hv, size, four])
  have all : anchors G S v = Q := by
    apply eq_of_subset_of_card_le
    · rw [eq]
      intro w hw
      exact mem_erase.mpr ⟨(mem_anchors.mp hw).2.ne.symm, (mem_anchors.mp hw).1⟩
    · rw [four]
      exact s.min_degree v hv
  have hit : anchors G Q v = Q := by
    ext w
    rw [mem_anchors]
    exact ⟨And.left, fun hw => ⟨hw, (mem_anchors.mp (all.symm ▸ hw : w ∈ anchors G S v)).2⟩⟩
  exact ⟨by rw [degIn, hit, four], eq⟩

namespace OreJoin
variable (j : OreJoin G S F A K B x y)
include j

omit [DecidableRel K.Adj] in
private theorem edge_high_degree {u : V} (hu : u ∈ A) :
    degIn F A u ≤ degIn G S u := by
  by_cases h : u = x
  · subst u
    have := j.deg_x
    have : 0 < degIn G B x := degIn_pos_iff.mpr j.first
    omega
  by_cases h' : u = y
  · subst u
    have := j.deg_y
    have : 0 < degIn G B y := degIn_pos_iff.mpr j.second
    omega
  exact (j.deg_edge_interior hu h h').ge

omit [DecidableRel K.Adj] in
private theorem same_edge_contacts (sub : Q ⊆ A) {u : V} (hu : u ∈ A)
    (safe : (u = x → y ∉ Q) ∧ (u = y → x ∉ Q)) :
    anchors G Q u = anchors F Q u := by
  ext v
  rw [mem_anchors, mem_anchors]
  by_cases hv : v ∈ Q
  · rw [j.edge_child u hu v (sub hv)]
    grind
  · tauto

omit [DecidableRel K.Adj] in
private theorem lose_one_contact (sub : Q ⊆ A) {u : V} (hu : u ∈ A) :
    degIn F Q u ≤ degIn G Q u + 1 := by
  have incl : anchors F Q u ⊆ insert (if u = x then y else x) (anchors G Q u) := by
    intro v hv
    obtain ⟨hv, adj⟩ := mem_anchors.mp hv
    apply mem_insert.mpr
    rcases (j.edge_child u hu v (sub hv)).mp adj with e | ⟨ux, vy⟩ | ⟨uy, vx⟩
    · exact .inr (mem_anchors.mpr ⟨hv, e⟩)
    · simp [ux, vy]
    · simp [uy, vx, j.ne.symm]
  exact (card_le_card incl).trans (card_insert_le ..)

private theorem edge_case (e : FiveOreOn F A) (s : FiveOreOn K (insert x B))
    (four : Q.card = 4) (cl : CliqueOn G Q) (sub : Q ⊆ A)
    (child : FourConclusion F A Q) : FourConclusion G S Q := by
  have incl : A ⊆ S := j.support.symm ▸ subset_union_left
  have cost := j.budget_monotone e s
  have base (size : A.card = 5) :
      ∃ u ∈ S, u ∉ Q ∧ (u = x ∨ u = y) ∧ 3 ≤ degIn G Q u := by
    have out : ∃ u ∈ A, u ∉ Q ∧ (u = x ∨ u = y) := by
      rcases j.avoid_both cl with a | a
      · exact ⟨x, j.hx, a, .inl rfl⟩
      · exact ⟨y, j.hy, a, .inr rfl⟩
    obtain ⟨u, hu, uq, endpt⟩ := out
    have := (five_neighbours e size four sub hu uq).1
    have := j.lose_one_contact sub hu
    exact ⟨u, incl hu, uq, endpt, by omega⟩
  have persist {n u} (w : Sees F A Q n u) (safe : (u = x → y ∉ Q) ∧ (u = y → x ∉ Q)) :
      Sees G S Q n u := by
    refine ⟨incl w.1, w.2.1, w.2.2.1.trans (j.edge_high_degree w.1), ?_⟩
    unfold degIn
    rw [j.same_edge_contacts sub w.1 safe]
    exact w.2.2.2
  have unchanged (z : budget G S = budget F A + budget K (insert x B)) {n u}
      (w : Sees F A Q n u) : (u = x → y ∉ Q) ∧ (u = y → x ∉ Q) := by
    obtain ⟨hx, hy, _⟩ := j.zero_growth e s z
    have := w.2.2.1
    constructor <;> intro eq <;> subst u <;> omega
  constructor
  · intro zero
    right
    have z : budget G S = budget F A + budget K (insert x B) := by omega
    rcases child.1 (by omega) with size | ⟨u, w⟩ | ⟨u, v, ne, a, b, dis⟩
    · obtain ⟨u, hu, no, endpt, hit⟩ := base size
      obtain ⟨_, _, _, _, _, hx, hy⟩ := j.zero_growth e s z
      refine .inl ⟨u, hu, no, ?_, hit⟩
      rcases endpt with rfl | rfl <;> omega
    · exact .inl ⟨u, persist w (unchanged z w)⟩
    · refine .inr ⟨u, v, ne, persist a (unchanged z a), persist b (unchanged z b), ?_⟩
      rw [j.same_edge_contacts sub a.1 (unchanged z a),
          j.same_edge_contacts sub b.1 (unchanged z b)]
      exact dis
  · intro one
    by_cases z : budget F A = 0
    · rcases child.1 z with size | ⟨u, w⟩ | ⟨u, v, ne, a, b, _⟩
      · obtain ⟨u, hu, no, _, hit⟩ := base size
        exact .inr ⟨u, hu, no, hit⟩
      · have := w.2.2.2
        have := j.lose_one_contact sub w.1
        exact .inl ⟨u, incl w.1, w.2.1, w.2.2.1.trans (j.edge_high_degree w.1), by omega⟩
      · have no := j.avoid_both cl
        by_cases safe : (u = x → y ∉ Q) ∧ (u = y → x ∉ Q)
        · exact .inl ⟨u, persist a safe⟩
        · exact .inl ⟨v, persist b (by grind)⟩
    · have same : budget G S = budget F A + budget K (insert x B) := by omega
      rcases child.2 (by omega) with ⟨u, w⟩ | ⟨u, hu, no, hit⟩
      · exact .inl ⟨u, persist w (unchanged same w)⟩
      · by_cases endpt : u = x ∨ u = y
        · obtain ⟨_, _, _, _, _, hx, hy⟩ := j.zero_growth e s same
          have := j.lose_one_contact sub hu
          refine .inl ⟨u, incl hu, no, ?_, by omega⟩
          rcases endpt with rfl | rfl <;> omega
        · refine .inr ⟨u, incl hu, no, ?_⟩
          unfold degIn
          rw [j.same_edge_contacts sub hu (by tauto)]
          exact hit

private theorem split_exterior (e : FiveOreOn F A) (s : FiveOreOn K (insert x B))
    (four : Q.card = 4) (sub : Q ⊆ B)
    (child : FourConclusion K (insert x B) Q) : FourConclusion G S Q := by
  have incl : B ⊆ S := j.support.symm ▸ subset_union_right
  have xa : x ∈ S := j.support.symm ▸ mem_union_left _ j.hx
  have ya : y ∈ S := j.support.symm ▸ mem_union_left _ j.hy
  have xq : x ∉ Q := fun h => j.x_out (sub h)
  have yq : y ∉ Q := fun h => j.y_out (sub h)
  have cost := j.budget_monotone e s
  have same (u) (hu : u ∈ B) : anchors G Q u = anchors K Q u :=
    filter_congr fun _ hv => (j.interior u hu _ (sub hv)).symm
  have persist {n u} (a : Sees K (insert x B) Q n u) (ne : u ≠ x) :
      Sees G S Q n u := by
    have hu := (mem_insert.mp a.1).resolve_left ne
    refine ⟨incl hu, a.2.1, ?_, ?_⟩
    · rw [j.deg_split_interior hu]
      exact a.2.2.1
    · unfold degIn
      rw [same u hu]
      exact a.2.2.2
  have base (size : (insert x B).card = 5) : Q = B := by
    rw [card_insert_of_notMem j.x_out] at size
    exact eq_of_subset_of_card_le sub (by omega)
  have divided (hit : 3 ≤ degIn K Q x) : WeakFour G S Q := by
    have both : anchors K Q x = anchors G Q x ∪ anchors G Q y := by
      ext v
      by_cases hv : v ∈ Q
      · simp only [mem_anchors, mem_union, hv, true_and, j.split v (sub hv)]
      · simp [hv]
    have le : degIn K Q x ≤ degIn G Q x + degIn G Q y := by
      unfold degIn
      rw [both]
      exact card_union_le ..
    left
    by_cases hx : 2 ≤ degIn G Q x
    · have := j.deg_x
      have := e.min_degree x j.hx
      have := degIn_mono (G := G) sub x
      exact ⟨x, xa, xq, by omega, hx⟩
    · have := j.deg_y
      have := e.min_degree y j.hy
      have := degIn_mono (G := G) sub y
      exact ⟨y, ya, yq, by omega, by omega⟩
  have weak_three (u) (hu : u ∈ insert x B) (out : u ∉ Q) (hit : 3 ≤ degIn K Q u) :
      WeakFour G S Q := by
    rcases mem_insert.mp hu with rfl | hu
    · exact divided hit
    · refine .inr ⟨u, incl hu, out, ?_⟩
      unfold degIn
      rw [same u hu]
      exact hit
  have safe (z : budget G S = budget F A + budget K (insert x B)) {n u}
      (a : Sees K (insert x B) Q n u) : u ≠ x := by
    intro eq
    subst u
    have := (j.zero_growth e s z).2.2.1
    have := a.2.2.1
    omega
  constructor
  · intro zero
    right
    have z : budget G S = budget F A + budget K (insert x B) := by omega
    rcases child.1 (by omega) with size | ⟨u, w⟩ | ⟨u, v, ne, a, b, dis⟩
    · obtain ⟨_, _, _, hx, hy, hi, hj⟩ := j.zero_growth e s z
      refine .inr ⟨x, y, j.ne, ⟨xa, xq, hi.ge, (base size).symm ▸ hx.ge⟩,
        ⟨ya, yq, hj.ge, (base size).symm ▸ hy.ge⟩, ?_⟩
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact j.separate v (sub (mem_anchors.mp hv).1) (mem_anchors.mp hv).2 (mem_anchors.mp hw).2
    · exact .inl ⟨u, persist w (safe z w)⟩
    · refine .inr ⟨u, v, ne, persist a (safe z a), persist b (safe z b), ?_⟩
      rw [same u ((mem_insert.mp a.1).resolve_left (safe z a)),
          same v ((mem_insert.mp b.1).resolve_left (safe z b))]
      exact dis
  · intro one
    by_cases z : budget K (insert x B) = 0
    · rcases child.1 z with size | ⟨u, w⟩ | ⟨u, v, ne, a, b, _⟩
      · apply divided
        have := (five_neighbours s size four (sub.trans (subset_insert ..))
          (mem_insert_self ..) xq).1
        omega
      · exact weak_three u w.1 w.2.1 w.2.2.2
      · by_cases h : u = x
        · exact .inl ⟨v, persist b (by grind)⟩
        · exact .inl ⟨u, persist a h⟩
    · have sameBudget : budget G S = budget F A + budget K (insert x B) := by omega
      rcases child.2 (by omega) with ⟨u, w⟩ | ⟨u, hu, no, hit⟩
      · exact .inl ⟨u, persist w (safe sameBudget w)⟩
      · exact weak_three u hu no hit

private theorem split_inside (e : FiveOreOn F A) (s : FiveOreOn K (insert x B))
    (four : Q.card = 4) (sub : Q ⊆ S) (cl : CliqueOn G Q) (other : ¬ Q ⊆ A)
    (inside : ¬ Q ⊆ B) (child : FourConclusion K (insert x B) (Q.image (collapse x y))) :
    FourConclusion G S Q := by
  let P := Q.image (collapse x y)
  obtain ⟨subP, size, _⟩ := j.split_projection sub cl other
  have sizeP : P.card = 4 := size.trans four
  obtain ⟨t, ht, tb⟩ := not_subset.mp inside
  have endpt : t = x ∨ t = y := by
    have := j.split_support sub cl other t ht
    tauto
  have xp : x ∈ P := by
    refine mem_image.mpr ⟨t, ht, ?_⟩
    rcases endpt with h | h <;> simp [collapse, h]
  have growth : budget F A + budget K (insert x B) < budget G S := by
    apply lt_of_le_of_ne (j.budget_monotone e s)
    intro eq
    obtain ⟨_, _, _, hx, hy, _⟩ := j.zero_growth e s eq.symm
    have := j.split_part sub cl four other ht endpt
    rcases endpt with h | h <;> rw [h] at this <;> omega
  have fromP (w) (hw : w ∈ P) (wx : w ≠ x) : w ∈ Q ∧ w ∈ B := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hw
    have hs := j.split_support sub cl other a ha
    unfold collapse at wx ⊢
    split_ifs at * <;> tauto
  have fromB (u) (hu : u ∈ insert x B) (no : u ∉ P) : u ∈ B ∧ u ∈ S ∧ u ∉ Q := by
    have ub := (mem_insert.mp hu).resolve_left (fun eq => no (eq.symm ▸ xp))
    refine ⟨ub, j.support.symm ▸ mem_union_right _ ub, fun h => no ?_⟩
    exact mem_image.mpr ⟨u, h, ite_eq_right (fun eq : u = y => j.y_out (eq ▸ ub))⟩
  have keep (u) (ub : u ∈ B) (w) (hw : w ∈ anchors K P u) (wx : w ≠ x) :
      w ∈ anchors G Q u := by
    obtain ⟨hw, adj⟩ := mem_anchors.mp hw
    obtain ⟨wq, wb⟩ := fromP w hw wx
    exact mem_anchors.mpr ⟨wq, (j.interior u ub w wb).mp adj⟩
  have le (u) (ub : u ∈ B) : degIn K P u ≤ degIn G Q u + 1 := by
    have inc : anchors K P u ⊆ insert x (anchors G Q u) := by
      intro w hw
      by_cases h : w = x
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert_of_mem (keep u ub w hw h)
    exact (card_le_card inc).trans (card_insert_le ..)
  have pair (u) (h : Sees K (insert x B) P 2 u) (no : x ∉ anchors K P u) :
      Sees G S Q 2 u := by
    obtain ⟨ub, us, out⟩ := fromB u h.1 h.2.1
    refine ⟨us, out, ?_, h.2.2.2.trans (card_le_card ?_)⟩
    · rw [j.deg_split_interior ub]
      exact h.2.2.1
    · intro w hw
      exact keep u ub w hw (fun eq => no (eq ▸ hw))
  refine ⟨fun _ => by omega, ?_⟩
  intro one
  rcases child.1 (by omega) with base | ⟨u, w⟩ | ⟨u, v, _, a, b, dis⟩
  · have extra : ¬ insert x B ⊆ P := fun h => by have := card_le_card h; omega
    obtain ⟨u, hu, no⟩ := not_subset.mp extra
    obtain ⟨ub, us, out⟩ := fromB u hu no
    have := (five_neighbours s base sizeP subP hu no).1
    have := le u ub
    exact .inr ⟨u, us, out, by omega⟩
  · obtain ⟨ub, us, out⟩ := fromB u w.1 w.2.1
    have hit : 3 ≤ degIn K P u := w.2.2.2
    have := le u ub
    refine .inl ⟨u, us, out, ?_, by omega⟩
    rw [j.deg_split_interior ub]
    exact w.2.2.1
  · by_cases adj : x ∈ anchors K P u
    · exact .inl ⟨v, pair v b (Finset.disjoint_left.mp dis adj)⟩
    · exact .inl ⟨u, pair u a adj⟩

end OreJoin

/-- A353 v2 IX §1, including projection through one endpoint of the split. -/
theorem FiveOreOn.four_contacts (h : FiveOreOn G S) (sub : Q ⊆ S)
    (cl : CliqueOn G Q) (four : Q.card = 4) : FourConclusion G S Q := by
  classical
  rename_i _ dec
  revert dec
  induction h generalizing Q with
  | @five G S size clique =>
    intro dec
    have zero : budget G S = 0 := by
      apply sum_eq_zero
      intro v hv
      have := clique.degIn_add_one hv
      omega
    exact ⟨fun _ => .inl size, fun _ => by omega⟩
  | @join G S F A K B x y j e s a b =>
    intro dec
    by_cases side : Q ⊆ A
    · exact j.edge_case e s four cl side (a side (j.edge_projection cl side) four)
    by_cases inside : Q ⊆ B
    · have kc : CliqueOn K Q := fun u hu v hv ne =>
        (j.interior u (inside hu) v (inside hv)).mpr (cl u hu v hv ne)
      exact j.split_exterior e s four inside (b (inside.trans (subset_insert ..)) kc four)
    obtain ⟨subP, sizeP, clP⟩ := j.split_projection sub cl side
    exact j.split_inside e s four sub cl side inside (b subP clP (sizeP.trans four))

/-- At zero budget the only possible exception is the five. -/
theorem FiveOreOn.zero_contacts (h : FiveOreOn G S) (sub : Q ⊆ S)
    (cl : CliqueOn G Q) (four : Q.card = 4) (zero : budget G S = 0) (ne : S.card ≠ 5) :
    StrongFour G S Q :=
  ((h.four_contacts sub cl four).1 zero).resolve_left ne

/-- At budget one the three-contact alternative can be restricted to lows. -/
theorem FiveOreOn.one_contacts (h : FiveOreOn G S) (sub : Q ⊆ S)
    (cl : CliqueOn G Q) (four : Q.card = 4) (one : budget G S = 1) :
    (∃ v, Sees G S Q 2 v) ∨ ∃ v ∈ S, v ∉ Q ∧ degIn G S v = 4 ∧ 3 ≤ degIn G Q v := by
  rcases (h.four_contacts sub cl four).2 one with high | ⟨v, hv, out, hit⟩
  · exact .inl high
  by_cases high : 5 ≤ degIn G S v
  · exact .inl ⟨v, hv, out, high, by omega⟩
  · have := h.min_degree v hv
    exact .inr ⟨v, hv, out, by omega, hit⟩

end BK9.V3
