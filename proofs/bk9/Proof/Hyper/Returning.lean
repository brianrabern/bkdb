import Hyper.K5Minus

/-!
# The returning argument (v3 note A-019 §1, via A-014 §4)

`k5minus_of_retInput`: the output of the walk (`RetInput`) yields an ordinary five-clique or a
`K₅` minus an edge on three lows and two removable vertices of degree five.

Helpers:

* `pair_right_inj'`, `pair_sub`, `card_five`, `oclique_five`: bookkeeping for pairs and five-sets.
* `smark_pair`: the two neighbours of a mark vertex at a low split, in terms of `E`.
* `smark_other`: given one neighbour of a mark vertex inside its side, the other one.
* `ret_cross` (Lemma N): a low `w` on the mark of `A` adjacent to a neighbour `y ∈ B` of the hole
  is adjacent to the other neighbour `y' ∈ B` of the hole.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

theorem pair_right_inj' {u a b : V} (h : ({u, a} : Finset V) = {u, b}) (ha : a ≠ u) : a = b := by
  have hm : a ∈ ({u, b} : Finset V) := by
    rw [← h]
    simp
  rcases mem_insert.mp hm with h' | h'
  · exact absurd h' ha
  · exact mem_singleton.mp h'

theorem pair_sub {a b : V} {X : Finset V} (ha : a ∈ X) (hb : b ∈ X) :
    ({a, b} : Finset V) ⊆ X := by
  intro v hv
  rcases mem_insert.mp hv with h | h
  · rw [h]
    exact ha
  · rw [mem_singleton.mp h]
    exact hb

theorem card_five {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Finset V).card = 5 := by
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_insert_of_notMem, card_singleton]
  all_goals simp [*]

theorem oclique_five {a b c d e : V} (hab : ({a, b} : Finset V) ∈ E)
    (hac : ({a, c} : Finset V) ∈ E) (had : ({a, d} : Finset V) ∈ E)
    (hae : ({a, e} : Finset V) ∈ E) (hbc : ({b, c} : Finset V) ∈ E)
    (hbd : ({b, d} : Finset V) ∈ E) (hbe : ({b, e} : Finset V) ∈ E)
    (hcd : ({c, d} : Finset V) ∈ E) (hce : ({c, e} : Finset V) ∈ E)
    (hde : ({d, e} : Finset V) ∈ E) : OClique E {a, b, c, d, e} := by
  intro u hu v hv hne
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl hne
      | assumption
      | rwa [pair_comm]

variable {x : V} {A B : Finset V}

/-- The two neighbours of a mark vertex at a low split, with edges stated in `E`. -/
theorem smark_pair (hC : Ctx E) (hl : LowSplit E x A B) {u : V} (hu : u ∈ smark E x A) :
    ∃ a b, a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ a ∈ smark E x A ∧ b ∈ smark E x A ∧
      ({u, a} : Finset V) ∈ E ∧ ({u, b} : Finset V) ∈ E ∧
      ∀ c, ({u, c} : Finset V) ∈ E → c ∈ insert x A → c = a ∨ c = b := by
  obtain ⟨a, b, hab, hau, hbu, ha, hb, hea, heb, hall⟩ :=
    markOf_pair (hC.wf_side _) (hl.1.1.not_hcol_side hC.ncol) (hl.1.sideOpt hC (hl.tight hC)) hu
  refine ⟨a, b, hab, hau, hbu, ha, hb, (mem_inside.mp hea).1, (mem_inside.mp heb).1,
    fun c hc hcA => ?_⟩
  rcases hall _ (mem_inside.mpr ⟨hc, pair_sub (smark_subset hu) hcA⟩) (by simp) with h | h
  · exact Or.inl (pair_right_inj' h.symm hau).symm
  · exact Or.inr (pair_right_inj' h.symm hbu).symm

/-- Given one neighbour `a` of a mark vertex `u` inside its side, the other neighbour. -/
theorem smark_other (hC : Ctx E) (hl : LowSplit E x A B) {u a : V} (hu : u ∈ smark E x A)
    (ha : ({u, a} : Finset V) ∈ E) (haA : a ∈ insert x A) :
    ∃ b, b ≠ a ∧ b ≠ u ∧ b ∈ smark E x A ∧ ({u, b} : Finset V) ∈ E ∧
      ∀ c, ({u, c} : Finset V) ∈ E → c ∈ insert x A → c = a ∨ c = b := by
  obtain ⟨p, q, hpq, hpu, hqu, hp, hq, hep, heq, hall⟩ := smark_pair hC hl hu
  rcases hall a ha haA with h | h
  · refine ⟨q, fun hqa => hpq (h.symm.trans hqa.symm), hqu, hq, heq, fun c hc hcA => ?_⟩
    rw [h]
    exact hall c hc hcA
  · refine ⟨p, fun hpa => hpq (hpa.trans h), hpu, hp, hep, fun c hc hcA => ?_⟩
    rw [h]
    exact (hall c hc hcA).symm

/-- **Lemma N.**  A low vertex `w` of the mark of `A`, adjacent to a neighbour `y ∈ B` of the
hole, is adjacent to every other neighbour `y' ∈ B` of the hole. -/
theorem ret_cross (hC : Ctx E) (hl : LowSplit E x A B) {w y y' : V} (hw : w ∈ smark E x A)
    (hwl : Low E w) (hwx : w ≠ x) (hy : y ∈ B) (hyw : ({y, w} : Finset V) ∈ E)
    (hxy : ({x, y} : Finset V) ∈ E) (hy' : y' ∈ B)
    (hxy' : ({x, y'} : Finset V) ∈ E) : ({w, y'} : Finset V) ∈ E := by
  have hdis : Disjoint A B := hl.1.1.2.2.1
  have hxB : x ∉ B := hl.1.1.notMem_right
  have hwA : w ∈ A := (mem_insert.mp (smark_subset hw)).resolve_left hwx
  have hwB : w ∉ B := fun h => disjoint_left.mp hdis hwA h
  have hyA : y ∉ A := fun h => disjoint_left.mp hdis h hy
  have hyx : y ≠ x := fun h : y = x => hxB (h ▸ hy)
  have hy'x : y' ≠ x := fun h : y' = x => hxB (h ▸ hy')
  have hyw' : y ≠ w := fun h : y = w => hwB (h ▸ hy)
  have hlB : LowSplit E x B A := hl.symm
  have hlw : LowSplit E w ((insert x A).erase w) B :=
    LowSplit.of_smark hC hl.1 (hl.tight hC) hw hwl.2
  have hlw' : LowSplit E w B ((insert x A).erase w) := hlw.symm
  have hyTw : y ∈ smark E w B := by
    rcases hlw.nbr hC (by rwa [pair_comm]) hyw' with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hyx h'
      · exact hyA h'
    · exact h.2
  have hyT : y ∈ smark E x B := by
    rcases hl.nbr hC hxy hyx with h | h
    · exact absurd h.1 hyA
    · exact h.2
  have hy'T : y' ∈ smark E x B := by
    rcases hl.nbr hC hxy' hy'x with h | h
    · exact absurd h.1 (fun h' => disjoint_left.mp hdis h' hy')
    · exact h.2
  have hy'I : y' ∈ (smark E x B).erase x ∩ (smark E w B).erase w := by
    refine mark_both_nbrs (F := inside E (insert x B)) (h := x) (hC.wf_side _)
      (hlB.1.1.not_hcol_side hC.ncol) (hlB.1.sideOpt hC (hlB.tight hC))
      (self_mem_smark hC hlB.1) ?_ ?_ ⟨y, ?_⟩ ?_
      (mem_inside.mpr ⟨hxy', pair_sub (mem_insert_self _ _) (mem_insert_of_mem hy')⟩) hy'x
    · exact fun v hv => (mem_erase.mp (mem_inter.mp hv).1).2
    · exact fun h => (mem_erase.mp (mem_inter.mp h).1).1 rfl
    · exact mem_inter.mpr ⟨mem_erase.mpr ⟨hyx, hyT⟩, mem_erase.mpr ⟨hyw', hyTw⟩⟩
    · rintro e he hxe ⟨u, hue, hu⟩ v hv
      obtain ⟨heE, heB⟩ := mem_inside.mp he
      have huT : u ∈ smark E x B := (mem_erase.mp (mem_inter.mp hu).1).2
      have huTw : u ∈ smark E w B := (mem_erase.mp (mem_inter.mp hu).2).2
      have heB₀ : ∀ t ∈ e, t ∈ B := fun t ht =>
        (mem_insert.mp (heB ht)).resolve_left (fun h : t = x => hxe (h ▸ ht))
      have hvB : v ∈ B := heB₀ v hv
      have heB' : e ⊆ insert w B := fun t ht => mem_insert_of_mem (heB₀ t ht)
      exact mem_inter.mpr
        ⟨mem_erase.mpr ⟨fun h : v = x => hxB (h ▸ hvB),
          smark_closed hC hlB.1 (hlB.tight hC) heE heB hue huT hv⟩,
        mem_erase.mpr ⟨fun h : v = w => hwB (h ▸ hvB),
          smark_closed hC hlw'.1 (hlw'.tight hC) heE heB' hue huTw hv⟩⟩
  have hy'Tw : y' ∈ smark E w B := (mem_erase.mp (mem_inter.mp hy'I).2).2
  obtain ⟨a, b, hab, -, -, ha, hb, hea, heb, -⟩ := smark_pair hC hlw' hy'Tw
  by_cases haw : a = w
  · rw [pair_comm, ← haw]
    exact hea
  by_cases hbw : b = w
  · rw [pair_comm, ← hbw]
    exact heb
  exfalso
  have haB : a ∈ B := (mem_insert.mp (smark_subset ha)).resolve_left haw
  have hbB : b ∈ B := (mem_insert.mp (smark_subset hb)).resolve_left hbw
  obtain ⟨r, -, -, -, -, hall⟩ := smark_other hC hlB hy'T (a := x)
    (by rwa [pair_comm]) (mem_insert_self _ _)
  have h1 := (hall a hea (mem_insert_of_mem haB)).resolve_left (fun h : a = x => hxB (h ▸ haB))
  have h2 := (hall b heb (mem_insert_of_mem hbB)).resolve_left (fun h : b = x => hxB (h ▸ hbB))
  exact hab (h1.trans h2.symm)

/-- **The returning argument.**  The output of the walk gives an ordinary five-clique or a `K₅`
minus an edge on three lows and two removable vertices of degree five. -/
theorem k5minus_of_retInput (hC : Ctx E) (h : RetInput E) :
    (∃ Q : Finset V, Q.card = 5 ∧ OClique E Q) ∨ ∃ l₁ l₂ l₃ p q, K5Minus E l₁ l₂ l₃ p q := by
  obtain ⟨x, A, B, z, z', y, hl, hz, hzl, hzx, hxz, hz', hz'x, hz'z, hxz', hyl, hyB, hyz, hyz'⟩ := h
  have hdis : Disjoint A B := hl.1.1.2.2.1
  have hxA : x ∉ A := hl.1.1.notMem_left
  have hxB : x ∉ B := hl.1.1.notMem_right
  have hzA : z ∈ A := (mem_insert.mp (smark_subset hz)).resolve_left hzx
  have hz'A : z' ∈ A := (mem_insert.mp (smark_subset hz')).resolve_left hz'x
  have hzB : z ∉ B := fun h => disjoint_left.mp hdis hzA h
  have hz'B : z' ∉ B := fun h => disjoint_left.mp hdis hz'A h
  have hyA : y ∉ A := fun h => disjoint_left.mp hdis h hyB
  have hyx : y ≠ x := fun h : y = x => hxB (h ▸ hyB)
  have hyz_ne : y ≠ z := fun h : y = z => hzB (h ▸ hyB)
  have hyz'_ne : y ≠ z' := fun h : y = z' => hz'B (h ▸ hyB)
  have hlB : LowSplit E x B A := hl.symm
  have hxS : x ∈ smark E x A := self_mem_smark hC hl.1
  have hxT : x ∈ smark E x B := self_mem_smark hC hlB.1
  -- Step 1: move the hole to `z`
  have hl1 : LowSplit E z ((insert x A).erase z) B :=
    LowSplit.of_smark hC hl.1 (hl.tight hC) hz hzl.2
  have hl1' : LowSplit E z B ((insert x A).erase z) := hl1.symm
  have hy1 : y ∈ smark E z B := by
    rcases hl1.nbr hC (by rwa [pair_comm]) hyz_ne with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hyx h'
      · exact hyA h'
    · exact h.2
  -- Step 2: move the hole to `y`
  have hl2 : LowSplit E y ((insert z B).erase y) ((insert x A).erase z) :=
    LowSplit.of_smark hC hl1'.1 (hl1'.tight hC) hy1 hyl.2
  have hl2' : LowSplit E y ((insert x A).erase z) ((insert z B).erase y) := hl2.symm
  have hz'2 : z' ∈ smark E y ((insert x A).erase z) := by
    rcases hl2.nbr hC hyz' hyz'_ne.symm with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hz'z h'
      · exact hz'B h'
    · exact h.2
  have hxA1 : x ∈ (insert x A).erase z := mem_erase.mpr ⟨hzx.symm, mem_insert_self _ _⟩
  have hz'A1 : z' ∈ (insert x A).erase z := mem_erase.mpr ⟨hz'z, mem_insert_of_mem hz'A⟩
  have hz'x_edge : ({z', x} : Finset V) ∈ E := by
    rwa [pair_comm]
  have hzz' : ({z, z'} : Finset V) ∈ E := by
    obtain ⟨b, hbx, -, hbS, hb, -⟩ := smark_other hC hl hz' (a := x) hz'x_edge
      (mem_insert_self _ _)
    obtain ⟨r, -, -, -, -, hall⟩ := smark_other hC hl2' hz'2 (a := y)
      (by rwa [pair_comm]) (mem_insert_self _ _)
    have hr : x = r := (hall x hz'x_edge (mem_insert_of_mem hxA1)).resolve_left hyx.symm
    by_cases hbz : b = z
    · rw [pair_comm, ← hbz]
      exact hb
    · exfalso
      have hbA : b ∈ A := (mem_insert.mp (smark_subset hbS)).resolve_left hbx
      have hbA1 : b ∈ (insert x A).erase z := mem_erase.mpr ⟨hbz, smark_subset hbS⟩
      rcases hall b hb (mem_insert_of_mem hbA1) with h | h
      · exact hyA (h ▸ hbA)
      · exact hbx (h.trans hr.symm)
  have hx2 : x ∈ smark E y ((insert x A).erase z) :=
    smark_closed hC hl2'.1 (hl2'.tight hC) hz'x_edge
      (pair_sub (mem_insert_of_mem hz'A1) (mem_insert_of_mem hxA1)) (by simp) hz'2 (by simp)
  have hxy : ({x, y} : Finset V) ∈ E := by
    obtain ⟨b, hbz', -, hbT, hb, -⟩ := smark_other hC hl2' hx2 (a := z') hxz'
      (mem_insert_of_mem hz'A1)
    rcases mem_insert.mp (smark_subset hbT) with h | h
    · rw [← h]
      exact hb
    · exfalso
      obtain ⟨hbz, hbxA⟩ := mem_erase.mp h
      obtain ⟨r, -, -, -, -, hall⟩ := smark_other hC hl hxS (a := z) hxz
        (mem_insert_of_mem hzA)
      have hr : z' = r := (hall z' hxz' (mem_insert_of_mem hz'A)).resolve_left hz'z
      rcases hall b hb hbxA with h' | h'
      · exact hbz h'
      · exact hbz' (h'.trans hr.symm)
  -- Step 3: the other neighbour `y'` of `x` on the side `B`
  obtain ⟨y', hy'y, hy'x, hy'T, hxy', -⟩ := smark_other hC hlB hxT (a := y) hxy
    (mem_insert_of_mem hyB)
  have hy'B : y' ∈ B := (mem_insert.mp (smark_subset hy'T)).resolve_left hy'x
  have hy'A : y' ∉ A := fun h => disjoint_left.mp hdis h hy'B
  have hy'z : y' ≠ z := fun h : y' = z => hzB (h ▸ hy'B)
  have hy'z' : y' ≠ z' := fun h : y' = z' => hz'B (h ▸ hy'B)
  have hy'x_edge : ({y', x} : Finset V) ∈ E := by
    rw [pair_comm]
    exact hxy'
  have hzy' : ({z, y'} : Finset V) ∈ E :=
    ret_cross hC hl hz hzl hzx hyB hyz hxy hy'B hxy'
  -- Step 4: move the hole back to `x`
  have hl3 : LowSplit E x ((insert y ((insert x A).erase z)).erase x) ((insert z B).erase y) :=
    LowSplit.of_smark hC hl2'.1 (hl2'.tight hC) hx2 hl.2
  have hl3' : LowSplit E x ((insert z B).erase y) ((insert y ((insert x A).erase z)).erase x) :=
    hl3.symm
  have hy'3 : y' ∈ smark E x ((insert z B).erase y) := by
    rcases hl3.nbr hC hxy' hy'x with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hy'y h'
      · rcases mem_insert.mp (mem_erase.mp h').2 with h'' | h''
        · exact hy'x h''
        · exact hy'A h''
    · exact h.2
  have hyy' : ({y, y'} : Finset V) ∈ E := by
    obtain ⟨w, hwx, -, hwT, hw, -⟩ := smark_other hC hlB hy'T (a := x) hy'x_edge
      (mem_insert_self _ _)
    have hwB : w ∈ B := (mem_insert.mp (smark_subset hwT)).resolve_left hwx
    by_cases hwy : w = y
    · rw [pair_comm, ← hwy]
      exact hw
    · exfalso
      obtain ⟨r, -, -, -, -, hall⟩ := smark_other hC hl3' hy'3 (a := x) hy'x_edge
        (mem_insert_self _ _)
      have hzB2 : z ∈ (insert z B).erase y := mem_erase.mpr ⟨hyz_ne.symm, mem_insert_self _ _⟩
      have hr : z = r :=
        (hall z (by rwa [pair_comm]) (mem_insert_of_mem hzB2)).resolve_left hzx
      have hwB2 : w ∈ (insert z B).erase y := mem_erase.mpr ⟨hwy, mem_insert_of_mem hwB⟩
      rcases hall w hw (mem_insert_of_mem hwB2) with h | h
      · exact hwx h
      · have hwz : w = z := h.trans hr.symm
        exact hzB (hwz ▸ hwB)
  -- Step 5
  have hz'rem : Rem E 4 z' := rem_of_mem_smark hC hl.1 (hl.tight hC) hz'
  have hy'rem : Rem E 4 y' := rem_of_mem_smark hC hlB.1 (hlB.tight hC) hy'T
  have hclique : ({z', y'} : Finset V) ∈ E → ∃ Q : Finset V, Q.card = 5 ∧ OClique E Q := by
    intro hz'y'
    refine ⟨{x, z, z', y, y'}, ?_, ?_⟩
    · exact card_five hzx.symm hz'x.symm hyx.symm hy'x.symm hz'z.symm hyz_ne.symm hy'z.symm
        hyz'_ne.symm hy'z'.symm hy'y.symm
    · exact oclique_five hxz hxz' hxy hxy' hzz' (by rwa [pair_comm]) hzy'
        (by rwa [pair_comm]) hz'y' hyy'
  rcases hdeg_of_mem_smark hC hl.1 (hl.tight hC) hz' with hz4 | hz5
  · exact Or.inl (hclique (ret_cross hC hl hz' ⟨hz'rem, hz4⟩ hz'x hyB hyz' hxy hy'B hxy'))
  rcases hdeg_of_mem_smark hC hlB.1 (hlB.tight hC) hy'T with hy4 | hy5
  · refine Or.inl (hclique ?_)
    have hl4 : LowSplit E y' ((insert x B).erase y') A :=
      LowSplit.of_smark hC hlB.1 (hlB.tight hC) hy'T hy4
    have hl4' : LowSplit E y' A ((insert x B).erase y') := hl4.symm
    have hz4' : z ∈ smark E y' A := by
      rcases hl4.nbr hC (by rwa [pair_comm]) hy'z.symm with h | h
      · exfalso
        rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
        · exact hzx h'
        · exact hzB h'
      · exact h.2
    have hz'4 : z' ∈ smark E y' A :=
      smark_closed hC hl4'.1 (hl4'.tight hC) hzz'
        (pair_sub (mem_insert_of_mem hzA) (mem_insert_of_mem hz'A)) (by simp) hz4' (by simp)
    obtain ⟨a, b, hab, -, -, ha, hb, hea, heb, -⟩ := smark_pair hC hl4' hz'4
    by_cases hay : a = y'
    · rw [← hay]
      exact hea
    by_cases hby : b = y'
    · rw [← hby]
      exact heb
    exfalso
    have haA : a ∈ A := (mem_insert.mp (smark_subset ha)).resolve_left hay
    have hbA : b ∈ A := (mem_insert.mp (smark_subset hb)).resolve_left hby
    obtain ⟨r, -, -, -, -, hall⟩ := smark_other hC hl hz' (a := x) hz'x_edge
      (mem_insert_self _ _)
    have h1 := (hall a hea (mem_insert_of_mem haA)).resolve_left (fun h : a = x => hxA (h ▸ haA))
    have h2 := (hall b heb (mem_insert_of_mem hbA)).resolve_left (fun h : b = x => hxA (h ▸ hbA))
    exact hab (h1.trans h2.symm)
  · exact Or.inr ⟨x, z, y, z', y', hl.low, hzl, hyl, hz'rem, hz5, hy'rem, hy5, hy'z'.symm,
      hxz, hxy, by rwa [pair_comm], hxz', hzz', hyz', hxy', hzy', hyy'⟩

end BK9.Hyper
