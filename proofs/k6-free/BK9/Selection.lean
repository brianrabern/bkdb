import Mathlib.Combinatorics.Hall.Basic
import BK9.FourColours

/-!
# Distinct colours from lists (Hall's theorem, from Mathlib)

`clique_sdr`: if every subset `K'` of `K` has at least `|K'|` colours in the union of its lists,
the vertices of `K` can be given distinct colours from their lists.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

theorem clique_sdr {K : Finset V} {L : V → Finset ℕ}
    (hall : ∀ K' ⊆ K, K'.card ≤ (K'.biUnion L).card) :
    ∃ γ : V → ℕ, (∀ u ∈ K, γ u ∈ L u) ∧ Set.InjOn γ K := by
  classical
  have h := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun u : {v // v ∈ K} => L u.1)).mp (by
      intro s
      have hsub : s.map (Function.Embedding.subtype _) ⊆ K := by
        intro v hv
        obtain ⟨u, -, rfl⟩ := mem_map.mp hv
        exact u.2
      have h1 := hall _ hsub
      rw [card_map] at h1
      refine h1.trans (le_of_eq ?_)
      congr 1
      ext a
      simp only [mem_biUnion, mem_map, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨v, ⟨u, hu, rfl⟩, ha⟩
        exact ⟨u, hu, ha⟩
      · rintro ⟨u, hu, ha⟩
        exact ⟨u.1, ⟨u, hu, rfl⟩, ha⟩)
  obtain ⟨f, hinj, hf⟩ := h
  refine ⟨fun v => if hv : v ∈ K then f ⟨v, hv⟩ else 0, ?_, ?_⟩
  · intro u hu
    simp only [hu, dite_true]
    exact hf ⟨u, hu⟩
  · intro a ha b hb hab
    simp only [mem_coe] at ha hb
    simp only [ha, hb, dite_true] at hab
    exact congrArg Subtype.val (hinj hab)

end BK9.Hyper

/-!
# Interface for the matching theorem

* `MHyp E`: the hypotheses of the theorem for the hypergraph `E`.
* `HasK6 E`: an ordinary six-clique.
* `IHyp E`: the induction hypothesis, i.e. the theorem for all hypergraphs with fewer vertices.
* `XSel E X`: the outcome of §4.1, the choice of the independent set `X`.  Writing
  `V = verts E \ X` and `EV = inside E V`: `EV` satisfies the hypotheses `Ctx` of the four-colour
  lemma and has a removable vertex; a vertex removable in `EV` is removable in `E` and has an edge
  whose other members all lie in `X`; if moreover it has degree five in `EV`, it has degree six in
  `E` and those other members are all removable of degree six.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- The hypotheses of the matching theorem. -/
structure MHyp (E : Finset (Finset V)) : Prop where
  wf : WF E
  ncol : ¬ HCol E 5
  exR : ∃ v, Rem E 5 v
  deg6 : ∀ v, Rem E 5 v → hdeg E v ≤ 6
  mat : ∀ v a b, Rem E 5 v → hdeg E v = 6 → Rem E 5 a → hdeg E a = 6 → Rem E 5 b →
    hdeg E b = 6 → OAdj E v a → OAdj E v b → a = b

/-- `E` has an ordinary six-clique. -/
def HasK6 (E : Finset (Finset V)) : Prop := ∃ Q : Finset V, Q.card = 6 ∧ OClique E Q

/-- The matching theorem holds for every hypergraph with fewer vertices than `E`. -/
def IHyp (E : Finset (Finset V)) : Prop :=
  ∀ E' : Finset (Finset V), (verts E').card < (verts E).card → MHyp E' → HasK6 E'

/-- The choice of `X` in §4.1. -/
structure XSel (E : Finset (Finset V)) (X : Finset V) : Prop where
  sub : X ⊆ verts E
  indep : ∀ e ∈ E, ¬ e ⊆ X
  ctx : Ctx (inside E (verts E \ X))
  exR : ∃ d, Rem (inside E (verts E \ X)) 4 d
  remJ : ∀ v, Rem (inside E (verts E \ X)) 4 v → Rem E 5 v
  edgeX : ∀ v, Rem (inside E (verts E \ X)) 4 v → ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X
  contact : ∀ v, Rem (inside E (verts E \ X)) 4 v → hdeg (inside E (verts E \ X)) v = 5 →
    hdeg E v = 6 ∧ ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X ∧
      ∀ w ∈ e, w ≠ v → (Rem E 5 w ∧ hdeg E w = 6)

end BK9.Hyper

/-!
# The choice of the independent set `X`

`exists_xsel`: under the hypotheses `MHyp E` of the matching theorem there is a set `X` with
`XSel E X`.

A *candidate* (`Cand`) is an independent set `X ⊆ verts E` whose complement side
`inside E (verts E \ X)` has a vertex removable for four colours.  Among candidates we

1. maximise `X.card` (`Cl1`);
2. maximise the number of high vertices in `X` (`Cl2`; high = removable of degree six in `E`);
3. minimise the number of active edges (`Cl3`; an edge is active if it has at least three members
   and exactly one of them outside `X`);
4. fix `X₀` in `Cl3` and, among the members of `Cl3` with the same active edges as `X₀`, maximise
   the number of vertices of `X₀` outside `X`.

The trade lemmas (`trade_edge`, `trade_cand`, `trade_cl2`, `trade_active`, `trade_cl3`) exchange a
removable vertex `v` of degree five in the complement side with a member `w ∈ X` of its contact
edge.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V] {E : Finset (Finset V)}

/-- Removable of degree six. -/
def High (E : Finset (Finset V)) (v : V) : Prop := Rem E 5 v ∧ hdeg E v = 6

/-- A candidate: an independent set whose complement side has a removable vertex. -/
def Cand (E : Finset (Finset V)) (X : Finset V) : Prop :=
  X ⊆ verts E ∧ (∀ e ∈ E, ¬ e ⊆ X) ∧ ∃ d, Rem (inside E (verts E \ X)) 4 d

/-- An independent side is 1-colourable. -/
theorem hcol_one_of_indep {Y : Finset V} (h : ∀ e ∈ E, ¬ e ⊆ Y) : HCol (inside E Y) 1 :=
  ⟨fun _ => 0, fun _ => Nat.zero_lt_one,
    fun e he => absurd (mem_inside.mp he).2 (h e (mem_inside.mp he).1)⟩

/-- Candidates exist: the fifth colour class of a colouring of `E - v`. -/
theorem exists_cand (hM : MHyp E) : ∃ X, Cand E X := by
  obtain ⟨v, c, hc1, hc2⟩ := hM.exR
  refine ⟨((verts E).erase v).filter (fun u => c u = 4), ?_, ?_, v, ?_⟩
  · exact (filter_subset _ _).trans (erase_subset _ _)
  · intro e he hsub
    have hv : v ∉ e := fun hv => (mem_erase.mp (mem_filter.mp (hsub hv)).1).1 rfl
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 e (mem_del.mpr ⟨he, hv⟩)
    exact hab ((mem_filter.mp (hsub ha)).2.trans (mem_filter.mp (hsub hb)).2.symm)
  · unfold Rem
    rw [del_inside]
    refine ⟨fun u => if c u < 4 then c u else 0, fun u => ?_, fun e he => ?_⟩
    · by_cases h : c u < 4
      · simp only [h, ite_true]
      · simp only [h, ite_false]
        norm_num
    · obtain ⟨heE, hsub⟩ := mem_inside.mp he
      have hlt : ∀ x ∈ e, c x < 4 := by
        intro x hx
        have h1 := mem_erase.mp (hsub hx)
        have h2 := mem_sdiff.mp h1.2
        have h3 : c x ≠ 4 := fun h => h2.2 (mem_filter.mpr ⟨mem_erase.mpr ⟨h1.1, h2.1⟩, h⟩)
        have := hc1 x
        omega
      have hv : v ∉ e := fun hv => (mem_erase.mp (hsub hv)).1 rfl
      obtain ⟨a, ha, b, hb, hab⟩ := hc2 e (mem_del.mpr ⟨heE, hv⟩)
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [hlt a ha, hlt b hb, ite_true]
      exact hab

/-! ### Facts for an independent set -/

/-- (F1) The complement side of an independent set is not 4-colourable. -/
theorem ncol_side (hM : MHyp E) {X : Finset V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) : ¬ HCol (inside E (verts E \ X)) 4 := by
  intro h
  refine hM.ncol (hcol_add (a := 4) (b := 1) h (hcol_one_of_indep hind) ?_ sdiff_disjoint
    (by norm_num))
  intro e he
  rw [sdiff_union_of_subset hsub]
  exact subset_verts he

/-- (F2) A vertex removable in the complement side is removable in `E`. -/
theorem rem_lift {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) 4 v) : Rem E 5 v := by
  unfold Rem at hr ⊢
  rw [del_inside] at hr
  refine hcol_add (a := 4) (b := 1) (X := (verts E \ X).erase v) (Y := X) (hr.mono ?_) ?_ ?_ ?_
    (by norm_num)
  · exact fun e he => mem_inside.mpr ⟨(mem_del.mp (mem_inside.mp he).1).1, (mem_inside.mp he).2⟩
  · exact hcol_one_of_indep fun e he => hind e (mem_del.mp he).1
  · intro e he x hx
    obtain ⟨heE, hve⟩ := mem_del.mp he
    by_cases hxX : x ∈ X
    · exact mem_union_right _ hxX
    · exact mem_union_left _ (mem_erase.mpr ⟨fun h : x = v => hve (h ▸ hx),
        mem_sdiff.mpr ⟨subset_verts heE hx, hxX⟩⟩)
  · exact disjoint_left.mpr fun x hx hxX => (mem_sdiff.mp (mem_erase.mp hx).2).2 hxX

/-- (F3) A vertex removable in the complement side has an edge whose other members lie in `X`. -/
theorem edge_of_rem (hM : MHyp E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) 4 v) : ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X := by
  by_contra hno
  have hno' : ∀ e ∈ E, v ∈ e → ¬ e.erase v ⊆ X := fun e he hv hs => hno ⟨e, he, hv, hs⟩
  unfold Rem at hr
  rw [del_inside] at hr
  refine hM.ncol (hcol_add (a := 4) (b := 1) (X := (verts E \ X).erase v) (Y := insert v X) hr
    (hcol_one_of_indep ?_) ?_ ?_ (by norm_num))
  · intro e he hsub
    by_cases hv : v ∈ e
    · exact hno' e he hv fun x hx =>
        (mem_insert.mp (hsub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    · exact hind e he fun x hx =>
        (mem_insert.mp (hsub hx)).resolve_left fun h : x = v => hv (h ▸ hx)
  · intro e he x hx
    by_cases hxv : x = v
    · exact mem_union_right _ (hxv ▸ mem_insert_self _ _)
    · by_cases hxX : x ∈ X
      · exact mem_union_right _ (mem_insert_of_mem hxX)
      · exact mem_union_left _ (mem_erase.mpr ⟨hxv, mem_sdiff.mpr ⟨subset_verts he hx, hxX⟩⟩)
  · refine disjoint_left.mpr fun x hx hxX => ?_
    rcases mem_insert.mp hxX with h | h
    · exact (mem_erase.mp hx).1 h
    · exact (mem_sdiff.mp (mem_erase.mp hx).2).2 h

/-- A vertex removable in the complement side lies outside `X`. -/
theorem rem_mem (hM : MHyp E) {X : Finset V} {v : V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) (hr : Rem (inside E (verts E \ X)) 4 v) : v ∈ verts E \ X := by
  have h4 := le_hdeg_of_rem (hM.wf.mono (inside_subset _ _)) (ncol_side hM hsub hind) hr
  obtain ⟨e, he, hve⟩ := mem_verts.mp (hdeg_pos_iff.mp (lt_of_lt_of_le (by norm_num) h4))
  exact (mem_inside.mp he).2 hve

/-- An edge through `v` whose other members lie in `X` is not inside the complement side. -/
theorem edge_not_inside (hwf : WF E) {X e : Finset V} {v : V} (he : e ∈ E) (hv : v ∈ e)
    (hs : e.erase v ⊆ X) : ¬ e ⊆ verts E \ X := by
  intro h
  obtain ⟨h1, h2⟩ := pick_spec (hwf e he) hv
  exact (mem_sdiff.mp (h h1)).2 (hs (mem_erase.mpr ⟨h2, h1⟩))

/-- (F4) A vertex removable in the complement side loses at least one edge there. -/
theorem hdeg_side_succ (hM : MHyp E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) 4 v) :
    hdeg (inside E (verts E \ X)) v + 1 ≤ hdeg E v := by
  obtain ⟨e, he, hv, hs⟩ := edge_of_rem hM hind hr
  exact hdeg_succ_le (inside_subset _ _) he
    (fun h => edge_not_inside hM.wf he hv hs (mem_inside.mp h).2) hv

/-- If the other members of `e` lie in `X`, then `v` is the only member of `e` outside `X`. -/
theorem inter_eq_singleton {X e : Finset V} {v : V} (hv : v ∈ e) (hvD : v ∈ verts E \ X)
    (hs : e.erase v ⊆ X) : e ∩ (verts E \ X) = {v} := by
  ext x
  rw [mem_inter, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    exact (mem_sdiff.mp h2).2 (hs (mem_erase.mpr ⟨hne, h1⟩))
  · rintro rfl
    exact ⟨hv, hvD⟩

/-! ### The trade -/

/-- A removable vertex of degree five in the complement side has degree six in `E`, and exactly
one of its edges is not inside the complement side. -/
theorem trade_edge (hM : MHyp E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) 4 v) (hd : hdeg (inside E (verts E \ X)) v = 5) :
    hdeg E v = 6 ∧ ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X ∧
      ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X := by
  have h6 : hdeg E v = 6 := by
    have h1 := hdeg_side_succ hM hind hr
    have h2 := hM.deg6 v (rem_lift hind hr)
    omega
  obtain ⟨e, he, hv, hs⟩ := edge_of_rem hM hind hr
  refine ⟨h6, e, he, hv, hs, fun g hg hvg hge => ?_⟩
  by_contra hns
  have hsubset : (inside E (verts E \ X)).filter (fun f => v ∈ f)
      ⊆ ((E.filter fun f => v ∈ f).erase e).erase g := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
    obtain ⟨hfE, hfs⟩ := mem_inside.mp hf1
    exact mem_erase.mpr ⟨fun h : f = g => hns (h ▸ hfs),
      mem_erase.mpr ⟨fun h : f = e => edge_not_inside hM.wf he hv hs (h ▸ hfs),
        mem_filter.mpr ⟨hfE, hf2⟩⟩⟩
  have hcard := card_le_card hsubset
  have hge' : g ∈ (E.filter fun f => v ∈ f).erase e :=
    mem_erase.mpr ⟨hge, mem_filter.mpr ⟨hg, hvg⟩⟩
  rw [card_erase_of_mem hge', card_erase_of_mem (mem_filter.mpr ⟨he, hv⟩)] at hcard
  unfold hdeg at hd h6
  omega

/-- Exchanging `v` with a member `w` of its contact edge gives a candidate of the same size. -/
theorem trade_cand (hM : MHyp E) {X e : Finset V} {v w : V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) (hr : Rem (inside E (verts E \ X)) 4 v)
    (hvD : v ∈ verts E \ X) (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v) :
    Cand E (insert v (X.erase w)) ∧ (insert v (X.erase w)).card = X.card := by
  have hwX : w ∈ X := hs (mem_erase.mpr ⟨hwv, hw⟩)
  have hvX : v ∉ X := (mem_sdiff.mp hvD).2
  refine ⟨⟨?_, ?_, w, ?_⟩, ?_⟩
  · exact insert_subset (mem_sdiff.mp hvD).1 ((erase_subset _ _).trans hsub)
  · intro e' he' hsub'
    by_cases hve' : v ∈ e'
    · by_cases hee : e' = e
      · rcases mem_insert.mp (hsub' (hee ▸ hw)) with h | h
        · exact hwv h
        · exact (mem_erase.mp h).1 rfl
      · obtain ⟨h1, h2⟩ := pick_spec (hM.wf e' he') hve'
        have h3 := (mem_insert.mp (hsub' h1)).resolve_left h2
        exact (mem_sdiff.mp (hoth e' he' hve' hee h1)).2 (mem_erase.mp h3).2
    · exact hind e' he' fun x hx =>
        (mem_erase.mp ((mem_insert.mp (hsub' hx)).resolve_left
          fun h : x = v => hve' (h ▸ hx))).2
  · unfold Rem at hr ⊢
    rw [del_inside] at hr ⊢
    have heq : (verts E \ insert v (X.erase w)).erase w = (verts E \ X).erase v := by
      ext x
      simp only [mem_erase, mem_sdiff, mem_insert]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun h => h3 (Or.inl h), h2, fun h => h3 (Or.inr ⟨h1, h⟩)⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun h : x = w => h3 (h ▸ hwX), h2, fun h => h.elim h1 fun h' => h3 h'.2⟩
    rw [heq]
    exact hr
  · rw [card_insert_of_notMem (fun h => hvX (mem_erase.mp h).2), card_erase_of_mem hwX]
    have := card_pos.mpr ⟨w, hwX⟩
    omega

open Classical in
/-- The number of high vertices in `X`. -/
noncomputable def hcount (E : Finset (Finset V)) (X : Finset V) : ℕ :=
  (X.filter fun v => High E v).card

theorem hcount_swap_eq {X : Finset V} {v w : V} (hvX : v ∉ X) (hwX : w ∈ X) (hv : High E v)
    (hw : High E w) : hcount E (insert v (X.erase w)) = hcount E X := by
  classical
  unfold hcount
  have hwm : w ∈ X.filter fun u => High E u := mem_filter.mpr ⟨hwX, hw⟩
  have hvm : v ∉ (X.filter fun u => High E u).erase w :=
    fun h => hvX (mem_filter.mp (mem_erase.mp h).2).1
  rw [filter_insert, ite_eq_left hv, filter_erase, card_insert_of_notMem hvm, card_erase_of_mem hwm]
  have := card_pos.mpr ⟨w, hwm⟩
  omega

theorem hcount_swap_lt {X : Finset V} {v w : V} (hvX : v ∉ X) (hv : High E v)
    (hw : ¬ High E w) : hcount E X < hcount E (insert v (X.erase w)) := by
  classical
  unfold hcount
  have hwm : w ∉ X.filter fun u => High E u := fun h => hw (mem_filter.mp h).2
  have hvm : v ∉ X.filter fun u => High E u := fun h => hvX (mem_filter.mp h).1
  rw [filter_insert, ite_eq_left hv, filter_erase, erase_eq_of_notMem hwm, card_insert_of_notMem hvm]
  omega

/-- Candidates of maximum size. -/
def Cl1 (E : Finset (Finset V)) (X : Finset V) : Prop :=
  Cand E X ∧ ∀ Y, Cand E Y → Y.card ≤ X.card

/-- ... with the maximum number of high vertices. -/
def Cl2 (E : Finset (Finset V)) (X : Finset V) : Prop :=
  Cl1 E X ∧ ∀ Y, Cl1 E Y → hcount E Y ≤ hcount E X

/-- The edges with at least three members, exactly one of them outside `X`. -/
def Active (E : Finset (Finset V)) (X : Finset V) : Finset (Finset V) :=
  E.filter fun e => 3 ≤ e.card ∧ (e ∩ (verts E \ X)).card = 1

/-- ... with the minimum number of active edges. -/
def Cl3 (E : Finset (Finset V)) (X : Finset V) : Prop :=
  Cl2 E X ∧ ∀ Y, Cl2 E Y → (Active E X).card ≤ (Active E Y).card

omit [DecidableEq V] in
theorem exists_max_of {P : Finset V → Prop} (f : Finset V → ℕ) (W : Finset V)
    (hP : ∀ X, P X → X ⊆ W) (hex : ∃ X, P X) : ∃ X, P X ∧ ∀ Y, P Y → f Y ≤ f X := by
  classical
  obtain ⟨X₀, h₀⟩ := hex
  obtain ⟨X, hX, hmax⟩ := exists_max_image (W.powerset.filter P) f
    ⟨X₀, mem_filter.mpr ⟨mem_powerset.mpr (hP X₀ h₀), h₀⟩⟩
  exact ⟨X, (mem_filter.mp hX).2,
    fun Y hY => hmax Y (mem_filter.mpr ⟨mem_powerset.mpr (hP Y hY), hY⟩)⟩

omit [DecidableEq V] in
theorem exists_min_of {P : Finset V → Prop} (f : Finset V → ℕ) (W : Finset V)
    (hP : ∀ X, P X → X ⊆ W) (hex : ∃ X, P X) : ∃ X, P X ∧ ∀ Y, P Y → f X ≤ f Y := by
  classical
  obtain ⟨X₀, h₀⟩ := hex
  obtain ⟨X, hX, hmin⟩ := exists_min_image (W.powerset.filter P) f
    ⟨X₀, mem_filter.mpr ⟨mem_powerset.mpr (hP X₀ h₀), h₀⟩⟩
  exact ⟨X, (mem_filter.mp hX).2,
    fun Y hY => hmin Y (mem_filter.mpr ⟨mem_powerset.mpr (hP Y hY), hY⟩)⟩

theorem exists_cl3 (hM : MHyp E) : ∃ X, Cl3 E X := by
  have h1 : ∃ X, Cl1 E X :=
    exists_max_of (P := Cand E) card (verts E) (fun X h => h.1) (exists_cand hM)
  have h2 : ∃ X, Cl2 E X :=
    exists_max_of (P := Cl1 E) (hcount E) (verts E) (fun X h => h.1.1) h1
  exact exists_min_of (P := Cl2 E) (fun X => (Active E X).card) (verts E)
    (fun X h => h.1.1.1) h2

/-- In `Cl2`, every other member of the contact edge is high, and the exchange stays in `Cl2`. -/
theorem trade_cl2 (hM : MHyp E) {X e : Finset V} {v w : V} (hX : Cl2 E X)
    (hr : Rem (inside E (verts E \ X)) 4 v) (hd : hdeg (inside E (verts E \ X)) v = 5)
    (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v) :
    High E w ∧ Cl2 E (insert v (X.erase w)) := by
  have hsub := hX.1.1.1
  have hind := hX.1.1.2.1
  have hvD := rem_mem hM hsub hind hr
  have hvH : High E v := ⟨rem_lift hind hr, (trade_edge hM hind hr hd).1⟩
  obtain ⟨hc, hcard⟩ := trade_cand hM hsub hind hr hvD hs hoth hw hwv
  have hwX : w ∈ X := hs (mem_erase.mpr ⟨hwv, hw⟩)
  have hvX : v ∉ X := (mem_sdiff.mp hvD).2
  have hc1 : Cl1 E (insert v (X.erase w)) :=
    ⟨hc, fun Y hY => by rw [hcard]; exact hX.1.2 Y hY⟩
  have hwH : High E w := by
    by_contra hn
    have h1 := hcount_swap_lt (X := X) hvX hvH hn
    have h2 := hX.2 _ hc1
    omega
  exact ⟨hwH, hc1, fun Y hY => by rw [hcount_swap_eq hvX hwX hvH hwH]; exact hX.2 Y hY⟩

/-- If the contact edge is large, the exchange creates no active edge. -/
theorem trade_active {X e : Finset V} {v w : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hvD : v ∈ verts E \ X) (he : e ∈ E) (hv : v ∈ e) (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v)
    (h3 : 3 ≤ e.card) : Active E (insert v (X.erase w)) ⊆ Active E X := by
  have hwX : w ∈ X := hs (mem_erase.mpr ⟨hwv, hw⟩)
  have hvX : v ∉ X := (mem_sdiff.mp hvD).2
  have hD' : ∀ x, x ∈ verts E \ insert v (X.erase w) ↔
      x ∈ verts E ∧ x ≠ v ∧ (x = w ∨ x ∉ X) := by
    intro x
    simp only [mem_sdiff, mem_insert, mem_erase]
    tauto
  intro g hg
  obtain ⟨hgE, hg3, hg1⟩ := mem_filter.mp hg
  by_cases hge : g = e
  · rw [hge]
    exact mem_filter.mpr ⟨he, h3, by rw [inter_eq_singleton hv hvD hs, card_singleton]⟩
  · by_cases hwg : w ∈ g
    · exfalso
      obtain ⟨a, ha⟩ := card_eq_one.mp hg1
      have hwa : w ∈ g ∩ (verts E \ insert v (X.erase w)) :=
        mem_inter.mpr ⟨hwg, (hD' w).mpr ⟨subset_verts hgE hwg, hwv, Or.inl rfl⟩⟩
      have haw : a = w := by
        rw [ha] at hwa
        exact (mem_singleton.mp hwa).symm
      have hothers : ∀ x ∈ g, x ≠ w → x = v ∨ x ∈ X := by
        intro x hx hxw
        by_contra hno
        have hno1 : x ≠ v := fun h => hno (Or.inl h)
        have hno2 : x ∉ X := fun h => hno (Or.inr h)
        have hxa : x ∈ g ∩ (verts E \ insert v (X.erase w)) :=
          mem_inter.mpr ⟨hx, (hD' x).mpr ⟨subset_verts hgE hx, hno1, Or.inr hno2⟩⟩
        rw [ha, mem_singleton] at hxa
        exact hxw (hxa.trans haw)
      have hvg : v ∉ g := fun hvg => (mem_sdiff.mp (hoth g hgE hvg hge hwg)).2 hwX
      refine hind g hgE fun x hx => ?_
      by_cases hxw : x = w
      · rw [hxw]
        exact hwX
      · exact (hothers x hx hxw).resolve_left fun h : x = v => hvg (h ▸ hx)
    · have hvg : v ∉ g := by
        intro hvg
        have hgD := hoth g hgE hvg hge
        have hsub : g.erase v ⊆ g ∩ (verts E \ insert v (X.erase w)) := by
          intro x hx
          obtain ⟨hxv, hxg⟩ := mem_erase.mp hx
          exact mem_inter.mpr ⟨hxg, (hD' x).mpr
            ⟨subset_verts hgE hxg, hxv, Or.inr (mem_sdiff.mp (hgD hxg)).2⟩⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem hvg] at hc
        omega
      refine mem_filter.mpr ⟨hgE, hg3, ?_⟩
      have heq : g ∩ (verts E \ X) = g ∩ (verts E \ insert v (X.erase w)) := by
        ext x
        rw [mem_inter, mem_inter, hD', mem_sdiff]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, fun h : x = v => hvg (h ▸ h1), Or.inr h3⟩
        · rintro ⟨h1, h2, _, h3⟩
          exact ⟨h1, h2, h3.resolve_left fun h : x = w => hwg (h ▸ h1)⟩
      rw [heq]
      exact hg1

/-- In `Cl3` with a large contact edge, the exchange stays in `Cl3` with the same active edges. -/
theorem trade_cl3 (hM : MHyp E) {X e : Finset V} {v w : V} (hX : Cl3 E X)
    (hr : Rem (inside E (verts E \ X)) 4 v) (hd : hdeg (inside E (verts E \ X)) v = 5)
    (he : e ∈ E) (hv : v ∈ e) (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v)
    (h3 : 3 ≤ e.card) :
    Cl3 E (insert v (X.erase w)) ∧ Active E (insert v (X.erase w)) = Active E X := by
  have hsub := hX.1.1.1.1
  have hind := hX.1.1.1.2.1
  have hvD := rem_mem hM hsub hind hr
  have hc2 := (trade_cl2 hM hX.1 hr hd hs hoth hw hwv).2
  have hsubA := trade_active hind hvD he hv hs hoth hw hwv h3
  have heq := eq_of_subset_of_card_le hsubA (hX.2 _ hc2)
  exact ⟨⟨hc2, fun Y hY => by rw [heq]; exact hX.2 Y hY⟩, heq⟩

/-- With the final choice of `X`, a removable vertex of degree five in the complement side that
has a high neighbour outside `X` lies in the reference set `X₀`. -/
theorem key_mem (hM : MHyp E) {X X₀ : Finset V} {v v' : V} (hX : Cl3 E X)
    (hAct : Active E X = Active E X₀)
    (hmax : ∀ Y, Cl3 E Y ∧ Active E Y = Active E X₀ →
      ((verts E \ Y) ∩ X₀).card ≤ ((verts E \ X) ∩ X₀).card)
    (hr : Rem (inside E (verts E \ X)) 4 v) (hd : hdeg (inside E (verts E \ X)) v = 5)
    (hv' : High E v') (hadj : OAdj E v v') (hv'X : v' ∉ X) : v ∈ X₀ := by
  have hsub := hX.1.1.1.1
  have hind := hX.1.1.1.2.1
  have hvD := rem_mem hM hsub hind hr
  obtain ⟨h6, e, he, hv, hs, hoth⟩ := trade_edge hM hind hr hd
  have hvH : High E v := ⟨rem_lift hind hr, h6⟩
  obtain ⟨w, hw1, hwv⟩ : ∃ w, w ∈ e ∧ w ≠ v := ⟨_, pick_spec (hM.wf e he) hv⟩
  have hwX : w ∈ X := hs (mem_erase.mpr ⟨hwv, hw1⟩)
  by_cases h3 : 3 ≤ e.card
  · by_contra hv0
    have heA : e ∈ Active E X₀ := by
      rw [← hAct]
      exact mem_filter.mpr ⟨he, h3, by rw [inter_eq_singleton hv hvD hs, card_singleton]⟩
    obtain ⟨_, _, h1⟩ := mem_filter.mp heA
    obtain ⟨a, ha⟩ := card_eq_one.mp h1
    have hva : v ∈ e ∩ (verts E \ X₀) :=
      mem_inter.mpr ⟨hv, mem_sdiff.mpr ⟨(mem_sdiff.mp hvD).1, hv0⟩⟩
    have hw0 : w ∈ X₀ := by
      by_contra hw0
      have hwa : w ∈ e ∩ (verts E \ X₀) :=
        mem_inter.mpr ⟨hw1, mem_sdiff.mpr ⟨subset_verts he hw1, hw0⟩⟩
      rw [ha, mem_singleton] at hva hwa
      exact hwv (hwa.trans hva.symm)
    obtain ⟨hc3, hA'⟩ := trade_cl3 hM hX hr hd he hv hs hoth hw1 hwv h3
    have hle := hmax _ ⟨hc3, hA'.trans hAct⟩
    have hss : insert w ((verts E \ X) ∩ X₀) ⊆ (verts E \ insert v (X.erase w)) ∩ X₀ := by
      intro x hx
      rcases mem_insert.mp hx with hxw | hx
      · rw [hxw]
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨subset_verts he hw1,
          fun h => (mem_insert.mp h).elim hwv fun h' => (mem_erase.mp h').1 rfl⟩, hw0⟩
      · obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
        refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hx1).1, fun h => ?_⟩, hx2⟩
        rcases mem_insert.mp h with h | h
        · exact hv0 (h ▸ hx2)
        · exact (mem_sdiff.mp hx1).2 (mem_erase.mp h).2
    have hcard := card_le_card hss
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 hwX)] at hcard
    omega
  · exfalso
    have h2 := hM.wf e he
    have hecard : (e.erase v).card = 1 := by
      rw [card_erase_of_mem hv]
      omega
    obtain ⟨b, hb⟩ := card_eq_one.mp hecard
    have hwb : w = b := by
      have hwe : w ∈ e.erase v := mem_erase.mpr ⟨hwv, hw1⟩
      rw [hb] at hwe
      exact mem_singleton.mp hwe
    have hee : ({v, w} : Finset V) = e := by
      rw [hwb, ← hb, insert_erase hv]
    have hwH := (trade_cl2 hM hX.1 hr hd hs hoth hw1 hwv).1
    have hadj2 : OAdj E v w := ⟨hwv.symm, by rw [hee]; exact he⟩
    have hww := hM.mat v w v' hvH.1 hvH.2 hwH.1 hwH.2 hv'.1 hv'.2 hadj2 hadj
    exact hv'X (hww ▸ hwX)

/-- **§4.1.**  The choice of `X`. -/
theorem exists_xsel (hM : MHyp E) : ∃ X, XSel E X := by
  obtain ⟨X₀, hX₀⟩ := exists_cl3 hM
  obtain ⟨X, ⟨hX, hAct⟩, hmax⟩ :=
    exists_max_of (P := fun X => Cl3 E X ∧ Active E X = Active E X₀)
      (fun X => ((verts E \ X) ∩ X₀).card) (verts E) (fun X h => h.1.1.1.1.1) ⟨X₀, hX₀, rfl⟩
  have hmax' : ∀ Y, Cl3 E Y ∧ Active E Y = Active E X₀ →
      ((verts E \ Y) ∩ X₀).card ≤ ((verts E \ X) ∩ X₀).card := hmax
  have hsub := hX.1.1.1.1
  have hind := hX.1.1.1.2.1
  have hhigh : ∀ v, Rem (inside E (verts E \ X)) 4 v →
      hdeg (inside E (verts E \ X)) v = 5 → High E v :=
    fun v hr hd => ⟨rem_lift hind hr, (trade_edge hM hind hr hd).1⟩
  refine ⟨X, hsub, hind, ⟨hM.wf.mono (inside_subset _ _), ncol_side hM hsub hind, ?_, ?_⟩,
    hX.1.1.1.2.2, fun v hr => rem_lift hind hr, fun v hr => edge_of_rem hM hind hr, ?_⟩
  · intro v hr
    have h1 := hdeg_side_succ hM hind hr
    have h2 := hM.deg6 v (rem_lift hind hr)
    omega
  · intro u v hu hv hdu hdv hadj
    have hpair := mem_inside.mp hadj.2
    have huD : u ∈ verts E \ X := hpair.2 (mem_insert_self _ _)
    have hvD : v ∈ verts E \ X := hpair.2 (mem_insert_of_mem (mem_singleton_self _))
    have hadjE : OAdj E u v := ⟨hadj.1, hpair.1⟩
    have hu0 := key_mem hM hX hAct hmax' hu hdu (hhigh v hv hdv) hadjE (mem_sdiff.mp hvD).2
    have hv0 := key_mem hM hX hAct hmax' hv hdv (hhigh u hu hdu) hadjE.symm (mem_sdiff.mp huD).2
    refine hX₀.1.1.1.2.1 _ hpair.1 fun x hx => ?_
    rcases mem_insert.mp hx with hxu | hx
    · rw [hxu]
      exact hu0
    · rw [mem_singleton.mp hx]
      exact hv0
  · intro v hr hd
    obtain ⟨h6, e, he, hv, hs, hoth⟩ := trade_edge hM hind hr hd
    exact ⟨h6, e, he, hv, hs,
      fun w hw hwv => (trade_cl2 hM hX.1 hr hd hs hoth hw hwv).1⟩

end BK9.Hyper

/-!
# Five-cliques on the four-colour side are all-removable

* `clique_all_rem`: in a hypergraph satisfying `Ctx` with a removable vertex, every vertex of an
  ordinary five-clique is removable.
* `k5_all_removable`: for a selection `XSel E X`, a five-clique of the four-colour side
  `inside E (verts E \ X)` is a five-clique of `E` all of whose vertices are removable in `E`.

The argument.  Let `c` colour `F - d` with four colours.  The hole `d` lies in the clique `Q`
(`hole_mem_clique`), since otherwise `c` is injective on five vertices.  A mate `u` of `d` is
removable unless some edge through `d` avoiding `u` has all its other members coloured `c u`
(`mate_rem_or_bad`).  Two distinct mates cannot both have such an edge: together with the four
pairs `{d, u'}` that would be six edges through `d` (`two_bad_false`).  Hence some vertex of `Q`
is removable of degree four, and `rem_of_edge` trades the hole to every other vertex of `Q`.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-- The two ends of an ordinary edge avoiding the hole `d` have different colours. -/
theorem pair_col {F : Finset (Finset V)} {d : V} {c : V → ℕ}
    (hc2 : ∀ e ∈ del F d, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) {u v : V}
    (h : ({u, v} : Finset V) ∈ F) (hu : u ≠ d) (hv : v ≠ d) : c u ≠ c v := by
  have hd : d ∉ ({u, v} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => hu h.symm, fun h => hv h.symm⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨h, hd⟩)
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst ha <;> subst hb
  · exact absurd rfl hab
  · exact hab
  · exact hab.symm
  · exact absurd rfl hab

/-- The hole of a four-colouring lies in every ordinary five-clique. -/
theorem hole_mem_clique {F : Finset (Finset V)} {d : V} {c : V → ℕ} (hc1 : ∀ v, c v < 4)
    (hc2 : ∀ e ∈ del F d, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) {Q : Finset V} (hQc : Q.card = 5)
    (hQ : OClique F Q) : d ∈ Q := by
  by_contra hd
  have hinj : Set.InjOn c (Q : Set V) := by
    intro u hu v hv huv
    by_contra hne
    exact pair_col hc2 (hQ u hu v hv hne) (fun h => hd (h ▸ hu)) (fun h => hd (h ▸ hv)) huv
  have h := card_le_card_of_injOn c (fun u _ => mem_range.mpr (hc1 u)) hinj
  rw [card_range, hQc] at h
  omega

/-- A vertex `u` other than the hole `d` is removable, unless some edge through `d` avoiding `u`
has all its members other than `d` coloured like `u`. -/
theorem mate_rem_or_bad {F : Finset (Finset V)} {k : ℕ} {d u : V} {c : V → ℕ}
    (hc1 : ∀ v, c v < k) (hc2 : ∀ e ∈ del F d, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    Rem F k u ∨ ∃ g ∈ F, d ∈ g ∧ u ∉ g ∧ ∀ w ∈ g, w ≠ d → c w = c u := by
  by_cases hbad : ∃ g ∈ F, d ∈ g ∧ u ∉ g ∧ ∀ w ∈ g, w ≠ d → c w = c u
  · exact Or.inr hbad
  · left
    push Not at hbad
    refine ⟨Function.update c d (c u), ?_, ?_⟩
    · intro x
      by_cases h : x = d
      · subst h
        rw [Function.update_self]
        exact hc1 u
      · rw [Function.update_of_ne h]
        exact hc1 x
    · intro g hg
      obtain ⟨hgF, hug⟩ := mem_del.mp hg
      by_cases hdg : d ∈ g
      · obtain ⟨w, hw, hwd, hwc⟩ := hbad g hgF hdg hug
        refine ⟨w, hw, d, hdg, ?_⟩
        rw [Function.update_of_ne hwd, Function.update_self]
        exact hwc
      · obtain ⟨x, hx, y, hy, hxy⟩ := hc2 g (mem_del.mpr ⟨hgF, hdg⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        rw [Function.update_of_ne (fun h : x = d => hdg (h ▸ hx)),
          Function.update_of_ne (fun h : y = d => hdg (h ▸ hy))]
        exact hxy

/-- Two distinct mates of the hole cannot both have a blocking edge: with the four pairs at the
hole that would be six edges through it. -/
theorem two_bad_false {F : Finset (Finset V)} (hwf : WF F) {d : V} {c : V → ℕ}
    (hc2 : ∀ e ∈ del F d, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) (hdd : hdeg F d ≤ 5) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique F Q) (hdQ : d ∈ Q) {u₁ u₂ : V} (h1Q : u₁ ∈ Q)
    (h2Q : u₂ ∈ Q) (h1d : u₁ ≠ d) (h2d : u₂ ≠ d) (h12 : u₁ ≠ u₂) {g₁ g₂ : Finset V}
    (hg₁ : g₁ ∈ F) (hdg₁ : d ∈ g₁) (hu₁ : u₁ ∉ g₁) (hall₁ : ∀ w ∈ g₁, w ≠ d → c w = c u₁)
    (hg₂ : g₂ ∈ F) (hdg₂ : d ∈ g₂) (hu₂ : u₂ ∉ g₂) (hall₂ : ∀ w ∈ g₂, w ≠ d → c w = c u₂) :
    False := by
  have hPc : ((Q.erase d).image fun u => ({d, u} : Finset V)).card = 4 := by
    rw [card_image_of_injOn, card_erase_of_mem hdQ, hQc]
    intro u hu v hv huv
    have huv' : ({d, u} : Finset V) = {d, v} := huv
    have hmem : u ∈ ({d, v} : Finset V) := by
      rw [← huv']
      simp
    rcases mem_insert.mp hmem with h | h
    · exact absurd h (ne_of_mem_erase hu)
    · exact mem_singleton.mp h
  have hnot : ∀ {u : V} {g : Finset V}, u ∈ Q → u ≠ d → u ∉ g →
      (∀ w ∈ g, w ≠ d → c w = c u) → g ∉ (Q.erase d).image fun u => ({d, u} : Finset V) := by
    intro u g huQ hud hug hall hgP
    obtain ⟨u', hu', rfl⟩ := mem_image.mp hgP
    obtain ⟨hu'd, hu'Q⟩ := mem_erase.mp hu'
    have hne : u' ≠ u := fun h => hug (by simp [h])
    exact pair_col hc2 (hQ u' hu'Q u huQ hne) hu'd hud (hall u' (by simp) hu'd)
  have hg12 : g₁ ≠ g₂ := by
    intro h
    obtain ⟨hp1, hp2⟩ := pick_spec (hwf g₁ hg₁) hdg₁
    have e1 := hall₁ _ hp1 hp2
    have e2 := hall₂ _ (h ▸ hp1) hp2
    exact pair_col hc2 (hQ u₁ h1Q u₂ h2Q h12) h1d h2d (e1.symm.trans e2)
  have hsub : insert g₁ (insert g₂ ((Q.erase d).image fun u => ({d, u} : Finset V))) ⊆
      F.filter fun e => d ∈ e := by
    intro g hg
    rcases mem_insert.mp hg with h | hg
    · exact mem_filter.mpr ⟨h ▸ hg₁, h ▸ hdg₁⟩
    rcases mem_insert.mp hg with h | hg
    · exact mem_filter.mpr ⟨h ▸ hg₂, h ▸ hdg₂⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
    obtain ⟨hud, huQ⟩ := mem_erase.mp hu
    exact mem_filter.mpr ⟨hQ d hdQ u huQ hud.symm, by simp⟩
  have hn1 : g₁ ∉ insert g₂ ((Q.erase d).image fun u => ({d, u} : Finset V)) := by
    simp only [mem_insert, not_or]
    exact ⟨hg12, hnot h1Q h1d hu₁ hall₁⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hn1, card_insert_of_notMem (hnot h2Q h2d hu₂ hall₂), hPc] at hcard
  unfold hdeg at hdd
  omega

/-- In a hypergraph satisfying `Ctx` with a removable vertex, every vertex of an ordinary
five-clique is removable. -/
theorem clique_all_rem {F : Finset (Finset V)} (hC : Ctx F) (hd : ∃ d, Rem F 4 d)
    {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique F Q) : ∀ u ∈ Q, Rem F 4 u := by
  obtain ⟨d, hdr⟩ := hd
  obtain ⟨c, hc1, hc2⟩ := id hdr
  have hdQ : d ∈ Q := hole_mem_clique hc1 hc2 hQc hQ
  -- some vertex of `Q` is removable of degree four
  have hr : ∃ r ∈ Q, Rem F 4 r ∧ hdeg F r = 4 := by
    by_cases h4 : hdeg F d = 4
    · exact ⟨d, hdQ, hdr, h4⟩
    · have h5 : hdeg F d = 5 := by
        have h1 := hC.four_le hdr
        have h2 := hC.deg5 d hdr
        omega
      have hcd : 1 < (Q.erase d).card := by
        rw [card_erase_of_mem hdQ, hQc]
        norm_num
      obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := one_lt_card.mp hcd
      obtain ⟨h1d, h1Q⟩ := mem_erase.mp hu₁
      obtain ⟨h2d, h2Q⟩ := mem_erase.mp hu₂
      have key : ∀ u ∈ Q, u ≠ d → Rem F 4 u → ∃ r ∈ Q, Rem F 4 r ∧ hdeg F r = 4 := by
        intro u huQ hud hur
        refine ⟨u, huQ, hur, ?_⟩
        have h1 := hC.four_le hur
        have h2 := hC.deg5 u hur
        have hne : hdeg F u ≠ 5 := fun h =>
          hC.ind d u hdr hur h5 h ⟨hud.symm, hQ d hdQ u huQ hud.symm⟩
        omega
      rcases mate_rem_or_bad (u := u₁) hc1 hc2 with hr1 | ⟨g₁, hg₁, hdg₁, hug₁, hall₁⟩
      · exact key u₁ h1Q h1d hr1
      rcases mate_rem_or_bad (u := u₂) hc1 hc2 with hr2 | ⟨g₂, hg₂, hdg₂, hug₂, hall₂⟩
      · exact key u₂ h2Q h2d hr2
      exact (two_bad_false hC.wf hc2 (hC.deg5 d hdr) hQc hQ hdQ h1Q h2Q h1d h2d h12
        hg₁ hdg₁ hug₁ hall₁ hg₂ hdg₂ hug₂ hall₂).elim
  obtain ⟨r, hrQ, hrr, hr4⟩ := hr
  intro u hu
  by_cases hur : u = r
  · exact hur ▸ hrr
  · exact rem_of_edge hC.wf hC.ncol hrr (le_of_eq hr4) (hQ r hrQ u hu (Ne.symm hur))
      (by simp) (by simp) hur

/-- A five-clique on the four-colour side gives an all-removable five-clique of `E`. -/
theorem k5_all_removable {E : Finset (Finset V)} {X : Finset V} (hX : XSel E X)
    (hK : HasK5 (inside E (verts E \ X))) :
    ∃ Q : Finset V, Q.card = 5 ∧ OClique E Q ∧ ∀ u ∈ Q, Rem E 5 u := by
  obtain ⟨Q, hQc, hQ⟩ := hK
  exact ⟨Q, hQc, fun u hu v hv huv => (mem_inside.mp (hQ u hu v hv huv)).1,
    fun u hu => hX.remJ u (clique_all_rem hX.ctx hX.exR hQc hQ u hu)⟩

end BK9.Hyper
