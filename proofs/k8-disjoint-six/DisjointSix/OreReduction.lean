import DisjointSix.Returns
import DisjointSix.FourColours
import Mathlib.Combinatorics.Hall.Basic
import DisjointSix.Removability

/-! ## Hyper.FourColour -/

section
/-!
# The four-colour lemma (v3 note A-019, §1)

`four_colour`: a well-formed hypergraph that is not 4-colourable, has a removable vertex, has all
removable vertices of degree at most five and no two adjacent removable vertices of degree five,
contains an ordinary five-clique or has an `O₅` component.

The proof is by induction on the number of vertices: the returning argument (`exists_retInput`,
`k5minus_of_retInput`) gives a five-clique or a five-clique minus an edge, and
`four_colour_step` identifies the two ends of the missing edge.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

theorem four_colour_aux : ∀ (n : ℕ) (E : Finset (Finset V)), (verts E).card = n → Ctx E →
    (∃ v, Rem E 4 v) → HasK5 E ∨ HasO5 E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hn hC hrem
    rcases k5minus_of_retInput hC (exists_retInput hC hrem) with hK | ⟨l₁, l₂, l₃, p, q, hK⟩
    · exact Or.inl hK
    · exact four_colour_step hC hK fun E' hlt hC' hrem' =>
        ih (verts E').card (hn ▸ hlt) E' rfl hC' hrem'

/-- **The four-colour lemma** (A-019, §1). -/
theorem four_colour {E : Finset (Finset V)} (hC : Ctx E) (hrem : ∃ v, Rem E 4 v) :
    HasK5 E ∨ HasO5 E :=
  four_colour_aux _ E rfl hC hrem

end BK9.Hyper

end

/-! ## Hyper.Hall -/

section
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

end

/-! ## Hyper.MatchDefs -/

section
/-!
# Interface for the matching theorem (v3 note A-020)

* `MHyp E`: the hypotheses of the theorem for the hypergraph `E`.
* `HasK6 E`: an ordinary six-clique.
* `IHyp E`: the induction hypothesis, i.e. the theorem for all hypergraphs with fewer vertices.
* `XSel E X`: the outcome of A-020 §1, the choice of the independent set `X`.  Writing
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

/-- The choice of `X` in A-020 §1. -/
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

end

/-! ## Hyper.XSelect -/

section
/-!
# The choice of the independent set `X` (v3 note A-020 §1)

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

/-- **A-020 §1.**  The choice of `X`. -/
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

end

/-! ## Hyper.CliqueRemovable -/

section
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

end

/-! ## Hyper.O5Facts -/

section
/-!
# Facts about O₅ (v3 note A-019)

* `o5_not_hcol`: `O₅` is not 4-colourable.
* `o5_del_hcol`: `O₅` minus any vertex is 4-colourable.
* `IsO5.rem`: in a hypergraph with an `O₅` component and some removable vertex (four colours),
  every vertex of the component is removable.
* `IsO5.hdeg_x` … `IsO5.hdeg_g₂`: the degrees in the component are 5 at `x`, `y` and 4 elsewhere.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-! ### Helpers -/

/-- A colouring separates the two ends of a pair-edge. -/
theorem col_pair {E : Finset (Finset V)} {c : V → ℕ}
    (hc : ∀ e ∈ E, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) {a b : V} (h : ({a, b} : Finset V) ∈ E) :
    c a ≠ c b := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hc _ h
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact absurd rfl hpq
  · exact hpq
  · exact hpq.symm
  · exact absurd rfl hpq

/-- A pair with differently coloured ends is not monochromatic. -/
theorem pair_good {c : V → ℕ} {a b : V} (h : c a ≠ c b) :
    ∃ p ∈ ({a, b} : Finset V), ∃ q ∈ ({a, b} : Finset V), c p ≠ c q :=
  ⟨a, by simp, b, by simp, h⟩

/-- Equality of two pairs. -/
theorem pair_eq_pair_iff' {a b c d : V} :
    ({a, b} : Finset V) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← Finset.coe_inj]
  push_cast
  exact Set.pair_eq_pair_iff

/-- Five pairwise different numbers below four do not exist. -/
theorem five_lt_four {a b c d e : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (he : e < 4) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e) (h5 : b ≠ c) (h6 : b ≠ d)
    (h7 : b ≠ e) (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) : False := by omega

/-- Turn `hn : [t₁, …, g₂].Nodup` into the 36 inequalities (in `hn`) and their 36 mirror images
(in `hr`), each as one conjunction usable by `simp`. -/
macro "o5_prep " hn:ident hr:ident : tactic => `(tactic| (
  have $hr := List.nodup_reverse.mpr $hn
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at $hn:ident $hr:ident))

/-- Every edge of `O₅` lies inside the nine vertices. -/
theorem o5Edges_sub {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V} {e : Finset V}
    (he : e ∈ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : e ⊆ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ := by
  simp only [o5Edges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl <;> simp [o5Verts, insert_subset_iff]

/-- The colouring of the nine vertices with prescribed values (and `0` elsewhere). -/
def o5col (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℕ) (v : V) : ℕ :=
  if v = t₁ then a₁ else if v = t₂ then a₂ else if v = t₃ then a₃ else if v = x then a₄ else
  if v = y then a₅ else if v = f₁ then a₆ else if v = f₂ then a₇ else if v = g₁ then a₈ else
  if v = g₂ then a₉ else 0

theorem o5col_lt {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V} {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℕ}
    (h₁ : a₁ < 4) (h₂ : a₂ < 4) (h₃ : a₃ < 4) (h₄ : a₄ < 4) (h₅ : a₅ < 4) (h₆ : a₆ < 4)
    (h₇ : a₇ < 4) (h₈ : a₈ < 4) (h₉ : a₉ < 4) (v : V) :
    o5col t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ v < 4 := by
  unfold o5col
  split_ifs <;> omega

/-- A colouring that handles every edge of `O₅` avoiding `u` colours `O₅ - u`. -/
theorem o5_del_aux {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ u : V} (c : V → ℕ) (hc : ∀ v, c v < 4)
    (H : ∀ e ∈ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, u ∉ e → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    HCol (del (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) u) 4 :=
  ⟨c, hc, fun e he => H e (mem_del.mp he).1 (mem_del.mp he).2⟩

set_option hygiene false in
/-- Check the 19 edges for an `o5col` colouring: an edge through the deleted vertex contradicts
`hue`, any other edge has differently coloured ends. -/
macro "o5_check " he:ident hue:ident hn:ident hr:ident : tactic => `(tactic| (
  simp only [o5Edges, mem_insert, mem_singleton] at $he:ident
  rcases $he:ident with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | (simp at $hue:ident <;> fail)
  | (refine pair_good ?_; simp [o5col, $hn:ident, $hr:ident])))

/-! ### Colourings -/

set_option linter.unusedVariables false in
/-- O₅ is not 4-colourable.  (The hypothesis `hn` is not needed.) -/
theorem o5_not_hcol {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup) :
    ¬ HCol (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) 4 := by
  rintro ⟨c, hc1, hc2⟩
  have e1 : c t₁ ≠ c t₂ := col_pair hc2 (by simp [o5Edges])
  have e2 : c t₁ ≠ c t₃ := col_pair hc2 (by simp [o5Edges])
  have e3 : c t₂ ≠ c t₃ := col_pair hc2 (by simp [o5Edges])
  have e4 : c x ≠ c t₁ := col_pair hc2 (by simp [o5Edges])
  have e5 : c x ≠ c t₂ := col_pair hc2 (by simp [o5Edges])
  have e6 : c x ≠ c t₃ := col_pair hc2 (by simp [o5Edges])
  have e7 : c y ≠ c t₁ := col_pair hc2 (by simp [o5Edges])
  have e8 : c y ≠ c t₂ := col_pair hc2 (by simp [o5Edges])
  have e9 : c y ≠ c t₃ := col_pair hc2 (by simp [o5Edges])
  have e10 : c f₁ ≠ c f₂ := col_pair hc2 (by simp [o5Edges])
  have e11 : c f₁ ≠ c g₁ := col_pair hc2 (by simp [o5Edges])
  have e12 : c f₁ ≠ c g₂ := col_pair hc2 (by simp [o5Edges])
  have e13 : c f₂ ≠ c g₁ := col_pair hc2 (by simp [o5Edges])
  have e14 : c f₂ ≠ c g₂ := col_pair hc2 (by simp [o5Edges])
  have e15 : c g₁ ≠ c g₂ := col_pair hc2 (by simp [o5Edges])
  have e16 : c x ≠ c f₁ := col_pair hc2 (by simp [o5Edges])
  have e17 : c x ≠ c f₂ := col_pair hc2 (by simp [o5Edges])
  have e18 : c y ≠ c g₁ := col_pair hc2 (by simp [o5Edges])
  have e19 : c y ≠ c g₂ := col_pair hc2 (by simp [o5Edges])
  by_cases hxy : c x = c y
  · exact five_lt_four (hc1 x) (hc1 f₁) (hc1 f₂) (hc1 g₁) (hc1 g₂) e16 e17 (hxy ▸ e18)
      (hxy ▸ e19) e10 e11 e12 e13 e14 e15
  · exact five_lt_four (hc1 t₁) (hc1 t₂) (hc1 t₃) (hc1 x) (hc1 y) e1 e2 e4.symm e7.symm e3
      e5.symm e8.symm e6.symm e9.symm hxy

/-- O₅ minus any vertex is 4-colourable. -/
theorem o5_del_hcol {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup) {u : V}
    (hu : u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    HCol (del (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) u) 4 := by
  o5_prep hn hr
  simp only [o5Verts, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine o5_del_aux (o5col u t₂ t₃ x y f₁ f₂ g₁ g₂ 0 2 3 0 1 1 2 0 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ u t₃ x y f₁ f₂ g₁ g₂ 2 0 3 0 1 1 2 0 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ u x y f₁ f₂ g₁ g₂ 2 3 0 0 1 1 2 0 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ u y f₁ f₂ g₁ g₂ 1 2 3 0 0 0 1 2 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ x u f₁ f₂ g₁ g₂ 1 2 3 0 0 2 3 0 1)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ x y u f₂ g₁ g₂ 1 2 3 0 0 0 1 2 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ x y f₁ u g₁ g₂ 1 2 3 0 0 1 0 2 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ x y f₁ f₂ u g₂ 1 2 3 0 0 1 2 0 3)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr
  · refine o5_del_aux (o5col t₁ t₂ t₃ x y f₁ f₂ g₁ u 1 2 3 0 0 1 2 3 0)
      (o5col_lt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)) fun e he hue => ?_
    o5_check he hue hn hr

/-! ### An O₅ component -/

/-- In a hypergraph with an O₅ component and some vertex removable for four colours, every vertex
of the component is removable. -/
theorem IsO5.rem {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) (hd : ∃ d, Rem E 4 d) :
    ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, Rem E 4 u := by
  obtain ⟨d, c, hc1, hc2⟩ := hd
  have hdV : d ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ := by
    by_contra hd'
    exact o5_not_hcol h.nodup ⟨c, hc1, fun e he =>
      hc2 e (mem_del.mpr ⟨h.sub he, fun hde => hd' (o5Edges_sub he hde)⟩)⟩
  intro u hu
  obtain ⟨cu, hcu1, hcu2⟩ := o5_del_hcol h.nodup hu
  refine ⟨fun v => if v ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ then cu v else c v, fun v => ?_,
    fun e he => ?_⟩
  · by_cases hv : v ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
    · simp only [hv, ite_true]
      exact hcu1 v
    · simp only [hv, ite_false]
      exact hc1 v
  · obtain ⟨heE, hue⟩ := mem_del.mp he
    by_cases hm : ∃ w ∈ e, w ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
    · have heO := h.comp e heE hm
      obtain ⟨a, ha, b, hb, hab⟩ := hcu2 e (mem_del.mpr ⟨heO, hue⟩)
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [o5Edges_sub heO ha, o5Edges_sub heO hb, ite_true]
      exact hab
    · have hm' : ∀ w ∈ e, w ∉ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ := fun w hw hw' =>
        hm ⟨w, hw, hw'⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hc2 e (mem_del.mpr ⟨heE, fun hde => hm' d hde hdV⟩)
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [hm' a ha, hm' b hb, ite_false]
      exact hab

/-- The edges of `E` through a vertex of the component are the edges of `O₅` through it. -/
theorem IsO5.filter_eq {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {v : V}
    (hv : v ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    (E.filter fun e => v ∈ e) = (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂).filter fun e => v ∈ e := by
  ext e
  simp only [mem_filter]
  exact ⟨fun ⟨he, hve⟩ => ⟨h.comp e he ⟨v, hve, hv⟩, hve⟩, fun ⟨he, hve⟩ => ⟨h.sub he, hve⟩⟩

/-- Compute a degree in the component. -/
macro "o5_deg " h:ident : tactic => `(tactic| (
  have hn := IsO5.nodup $h
  o5_prep hn hr
  unfold hdeg
  rw [IsO5.filter_eq $h (by simp [o5Verts])]
  simp [o5Edges, filter_insert, filter_singleton, pair_eq_pair_iff', hn, hr]))

/-- Degrees in a hypergraph with an O₅ component. -/
theorem IsO5.hdeg_x {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E x = 5 := by
  o5_deg h

theorem IsO5.hdeg_y {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E y = 5 := by
  o5_deg h

theorem IsO5.hdeg_t₁ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E t₁ = 4 := by
  o5_deg h

theorem IsO5.hdeg_t₂ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E t₂ = 4 := by
  o5_deg h

theorem IsO5.hdeg_t₃ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E t₃ = 4 := by
  o5_deg h

theorem IsO5.hdeg_f₁ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E f₁ = 4 := by
  o5_deg h

theorem IsO5.hdeg_f₂ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E f₂ = 4 := by
  o5_deg h

theorem IsO5.hdeg_g₁ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E g₁ = 4 := by
  o5_deg h

theorem IsO5.hdeg_g₂ {E : Finset (Finset V)} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (h : IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : hdeg E g₂ = 4 := by
  o5_deg h

end BK9.Hyper

end

/-! ## Hyper.O5Reduction -/

section
/-!
# The O₅ case of the matching theorem (v3 note A-020 §2)

`o5_reduction`: with the choice `X` of A-020 §1, the hypergraph inside `verts E \ X` has no `O₅`
component (given the induction hypothesis and that `E` has no six-clique).

* Part A (`o5r_sdr`, `o5r_assemble`, `o5r_attempt`, `o5r_lists`): a list-colouring statement for
  `O₅` with five colours, proved with Hall's theorem.
* Part B (`o5r_Loc`, `o5r_loc`): the position of the nine vertices in `E`.
* Part C (`o5r_claim`): a colouring of the edges away from the nine vertices extends, unless all
  the "extra" edges are blocked by one colour.
* Part D: the reduced hypergraph and the theorem.
-/

open Finset

namespace BK9.Hyper

variable {V : Type*} [DecidableEq V]

/-! ### Part A: list colourings of O₅ -/

/-- A colour below five outside a set of fewer than five colours. -/
theorem o5r_fresh {A : Finset ℕ} (hA : A.card < 5) : ∃ k, k < 5 ∧ k ∉ A := by
  obtain ⟨k, hk, hkA⟩ := exists_mem_notMem_of_card_lt_card (s := A) (t := range 5)
    (by simpa using hA)
  exact ⟨k, mem_range.mp hk, hkA⟩

/-- Distinct colours below five on `K`, avoiding the sets `A u`: Hall's condition holds when all
vertices but one have large lists and the union of the lists is large. -/
theorem o5r_sdr {K : Finset V} {A : V → Finset ℕ} (f : V)
    (h1 : ∀ u ∈ K, u ≠ f → (A u).card + K.card ≤ 6)
    (h2 : f ∈ K → (A f).card ≤ 4)
    {S : Finset ℕ} (hS : S ⊆ range 5) (hSc : K.card ≤ S.card)
    (hSu : ∀ k ∈ S, ∃ u ∈ K, k ∉ A u) :
    ∃ γ : V → ℕ, (∀ u ∈ K, γ u < 5 ∧ γ u ∉ A u) ∧ Set.InjOn γ K := by
  have hsd : ∀ u, 5 - (A u).card ≤ (range 5 \ A u).card := fun u => by
    simpa using le_card_sdiff (A u) (range 5)
  obtain ⟨γ, hγ, hinj⟩ := clique_sdr (K := K) (L := fun u => range 5 \ A u) (by
    intro K' hK'
    by_cases hKK : K' = K
    · subst hKK
      refine hSc.trans (card_le_card ?_)
      intro k hk
      obtain ⟨u, hu, hku⟩ := hSu k hk
      exact mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hS hk, hku⟩⟩
    · have hlt : K'.card < K.card := card_lt_card (ssubset_of_subset_of_ne hK' hKK)
      have hsub : ∀ u ∈ K', (range 5 \ A u).card ≤ (K'.biUnion fun u => range 5 \ A u).card :=
        fun u hu => card_le_card (subset_biUnion_of_mem (fun u => range 5 \ A u) hu)
      by_cases hex : ∃ u ∈ K', u ≠ f
      · obtain ⟨u, hu, huf⟩ := hex
        have h3 := h1 u (hK' hu) huf
        have h4 := hsd u
        have h5 := hsub u hu
        omega
      · push Not at hex
        rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
        · simp
        · have hK1 : K'.card ≤ 1 :=
            card_le_one.mpr fun a ha b hb => (hex a ha).trans (hex b hb).symm
          have huf := hex u hu
          subst huf
          have h3 := h2 (hK' hu)
          have h4 := hsd u
          have h5 := hsub u hu
          omega)
  refine ⟨γ, fun u hu => ?_, hinj⟩
  have := hγ u hu
  simp only [mem_sdiff, mem_range] at this
  exact this

/-- The colourings of the nine vertices that are sought: five colours, proper on the 19 edges,
avoiding the set `B u` at `u`. -/
def o5r_Good (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) (B : V → Finset ℕ) (γ : V → ℕ) : Prop :=
  (∀ v, γ v < 5) ∧ (∀ e ∈ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, ∃ a ∈ e, ∃ b ∈ e, γ a ≠ γ b) ∧
    ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, γ u ∉ B u

/-- Colours for `x`, `y`, the triangle and the four-clique fit together. -/
theorem o5r_assemble {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup)
    {B : V → Finset ℕ} {cx cy : ℕ} (hcx : cx < 5) (hcy : cy < 5) (hx : cx ∉ B x) (hy : cy ∉ B y)
    (hT : ∃ γ : V → ℕ, (∀ u ∈ ({t₁, t₂, t₃} : Finset V),
      γ u < 5 ∧ γ u ∉ insert cx (insert cy (B u))) ∧ Set.InjOn γ ({t₁, t₂, t₃} : Finset V))
    (hF : ∃ γ : V → ℕ, (∀ u ∈ ({f₁, f₂, g₁, g₂} : Finset V),
      γ u < 5 ∧ γ u ∉ insert (if u = f₁ ∨ u = f₂ then cx else cy) (B u)) ∧
      Set.InjOn γ ({f₁, f₂, g₁, g₂} : Finset V)) :
    ∃ γ, o5r_Good t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ B γ := by
  obtain ⟨γT, hγT, hTinj⟩ := hT
  obtain ⟨γF, hγF, hFinj⟩ := hF
  o5_prep hn hr
  have a1 := hγT t₁ (by simp)
  have a2 := hγT t₂ (by simp)
  have a3 := hγT t₃ (by simp)
  have b1 := hγF f₁ (by simp)
  have b2 := hγF f₂ (by simp)
  have b3 := hγF g₁ (by simp)
  have b4 := hγF g₂ (by simp)
  simp only [mem_insert, not_or, true_or, or_true, ite_true, hn, hr, ite_false, or_self]
    at a1 a2 a3 b1 b2 b3 b4
  obtain ⟨a11, a12, a13, a14⟩ := a1
  obtain ⟨a21, a22, a23, a24⟩ := a2
  obtain ⟨a31, a32, a33, a34⟩ := a3
  obtain ⟨b11, b12, b13⟩ := b1
  obtain ⟨b21, b22, b23⟩ := b2
  obtain ⟨b31, b32, b33⟩ := b3
  obtain ⟨b41, b42, b43⟩ := b4
  have i12 : γT t₁ ≠ γT t₂ := hTinj.ne (by simp) (by simp) hn.1.1
  have i13 : γT t₁ ≠ γT t₃ := hTinj.ne (by simp) (by simp) hn.1.2.1
  have i23 : γT t₂ ≠ γT t₃ := hTinj.ne (by simp) (by simp) hn.2.1.1
  have j12 : γF f₁ ≠ γF f₂ := hFinj.ne (by simp) (by simp) (by simp [hn])
  have j13 : γF f₁ ≠ γF g₁ := hFinj.ne (by simp) (by simp) (by simp [hn])
  have j14 : γF f₁ ≠ γF g₂ := hFinj.ne (by simp) (by simp) (by simp [hn])
  have j23 : γF f₂ ≠ γF g₁ := hFinj.ne (by simp) (by simp) (by simp [hn])
  have j24 : γF f₂ ≠ γF g₂ := hFinj.ne (by simp) (by simp) (by simp [hn])
  have j34 : γF g₁ ≠ γF g₂ := hFinj.ne (by simp) (by simp) (by simp [hn])
  obtain ⟨γ, hγd⟩ : ∃ γ : V → ℕ, γ = o5col t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ (γT t₁) (γT t₂) (γT t₃) cx cy
    (γF f₁) (γF f₂) (γF g₁) (γF g₂) := ⟨_, rfl⟩
  have e1 : γ t₁ = γT t₁ := by simp [hγd, o5col]
  have e2 : γ t₂ = γT t₂ := by simp [hγd, o5col, hr]
  have e3 : γ t₃ = γT t₃ := by simp [hγd, o5col, hr]
  have e4 : γ x = cx := by simp [hγd, o5col, hr]
  have e5 : γ y = cy := by simp [hγd, o5col, hr]
  have e6 : γ f₁ = γF f₁ := by simp [hγd, o5col, hr]
  have e7 : γ f₂ = γF f₂ := by simp [hγd, o5col, hr]
  have e8 : γ g₁ = γF g₁ := by simp [hγd, o5col, hr]
  have e9 : γ g₂ = γF g₂ := by simp [hγd, o5col, hr]
  refine ⟨γ, fun v => ?_, fun e he => ?_, fun u hu => ?_⟩
  · rw [hγd]
    unfold o5col
    split_ifs <;> omega
  · simp only [o5Edges, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl <;> refine pair_good ?_ <;>
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9] <;>
      first | assumption | exact Ne.symm (by assumption)
  · simp only [o5Verts, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9] <;> assumption

/-- The hypotheses on the forbidden sets: at most one colour is forbidden at `x`, `y`, the
triangle and the good members of the four-clique; at most two at the remaining member (there is at
most one member that is not good). -/
structure o5r_Lists (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) (B : V → Finset ℕ) (good : V → Prop) :
    Prop where
  nodup : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup
  bx : (B x).card ≤ 1
  by' : (B y).card ≤ 1
  bt : ∀ t ∈ ({t₁, t₂, t₃} : Finset V), (B t).card ≤ 1
  bf : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), (B f).card ≤ 2
  bg : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), good f → (B f).card ≤ 1
  uniq : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), ∀ f' ∈ ({f₁, f₂, g₁, g₂} : Finset V),
    ¬ good f → ¬ good f' → f = f'

/-- One attempt: colours `cx`, `cy` for `x`, `y` (equal or not) work as soon as the triangle and
the four-clique have enough colours left in the union of their lists. -/
theorem o5r_attempt {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V} {B : V → Finset ℕ} {good : V → Prop}
    (h : o5r_Lists t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ B good)
    {cx cy : ℕ} (hcx : cx < 5) (hcy : cy < 5) (hx : cx ∉ B x) (hy : cy ∉ B y)
    (hT : cx = cy ∨ ∀ k < 5, k ≠ cx → k ≠ cy → ∃ t ∈ ({t₁, t₂, t₃} : Finset V), k ∉ B t)
    {S : Finset ℕ} (hS : S ⊆ range 5) (hSc : 4 ≤ S.card)
    (hSu : ∀ k ∈ S, ∃ f ∈ ({f₁, f₂, g₁, g₂} : Finset V),
      k ∉ insert (if f = f₁ ∨ f = f₂ then cx else cy) (B f)) :
    ∃ γ, o5r_Good t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ B γ := by
  classical
  have hn := h.nodup
  have hn' := h.nodup
  o5_prep hn hr
  have hT3 : ({t₁, t₂, t₃} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hn]), card_insert_of_notMem (by simp [hn]),
      card_singleton]
  have hF4 : ({f₁, f₂, g₁, g₂} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [hn]), card_insert_of_notMem (by simp [hn]),
      card_insert_of_notMem (by simp [hn]), card_singleton]
  -- the exceptional member of the four-clique
  obtain ⟨fs, hfs⟩ : ∃ fs, ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), f ≠ fs → good f := by
    by_cases hall : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), good f
    · exact ⟨f₁, fun f hf _ => hall f hf⟩
    · push Not at hall
      obtain ⟨fs, hfs, hng⟩ := hall
      refine ⟨fs, fun f hf hne => ?_⟩
      by_contra hg
      exact hne (h.uniq f hf fs hfs hg hng)
  refine o5r_assemble hn' hcx hcy hx hy ?_ ?_
  · have hA : ∀ u ∈ ({t₁, t₂, t₃} : Finset V), (insert cx (insert cy (B u))).card ≤ 3 := by
      intro u hu
      have h1 := card_insert_le cx (insert cy (B u))
      have h2 := card_insert_le cy (B u)
      have h3 := h.bt u hu
      omega
    rcases hT with rfl | hT
    · refine o5r_sdr (K := ({t₁, t₂, t₃} : Finset V))
        (A := fun u => insert cx (insert cx (B u))) t₁ (fun u hu _ => ?_) (fun hu => ?_)
        (S := range 5 \ insert cx (insert cx (B t₁))) sdiff_subset ?_ ?_
      · show (insert cx (insert cx (B u))).card + _ ≤ 6
        rw [hT3]
        have := hA u hu
        omega
      · show (insert cx (insert cx (B t₁))).card ≤ 4
        have := hA t₁ hu
        omega
      · rw [hT3]
        have h1 := le_card_sdiff (insert cx (insert cx (B t₁))) (range 5)
        rw [insert_idem, card_range] at h1
        rw [insert_idem]
        have h2 := card_insert_le cx (B t₁)
        have h3 := h.bt t₁ (by simp)
        omega
      · intro k hk
        exact ⟨t₁, by simp, (mem_sdiff.mp hk).2⟩
    · refine o5r_sdr (K := ({t₁, t₂, t₃} : Finset V))
        (A := fun u => insert cx (insert cy (B u))) t₁ (fun u hu _ => ?_) (fun hu => ?_)
        (S := range 5 \ {cx, cy}) sdiff_subset ?_ ?_
      · show (insert cx (insert cy (B u))).card + _ ≤ 6
        rw [hT3]
        have := hA u hu
        omega
      · show (insert cx (insert cy (B t₁))).card ≤ 4
        have := hA t₁ hu
        omega
      · rw [hT3]
        have h1 := le_card_sdiff ({cx, cy} : Finset ℕ) (range 5)
        rw [card_range] at h1
        have h2 : ({cx, cy} : Finset ℕ).card ≤ 2 := card_le_two
        omega
      · intro k hk
        simp only [mem_sdiff, mem_range, mem_insert, mem_singleton, not_or] at hk
        obtain ⟨t, ht, hkt⟩ := hT k hk.1 hk.2.1 hk.2.2
        refine ⟨t, ht, ?_⟩
        show k ∉ insert cx (insert cy (B t))
        simp only [mem_insert, not_or]
        exact ⟨hk.2.1, hk.2.2, hkt⟩
  · refine o5r_sdr (K := ({f₁, f₂, g₁, g₂} : Finset V))
      (A := fun u => insert (if u = f₁ ∨ u = f₂ then cx else cy) (B u)) fs
      (fun u hu hne => ?_) (fun hu => ?_) hS (by rw [hF4]; exact hSc) hSu
    · show (insert (if u = f₁ ∨ u = f₂ then cx else cy) (B u)).card + _ ≤ 6
      rw [hF4]
      have h1 := card_insert_le (if u = f₁ ∨ u = f₂ then cx else cy) (B u)
      have h2 := h.bg u hu (hfs u hu hne)
      omega
    · show (insert (if fs = f₁ ∨ fs = f₂ then cx else cy) (B fs)).card ≤ 4
      have h1 := card_insert_le (if fs = f₁ ∨ fs = f₂ then cx else cy) (B fs)
      have h2 := h.bf fs hu
      omega

/-- **List colouring of O₅.**  Either the nine vertices get a proper colouring with five colours
avoiding the forbidden sets, or one colour is forbidden at all nine vertices. -/
theorem o5r_lists {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V} {B : V → Finset ℕ} {good : V → Prop}
    (h : o5r_Lists t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ B good) :
    (∃ γ, o5r_Good t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ B γ) ∨
      ∃ d, ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, d ∈ B u := by
  classical
  have hn := h.nodup
  o5_prep hn hr
  have erase4 : ∀ d < 5, 4 ≤ ((range 5).erase d).card := by
    intro d hd
    rw [card_erase_of_mem (mem_range.mpr hd), card_range]
  by_cases hC : ∃ d < 5, ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), d ∈ B f
  · obtain ⟨d, hd5, hd⟩ := hC
    have hgd : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), good f → ∀ k ∈ B f, k = d :=
      fun f hf hg k hk => card_le_one.mp (h.bg f hf hg) k hk d (hd f hf)
    obtain ⟨fa, hfa, hfag⟩ : ∃ f, (f = f₁ ∨ f = f₂) ∧ good f := by
      by_cases h1 : good f₁
      · exact ⟨f₁, Or.inl rfl, h1⟩
      · by_cases h2 : good f₂
        · exact ⟨f₂, Or.inr rfl, h2⟩
        · exact absurd (h.uniq f₁ (by simp) f₂ (by simp) h1 h2) (by simp [hn])
    obtain ⟨ga, hga, hgag⟩ : ∃ f, (f = g₁ ∨ f = g₂) ∧ good f := by
      by_cases h1 : good g₁
      · exact ⟨g₁, Or.inl rfl, h1⟩
      · by_cases h2 : good g₂
        · exact ⟨g₂, Or.inr rfl, h2⟩
        · exact absurd (h.uniq g₁ (by simp) g₂ (by simp) h1 h2) (by simp [hn])
    have hfaF : fa ∈ ({f₁, f₂, g₁, g₂} : Finset V) := by rcases hfa with rfl | rfl <;> simp
    have hgaF : ga ∈ ({f₁, f₂, g₁, g₂} : Finset V) := by rcases hga with rfl | rfl <;> simp
    -- the four-clique when `x` and `y` get different colours
    have four2 : ∀ cx cy : ℕ, cx ≠ cy → ∀ k ∈ (range 5).erase d,
        ∃ f ∈ ({f₁, f₂, g₁, g₂} : Finset V),
          k ∉ insert (if f = f₁ ∨ f = f₂ then cx else cy) (B f) := by
      intro cx cy hne k hk
      obtain ⟨hkd, -⟩ := mem_erase.mp hk
      by_cases hkx : k = cx
      · refine ⟨ga, hgaF, ?_⟩
        have hif : ¬ (ga = f₁ ∨ ga = f₂) := by rcases hga with rfl | rfl <;> simp [hr]
        simp only [hif, ↓reduceIte, mem_insert, not_or]
        exact ⟨fun hk' => hne (hkx.symm.trans hk'), fun hkB => hkd (hgd ga hgaF hgag k hkB)⟩
      · refine ⟨fa, hfaF, ?_⟩
        simp only [hfa, ↓reduceIte, mem_insert, not_or]
        exact ⟨hkx, fun hkB => hkd (hgd fa hfaF hfag k hkB)⟩
    by_cases hdx : d ∈ B x ∨ d ∈ B y
    · by_cases hTC : ∃ e < 5, ∀ t ∈ ({t₁, t₂, t₃} : Finset V), e ∈ B t
      · obtain ⟨e, he5, he⟩ := hTC
        have hte : ∀ k < 5, k ≠ e → ∃ t ∈ ({t₁, t₂, t₃} : Finset V), k ∉ B t :=
          fun k _ hke => ⟨t₁, by simp, fun hk =>
            hke (card_le_one.mp (h.bt t₁ (by simp)) k hk e (he t₁ (by simp)))⟩
        by_cases hex : e ∈ B x
        · by_cases hey : e ∈ B y
          · right
            have hde : d = e := by
              rcases hdx with h1 | h1
              · exact card_le_one.mp h.bx d h1 e hex
              · exact card_le_one.mp h.by' d h1 e hey
            subst hde
            refine ⟨d, fun u hu => ?_⟩
            simp only [o5Verts, mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact he _ (by simp)
            · exact he _ (by simp)
            · exact he _ (by simp)
            · exact hex
            · exact hey
            · exact hd _ (by simp)
            · exact hd _ (by simp)
            · exact hd _ (by simp)
            · exact hd _ (by simp)
          · left
            obtain ⟨cx, hcx5, hcx⟩ := o5r_fresh (A := insert e (B x)) (by
              have := card_insert_le e (B x)
              have := h.bx
              omega)
            rw [mem_insert, not_or] at hcx
            exact o5r_attempt h hcx5 he5 hcx.2 hey (Or.inr fun k hk _ hke => hte k hk hke)
              (erase_subset _ _) (erase4 d hd5) (four2 cx e hcx.1)
        · left
          obtain ⟨cy, hcy5, hcy⟩ := o5r_fresh (A := insert e (B y)) (by
            have := card_insert_le e (B y)
            have := h.by'
            omega)
          rw [mem_insert, not_or] at hcy
          exact o5r_attempt h he5 hcy5 hex hcy.2 (Or.inr fun k hk hke _ => hte k hk hke)
            (erase_subset _ _) (erase4 d hd5) (four2 e cy (Ne.symm hcy.1))
      · left
        push Not at hTC
        obtain ⟨cx, hcx5, hcx⟩ := o5r_fresh (A := B x) (by
          have := h.bx
          omega)
        obtain ⟨cy, hcy5, hcy⟩ := o5r_fresh (A := insert cx (B y)) (by
          have := card_insert_le cx (B y)
          have := h.by'
          omega)
        rw [mem_insert, not_or] at hcy
        exact o5r_attempt h hcx5 hcy5 hcx hcy.2 (Or.inr fun k hk _ _ => hTC k hk)
          (erase_subset _ _) (erase4 d hd5) (four2 cx cy (Ne.symm hcy.1))
    · left
      push Not at hdx
      refine o5r_attempt h hd5 hd5 hdx.1 hdx.2 (Or.inl rfl) (erase_subset _ _) (erase4 d hd5) ?_
      intro k hk
      refine ⟨fa, hfaF, ?_⟩
      rw [ite_self, mem_insert, not_or]
      exact ⟨(mem_erase.mp hk).1, fun hkB => (mem_erase.mp hk).1 (hgd fa hfaF hfag k hkB)⟩
  · left
    push Not at hC
    obtain ⟨d₀, hd5, hd₀⟩ := o5r_fresh (A := B x ∪ B y) (by
      have := card_union_le (B x) (B y)
      have := h.bx
      have := h.by'
      omega)
    rw [mem_union, not_or] at hd₀
    refine o5r_attempt h hd5 hd5 hd₀.1 hd₀.2 (Or.inl rfl) (erase_subset _ _) (erase4 d₀ hd5) ?_
    intro k hk
    obtain ⟨hkd, hk5⟩ := mem_erase.mp hk
    obtain ⟨f, hf, hkf⟩ := hC k (mem_range.mp hk5)
    refine ⟨f, hf, ?_⟩
    rw [ite_self, mem_insert, not_or]
    exact ⟨hkd, hkf⟩

/-! ### Part B: the nine vertices inside `E` -/

/-- The edges of `E` through `u` that are not in `O`: the *extra* edges at `u`. -/
def o5r_xt (E O : Finset (Finset V)) (u : V) : Finset (Finset V) :=
  E.filter fun g => u ∈ g ∧ g ∉ O

theorem o5r_mem_xt {E O : Finset (Finset V)} {u : V} {g : Finset V} :
    g ∈ o5r_xt E O u ↔ g ∈ E ∧ u ∈ g ∧ g ∉ O := by
  simp [o5r_xt]

section PartB

variable {E : Finset (Finset V)} {X : Finset V} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}

local notation "𝒩" => o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
local notation "𝒪" => o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂

theorem o5r_T_sub {t : V} (ht : t ∈ ({t₁, t₂, t₃} : Finset V)) : t ∈ 𝒩 := by
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> simp [o5Verts]

theorem o5r_F_sub {f : V} (hf : f ∈ ({f₁, f₂, g₁, g₂} : Finset V)) : f ∈ 𝒩 := by
  simp only [mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> simp [o5Verts]

theorem o5r_x_mem : x ∈ 𝒩 := by simp [o5Verts]

theorem o5r_y_mem : y ∈ 𝒩 := by simp [o5Verts]

omit [DecidableEq V] in
theorem o5r_xy (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup) : x ≠ y := by
  o5_prep hn hr
  simp [hn]

/-- A triangle vertex is adjacent to `x` and to `y`. -/
theorem o5r_adjT (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup) (hs : 𝒪 ⊆ E) {t : V}
    (ht : t ∈ ({t₁, t₂, t₃} : Finset V)) : OAdj E t x ∧ OAdj E t y := by
  o5_prep hn hr
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;>
    exact ⟨⟨by simp [hn], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩,
      ⟨by simp [hn], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩⟩

/-- A vertex of the four-clique is adjacent to `x` or to `y`, and is neither. -/
theorem o5r_adjF (hn : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup) (hs : 𝒪 ⊆ E) {f : V}
    (hf : f ∈ ({f₁, f₂, g₁, g₂} : Finset V)) : (OAdj E f x ∨ OAdj E f y) ∧ f ≠ x ∧ f ≠ y := by
  o5_prep hn hr
  simp only [mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨Or.inl ⟨by simp [hr], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩,
      by simp [hr], by simp [hr]⟩
  · exact ⟨Or.inl ⟨by simp [hr], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩,
      by simp [hr], by simp [hr]⟩
  · exact ⟨Or.inr ⟨by simp [hr], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩,
      by simp [hr], by simp [hr]⟩
  · exact ⟨Or.inr ⟨by simp [hr], by rw [pair_comm]; exact hs (by simp [o5Edges])⟩,
      by simp [hr], by simp [hr]⟩

/-- The four-clique is a clique. -/
theorem o5r_adjFF (hs : 𝒪 ⊆ E) {f f' : V} (hf : f ∈ ({f₁, f₂, g₁, g₂} : Finset V))
    (hf' : f' ∈ ({f₁, f₂, g₁, g₂} : Finset V)) (hne : f ≠ f') : OAdj E f f' := by
  refine ⟨hne, ?_⟩
  simp only [mem_insert, mem_singleton] at hf hf'
  rcases hf with rfl | rfl | rfl | rfl <;> rcases hf' with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | exact hs (by simp [o5Edges, pair_comm])

/-- A vertex of the component is removable in both hypergraphs and lies outside `X`. -/
theorem o5r_base (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V} (hu : u ∈ 𝒩) :
    Rem (inside E (verts E \ X)) 4 u ∧ u ∉ X ∧ Rem E 5 u := by
  have hr := hO.rem hX.exR u hu
  have h4 := hX.ctx.four_le hr
  obtain ⟨e, he, hue⟩ := mem_verts.mp
    ((hdeg_pos_iff (E := inside E (verts E \ X)) (v := u)).mp (by omega))
  exact ⟨hr, (mem_sdiff.mp ((mem_inside.mp he).2 hue)).2, hX.remJ u hr⟩

theorem o5r_sub (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : 𝒪 ⊆ E :=
  hO.sub.trans (inside_subset _ _)

/-- The degree in `E` is the degree in the component plus the number of extra edges. -/
theorem o5r_hdeg (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V}
    (hu : u ∈ 𝒩) :
    hdeg E u = hdeg (inside E (verts E \ X)) u + (o5r_xt E 𝒪 u).card := by
  classical
  unfold hdeg o5r_xt
  have h1 : (inside E (verts E \ X)).filter (fun g => u ∈ g)
      = (E.filter fun g => u ∈ g).filter fun g => g ∈ 𝒪 := by
    ext g
    simp only [mem_filter, mem_inside]
    constructor
    · rintro ⟨⟨hg, hsub⟩, hug⟩
      exact ⟨⟨hg, hug⟩, hO.comp g (mem_inside.mpr ⟨hg, hsub⟩) ⟨u, hug, hu⟩⟩
    · rintro ⟨⟨hg, hug⟩, hgO⟩
      exact ⟨⟨hg, (mem_inside.mp (hO.sub hgO)).2⟩, hug⟩
  have h2 : (E.filter fun g => u ∈ g ∧ g ∉ 𝒪)
      = (E.filter fun g => u ∈ g).filter fun g => g ∉ 𝒪 := by
    ext g
    simp only [mem_filter, and_assoc]
  rw [h1, h2]
  exact (card_filter_add_card_filter_not (s := E.filter fun g => u ∈ g)
    (p := fun g => g ∈ 𝒪)).symm

/-- An edge through `u` whose other members lie in `X` is an extra edge. -/
theorem o5r_edge_xt (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V}
    {e : Finset V} (he : e ∈ E) (hue : u ∈ e) (heX : e.erase u ⊆ X) : e ∈ o5r_xt E 𝒪 u := by
  refine o5r_mem_xt.mpr ⟨he, hue, fun heO => ?_⟩
  obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e he) hue
  exact (o5r_base hX hO (o5Edges_sub heO hp1)).2.1 (heX (mem_erase.mpr ⟨hp2, hp1⟩))

/-- The unique extra edge at a vertex with one extra edge has its other members in `X`. -/
theorem o5r_tail (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V} (hu : u ∈ 𝒩)
    (h1 : (o5r_xt E 𝒪 u).card = 1) {g : Finset V} (hg : g ∈ o5r_xt E 𝒪 u) : g.erase u ⊆ X := by
  obtain ⟨e, he, hue, heX⟩ := hX.edgeX u (o5r_base hX hO hu).1
  have := card_le_one.mp h1.le g hg e (o5r_edge_xt hM hX hO he hue heX)
  rw [this]
  exact heX

/-- `x` has degree six, one extra edge, and the other members of that edge are high. -/
theorem o5r_at_x (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    hdeg E x = 6 ∧ (o5r_xt E 𝒪 x).card = 1 ∧
      ∀ g ∈ o5r_xt E 𝒪 x, ∀ w ∈ g, w ≠ x → Rem E 5 w ∧ hdeg E w = 6 := by
  obtain ⟨h6, e, he, hxe, heX, hhigh⟩ := hX.contact x (o5r_base hX hO o5r_x_mem).1 hO.hdeg_x
  have h3 := o5r_hdeg hO (o5r_x_mem (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (x := x) (y := y)
    (f₁ := f₁) (f₂ := f₂) (g₁ := g₁) (g₂ := g₂))
  have h5 := hO.hdeg_x
  have h1 : (o5r_xt E 𝒪 x).card = 1 := by omega
  refine ⟨h6, h1, fun g hg => ?_⟩
  have := card_le_one.mp h1.le g hg e (o5r_edge_xt hM hX hO he hxe heX)
  rw [this]
  exact hhigh

/-- The same at `y`. -/
theorem o5r_at_y (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    hdeg E y = 6 ∧ (o5r_xt E 𝒪 y).card = 1 := by
  obtain ⟨h6, -⟩ := hX.contact y (o5r_base hX hO o5r_y_mem).1 hO.hdeg_y
  have h3 := o5r_hdeg hO (o5r_y_mem (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (x := x) (y := y)
    (f₁ := f₁) (f₂ := f₂) (g₁ := g₁) (g₂ := g₂))
  have h5 := hO.hdeg_y
  exact ⟨h6, by omega⟩

/-- A triangle vertex has exactly one extra edge. -/
theorem o5r_card_T (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {t : V}
    (ht : t ∈ ({t₁, t₂, t₃} : Finset V)) :
    (o5r_xt E 𝒪 t).card = 1 := by
  have htN : t ∈ 𝒩 := o5r_T_sub ht
  obtain ⟨-, -, hr5⟩ := o5r_base hX hO htN
  have h4 : hdeg (inside E (verts E \ X)) t = 4 := by
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [hO.hdeg_t₁, hO.hdeg_t₂, hO.hdeg_t₃]
  have h3 := o5r_hdeg hO htN
  have h5 := le_hdeg_of_rem hM.wf hM.ncol hr5
  have h6 := hM.deg6 t hr5
  have hne : hdeg E t ≠ 6 := by
    intro h66
    obtain ⟨ax, ay⟩ := o5r_adjT hO.nodup (o5r_sub hO) ht
    exact o5r_xy hO.nodup (hM.mat t x y hr5 h66 (o5r_base hX hO o5r_x_mem).2.2
      (o5r_at_x hM hX hO).1 (o5r_base hX hO o5r_y_mem).2.2 (o5r_at_y hX hO).1 ax ay)
  omega

/-- A vertex of the four-clique has one or two extra edges; with two it is high. -/
theorem o5r_card_F (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {f : V}
    (hf : f ∈ ({f₁, f₂, g₁, g₂} : Finset V)) :
    (o5r_xt E 𝒪 f).card ≤ 2 ∧ ((o5r_xt E 𝒪 f).card ≠ 1 → hdeg E f = 6) := by
  have hfN : f ∈ 𝒩 := o5r_F_sub hf
  obtain ⟨-, -, hr5⟩ := o5r_base hX hO hfN
  have h4 : hdeg (inside E (verts E \ X)) f = 4 := by
    simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [hO.hdeg_f₁, hO.hdeg_f₂, hO.hdeg_g₁, hO.hdeg_g₂]
  have h3 := o5r_hdeg hO hfN
  have h5 := le_hdeg_of_rem hM.wf hM.ncol hr5
  have h6 := hM.deg6 f hr5
  exact ⟨by omega, fun h => by omega⟩

/-- At most one vertex of the four-clique has two extra edges. -/
theorem o5r_uniq (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {f f' : V}
    (hf : f ∈ ({f₁, f₂, g₁, g₂} : Finset V)) (hf' : f' ∈ ({f₁, f₂, g₁, g₂} : Finset V))
    (h1 : (o5r_xt E 𝒪 f).card ≠ 1) (h1' : (o5r_xt E 𝒪 f').card ≠ 1) :
    f = f' := by
  by_contra hne
  have h6 := (o5r_card_F hM hX hO hf).2 h1
  have h6' := (o5r_card_F hM hX hO hf').2 h1'
  have hr := (o5r_base hX hO (o5r_F_sub hf)).2.2
  have hr' := (o5r_base hX hO (o5r_F_sub hf')).2.2
  have hadj := o5r_adjFF (o5r_sub hO) hf hf' hne
  obtain ⟨hxy, -, -⟩ := o5r_adjF hO.nodup (o5r_sub hO) hf
  obtain ⟨-, hf'x, hf'y⟩ := o5r_adjF hO.nodup (o5r_sub hO) hf'
  rcases hxy with ha | ha
  · exact hf'x (hM.mat f f' x hr h6 hr' h6' (o5r_base hX hO o5r_x_mem).2.2
      (o5r_at_x hM hX hO).1 hadj ha)
  · exact hf'y (hM.mat f f' y hr h6 hr' h6' (o5r_base hX hO o5r_y_mem).2.2
      (o5r_at_y hX hO).1 hadj ha)

/-- A vertex of the component without exactly one extra edge lies in the four-clique. -/
theorem o5r_in_F (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {u : V} (hu : u ∈ 𝒩)
    (h1 : (o5r_xt E 𝒪 u).card ≠ 1) : u ∈ ({f₁, f₂, g₁, g₂} : Finset V) := by
  have hT := fun t ht => o5r_card_T hM hX hO (t := t) ht
  have hx := (o5r_at_x hM hX hO).2.1
  have hy := (o5r_at_y hX hO).2
  simp only [o5Verts, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (hT _ (by simp)) h1
  · exact absurd (hT _ (by simp)) h1
  · exact absurd (hT _ (by simp)) h1
  · exact absurd hx h1
  · exact absurd hy h1
  all_goals simp

/-- An extra edge meets the component in one vertex only. -/
theorem o5r_one (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {g : Finset V} (hg : g ∈ E)
    (hgO : g ∉ 𝒪) {u u' : V} (hu : u ∈ g) (hu' : u' ∈ g) (huN : u ∈ 𝒩) (hu'N : u' ∈ 𝒩) :
    u = u' := by
  by_contra hne
  have key : ∀ a b : V, a ∈ g → b ∈ g → a ∈ 𝒩 → b ∈ 𝒩 → a ≠ b → (o5r_xt E 𝒪 b).card ≠ 1 := by
    intro a b ha hb haN hbN hab h1
    have h2 := o5r_tail hM hX hO hbN h1 (o5r_mem_xt.mpr ⟨hg, hb, hgO⟩)
    exact (o5r_base hX hO haN).2.1 (h2 (mem_erase.mpr ⟨hab, ha⟩))
  have h1 := key u u' hu hu' huN hu'N hne
  have h2 := key u' u hu' hu hu'N huN (Ne.symm hne)
  exact hne (o5r_uniq hM hX hO (o5r_in_F hM hX hO huN h2) (o5r_in_F hM hX hO hu'N h1) h2 h1)

end PartB

/-- The position of the nine vertices in `E`: everything the reduction uses. -/
structure o5r_Loc (E : Finset (Finset V)) (X : Finset V) (t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V) :
    Prop where
  hM : MHyp E
  nodup : [t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂].Nodup
  sub : o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ ⊆ E
  notX : ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, u ∉ X
  rem : ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, Rem E 5 u
  one : ∀ g ∈ E, g ∉ o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ → ∀ u ∈ g, ∀ u' ∈ g,
    u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ → u' ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ → u = u'
  tail : ∀ u ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂,
    (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) u).card = 1 →
      ∀ g ∈ o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) u, g.erase u ⊆ X
  cx : (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) x).card = 1
  cy : (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) y).card = 1
  ct : ∀ t ∈ ({t₁, t₂, t₃} : Finset V),
    (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) t).card = 1
  cf : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V),
    (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) f).card ≤ 2
  uniq : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V), ∀ f' ∈ ({f₁, f₂, g₁, g₂} : Finset V),
    (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) f).card ≠ 1 →
      (o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) f').card ≠ 1 → f = f'
  hx6 : hdeg E x = 6
  hy6 : hdeg E y = 6
  high : ∀ g ∈ o5r_xt E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) x, ∀ w ∈ g, w ≠ x →
    Rem E 5 w ∧ hdeg E w = 6

/-- Step 1 of the reduction. -/
theorem o5r_loc {E : Finset (Finset V)} {X : Finset V} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}
    (hM : MHyp E) (hX : XSel E X)
    (hO : IsO5 (inside E (verts E \ X)) t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ where
  hM := hM
  nodup := hO.nodup
  sub := o5r_sub hO
  notX := fun _ hu => (o5r_base hX hO hu).2.1
  rem := fun _ hu => (o5r_base hX hO hu).2.2
  one := fun _ hg hgO _ hu _ hu' huN hu'N => o5r_one hM hX hO hg hgO hu hu' huN hu'N
  tail := fun _ hu h1 _ hg => o5r_tail hM hX hO hu h1 hg
  cx := (o5r_at_x hM hX hO).2.1
  cy := (o5r_at_y hX hO).2
  ct := fun _ ht => o5r_card_T hM hX hO ht
  cf := fun _ hf => (o5r_card_F hM hX hO hf).1
  uniq := fun _ hf _ hf' h1 h1' => o5r_uniq hM hX hO hf hf' h1 h1'
  hx6 := (o5r_at_x hM hX hO).1
  hy6 := (o5r_at_y hX hO).1
  high := (o5r_at_x hM hX hO).2.2

/-! ### Part C: the extension claim -/

open Classical in
/-- The colours blocked at `u`: some extra edge of `E₁` at `u` has all its other members of that
colour. -/
noncomputable def o5r_blocked (E₁ O : Finset (Finset V)) (c : V → ℕ) (u : V) : Finset ℕ :=
  (range 5).filter fun d => ∃ g ∈ E₁, u ∈ g ∧ g ∉ O ∧ ∀ w ∈ g, w ≠ u → c w = d

theorem o5r_mem_blocked {E₁ O : Finset (Finset V)} {c : V → ℕ} {u : V} {d : ℕ} :
    d ∈ o5r_blocked E₁ O c u ↔
      d < 5 ∧ ∃ g ∈ E₁, u ∈ g ∧ g ∉ O ∧ ∀ w ∈ g, w ≠ u → c w = d := by
  classical
  unfold o5r_blocked
  simp only [mem_filter, mem_range]

/-- There are no more blocked colours than extra edges. -/
theorem o5r_blocked_card {E E₁ O : Finset (Finset V)} {c : V → ℕ} {u : V} (hwf : WF E)
    (hE₁ : E₁ ⊆ E) : (o5r_blocked E₁ O c u).card ≤ (o5r_xt E O u).card := by
  refine (card_le_card ?_).trans (card_image_le (f := fun g => c (pick u g)))
  intro d hd
  obtain ⟨-, g, hg, hug, hgO, hall⟩ := o5r_mem_blocked.mp hd
  obtain ⟨hp1, hp2⟩ := pick_spec (hwf g (hE₁ hg)) hug
  exact mem_image.mpr ⟨g, o5r_mem_xt.mpr ⟨hE₁ hg, hug, hgO⟩, hall _ hp1 hp2⟩

section PartC

variable {E : Finset (Finset V)} {X : Finset V} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}

local notation "𝒩" => o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
local notation "𝒪" => o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂

/-- **The extension claim.**  A colouring of the edges of `E₁ ⊆ E` that avoid the nine vertices
extends to a colouring of `E₁`, unless one colour is blocked at all nine vertices. -/
theorem o5r_claim (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {E₁ : Finset (Finset V)}
    (hE₁ : E₁ ⊆ E) {c : V → ℕ} (hc : ∀ v, c v < 5)
    (hcol : ∀ e ∈ E₁, Disjoint e 𝒩 → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    HCol E₁ 5 ∨ ∃ d, ∀ u ∈ 𝒩, ∃ g ∈ E₁, u ∈ g ∧ g ∉ 𝒪 ∧ ∀ w ∈ g, w ≠ u → c w = d := by
  classical
  have hL : o5r_Lists t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ (o5r_blocked E₁ 𝒪 c)
      (fun f => (o5r_xt E 𝒪 f).card = 1) :=
    { nodup := h.nodup
      bx := (o5r_blocked_card h.hM.wf hE₁).trans h.cx.le
      by' := (o5r_blocked_card h.hM.wf hE₁).trans h.cy.le
      bt := fun t ht => (o5r_blocked_card h.hM.wf hE₁).trans (h.ct t ht).le
      bf := fun f hf => (o5r_blocked_card h.hM.wf hE₁).trans (h.cf f hf)
      bg := fun f _ hg => (o5r_blocked_card h.hM.wf hE₁).trans (le_of_eq hg)
      uniq := h.uniq }
  rcases o5r_lists hL with ⟨γ, hγ1, hγ2, hγ3⟩ | ⟨d, hd⟩
  · left
    refine ⟨fun v => if v ∈ 𝒩 then γ v else c v, fun v => ?_, fun e he => ?_⟩
    · by_cases hv : v ∈ 𝒩
      · simp only [hv, ite_true]
        exact hγ1 v
      · simp only [hv, ite_false]
        exact hc v
    · by_cases hdis : Disjoint e 𝒩
      · obtain ⟨a, ha, b, hb, hab⟩ := hcol e he hdis
        refine ⟨a, ha, b, hb, ?_⟩
        simp only [disjoint_left.mp hdis ha, disjoint_left.mp hdis hb, ite_false]
        exact hab
      · rw [not_disjoint_iff] at hdis
        obtain ⟨u, hue, huN⟩ := hdis
        by_cases heO : e ∈ 𝒪
        · obtain ⟨a, ha, b, hb, hab⟩ := hγ2 e heO
          refine ⟨a, ha, b, hb, ?_⟩
          simp only [o5Edges_sub heO ha, o5Edges_sub heO hb, ite_true]
          exact hab
        · by_cases hw : ∃ w ∈ e, w ≠ u ∧ c w ≠ γ u
          · obtain ⟨w, hwe, hwu, hcw⟩ := hw
            have hwN : w ∉ 𝒩 := fun hwN => hwu (h.one e (hE₁ he) heO w hwe u hue hwN huN)
            refine ⟨w, hwe, u, hue, ?_⟩
            simp only [hwN, huN, ite_true, ite_false]
            exact hcw
          · push Not at hw
            exact absurd (o5r_mem_blocked.mpr ⟨hγ1 u, e, he, hue, heO, hw⟩) (hγ3 u huN)
  · right
    exact ⟨d, fun u hu => (o5r_mem_blocked.mp (hd u hu)).2⟩

end PartC

/-! ### Part D: the reduced hypergraph -/

open Classical in
/-- The other members of the extra edges at the vertices with exactly one extra edge. -/
noncomputable def o5r_S (E O : Finset (Finset V)) (N : Finset V) : Finset V :=
  (verts E).filter fun s =>
    ∃ u ∈ N, (o5r_xt E O u).card = 1 ∧ ∃ g ∈ o5r_xt E O u, s ∈ g ∧ s ≠ u

theorem o5r_mem_S {E O : Finset (Finset V)} {N : Finset V} {s : V} :
    s ∈ o5r_S E O N ↔
      ∃ u ∈ N, (o5r_xt E O u).card = 1 ∧ ∃ g ∈ o5r_xt E O u, s ∈ g ∧ s ≠ u := by
  classical
  unfold o5r_S
  simp only [mem_filter, and_iff_right_iff_imp]
  rintro ⟨u, -, -, g, hg, hsg, -⟩
  exact mem_verts.mpr ⟨g, (o5r_mem_xt.mp hg).1, hsg⟩

/-- The edges of `E` that avoid `N`. -/
def o5r_Ext (E : Finset (Finset V)) (N : Finset V) : Finset (Finset V) :=
  E.filter fun e => Disjoint e N

theorem o5r_mem_Ext {E : Finset (Finset V)} {N e : Finset V} :
    e ∈ o5r_Ext E N ↔ e ∈ E ∧ Disjoint e N := by
  simp [o5r_Ext]

/-- The reduced hypergraph: the edges avoiding `N`, and the new edge `S`. -/
noncomputable def o5r_J (E O : Finset (Finset V)) (N : Finset V) : Finset (Finset V) :=
  insert (o5r_S E O N) (o5r_Ext E N)

theorem o5r_mem_J {E O : Finset (Finset V)} {N e : Finset V} :
    e ∈ o5r_J E O N ↔ e = o5r_S E O N ∨ e ∈ o5r_Ext E N := by
  simp [o5r_J]

/-- The number of edges through `s` that meet `N`. -/
def o5r_n (E : Finset (Finset V)) (N : Finset V) (s : V) : ℕ :=
  (E.filter fun e => s ∈ e ∧ ¬ Disjoint e N).card

theorem o5r_hdeg_Ext (E : Finset (Finset V)) (N : Finset V) (s : V) :
    hdeg (o5r_Ext E N) s + o5r_n E N s = hdeg E s := by
  unfold hdeg o5r_Ext o5r_n
  have h1 : (E.filter fun e => Disjoint e N).filter (fun e => s ∈ e)
      = (E.filter fun e => s ∈ e).filter fun e => Disjoint e N := by
    ext e
    simp only [mem_filter]
    tauto
  have h2 : (E.filter fun e => s ∈ e ∧ ¬ Disjoint e N)
      = (E.filter fun e => s ∈ e).filter fun e => ¬ Disjoint e N := by
    ext e
    simp only [mem_filter, and_assoc]
  rw [h1, h2]
  exact card_filter_add_card_filter_not (s := E.filter fun e => s ∈ e)
    (p := fun e => Disjoint e N)

section PartD

variable {E : Finset (Finset V)} {X : Finset V} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}

local notation "𝒩" => o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
local notation "𝒪" => o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
local notation "𝒮" => o5r_S E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) (o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
local notation "𝒥" => o5r_J E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) (o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)

/-- `S` lies inside `X`. -/
theorem o5r_S_sub_X (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {s : V} (hs : s ∈ 𝒮) : s ∈ X := by
  obtain ⟨u, hu, h1, g, hg, hsg, hsu⟩ := o5r_mem_S.mp hs
  exact h.tail u hu h1 g hg (mem_erase.mpr ⟨hsu, hsg⟩)

/-- `S` avoids the nine vertices. -/
theorem o5r_S_notN (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {s : V} (hs : s ∈ 𝒮) : s ∉ 𝒩 :=
  fun hsN => h.notX s hsN (o5r_S_sub_X h hs)

/-- If one colour is blocked at every vertex inside `E₁`, then `S` has that colour and each of
its members lies in an edge of `E₁`. -/
theorem o5r_S_mono {E₁ : Finset (Finset V)} (hE₁ : E₁ ⊆ E) {c : V → ℕ} {d : ℕ}
    (hd : ∀ u ∈ 𝒩, ∃ g ∈ E₁, u ∈ g ∧ g ∉ 𝒪 ∧ ∀ w ∈ g, w ≠ u → c w = d) {s : V} (hs : s ∈ 𝒮) :
    c s = d ∧ ∃ g ∈ E₁, s ∈ g := by
  obtain ⟨u, hu, h1, g, hg, hsg, hsu⟩ := o5r_mem_S.mp hs
  obtain ⟨g', hg', hug', hg'O, hall⟩ := hd u hu
  have heq : g = g' := card_le_one.mp h1.le g hg g' (o5r_mem_xt.mpr ⟨hE₁ hg', hug', hg'O⟩)
  subst heq
  exact ⟨hall s hsg hsu, g, hg', hsg⟩

/-- `S` has at least two members. -/
theorem o5r_two_le_S (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : 2 ≤ (𝒮).card := by
  obtain ⟨ex, hex⟩ := card_eq_one.mp h.cx
  obtain ⟨ey, hey⟩ := card_eq_one.mp h.cy
  have hexm : ex ∈ o5r_xt E 𝒪 x := by rw [hex]; exact mem_singleton_self _
  have heym : ey ∈ o5r_xt E 𝒪 y := by rw [hey]; exact mem_singleton_self _
  obtain ⟨hexE, hxex, -⟩ := o5r_mem_xt.mp hexm
  obtain ⟨heyE, hyey, -⟩ := o5r_mem_xt.mp heym
  obtain ⟨p, hp1, hp2⟩ : ∃ p, p ∈ ex ∧ p ≠ x := ⟨_, pick_spec (h.hM.wf ex hexE) hxex⟩
  obtain ⟨q, hq1, hq2⟩ : ∃ q, q ∈ ey ∧ q ≠ y := ⟨_, pick_spec (h.hM.wf ey heyE) hyey⟩
  have hxS : ∀ w ∈ ex, w ≠ x → w ∈ 𝒮 := fun w hw hwx =>
    o5r_mem_S.mpr ⟨x, o5r_x_mem, h.cx, ex, hexm, hw, hwx⟩
  have hyS : ∀ w ∈ ey, w ≠ y → w ∈ 𝒮 := fun w hw hwy =>
    o5r_mem_S.mpr ⟨y, o5r_y_mem, h.cy, ey, heym, hw, hwy⟩
  by_contra hlt
  have hS1 : (𝒮).card ≤ 1 := by omega
  have hall := card_le_one.mp hS1
  have hpS : p ∈ 𝒮 := hxS p hp1 hp2
  have hexp : ex = {x, p} := by
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hw
      by_cases hwx : w = x
      · exact Or.inl hwx
      · exact Or.inr (hall w (hxS w hw hwx) p hpS)
    · rintro (rfl | rfl)
      · exact hxex
      · exact hp1
  have hpy : p ≠ y := fun hpy => o5r_S_notN h hpS (hpy ▸ o5r_y_mem)
  have heyp : ey = {y, p} := by
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hw
      by_cases hwy : w = y
      · exact Or.inl hwy
      · exact Or.inr (hall w (hyS w hw hwy) p hpS)
    · rintro (rfl | rfl)
      · exact hyey
      · have hqp : q = w := hall q (hyS q hq1 hq2) w hpS
        rw [← hqp]
        exact hq1
  obtain ⟨hpr, hp6⟩ := h.high ex hexm p hp1 hp2
  have ax : OAdj E p x := ⟨hp2, by rw [pair_comm, ← hexp]; exact hexE⟩
  have ay : OAdj E p y := ⟨hpy, by rw [pair_comm, ← heyp]; exact heyE⟩
  exact o5r_xy h.nodup (h.hM.mat p x y hpr hp6 (h.rem x o5r_x_mem) h.hx6 (h.rem y o5r_y_mem)
    h.hy6 ax ay)

/-- The reduced hypergraph is well formed. -/
theorem o5r_J_wf (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : WF (𝒥) := by
  intro e he
  rcases o5r_mem_J.mp he with rfl | he
  · exact o5r_two_le_S h
  · exact h.hM.wf e (o5r_mem_Ext.mp he).1

/-- The reduced hypergraph is not 5-colourable. -/
theorem o5r_J_ncol (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : ¬ HCol (𝒥) 5 := by
  rintro ⟨c, hc1, hc2⟩
  rcases o5r_claim h (subset_refl E) hc1 (fun e he hdis =>
    hc2 e (o5r_mem_J.mpr (Or.inr (o5r_mem_Ext.mpr ⟨he, hdis⟩)))) with hcol | ⟨d, hd⟩
  · exact h.hM.ncol hcol
  · obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (o5r_mem_J.mpr (Or.inl rfl))
    exact hab ((o5r_S_mono (subset_refl E) hd ha).1.trans
      (o5r_S_mono (subset_refl E) hd hb).1.symm)

/-- The members of `S` are removable in the reduced hypergraph. -/
theorem o5r_rem_S (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {s : V} (hs : s ∈ 𝒮) :
    Rem (𝒥) 5 s := by
  have hx : HCol (del E x) 5 := h.rem x o5r_x_mem
  refine hx.mono fun e he => ?_
  obtain ⟨heJ, hse⟩ := mem_del.mp he
  rcases o5r_mem_J.mp heJ with rfl | heE
  · exact absurd hs hse
  · obtain ⟨heE', hdis⟩ := o5r_mem_Ext.mp heE
    exact mem_del.mpr ⟨heE', fun hxe => disjoint_left.mp hdis hxe o5r_x_mem⟩

/-- Removability lifts from the reduced hypergraph to `E`. -/
theorem o5r_lift (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {w : V} (hr : Rem (𝒥) 5 w) :
    Rem E 5 w := by
  by_cases hwN : w ∈ 𝒩
  · exact h.rem w hwN
  obtain ⟨c, hc1, hc2⟩ := hr
  have hsub : del E w ⊆ E := fun e he => (mem_del.mp he).1
  rcases o5r_claim h hsub hc1 (fun e he hdis => hc2 e (mem_del.mpr
    ⟨o5r_mem_J.mpr (Or.inr (o5r_mem_Ext.mpr ⟨(mem_del.mp he).1, hdis⟩)), (mem_del.mp he).2⟩))
    with hcol | ⟨d, hd⟩
  · exact hcol
  · exfalso
    have hwS : w ∉ 𝒮 := fun hw => by
      obtain ⟨-, g, hg, hwg⟩ := o5r_S_mono hsub hd hw
      exact (mem_del.mp hg).2 hwg
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨o5r_mem_J.mpr (Or.inl rfl), hwS⟩)
    exact hab ((o5r_S_mono hsub hd ha).1.trans (o5r_S_mono hsub hd hb).1.symm)

/-- A member of `S` loses at least as many edges as it gains (one). -/
theorem o5r_hdeg_S (s : V) :
    hdeg (𝒥) s + o5r_n E 𝒩 s ≤ hdeg E s + 1 := by
  have h1 : hdeg (𝒥) s ≤ hdeg (o5r_Ext E 𝒩) s + 1 := by
    unfold hdeg
    refine (card_le_card ?_).trans (card_insert_le (𝒮) _)
    intro e he
    obtain ⟨heJ, hse⟩ := mem_filter.mp he
    rcases o5r_mem_J.mp heJ with rfl | heE
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨heE, hse⟩)
  have h2 := o5r_hdeg_Ext E 𝒩 s
  omega

/-- A member of `S` lies in an edge meeting the nine vertices. -/
theorem o5r_n_pos {s : V} (hs : s ∈ 𝒮) : 1 ≤ o5r_n E 𝒩 s := by
  obtain ⟨u, hu, -, g, hg, hsg, -⟩ := o5r_mem_S.mp hs
  obtain ⟨hgE, hug, -⟩ := o5r_mem_xt.mp hg
  exact card_pos.mpr ⟨g, mem_filter.mpr ⟨hgE, hsg, not_disjoint_iff.mpr ⟨u, hug, hu⟩⟩⟩

/-- Degrees do not grow. -/
theorem o5r_hdeg_le (v : V) :
    hdeg (𝒥) v ≤ hdeg E v := by
  by_cases hv : v ∈ 𝒮
  · have h1 : hdeg (𝒥) v + o5r_n E 𝒩 v ≤ hdeg E v + 1 := o5r_hdeg_S v
    have h2 := o5r_n_pos hv
    omega
  · refine card_le_card fun e he => ?_
    obtain ⟨heJ, hve⟩ := mem_filter.mp he
    rcases o5r_mem_J.mp heJ with rfl | heE
    · exact absurd hve hv
    · exact mem_filter.mpr ⟨(o5r_mem_Ext.mp heE).1, hve⟩

/-- `S` does not have exactly two members. -/
theorem o5r_S_ne_two (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : (𝒮).card ≠ 2 := by
  intro h2
  obtain ⟨s₁, s₂, -, hS⟩ := card_eq_two.mp h2
  have hs₁ : s₁ ∈ 𝒮 := by rw [hS]; simp
  have hs₂ : s₂ ∈ 𝒮 := by rw [hS]; simp
  have hn2 : ∀ s ∈ 𝒮, o5r_n E 𝒩 s ≤ 2 := by
    intro s hs
    have h1 := le_hdeg_of_rem (o5r_J_wf h) (o5r_J_ncol h) (o5r_rem_S h hs)
    have h3 := h.hM.deg6 s (o5r_lift h (o5r_rem_S h hs))
    have h4 : hdeg (𝒥) s + o5r_n E 𝒩 s ≤ hdeg E s + 1 := o5r_hdeg_S s
    omega
  -- the five extra edges at `x`, `y` and the triangle
  have hn := h.nodup
  o5_prep hn hr
  have hP5 : ({x, y, t₁, t₂, t₃} : Finset V).card = 5 := by
    rw [card_insert_of_notMem (by simp [hn, hr]), card_insert_of_notMem (by simp [hr]),
      card_insert_of_notMem (by simp [hn]), card_insert_of_notMem (by simp [hn]),
      card_singleton]
  have hPN : ∀ u ∈ ({x, y, t₁, t₂, t₃} : Finset V), u ∈ 𝒩 := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [o5Verts]
  have hP1 : ∀ u ∈ ({x, y, t₁, t₂, t₃} : Finset V), (o5r_xt E 𝒪 u).card = 1 := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact h.cx
    · exact h.cy
    · exact h.ct _ (by simp)
    · exact h.ct _ (by simp)
    · exact h.ct _ (by simp)
  have hQ : (({x, y, t₁, t₂, t₃} : Finset V).biUnion (o5r_xt E 𝒪)).card = 5 := by
    rw [card_biUnion, sum_const_nat hP1, hP5]
    intro u hu u' hu' hne
    rw [Function.onFun, disjoint_left]
    intro g hg hg'
    obtain ⟨hgE, hug, hgO⟩ := o5r_mem_xt.mp hg
    obtain ⟨-, hug', -⟩ := o5r_mem_xt.mp hg'
    exact hne (h.one g hgE hgO u hug u' hug' (hPN u (mem_coe.mp hu)) (hPN u' (mem_coe.mp hu')))
  have hsub : ({x, y, t₁, t₂, t₃} : Finset V).biUnion (o5r_xt E 𝒪) ⊆
      (E.filter fun e => s₁ ∈ e ∧ ¬ Disjoint e 𝒩) ∪
        (E.filter fun e => s₂ ∈ e ∧ ¬ Disjoint e 𝒩) := by
    intro g hg
    obtain ⟨u, hu, hgu⟩ := mem_biUnion.mp hg
    obtain ⟨hgE, hug, -⟩ := o5r_mem_xt.mp hgu
    obtain ⟨hp1, hp2⟩ := pick_spec (h.hM.wf g hgE) hug
    have hpS : pick u g ∈ 𝒮 := o5r_mem_S.mpr ⟨u, hPN u hu, hP1 u hu, g, hgu, hp1, hp2⟩
    have hnd : ¬ Disjoint g 𝒩 := not_disjoint_iff.mpr ⟨u, hug, hPN u hu⟩
    rw [hS, mem_insert, mem_singleton] at hpS
    rcases hpS with hp | hp
    · exact mem_union_left _ (mem_filter.mpr ⟨hgE, hp ▸ hp1, hnd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hgE, hp ▸ hp1, hnd⟩)
  have h5 := card_le_card hsub
  have h6 := card_union_le (E.filter fun e => s₁ ∈ e ∧ ¬ Disjoint e 𝒩)
    (E.filter fun e => s₂ ∈ e ∧ ¬ Disjoint e 𝒩)
  have h7 : o5r_n E 𝒩 s₁ ≤ 2 := hn2 s₁ hs₁
  have h8 : o5r_n E 𝒩 s₂ ≤ 2 := hn2 s₂ hs₂
  unfold o5r_n at h7 h8
  omega

/-- A pair-edge of the reduced hypergraph is an edge of `E`. -/
theorem o5r_pair_J (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {a b : V}
    (hab : ({a, b} : Finset V) ∈ 𝒥) : ({a, b} : Finset V) ∈ E := by
  rcases o5r_mem_J.mp hab with heq | hE
  · exfalso
    have h2 := o5r_two_le_S h
    have h3 := o5r_S_ne_two h
    have h4 : ({a, b} : Finset V).card ≤ 2 := card_le_two
    rw [heq] at h4
    omega
  · exact (o5r_mem_Ext.mp hE).1

/-- The reduced hypergraph satisfies the hypotheses of the matching theorem. -/
theorem o5r_mhyp (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : MHyp (𝒥) where
  wf := o5r_J_wf h
  ncol := o5r_J_ncol h
  exR := by
    obtain ⟨s, hs⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (o5r_two_le_S h))
    exact ⟨s, o5r_rem_S h hs⟩
  deg6 := fun v hv =>
    (o5r_hdeg_le v).trans (h.hM.deg6 v (o5r_lift h hv))
  mat := by
    intro v a b hv hv6 ha ha6 hb hb6 hva hvb
    have key : ∀ w, Rem (𝒥) 5 w → hdeg (𝒥) w = 6 → Rem E 5 w ∧ hdeg E w = 6 := by
      intro w hw hw6
      have h1 := o5r_lift h hw
      have h2 := h.hM.deg6 w h1
      have h3 : hdeg (𝒥) w ≤ hdeg E w := o5r_hdeg_le w
      exact ⟨h1, by omega⟩
    exact h.hM.mat v a b (key v hv hv6).1 (key v hv hv6).2 (key a ha ha6).1 (key a ha ha6).2
      (key b hb hb6).1 (key b hb hb6).2 ⟨hva.1, o5r_pair_J h hva.2⟩ ⟨hvb.1, o5r_pair_J h hvb.2⟩

/-- The reduced hypergraph has fewer vertices. -/
theorem o5r_verts_lt (h : o5r_Loc E X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
    (verts (𝒥)).card < (verts E).card := by
  refine card_lt_card ((ssubset_iff_of_subset ?_).mpr ⟨x, ?_, ?_⟩)
  · intro v hv
    obtain ⟨e, he, hve⟩ := mem_verts.mp hv
    rcases o5r_mem_J.mp he with rfl | he
    · obtain ⟨u, -, -, g, hg, hvg, -⟩ := o5r_mem_S.mp hve
      exact mem_verts.mpr ⟨g, (o5r_mem_xt.mp hg).1, hvg⟩
    · exact mem_verts.mpr ⟨e, (o5r_mem_Ext.mp he).1, hve⟩
  · exact mem_verts.mpr ⟨{x, t₁}, h.sub (by simp [o5Edges]), by simp⟩
  · intro hx
    obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
    rcases o5r_mem_J.mp he with rfl | he
    · exact o5r_S_notN h hxe o5r_x_mem
    · exact disjoint_left.mp (o5r_mem_Ext.mp he).2 hxe o5r_x_mem

end PartD

section Main

variable {E : Finset (Finset V)}

/-- **The O₅ case (A-020 §2).**  With the choice `X` of A-020 §1, the hypergraph inside
`verts E \ X` has no `O₅` component. -/
theorem o5_reduction (hM : MHyp E) (hK6 : ¬ HasK6 E) (IH : IHyp E) {X : Finset V}
    (hX : XSel E X) (hO : HasO5 (inside E (verts E \ X))) : False := by
  obtain ⟨t₁, t₂, t₃, x, y, f₁, f₂, g₁, g₂, hO5⟩ := hO
  have h := o5r_loc hM hX hO5
  obtain ⟨Q, hQ6, hQ⟩ := IH _ (o5r_verts_lt h) (o5r_mhyp h)
  exact hK6 ⟨Q, hQ6, fun u hu v hv huv => o5r_pair_J h (hQ u hu v hv huv)⟩

end Main

end BK9.Hyper

end
