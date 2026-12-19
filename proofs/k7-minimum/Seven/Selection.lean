import Seven.Identification

/-! Independent-set trades. Adapted from BK9/Selection.lean to allow ordinary bindings. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem exists_cand (hM : Hyp E) : ∃ X, Cand E X := by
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
theorem ncol_side (hM : Hyp E) {X : Finset V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) : ¬ HCol (inside E (verts E \ X)) 4 := by
  intro h
  refine hM.ncol (hcol_add (a := 4) (b := 1) h (hcol_one_of_indep hind) ?_ sdiff_disjoint
    (by norm_num))
  intro e he
  rw [sdiff_union_of_subset hsub]
  exact subset_verts he

theorem edge_of_rem (hM : Hyp E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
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
theorem rem_mem (hM : Hyp E) {X : Finset V} {v : V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) (hr : Rem (inside E (verts E \ X)) 4 v) : v ∈ verts E \ X := by
  have h4 := le_hdeg_of_rem (hM.wf.mono (inside_subset _ _)) (ncol_side hM hsub hind) hr
  obtain ⟨e, he, hve⟩ := mem_verts.mp (hdeg_pos_iff.mp (lt_of_lt_of_le (by norm_num) h4))
  exact (mem_inside.mp he).2 hve

/-- An edge through `v` whose other members lie in `X` is not inside the complement side. -/
theorem hdeg_side_succ (hM : Hyp E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) 4 v) :
    hdeg (inside E (verts E \ X)) v + 1 ≤ hdeg E v := by
  obtain ⟨e, he, hv, hs⟩ := edge_of_rem hM hind hr
  exact hdeg_succ_le (inside_subset _ _) he
    (fun h => edge_not_inside hM.wf he hv hs (mem_inside.mp h).2) hv

/-- If the other members of `e` lie in `X`, then `v` is the only member of `e` outside `X`. -/
theorem trade_edge (hM : Hyp E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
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
theorem trade_cand (hM : Hyp E) {X e : Finset V} {v w : V} (hsub : X ⊆ verts E)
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

theorem exists_cl3 (hM : Hyp E) : ∃ X, Cl3 E X := by
  have h1 : ∃ X, Cl1 E X :=
    exists_max_of (P := Cand E) card (verts E) (fun X h => h.1) (exists_cand hM)
  have h2 : ∃ X, Cl2 E X :=
    exists_max_of (P := Cl1 E) (hcount E) (verts E) (fun X h => h.1.1) h1
  exact exists_min_of (P := Cl2 E) (fun X => (Active E X).card) (verts E)
    (fun X h => h.1.1.1) h2

/-- In `Cl2`, every other member of the contact edge is high, and the exchange stays in `Cl2`. -/
theorem trade_cl2 (hM : Hyp E) {X e : Finset V} {v w : V} (hX : Cl2 E X)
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

/-- The exchange creates no active edge. -/
theorem trade_active {X e : Finset V} {v w : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hvD : v ∈ verts E \ X) (he : e ∈ E) (hv : v ∈ e) (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v)
    : Active E (insert v (X.erase w)) ⊆ Active E X := by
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
    exact mem_filter.mpr ⟨he, hge ▸ hg3, by rw [inter_eq_singleton hv hvD hs, card_singleton]⟩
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

/-- In `Cl3` with any contact edge, the exchange stays in `Cl3` with the same active edges. -/
theorem trade_cl3 (hM : Hyp E) {X e : Finset V} {v w : V} (hX : Cl3 E X)
    (hr : Rem (inside E (verts E \ X)) 4 v) (hd : hdeg (inside E (verts E \ X)) v = 5)
    (he : e ∈ E) (hv : v ∈ e) (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v)
    :
    Cl3 E (insert v (X.erase w)) ∧ Active E (insert v (X.erase w)) = Active E X := by
  have hsub := hX.1.1.1.1
  have hind := hX.1.1.1.2.1
  have hvD := rem_mem hM hsub hind hr
  have hc2 := (trade_cl2 hM hX.1 hr hd hs hoth hw hwv).2
  have hsubA := trade_active hind hvD he hv hs hoth hw hwv
  have heq := eq_of_subset_of_card_le hsubA (hX.2 _ hc2)
  exact ⟨⟨hc2, fun Y hY => by rw [heq]; exact hX.2 Y hY⟩, heq⟩

end BK9.Branch

/-! Integer flow under exchanges. An exchange outside R carries one unit on an ordinary high edge. Only the local balance at degree-two vertices is needed. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

structure Rail (E : Finset (Finset V)) (x y : V) : Prop where
  left : High E x
  right : High E y
  ed : OAdj E x y

theorem Rail.rev (r : Rail E x y) : Rail E y x := ⟨r.right,r.left,r.ed.symm⟩
theorem Rail.ne (r : Rail E x y) : x ≠ y := r.ed.1
theorem Rail.eq (k : Chain E) (r : Rail E x y) (s : Rail E x z) (t : Rail E x w)
    (a : y ≠ z) (b : y ≠ w) : z = w := by
  by_contra c
  exact k.two r.left r.right s.right t.right r.ed s.ed t.ed a b c

def bit (X : Finset V) (x : V) : ℤ := if x ∈ X then 1 else 0

theorem bit_out (n : x ∉ X) : bit X x = 0 := by simp [bit,n]
theorem bit_in (n : x ∈ X) : bit X x = 1 := by simp [bit,n]

structure Flow (E : Finset (Finset V)) (R X Y : Finset V) (f : V → V → ℤ) : Prop where
  anti : ∀ a b, f a b + f b a = 0
  stop : ∀ a ∈ R, ∀ b, f a b = 0
  net : ∀ {a b c}, a ∉ R → Rail E a b → Rail E a c → b ≠ c →
    bit Y a = bit X a + f a b + f a c

def Linked (E : Finset (Finset V)) (R X Y : Finset V) : Prop :=
  ∃ f, Flow E R X Y f

theorem Linked.refl : Linked E R X X := by
  exact ⟨fun _ _ => 0,fun _ _ => by simp,fun _ _ _ => rfl,fun _ _ _ _ => by simp⟩

theorem Linked.symm (h : Linked E R X Y) : Linked E R Y X := by
  obtain ⟨f,l⟩ := h
  refine ⟨fun a b => -f a b,?_,?_,?_⟩
  · intro a b
    have := l.anti a b
    omega
  · intro a m b
    simp [l.stop a m b]
  · intro a b c n r s e
    have := l.net n r s e
    omega

theorem Linked.trans (h : Linked E R X Y) (k : Linked E R Y Z) : Linked E R X Z := by
  obtain ⟨f,l⟩ := h
  obtain ⟨g,t⟩ := k
  refine ⟨fun a b => f a b + g a b,?_,?_,?_⟩
  · intro a b
    have := l.anti a b
    have := t.anti a b
    omega
  · intro a m b
    simp [l.stop a m b,t.stop a m b]
  · intro a b c n r s e
    have := l.net n r s e
    have := t.net n r s e
    omega

def shift (X : Finset V) (x t : V) := insert x (X.erase t)

theorem mem_shift : a ∈ shift X x t ↔ a = x ∨ a ≠ t ∧ a ∈ X := by simp [shift]

theorem Linked.group (u : x ∈ R) (v : t ∈ R) : Linked E R X (shift X x t) := by
  refine ⟨fun _ _ => 0,fun _ _ => by simp,fun _ _ _ => rfl,?_⟩
  intro a b c n _ _ _
  simp [bit,mem_shift,show a ≠ x from fun e => n (e ▸ u),show a ≠ t from fun e => n (e ▸ v)]

def pulse (x t a b : V) : ℤ :=
  (if a = x ∧ b = t then 1 else 0) - (if a = t ∧ b = x then 1 else 0)

theorem pulse_at (k : Chain E) (r : Rail E x t) (p : Rail E x a)
    (q : Rail E x b) (e : a ≠ b) : pulse x t x a + pulse x t x b = 1 := by
  by_cases n : a = t
  · subst a
    simp [pulse,r.ne,e.symm]
  have eq := Rail.eq k p q r e n
  simp [pulse,r.ne,eq,n]

theorem shifted (k : Chain E) (r : Rail E x t) (u : x ∉ R) (v : t ∉ R)
    (a : x ∉ X) (b : t ∈ X) : Flow E R X (shift X x t) (pulse x t) := by
  constructor
  · intro i j
    simp only [pulse,and_comm]
    ring
  · intro i m j
    simp [pulse, show i ≠ x from fun h => u (h ▸ m),show i ≠ t from fun h => v (h ▸ m)]
  · intro i j l _ p q e
    by_cases h : i = x
    · subst i
      rw [bit_in (mem_shift.mpr (Or.inl rfl)),bit_out a]
      have := pulse_at k r p q e
      omega
    by_cases g : i = t
    · subst i
      rw [bit_out (by simp [mem_shift,h]),bit_in b]
      have := pulse_at k r.rev p q e
      unfold pulse at *
      omega
    simp [pulse,h,g,bit,mem_shift]

end BK9.Branch

/-! Fix an optimal independent set and its active family. A group is retained only if every position can be its unique unselected vertex in this family. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

abbrev rest (E : Finset (Finset V)) (X : Finset V) := inside E (verts E \ X)

structure Base (E : Finset (Finset V)) where
  M : Hyp E
  seed : Finset V
  cl : Cl3 E seed

namespace Base
variable {D : Base E} {g e : Finset V}

def active (D : Base E) := Active E D.seed
def fixed (D : Base E) := D.active.biUnion id

structure Good (D : Base E) (X : Finset V) : Prop where
  cl : Cl3 E X
  eq : Active E X = D.active
  link : Linked E D.fixed D.seed X

theorem first (D : Base E) : D.Good D.seed := ⟨D.cl,rfl,.refl⟩

theorem Good.cand (q : D.Good X) : Cand E X := q.cl.1.1.1
theorem Good.sub (q : D.Good X) : X ⊆ verts E := q.cand.1
theorem Good.ind (q : D.Good X) : ∀ e ∈ E, ¬ e ⊆ X := q.cand.2.1
theorem Good.hole (q : D.Good X) : ∃ v, Rem (rest E X) 4 v := q.cand.2.2
theorem Good.nc (q : D.Good X) : ¬ HCol (rest E X) 4 := ncol_side D.M q.sub q.ind
theorem Good.mem (q : D.Good X) (r : Rem (rest E X) 4 v) : v ∈ verts E \ X :=
  rem_mem D.M q.sub q.ind r
theorem Good.deg (q : D.Good X) (r : Rem (rest E X) 4 v) : hdeg (rest E X) v ≤ 5 := by
  unfold rest
  have := hdeg_side_succ D.M q.ind r
  have := D.M.deg6 _ (rem_lift q.ind r)
  omega
theorem Good.sep (q : D.Good X) (r : Rail E x y) (a : x ∈ X) : y ∉ X :=
  fun b => q.ind _ r.ed.2 (insert_subset a (singleton_subset_iff.mpr b))
theorem Good.sum (q : D.Good X) (r : Rail E x y) : bit X x + bit X y ≤ 1 := by
  by_cases n : x ∈ X
  · rw [bit_in n,bit_out (q.sep r n)]
    decide
  simp [bit,n]
  split <;> decide

theorem fixed_mem (m : e ∈ D.active) (n : x ∈ e) : x ∈ D.fixed :=
  mem_biUnion.mpr ⟨e,m,n⟩

theorem Good.active (q : D.Good X) (m : e ∈ D.active) :
    e ∈ E ∧ 3 ≤ e.card ∧ (e ∩ (verts E \ X)).card = 1 := by
  rw [← q.eq] at m
  exact mem_filter.mp m

theorem Good.solo (q : D.Good X) (m : e ∈ D.active) (a : x ∈ e) (b : y ∈ e)
    (i : x ∉ X) (j : y ∉ X) : x = y := by
  obtain ⟨h,_,k⟩ := q.active m
  exact card_le_one.mp k.le _ (mem_inter.mpr ⟨a,mem_sdiff.mpr ⟨subset_verts h a,i⟩⟩)
    _ (mem_inter.mpr ⟨b,mem_sdiff.mpr ⟨subset_verts h b,j⟩⟩)

structure Group (D : Base E) (g : Finset V) : Prop where
  mem : g ∈ D.active
  hi : ∀ i ∈ g, High E i
  disj : ∀ e ∈ D.active, ∀ i ∈ g, i ∈ e → e = g
  all : ∀ i ∈ g, ∃ X, D.Good X ∧ i ∉ X

def Pos (D : Base E) (x : V) : Prop := ∃ g, D.Group g ∧ x ∈ g

theorem Group.sz (m : D.Group g) : 3 ≤ g.card := (D.first.active m.mem).2.1
theorem Group.pos (m : D.Group g) (a : x ∈ g) : D.Pos x := ⟨g,m,a⟩
theorem Group.fix (m : D.Group g) (a : x ∈ g) : x ∈ D.fixed := fixed_mem m.mem a
theorem Group.eq (m : D.Group g) (n : D.Group e) (a : x ∈ g) (b : x ∈ e) :
    g = e := n.disj _ m.mem _ b a

theorem Group.one (m : D.Group g) (q : D.Good X) : ∃ x ∈ g, x ∉ X := by
  obtain ⟨u,l⟩ := card_pos.mp (by rw [(q.active m.mem).2.2]; decide :
    0 < (g ∩ (verts E \ X)).card)
  exact ⟨u,(mem_inter.mp l).1,(mem_sdiff.mp (mem_inter.mp l).2).2⟩

theorem Pos.fix (m : D.Pos x) : x ∈ D.fixed := by
  obtain ⟨_,h,l⟩ := m
  exact h.fix l

def Eligible (D : Base E) (X : Finset V) (x : V) : Prop :=
  x ∉ X ∧ High E x ∧ (D.Pos x ∨ ∃ t ∈ X, t ∉ D.fixed ∧ Rail E x t)

structure Binding (D : Base E) (X : Finset V) (x : V) (e : Finset V) : Prop where
  mem : e ∈ E
  here : x ∈ e
  high : High E x
  out : x ∉ X
  restX : e.erase x ⊆ X
  other : ∀ g ∈ E, x ∈ g → g ≠ e → g ⊆ verts E \ X
  trade : ∀ t ∈ e, t ≠ x → High E t ∧ Cl3 E (shift X x t) ∧
    Active E (shift X x t) = D.active

theorem Good.bind (q : D.Good X) (r : Rem (rest E X) 4 x) (d : hdeg (rest E X) x = 5) :
    ∃ e, D.Binding X x e := by
  obtain ⟨u,e,m,a,b,h⟩ := trade_edge D.M q.ind r d
  refine ⟨e,m,a,⟨rem_lift q.ind r,u⟩,(mem_sdiff.mp (q.mem r)).2,b,h,?_⟩
  intro t n ne
  obtain ⟨v,k⟩ := trade_cl3 D.M q.cl r d m a b h n ne
  exact ⟨(trade_cl2 D.M q.cl.1 r d b h n ne).1,v,k.trans q.eq⟩

end Base
end BK9.Branch

/-! A binding is either an ordinary edge outside the active family or a whole group. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

namespace Binding

theorem inside (b : D.Binding X x e) (m : t ∈ e) (n : t ≠ x) : t ∈ X :=
  b.restX (mem_erase.mpr ⟨n,m⟩)

theorem meets (b : D.Binding X x e) (q : D.Good X) (l : g ∈ D.active)
    (v : t ∈ e) (w : t ∈ g) : g = e := by
  obtain ⟨hg,sz,k⟩ := q.active l
  have gx : x ∈ g := by
    by_cases h : t = x
    · exact h ▸ w
    by_contra n
    obtain ⟨r,p⟩ := card_pos.mp (by rw [k]; decide : 0 < (g ∩ (verts E \ X)).card)
    obtain ⟨rg,rX⟩ := mem_inter.mp p
    have rx : r ≠ x := fun z => n (z ▸ rg)
    have rt : r ≠ t := fun z => (mem_sdiff.mp rX).2 (z ▸ b.inside v h)
    have d := (b.trade _ v h).2.2
    rw [← d] at l
    have a := (mem_filter.mp l).2.2
    apply rt
    refine card_le_one.mp a.le r (mem_inter.mpr ⟨rg,mem_sdiff.mpr
      ⟨(mem_sdiff.mp rX).1,by simp [mem_shift,rx,(mem_sdiff.mp rX).2]⟩⟩)
      t (mem_inter.mpr ⟨w,mem_sdiff.mpr ⟨subset_verts hg w,by simp [mem_shift,h]⟩⟩)
  by_contra ne
  have a := b.other _ hg gx ne
  rw [inter_eq_left.mpr a] at k
  omega

theorem next (b : D.Binding X x e) (q : D.Good X) (v : t ∈ e) (n : t ≠ x) :
    D.Good (shift X x t) ∧ (D.Group e ∨ (e = {x,t} ∧ x ∉ D.fixed ∧ t ∉ D.fixed ∧ Rail E x t)) := by
  obtain ⟨th,cl,act⟩ := b.trade _ v n
  by_cases sz : 3 ≤ e.card
  · have l : e ∈ D.active := by
      rw [← q.eq]
      refine mem_filter.mpr ⟨b.mem,sz,?_⟩
      rw [inter_eq_singleton b.here (mem_sdiff.mpr ⟨subset_verts b.mem b.here,b.out⟩) b.restX,
        card_singleton]
    have go (i) (m : i ∈ e) (ne : i ≠ x) : D.Good (shift X x i) :=
      ⟨(b.trade _ m ne).2.1,(b.trade _ m ne).2.2,
        q.link.trans (.group (fixed_mem l b.here) (fixed_mem l m))⟩
    refine ⟨go _ v n,Or.inl ⟨l,?_,fun z h _ a c => b.meets q h a c,?_⟩⟩
    · intro i m
      by_cases ne : i = x
      · exact ne ▸ b.high
      exact (b.trade _ m ne).1
    · intro i m
      by_cases ne : i = x
      · subst i
        exact ⟨X,q,b.out⟩
      exact ⟨_,go _ m ne,by simp [mem_shift,ne]⟩
  have out (i) (m : i ∈ e) : i ∉ D.fixed := by
    intro h
    obtain ⟨g,k,a⟩ := mem_biUnion.mp h
    have eq := b.meets q k m a
    exact sz (eq ▸ (q.active k).2.1)
  have r : Rail E x t := by
    have eq := eq_of_subset_of_card_le (insert_subset b.here (singleton_subset_iff.mpr v))
      (by rw [card_pair n.symm]; omega)
    exact ⟨b.high,th,n.symm,eq.symm ▸ b.mem⟩
  have eq := eq_of_subset_of_card_le (insert_subset b.here (singleton_subset_iff.mpr v))
    (by rw [card_pair n.symm]; omega)
  have i := out _ b.here
  have j := out _ v
  exact ⟨⟨cl,act,q.link.trans ⟨_,shifted D.M.chain r i j b.out (b.inside v n)⟩⟩,
    Or.inr ⟨eq.symm,i,j,r⟩⟩

theorem eligible (b : D.Binding X x e) (q : D.Good X) : D.Eligible X x := by
  obtain ⟨m,n⟩ := pick_spec (D.M.wf _ b.mem) b.here
  refine ⟨b.out,b.high,?_⟩
  rcases (b.next q m n).2 with h|⟨_,_,a,r⟩
  · exact Or.inl (h.pos b.here)
  exact Or.inr ⟨_,b.inside m n,a,r⟩

theorem at_group (b : D.Binding X x e) (q : D.Good X) (m : D.Group g) (i : x ∈ g) : g = e :=
  b.meets q m.mem b.here i

theorem at_rail (b : D.Binding X x e) (q : D.Good X)
    (r : Rail E x t) (m : t ∈ X) :
    e = {x,t} ∧ x ∉ D.fixed ∧ t ∉ D.fixed ∧ D.Good (shift X x t) := by
  have eq : e = {x,t} := by
    by_contra ne
    exact (mem_sdiff.mp (b.other _ r.ed.2 (by simp) (Ne.symm ne) (by simp : t ∈ _))).2 m
  have tm : t ∈ e := by rw [eq]; simp
  obtain ⟨s,h⟩ := b.next q tm r.ne.symm
  rcases h with l|⟨_,i,j,_⟩
  · have k := l.sz
    rw [eq,card_pair r.ne] at k
    contradiction
  exact ⟨eq,i,j,s⟩

end Binding

theorem Good.eligible (q : D.Good X) (r : Rem (rest E X) 4 x) (d : hdeg (rest E X) x = 5) :
    D.Eligible X x := by
  obtain ⟨_,b⟩ := q.bind r d
  exact b.eligible q

end Base
end BK9.Branch

/-! Endpoints of an oriented high path cut at the fixed vertices. A nonbacktracking continuation in both directions cannot circulate outside triangles. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

inductive Ends (D : Base E) : V → V → V → Prop
  | stop {a b : V} : b ∈ D.fixed → Ends D a b b
  | step {a b c u : V} : b ∉ D.fixed → Rail E b c → a ≠ c → Ends D b c u → Ends D a b u

theorem Ends.eq (r : Rail E a b) (p : D.Ends a b u) (q : D.Ends a b v) : u = v := by
  induction p with
  | stop m =>
    cases q with
    | stop => rfl
    | step n => exact False.elim (n m)
  | step n s ne _ ih =>
    cases q with
    | stop m => exact False.elim (n m)
    | step n' t l k =>
      have eq := Rail.eq D.M.chain r.rev s t ne l
      subst_vars
      exact ih s k

theorem Ends.point (m : b ∈ D.fixed) (p : D.Ends a b u) : b = u := by
  cases p with
  | stop => rfl
  | step n => exact False.elim (n m)

theorem Ends.cross (r : Rail E a b) (p : D.Ends a b u) (q : D.Ends b a v) :
    ∃ c, Rail E u c ∧ D.Ends u c v := by
  induction p with
  | stop => exact ⟨_,r.rev,q⟩
  | step n s ne _ ih => exact ih s (.step n r.rev ne.symm q)

def Link (D : Base E) (u v : V) : Prop :=
  D.Pos u ∧ D.Pos v ∧ (∀ X, D.Good X → u ∈ X → v ∉ X) ∧
    ∃ a b, Rail E a b ∧ D.Ends a b u ∧ D.Ends b a v

theorem Link.rev (p : D.Link u v) : D.Link v u := by
  obtain ⟨m,n,k,a,b,r,s,t⟩ := p
  exact ⟨n,m,fun _ q h l => k _ q l h,b,a,r.rev,t,s⟩

theorem Link.separate (p : D.Link u v) (l : D.Group g) (m : u ∈ g) : v ∉ g := by
  intro n
  obtain ⟨i,a,b⟩ := exists_mem_notMem_of_card_lt_card
    (s := {u,v}) (t := g) (lt_of_le_of_lt card_le_two l.sz)
  obtain ⟨X,q,h⟩ := l.all _ a
  apply p.2.2.1 _ q
  · by_contra k
    exact b (mem_insert.mpr (Or.inl (q.solo l.mem a m h k)))
  by_contra k
  exact b (mem_insert.mpr (Or.inr (mem_singleton.mpr (q.solo l.mem a n h k))))

theorem Link.exit (p : D.Link u v) : ∃ c, Rail E u c ∧ D.Ends u c v := by
  obtain ⟨a,b,r,s,t⟩ := p.2.2.2
  exact s.cross r t

theorem Link.two (p : D.Link u x) (q : D.Link u y) (s : D.Link u z)
    (xy : x ≠ y) (xz : x ≠ z) : y = z := by
  obtain ⟨a,i,k⟩ := p.exit
  obtain ⟨b,j,l⟩ := q.exit
  obtain ⟨c,h,m⟩ := s.exit
  have ab : a ≠ b := by rintro rfl; exact xy (k.eq i l)
  have ac : a ≠ c := by rintro rfl; exact xz (k.eq i m)
  have := Rail.eq D.M.chain i j h ab ac
  subst c
  exact l.eq j m

end Base

theorem stop_advance [Fintype V] (k : Chain E) (bad : V → V → Prop)
    (adv : ∀ {a b}, bad a b → Rail E a b ∧
      ∃ t c, Rail E b t ∧ Rail E t c ∧ a ≠ t ∧ b ≠ c ∧ ¬ Rail E a t ∧ bad t c)
    (h : bad x y) : False := by
  classical
  let S := (univ : Finset (V × V)).filter fun p => bad p.1 p.2
  have get (i : V × V) (m : i ∈ S) : ∃ p : V × V, p ∈ S ∧ Rail E i.2 p.1 ∧
      i.1 ≠ p.1 ∧ i.2 ≠ p.2 := by
    obtain ⟨t,c,l,_,u,v,_,g⟩ := (adv (mem_filter.mp m).2).2
    exact ⟨(t,c),mem_filter.mpr ⟨mem_univ _,g⟩,l,u,v⟩
  have : Nonempty (V × V) := ⟨(x,y)⟩
  choose! f hf using get
  have same (i) (m : i ∈ S) (j) (n : j ∈ S) (e : f i = f j) : i = j := by
    obtain ⟨u,r,a,b⟩ := hf _ m
    obtain ⟨_,s,c,d⟩ := hf _ n
    rw [← e] at s c d
    have eq := Rail.eq k (adv (mem_filter.mp u).2).1 r.rev s.rev b.symm d.symm
    have t := (adv (mem_filter.mp n).2).1.rev
    rw [← eq] at t
    exact Prod.ext (Rail.eq k r (adv (mem_filter.mp m).2).1.rev t a.symm c.symm) eq
  have eq : S.image f = S := eq_of_subset_of_card_le (by
    intro i m
    obtain ⟨j,n,rfl⟩ := mem_image.mp m
    exact (hf _ n).1) (card_image_of_injOn (show Set.InjOn f ↑S from fun _ m _ n => same _ m _ n)).ge
  let T := univ.filter fun v => ∃ a b, bad a b ∧ (v = a ∨ v = b)
  have pair {a b} (m : bad a b) : a ∈ T ∧ b ∈ T :=
    ⟨mem_filter.mpr ⟨mem_univ _,a,b,m,Or.inl rfl⟩,mem_filter.mpr ⟨mem_univ _,a,b,m,Or.inr rfl⟩⟩
  have hi (i) (m : i ∈ T) : High E i := by
    obtain ⟨a,b,p,rfl|rfl⟩ := (mem_filter.mp m).2
    · exact (adv p).1.left
    exact (adv p).1.right
  have two (i) (m : i ∈ T) : Two E T i := by
    obtain ⟨a,b,p,rfl|rfl⟩ := (mem_filter.mp m).2
    · have u : (i,b) ∈ S := mem_filter.mpr ⟨mem_univ _,p⟩
      rw [← eq] at u
      obtain ⟨j,n,e⟩ := mem_image.mp u
      obtain ⟨_,r,_,l⟩ := hf _ n
      rw [e] at r l
      exact ⟨_,(pair (mem_filter.mp n).2).2,b,(pair p).2,l,r.rev.ed,(adv p).1.ed⟩
    obtain ⟨t,c,r,_,n,_,_,l⟩ := (adv p).2
    exact ⟨a,(pair p).1,t,(pair l).1,n,(adv p).1.rev.ed,r.ed⟩
  obtain ⟨r,t,c,l,_,n,_,no,_⟩ := adv h
  exact no ⟨r.left,l.right,k.force r.right r.left l.right r.rev.ed l.ed n T (pair h).2 hi two⟩

end BK9.Branch
