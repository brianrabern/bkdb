import HighSeven.Descent
import HighSeven.Labels

/-! ## Persist -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
variable {V : Type} [DecidableEq V] {E J : Finset (Finset V)} {A : Finset V}
  {i x y z w : V}

theorem Step.keepEdge (s : Step E A J) (k : Quiet E A) (m : i ∈ A)
    {g : Finset V} (b : g ∈ E) (ig : i ∈ g) : g ∈ J := by
  have off {Q : Finset V} (f : Far E A Q) : Disjoint g Q :=
    disjoint_right.mpr fun j n => k.noTouch m (f _ n) b ig
  cases s with
  | many _ _ _ far _ => exact b1_mem_J.mpr (.inr ⟨b,off far⟩)
  | single _ far => exact b2_mem_J.mpr (.inl ⟨b,off far⟩)
  | @merge T x y f far =>
    have d := off far
    have yt : y ∉ g := disjoint_right.mp d (by simp)
    have dt : Disjoint g T := d.mono_right ((subset_insert ..).trans (subset_insert ..))
    exact mem_ident.mpr ⟨_,b,dt,sig_of_notMem yt⟩

theorem Step.keepHigh (s : Step E A J) (k : Quiet E A) (m : i ∈ A)
    (h : High E i) (r : Rem J 5 i) : High J i := by
  have sub : E.filter (fun g => i ∈ g) ⊆ J.filter (fun g => i ∈ g) := by
    intro g hg
    obtain ⟨b,ig⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨s.keepEdge k m b ig,ig⟩
  exact ⟨r,le_antisymm (s.child.1.deg6 _ r) (h.2 ▸ (show hdeg E i ≤ hdeg J i from card_le_card sub))⟩

theorem Step.keepLow (s : Step E A J) (h : hdeg E w = 5) (r : Rem J 5 w) : hdeg J w ≤ 5 := by
  cases s with
  | many _ _ _ _ _ => exact (b1_hdeg_le _).trans h.le
  | @single Q v a b _ =>
    by_cases eq : w = v
    · rw [eq,b2_J_deg_w b]
    exact (b2_J_deg_le b eq).trans h.le
  | @merge T x y f _ =>
    have nx : w ≠ x := by rintro rfl; have := f.hx.2; omega
    exact (hdeg_ident_le nx (f.back r nx).2.2).trans h.le

def Tip (E : Finset (Finset V)) (w : V) := ∃ x y z, Exc E x y z w

theorem Step.keepExc (s : Step E A J) (m : Hyp E) (c : Cluster E) (k : Quiet E A)
    (a : Exc E x y z w) (eq : A = {x,y,z}) (live : ∃ v, Tip J v) : Exc J x y z w := by
  subst A
  have d := s.child.1
  have old {p q} (u : p ∈ ({x,y,z} : Finset V)) (ed : OAdj E p q) : OAdj J p q :=
    ⟨ed.1,s.keepEdge k u ed.2 (mem_insert_self ..)⟩
  have wx := (old (by simp) a.wa.symm).symm
  have wy := (old (by simp) a.wb.symm).symm
  have wz := (old (by simp) a.wc.symm).symm
  have rw : Rem J 5 w := by
    obtain ⟨v,p,q,t,b⟩ := live
    by_cases wv : w = v
    · exact wv ▸ b.rem
    have ed := s.pair (subset_verts wx.2 (mem_insert_self ..))
      (subset_verts b.wa.2 (mem_insert_self ..)) (c a (s.child.2 b) wv)
    exact rem_of_edge d.wf d.ncol b.rem (d.low b).le ed (by simp) (mem_insert_self ..) wv
  have high {i} (u : i ∈ ({x,y,z} : Finset V)) (hi : High E i) (ed : OAdj J w i) : High J i :=
    s.keepHigh k u hi (rem_of_edge d.wf d.ncol rw (s.keepLow (m.low a) rw) ed.2
      (mem_insert_self ..) (by simp) ed.1.symm)
  exact ⟨high (by simp) a.a wx,high (by simp) a.b wy,high (by simp) a.c wz,
    old (by simp) a.ab,old (by simp) a.ac,old (by simp) a.bc,wx,wy,wz,rw⟩
end BK9.F.Inner

end

/-! ## Exhibit -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (Paint Scene)
variable {V : Type} [DecidableEq V] {E J : Finset (Finset V)} {A : Finset V}
  {i x y z w : V}

noncomputable def others (E : Finset (Finset V)) (w : V) :=
  by classical exact (verts E).filter fun v => v ≠ w ∧ Tip E v

theorem mem_others : i ∈ others E w ↔ i ≠ w ∧ Tip E i := by
  classical
  rw [others,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,_,_,u⟩ := h.2
  exact subset_verts u.wa.2 (mem_insert_self ..)

def Pairs (E : Finset (Finset V)) (A : Finset V) :=
  ∀ i ∈ A, ∀ g ∈ E, i ∈ g → g.card = 2

theorem Exc.high (a : Exc E x y z w) (m : i ∈ ({x,y,z} : Finset V)) : High E i := by
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact a.a
  · exact a.b
  exact a.c

theorem Exc.clique (a : Exc E x y z w) : OClique E {x,y,z} := by
  intro i hi j hj n
  simp only [mem_insert,mem_singleton] at hi hj
  have ab := a.ab.2
  have ac := a.ac.2
  have bc := a.bc.2
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | assumption | exact (n rfl).elim | rwa [pair_comm]

theorem Exc.size (a : Exc E x y z w) : ({x,y,z} : Finset V).card = 3 := by
  simp [a.ab.1,a.ac.1,a.bc.1]

theorem Exc.quiet (a : Exc E x y z w) (m : Hyp E) (pa : Pairs E {x,y,z}) :
    Quiet E {x,y,z} := by
  refine ⟨pa,?_⟩
  intro i off ri j h ij
  apply (rem_deg m ri).resolve_right
  intro d
  have n : j ≠ i := fun eq => off (eq ▸ h)
  have high : High E i := ⟨ri,d⟩
  have ji : OAdj E j i := ⟨n,by rwa [pair_comm]⟩
  simp only [mem_insert,mem_singleton,not_or] at off h
  rcases h with rfl|rfl|rfl
  · exact m.chain.two a.a a.b a.c high a.ab a.ac ji a.bc.1 (Ne.symm off.2.1) (Ne.symm off.2.2)
  · exact m.chain.two a.b a.a a.c high a.ab.symm a.bc ji a.ac.1 (Ne.symm off.1) (Ne.symm off.2.2)
  exact m.chain.two a.c a.a a.b high a.ac.symm a.bc.symm ji a.ab.1 (Ne.symm off.1) (Ne.symm off.2.1)

theorem Exc.scene (a : Exc E x y z w) (m : Hyp E) (c : Cluster E) (pa : Pairs E {x,y,z})
    (n : (others E w).Nonempty) : Scene E {x,y,z} (others E w) w := by
  refine ⟨m.toBound,m.chain.lines,a.size,a.clique,fun _ h => Walk.mem_highs.mpr (a.high h),
    pa,(m.low a).le,?_,?_,n,?_,?_⟩
  · intro i h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact a.wa.2
    · exact a.wb.2
    exact a.wc.2
  · intro i off ri
    by_contra! none
    have ed (j) (h : j ∈ ({x,y,z} : Finset V)) : OAdj E i j :=
      ⟨fun eq => off (mem_insert_of_mem (eq ▸ h)),by rw [pair_comm]; exact none _ h⟩
    have v : Exc E x y z i := ⟨a.a,a.b,a.c,a.ab,a.ac,a.bc,
      ed _ (by simp),ed _ (by simp),ed _ (by simp),ri⟩
    exact off (mem_insert.mpr (.inl (m.one v a)))
  · intro i hi
    obtain ⟨ne,p,q,t,u⟩ := mem_others.mp hi
    refine ⟨?_,(m.low u).le,c a u ne.symm⟩
    intro h
    have := (a.high ((mem_insert.mp h).resolve_left ne)).2
    have := m.low u
    omega
  intro p q t u v ne rv pv qv tv
  have ed (j) (e : ({j,v} : Finset V) ∈ E) : OAdj E v j :=
    OAdj.symm ⟨ne_of_pair_mem m.wf e,e⟩
  exact mem_others.mpr ⟨ne,p,q,t,Walk.mem_highs.mp u.a,Walk.mem_highs.mp u.b,
    Walk.mem_highs.mp u.c,u.ab,u.ac,u.bc,ed _ pv,ed _ qv,ed _ tv,rv⟩

/-- C073 §5. The smaller obstruction has the same four distinguished
vertices and the same ordinary incidence condition, or has no exceptions. -/
theorem Exc.descend (a : Exc E x y z w) (m : Hyp E) (c : Cluster E) (pa : Pairs E {x,y,z})
    (nk : ¬ HasK6 E) (n : (others E w).Nonempty) (col : Paint E {x,y,z} (others E w) w) :
    ∃ J, Step E {x,y,z} J ∧ ¬ HasK6 J ∧ Cluster J ∧ Pairs J {x,y,z} ∧
      ((∀ v, ¬ Tip J v) ∨ Exc J x y z w) := by
  have k := a.quiet m pa
  obtain ⟨J,s,b⟩ := Inner.descend m nk k ((a.scene m c pa n).walk col)
  refine ⟨J,s,b,s.cluster c,s.ordinary k,?_⟩
  by_cases live : ∃ v, Tip J v
  · exact .inr (s.keepExc m c k a rfl live)
  exact .inl (not_exists.mp live)

/-- The two open induction inputs are the appearance of two distinct
exceptional lows (C047/C042) and the colouring of C072 at an ordinary A. -/
def PairInput (V : Type) [DecidableEq V] : Prop :=
  ∀ E : Finset (Finset V), Hyp E → Cluster E → ¬ HasK6 E →
    ∃ u v, Tip E u ∧ Tip E v ∧ u ≠ v

def PaintInput (V : Type) [DecidableEq V] : Prop :=
  ∀ E : Finset (Finset V), Hyp E → Cluster E → ¬ HasK6 E →
    ∀ x y z w, Exc E x y z w → Pairs E {x,y,z} → (others E w).Nonempty →
      Paint E {x,y,z} (others E w) w

theorem finish (two : PairInput V) (paint : PaintInput V)
    (m : Hyp E) (c : Cluster E) (a : Exc E x y z w) (pa : Pairs E {x,y,z}) : HasK6 E := by
  suffices ∀ n, ∀ J : Finset (Finset V), (verts J).card = n →
      Hyp J → Cluster J → Exc J x y z w → Pairs J {x,y,z} → HasK6 J from
    this _ E rfl m c a pa
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro J eq mj cj aj pj
    by_contra nk
    obtain ⟨u,v,hu,hv,ne⟩ := two J mj cj nk
    have other : (others J w).Nonempty := by
      by_cases uw : u = w
      · exact ⟨v,mem_others.mpr ⟨uw ▸ ne.symm,hv⟩⟩
      exact ⟨u,mem_others.mpr ⟨uw,hu⟩⟩
    obtain ⟨K,s,b,ck,pk,off|ak⟩ := aj.descend mj cj pj nk other (paint J mj cj nk _ _ _ _ aj pj other)
    · obtain ⟨i,_,h,_⟩ := two K s.child.1 ck b
      exact off i h
    exact b (ih _ (s.smaller.trans_eq eq) K rfl s.child.1 ck ak pk)
end BK9.F.Inner

end

/-! ## UCand -/

section
/-! Independent-set trades. Adapted from lean-a021/Hyper/XSelect to allow ordinary bindings. -/
open Finset
namespace BK9.F.Inner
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

end BK9.F.Inner

end

/-! ## UBag -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (Bound swapX highs mem_highs)
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)} {X Y Z H g : Finset V}
  {p t : V}

abbrev leftOver (P : Finset (Finset V)) (X : Finset V) := inside P (verts P \ X)

def Vacant (P : Finset (Finset V)) (X : Finset V) (p : V) :=
  Rem (leftOver P X) 4 p ∧ hdeg (leftOver P X) p = 5

def Bag (P : Finset (Finset V)) (Z X : Finset V) : Prop :=
  Cl3 P X ∧ Active P X = Active P Z

theorem Bag.cand (s : Bag P Z X) : Cand P X := s.1.1.1.1

theorem Bag.four (s : Bag P Z X) (d : Hyp P) : Branch.Four (leftOver P X) := by
  refine ⟨d.wf.mono (inside_subset ..),ncol_side d s.cand.1 s.cand.2.1,?_⟩
  intro v h
  have := hdeg_side_succ d s.cand.2.1 h
  have := d.deg6 v (rem_lift s.cand.2.1 h)
  unfold leftOver
  omega

theorem Bag.info (s : Bag P Z X) (d : Hyp P) (h : Vacant P X p) :
    ∃ g, Bound P X p g := by
  obtain ⟨_,g,gp,pg,sub,all⟩ := trade_edge d s.cand.2.1 h.1 h.2
  exact ⟨g,gp,pg,(mem_sdiff.mp (rem_mem d s.cand.1 s.cand.2.1 h.1)).2,sub,all⟩

theorem Bag.trade (s : Bag P Z X) (d : Hyp P) (h : Vacant P X p)
    (a : Bound P X p g) (m : t ∈ g.erase p) :
    t ∈ highs P ∧ Bag P Z (swapX X p t) := by
  obtain ⟨th,u⟩ := trade_cl2 d s.1.1 h.1 h.2 a.all a.only (mem_erase.mp m).2 (mem_erase.mp m).1
  have eq := eq_of_subset_of_card_le (a.reduce s.cand.2.1 m) (s.1.2 _ u)
  exact ⟨mem_highs.mpr th,⟨u,fun Y b => by rw [eq]; exact s.1.2 _ b⟩,eq.trans s.2⟩

theorem Bag.pair (s : Bag P Z X) (d : Hyp P) (h : Vacant P X p)
    (a : Bound P X p g) (m : t ∈ g.erase p) (size : g.card = 2) :
    p ∉ verts (Active P Z) ∧ t ∉ verts (Active P Z) ∧
      t ∈ highs P ∧ Bag P Z (swapX X p t) := by
  obtain ⟨th,y⟩ := s.trade d h a m
  have off : ∀ u ∈ Active P Z, p ∉ u ∧ t ∉ u := by
    intro u h
    rw [← s.2] at h
    have n := (Walk.active_iff.mp h).2.1
    exact a.avoidBoth m (y.2.trans s.2.symm) h (fun eq => by rw [eq] at n; omega)
  have pn : p ∉ verts (Active P Z) := by
    intro i
    obtain ⟨u,hu,pu⟩ := mem_verts.mp i
    exact (off u hu).1 pu
  have tn : t ∉ verts (Active P Z) := by
    intro i
    obtain ⟨u,hu,tu⟩ := mem_verts.mp i
    exact (off u hu).2 tu
  exact ⟨pn,tn,th,y⟩
end BK9.F.Inner

end

/-! ## UFitted -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)}
  {C H X Z O g : Finset V} {p t w r : V} {f : V → V → ℤ}

structure Fitted (P : Finset (Finset V)) (Z O X : Finset V) (f : V → V → ℤ) : Prop where
  first : Bag P Z X
  flow : PathFlow P O Z X f
  min : ∀ Y, Bag P Z Y → ∀ g, PathFlow P O Z Y g → price P Z X ≤ price P Z Y
  max : ∀ Y, Bag P Z Y → ∀ g, PathFlow P O Z Y g →
    price P Z X = price P Z Y → travel O g ≤ travel O f

theorem chooseFitted (z : Cl3 P Z) (k : Forest P O) :
    ∃ X f, Fitted P Z O X f := by
  classical
  let S X := Bag P Z X ∧ ∃ f, PathFlow P O Z X f
  obtain ⟨X,x,m⟩ := exists_min_of (P := S) (price P Z) (verts P) (fun _ s => s.1.cand.1)
    ⟨Z,⟨z,rfl⟩,_,PathFlow.zero ..⟩
  let R Y := S Y ∧ price P Z X = price P Z Y
  have all (Y) : R Y → ∃ f, PathFlow P O Z Y f := fun u => u.1.2
  choose! flow ok using all
  obtain ⟨Y,y,n⟩ := exists_max_of (P := R) (fun W => travel O (flow W)) (verts P)
    (fun _ s => s.1.1.cand.1) ⟨X,x,rfl⟩
  refine ⟨Y,_,y.1.1,ok Y y,fun W h g l => y.2.ge.trans (m W ⟨h,g,l⟩),?_⟩
  intro W h g l eq
  have r : R W := ⟨⟨h,g,l⟩,y.2.trans eq⟩
  rw [l.unique (ok W r) k]
  exact n W r

theorem Fitted.large (s : Fitted P Z O X f)
    (off : Disjoint O (verts (Active P Z)))
    (d : Hyp P) (h : Vacant P X p)
    (a : Bound P X p g) (size : 3 ≤ g.card) : p ∈ Z ∩ verts (Active P Z) := by
  have ag : g ∈ Active P Z := s.first.2 ▸ a.old size
  have subg := subset_verts ag
  refine mem_inter.mpr ⟨?_,subg a.src⟩
  by_contra n
  obtain ⟨_,_,i,ig,_,sub⟩ := active_iff.mp ag
  have ip : i = p := by_contra fun e => n (sub (mem_erase.mpr ⟨Ne.symm e,a.src⟩))
  subst i
  obtain ⟨t,tg,ne⟩ := exists_mem_ne (show 1 < g.card by omega) p
  have m := mem_erase.mpr ⟨ne,tg⟩
  have tr : t ∈ Z ∩ verts (Active P Z) := mem_inter.mpr ⟨sub m,subg tg⟩
  have nr : p ∉ Z ∩ verts (Active P Z) := fun a => n (mem_inter.mp a).1
  have eq := change (Z ∩ verts (Active P Z)) a.free (a.all m)
  rw [ite_eq_left tr,ite_eq_right nr] at eq
  have le := s.min _ (s.first.trade d h a m).2 _ (s.flow.skip
    (disjoint_right.mp off (subg a.src)) (disjoint_right.mp off (subg tg)))
  unfold price at le
  omega

theorem Fitted.split (s : Fitted P Z O X f)
    (off : O ⊆ Ground P (highs P) Z)
    (d : Hyp P) (h : Vacant P X p) (ph : p ∈ highs P) :
    p ∈ Z ∩ verts (Active P Z) ∨ (p ∈ Ground P (highs P) Z ∧
      ∃ t ∈ X, t ∈ Ground P (highs P) Z ∧ OAdj P p t ∧
        (p ∈ O → t ∈ O → f p t < 0) ∧
        (p ∉ O → t ∉ O → Fitted P Z O (swapX X p t) f)) := by
  obtain ⟨g,a⟩ := s.first.info d h
  by_cases large : 3 ≤ g.card
  · exact .inl (s.large (sdiff_disjoint.mono_left off) d h a large)
  have := d.wf g a.mem
  have size : g.card = 2 := by omega
  obtain ⟨t,ne,eq⟩ := eq_pair_of_card_two size a.src
  have m : t ∈ g.erase p := mem_erase.mpr ⟨ne,by rw [eq]; simp⟩
  obtain ⟨pn,tn,th,y⟩ := s.first.pair d h a m size
  have pt : OAdj P p t := ⟨ne.symm,eq ▸ a.mem⟩
  have same := change (Z ∩ verts (Active P Z)) a.free (a.all m)
  simp only [mem_inter,pn,tn,and_false,ite_false,add_zero] at same
  refine .inr ⟨mem_sdiff.mpr ⟨ph,pn⟩,t,a.all m,mem_sdiff.mpr ⟨th,tn⟩,pt,?_,?_⟩
  · intro po to'
    by_contra! n
    exact (s.flow.gain po to' ne.symm n).not_ge (s.max _ y _
      (s.flow.step po to' pt a.free (a.all m)) same.symm)
  intro po to'
  exact ⟨y,s.flow.skip po to',fun Y b g l => same.le.trans (s.min Y b g l),
    fun Y b g l e => s.max Y b g l (same.symm.trans e)⟩
end BK9.F.Inner

end

/-! ## UPicked -/

section
open Finset BK9.Hyper
open BK9.Branch (bit bit_in bit_out)
namespace BK9.F.Inner
open Walk
variable {V : Type} [DecidableEq V] {P : Finset (Finset V)} {H C X Y Z : Finset V}
  {p q t w r : V}

def Picked (P : Finset (Finset V)) (Z Y X : Finset V) : Prop :=
  (∃ f, Fitted P Z (plain P (Ground P (highs P) Z)) X f) ∧ Same P (Ground P (highs P) Z) Y X

theorem Picked.bag (s : Picked P Z Y X) : Bag P Z X := s.1.choose_spec.first

theorem Vacant.off (h : Vacant P X p) : p ∉ X := by
  obtain ⟨g,hm,pg⟩ := mem_verts.mp (hdeg_pos_iff.mp (show 0 < hdeg (leftOver P X) p by rw [h.2]; decide))
  exact (mem_sdiff.mp ((mem_inside.mp hm).2 pg)).2

theorem Picked.inward (s : Picked P Z Y X)
    (l : Lines P (highs P)) (d : Hyp P)
    {f} (pf : Fitted P Z (plain P (Ground P (highs P) Z)) X f)
    (h : Vacant P X p) (ph : p ∈ highs P) (qh : q ∈ highs P) (e : OAdj P p q)
    (qx : q ∉ X) (pm : p ∉ verts (marks P (Ground P (highs P) Z) Y)) :
    1 ≤ bit Z p + f p q := by
  rcases pf.split plain_sub d h ph with m|⟨pr,t,tx,tr,pt,neg,_⟩
  · have eq : f p q = 0 := by_contra fun n =>
      (mem_sdiff.mp (plain_sub (pf.flow.edge p q n).1)).2 (mem_inter.mp m).2
    rw [eq,bit_in (mem_inter.mp m).1]
    decide
  have po : p ∈ plain P (Ground P (highs P) Z) := by
    refine mem_plain.mpr ⟨pr,?_⟩
    rintro ⟨a,b,u⟩
    obtain ⟨j,v⟩ := u.all l ground_sub (ground_sub tr) pt
    exact pm (marked.mpr ⟨t,j,v,(s.2 _ _ _ v).mpr (.inr (.inl tx))⟩)
  have ft := neg po (l.along ground_sub po tr pt)
  have qt : q ≠ t := fun eq => qx (eq ▸ tx)
  have net := pf.flow.netTwo po (l.along ground_sub po tr pt) qt
    (fun i io => l.two q qh p ph t (ground_sub tr) qt e pt i (ground_sub (plain_sub io)))
  rw [bit_out h.off] at net
  omega

/-- The sum of the two endpoint comparisons contradicts independence of Z. -/
theorem Picked.separate (s : Picked P Z Y X) (z : Cl3 P Z)
    (l : Lines P (highs P)) (d : Hyp P)
    (h : Vacant P X p) (k : Vacant P X q) (ph : p ∈ highs P) (qh : q ∈ highs P) (e : OAdj P p q)
    (pm : p ∉ verts (marks P (Ground P (highs P) Z) Y))
    (qm : q ∉ verts (marks P (Ground P (highs P) Z) Y)) : False := by
  obtain ⟨f,pf⟩ := s.1
  have := s.inward l d pf h ph qh e k.off pm
  have := s.inward l d pf k qh ph e.symm h.off qm
  have := pf.flow.anti p q
  have bound : bit Z p + bit Z q ≤ 1 := by
    have n : p ∈ Z → q ∉ Z := fun m a => z.1.1.1.2.1 _ e.2 (pair_subset_of_mem m a)
    unfold bit
    split_ifs <;> first | decide | exact (n ‹_› ‹_›).elim
  omega

theorem Picked.trade (s : Picked P Z Y X)
    (l : Lines P (highs P)) (d : Hyp P)
    (u : Trio P (Ground P (highs P) Z) p q t) (h : Vacant P X p) (qx : q ∉ X) :
    Picked P Z Y (swapX X p t) := by
  obtain ⟨f,pf⟩ := s.1
  rcases pf.split plain_sub d h (ground_sub u.a) with m|⟨_,i,ix,ir,pi,_,go⟩
  · exact ((mem_sdiff.mp u.a).2 (mem_inter.mp m).2).elim
  have e := (u.only l ground_sub (ground_sub ir) pi).resolve_left (fun eq => qx (eq ▸ ix))
  subst i
  exact ⟨⟨f,go u.out u.rot.out⟩,s.2.exchange l ground_sub (ground_sub u.a) (ground_sub u.c) u.ac ix⟩

end BK9.F.Inner

end

/-! ## Walk047 -/

section
/- A fresh walk with a stopping condition and only one choice needed.
   The step and induction below adapt the corresponding proofs in
   verified/lean-b006/Branch/Return.lean. -/
open Finset
namespace BK9.Branch.Trace
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
variable {L : V → Finset V → Finset V → Finset V → Prop} {D : Prop}

def Pick (E : Finset (Finset V)) (L : V → Finset V → Finset V → Finset V → Prop)
    (x : V) (B A Tch : Finset V) : Prop :=
  ∃ x' z', x' ∈ smark E x B ∧ z' ∈ smark E x B ∧ Low E x' ∧ Low E z' ∧ z' ≠ x' ∧
      ({x', z'} : Finset V) ∈ E ∧ x' ≠ x ∧ L x' A ((insert x B).erase x') (Tch ∪ smark E x B)

def Step (E : Finset (Finset V)) (L : V → Finset V → Finset V → Finset V → Prop)
    (D : Prop) : Prop :=
  ∀ x B A Tch, L x B A Tch → OptSplit E x B A → hdeg (inside E (insert x B)) x = 2 →
    (∀ w ∈ smark E x B, w ≠ x → w ∉ Tch) → D ∨ Pick E L x B A Tch

theorem advance (hC : Four E) {x : V} {A B : Finset V} {z : V} {Tch : Finset V}
    {hist : List (WRec V)} (hinv : Inv E x A B z Tch hist)
    (hpick : Pick E L x B A Tch) (hfresh : ∀ w ∈ smark E x B, w ≠ x → w ∉ Tch) :
    ∃ x' z', L x' A ((insert x B).erase x') (Tch ∪ smark E x B) ∧
      x' ∈ verts E ∧ x' ∉ Tch ∧ x' ∈ smark E x B ∧
      Inv E x' ((insert x B).erase x') A z' (Tch ∪ smark E x B) (⟨x, A, B, z⟩ :: hist) := by
  have hl := hinv.cur.hl
  have hT := hC.tight hl
  have hTB := hC.tight hl.symm
  have hxA : x ∉ A := hl.1.1.notMem_left
  have hdis : Disjoint A B := hl.1.1.2.2.1
  have hxS : x ∈ smark E x A := self_mem_smark hC hl.1
  have hxT : x ∈ smark E x B := self_mem_smark hC hl.1.symm
  obtain ⟨x', z', hx'T, hz'T, hx'low, hz'low, hz'x', he', hx'x,next⟩ := hpick
  have hx'B : x' ∈ B := mem_of_smark_ne hx'T hx'x
  have hx'Tch : x' ∉ Tch := hfresh x' hx'T hx'x
  have hl' : LowSplit E x' ((insert x B).erase x') A :=
    hC.of_smark hl.1.symm hTB hx'T hx'low.2
  have hS' : smark E x' ((insert x B).erase x') = smark E x B := smark_move_eq (smark_subset hx'T)
  have hA'B : ∀ u, u ∈ (insert x B).erase x' → u ≠ x → u ∈ B := fun u hu hux =>
    (mem_insert.mp (mem_erase.mp hu).2).resolve_left hux
  have hBA' : ∀ u, u ∈ B → u ≠ x' → u ∈ (insert x B).erase x' := fun u hu hux =>
    mem_erase.mpr ⟨hux, mem_insert_of_mem hu⟩
  refine ⟨x', z', next, hl'.1.1.1, hx'Tch, hx'T,
    ⟨hl', by rw [hS']; exact hz'T, hz'low, hz'x', he'⟩, ?_, ?_, ?_⟩
  · rw [hS']
    exact subset_union_right
  · intro w hw
    rw [hS']
    rcases mem_union.mp hw with hw | hw
    · rcases hinv.i0 w hw with h | ⟨r, hr, h⟩
      · by_cases hwx : w = x
        · exact Or.inl (hwx ▸ hxT)
        · exact Or.inr ⟨⟨x, A, B, z⟩, List.mem_cons_self, mem_kset.mpr ⟨hwx, h⟩⟩
      · exact Or.inr ⟨r, List.mem_cons_of_mem _ hr, h⟩
    · exact Or.inl hw
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · -- the record just made
      have hKA : kset E (⟨x, A, B, z⟩ : WRec V) ⊆ A := fun u hu =>
        mem_of_smark_ne (mem_kset.mp hu).2 (mem_kset.mp hu).1
      refine ⟨hinv.cur, fun u hu => mem_union_left _ (hinv.sub (mem_kset.mp hu).2),
        Or.inr ⟨hKA, ?_⟩, ?_, fun _ => hx'B, ?_⟩
      · rintro e he heA ⟨u, hue, hu⟩ y hy
        have hsub := smark_closed hC hl.1 hT he (fun y hy => mem_insert_of_mem (heA hy)) hue
          (mem_kset.mp hu).2
        exact mem_kset.mpr ⟨fun h : y = x => hxA (h ▸ heA hy), hsub hy⟩
      · intro u hu hcase
        rcases hcase with ⟨hK, -⟩ | ⟨-, huA'⟩
        · have hzK : z ∈ kset E (⟨x, A, B, z⟩ : WRec V) :=
            mem_kset.mpr ⟨hinv.cur.zx, hinv.cur.zS⟩
          exact absurd (hA'B z (hK hzK) hinv.cur.zx) (disjoint_left.mp hdis (hKA hzK))
        · exact hA'B u huA' (fun h : u = x => hu (mem_union_left _ (hinv.sub (h ▸ hxS))))
      · rw [hS', disjoint_left]
        intro u hu huT
        exact disjoint_left.mp hdis (hKA hu) (mem_of_smark_ne huT (mem_kset.mp hu).1)
    · -- an older record
      have hR := hinv.recs r hr
      have hxK : x ∉ kset E r := fun h => disjoint_left.mp hR.i5 h hxS
      have hKT : ∀ u, u ∈ kset E r → u ∉ smark E x B := fun u hu huT =>
        hfresh u huT (fun h : u = x => hxK (h ▸ hu)) (hR.i1 hu)
      have hx'K : x' ∉ kset E r := fun h => hx'Tch (hR.i1 h)
      refine ⟨hR.ok, fun u hu => mem_union_left _ (hR.i1 hu), ?_, ?_, ?_, ?_⟩
      · rcases hR.i2 with ⟨hA, hclA⟩ | ⟨hB, hclB⟩
        · exact Or.inr ⟨hA, hclA⟩
        · refine Or.inl ⟨fun u hu => hBA' u (hB hu) (fun h : u = x' => hx'K (h ▸ hu)), ?_⟩
          rintro e he heA' ⟨u, hue, hu⟩
          by_cases hxe : x ∈ e
          · have hsub := smark_closed hC hl.1.symm hTB he
              (fun y hy => (mem_erase.mp (heA' hy)).2) hxe hxT
            exact absurd (hsub hue) (hKT u hu)
          · exact hclB e he (fun y hy => hA'B y (heA' hy) (fun h : y = x => hxe (h ▸ hy)))
              ⟨u, hue, hu⟩
      · intro u hu hcase
        have huTch : u ∉ Tch := fun h => hu (mem_union_left _ h)
        rcases hcase with ⟨hK, huA⟩ | ⟨hK, huA'⟩
        · exact hR.i3 u huTch
            (Or.inr ⟨fun y hy => hA'B y (hK hy) (fun h : y = x => hxK (h ▸ hy)), huA⟩)
        · exact hR.i3 u huTch
            (Or.inl ⟨hK, hA'B u huA' (fun h : u = x => huTch (hinv.sub (h ▸ hxS)))⟩)
      · intro hK
        exact hR.i3 x' hx'Tch (Or.inl ⟨hK, hx'B⟩)
      · rw [hS', disjoint_left]
        exact hKT

theorem follow (hC : Four E) (go : Step E L D) (n : ℕ) :
    ∀ (x : V) (A B : Finset V) (z : V) (Tch : Finset V) (hist : List (WRec V)),
      ((verts E) \ Tch).card = n → Inv E x A B z Tch hist → L x B A Tch → D ∨ RetInput E := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x A B z Tch hist hn hinv ready
    by_cases hhit : ∃ w ∈ smark E x B, w ≠ x ∧ w ∈ Tch
    · obtain ⟨w, hwT, hwx, hwTch⟩ := hhit
      have hl := hinv.cur.hl
      have hwB : w ∈ B := mem_of_smark_ne hwT hwx
      have hdis : Disjoint A B := hl.1.1.2.2.1
      rcases hinv.i0 w hwTch with h | ⟨r, hr, hwK⟩
      · exact absurd hwB (disjoint_left.mp hdis (mem_of_smark_ne h hwx))
      · have hR := hinv.recs r hr
        rcases hR.i2 with ⟨hA, -⟩ | ⟨hB, hclB⟩
        · exact absurd hwB (disjoint_left.mp hdis (hA hwK))
        · exact Or.inr (hit_case hC hl hR.ok hB hclB (hR.i4 hB) hwT hwK)
    · push Not at hhit
      have hl := hinv.cur.hl.symm
      rcases go x B A Tch ready hl.1 (hC.tight hl) hhit with done | choice
      · exact Or.inl done
      obtain ⟨x', z', next, hx'V, hx'T, hx'S, hinv'⟩ := advance hC hinv choice hhit
      refine ih _ ?_ _ _ _ _ _ _ rfl hinv' next
      rw [← hn]
      refine card_lt_card ((ssubset_iff_of_subset ?_).mpr
        ⟨x', mem_sdiff.mpr ⟨hx'V, hx'T⟩, fun h => (mem_sdiff.mp h).2 (mem_union_right _ hx'S)⟩)
      exact sdiff_subset_sdiff (Subset.refl _) subset_union_left

theorem escape {h : V} {A B : Finset V} (hC : Four E) (go : Step E L D)
    (a : L h A B ∅) (ho : OptSplit E h A B) (hT : hdeg (inside E (insert h A)) h = 2) :
    D ∨ (∃ Q : Finset V, Q.card = 5 ∧ OClique E Q ∧ ∀ u ∈ Q, Rem E 4 u) ∨
      ∃ l₁ l₂ l₃ p q, K5Minus E l₁ l₂ l₃ p q := by
  rcases go h A B ∅ a ho hT (by simp) with done | ⟨u,v,hu,hv,hlu,hlv,hvu,he,_,gu⟩
  · exact Or.inl done
  rw [empty_union] at gu
  have hl : LowSplit E u ((insert h A).erase u) B := hC.of_smark ho hT hu hlu.2
  have hS : smark E u ((insert h A).erase u) = smark E h A := smark_move_eq (smark_subset hu)
  refine Or.imp_right (k5minus_of_retInput hC) (follow hC go _ u _ B v (smark E h A) [] rfl
    ⟨⟨hl, by rw [hS]; exact hv, hlv, hvu, he⟩, by rw [hS], ?_, ?_⟩ gu)
  · intro w hw
    rw [hS]
    exact Or.inl hw
  · intro r hr
    exact absurd hr List.not_mem_nil

end BK9.Branch.Trace

end

/-! ## UPrime -/

section
/- Adapted from Branch.Prime for the unrestricted selection of C047. -/
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (count score plain Ground highs ground_sub marks)
open Branch (Four tight_move self_mem_smark)
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {A B X Y Z : Finset V}
  {x y u v : V}

structure Basis (E : Finset (Finset V)) where
  M : Hyp E
  seed : Finset V
  cl : Cl3 E seed
  Y : Finset V
  init : Picked E seed Y Y

namespace Basis
variable {D : Basis E}

def Good (D : Basis E) (X : Finset V) := Picked E D.seed D.Y X

theorem first (D : Basis E) : D.Good D.Y := D.init

theorem start (m : Hyp E) : Nonempty (Basis E) := by
  obtain ⟨z,cl⟩ := exists_cl3 m
  obtain ⟨y,f,h⟩ := chooseFitted cl (m.chain.lines.forest (ground_sub (P := E) (Z := z)))
  exact ⟨m,z,cl,y,⟨_,h⟩,fun _ _ _ _ => Iff.rfl⟩

theorem Good.cand (g : D.Good X) : Cand E X := Picked.bag g |>.cand

theorem Good.four (g : D.Good X) : Four (leftOver E X) := (Picked.bag g).four D.M

theorem Good.mem (g : D.Good X) (h : Rem (leftOver E X) 4 x) : x ∈ verts E \ X :=
  rem_mem D.M g.cand.1 g.cand.2.1 h

theorem Good.high (g : D.Good X) (h : Rem (leftOver E X) 4 x) (d : hdeg (leftOver E X) x = 5) :
    High E x := ⟨rem_lift g.cand.2.1 h,(trade_edge D.M g.cand.2.1 h d).1⟩
structure Prime (D : Basis E) (X : Finset V) (x : V) (A B : Finset V) : Prop where
  good : D.Good X
  sp : Split (leftOver E X) x A B
  best : ∀ Y, D.Good Y → ∀ t C F, Split (leftOver E Y) t C F →
    scost (leftOver E X) A B ≤ scost (leftOver E Y) C F

structure Tight (D : Basis E) (X : Finset V) (x : V) (A B : Finset V) : Prop extends Prime D X x A B where
  deg : hdeg (inside (leftOver E X) (insert x A)) x = 2

theorem Prime.opt (q : D.Prime X x A B) : OptSplit (leftOver E X) x A B :=
  ⟨q.sp,q.best _ q.good⟩

theorem Prime.rev (q : D.Prime X x A B) : D.Prime X x B A :=
  ⟨q.good,q.sp.symm,by rw [scost_comm]; exact q.best⟩

theorem Prime.choose (q : D.Prime X x A B) : D.Tight X x A B ∨ D.Tight X x B A := by
  have f := q.good.four
  have l := q.sp.two_le_side f.wf f.ncol
  have r := q.sp.symm.two_le_side f.wf f.ncol
  have d := q.sp.side_add_le f.wf
  have u := q.good.four.deg5 _ q.sp.rem
  by_cases h : hdeg (inside (leftOver E X) (insert x A)) x = 2
  · exact Or.inl ⟨q,h⟩
  exact Or.inr ⟨q.rev,by omega⟩

theorem tight_exists (D : Basis E) : ∃ X x A B, D.Tight X x A B := by
  classical
  let P (n : ℕ) := ∃ X, D.Good X ∧ ∃ x A B, Split (leftOver E X) x A B ∧ scost (leftOver E X) A B = n
  have h : ∃ n, P n := by
    obtain ⟨_,m⟩ := D.first.cand.2.2
    obtain ⟨i,a,b,l⟩ := exists_optSplit D.first.four.wf D.first.four.ncol m
    exact ⟨_,_,D.first,i,a,b,l.1,rfl⟩
  obtain ⟨X,q,x,A,B,s,e⟩ := Nat.find_spec h
  have u : D.Prime X x A B := ⟨q,s,fun Y k t C F f =>
    e.le.trans (Nat.find_min' h ⟨Y,k,t,C,F,f,rfl⟩)⟩
  rcases u.choose with l|l
  · exact ⟨_,_,_,_,l⟩
  exact ⟨_,_,_,_,l⟩

theorem Tight.move (q : D.Tight X x A B) (m : u ∈ smark (leftOver E X) x A) :
    D.Tight X u ((insert x A).erase u) B := by
  have t := q.good.four.move_smark q.opt q.deg m
  exact ⟨⟨q.good,t.1,fun Y g i a b s => (t.2 _ _ _ q.sp).trans (q.best _ g i a b s)⟩,
    tight_move q.good.four q.opt q.deg m⟩

theorem Tight.flip (q : D.Tight X x A B) (d : hdeg (leftOver E X) x = 4) : D.Tight X x B A :=
  ⟨q.toPrime.rev,q.good.four.tight (show LowSplit (leftOver E X) x B A from ⟨q.opt.symm,d⟩)⟩

noncomputable abbrev base (D : Basis E) := Ground E (highs E) D.seed
noncomputable def marked (D : Basis E) := marks E D.base D.Y

noncomputable def cost (D : Basis E) (G : Finset (Finset V)) (x : V) (A B : Finset V) :=
  score G (count D.marked) (insert x A) + score G (count D.marked) B

structure Best (D : Basis E) (X : Finset V) (x : V) (A B : Finset V) : Prop extends
    D.Tight X x A B where
  min : ∀ Y t J K, D.Tight Y t J K →
    D.cost (leftOver E X) x A B ≤ D.cost (leftOver E Y) t J K

theorem best (D : Basis E) : ∃ X x A B, D.Best X x A B := by
  classical
  let P n := ∃ X x A B, D.Tight X x A B ∧ D.cost (leftOver E X) x A B = n
  have ex : ∃ n, P n := by
    obtain ⟨X,x,A,B,s⟩ := D.tight_exists
    exact ⟨_,X,x,A,B,s,rfl⟩
  obtain ⟨X,x,A,B,t,e⟩ := Nat.find_spec ex
  exact ⟨X,x,A,B,t,fun Y i J K u => e.le.trans (Nat.find_min' ex ⟨Y,i,J,K,u,rfl⟩)⟩

theorem Tight.mark (q : D.Tight X x A B) : Walk.Tight (leftOver E X) x A := by
  have d := q.good.four
  exact ⟨d.wf_side _,q.sp.not_hcol_side d.ncol,d.sideOpt q.opt q.deg,self_mem_smark d q.opt⟩

theorem Best.move (q : D.Best X x A B) (m : u ∈ smark (leftOver E X) x A) :
    D.Best X u ((insert x A).erase u) B := by
  refine ⟨q.toTight.move m,?_⟩
  intro Y t J K h
  unfold cost
  rw [insert_erase (smark_subset m)]
  exact q.min _ _ _ _ h

theorem skip (n : x ∉ verts D.marked) (G : Finset (Finset V)) (A : Finset V) :
    score G (count D.marked) (insert x A) = score G (count D.marked) A := by
  unfold score count
  congr 1
  ext g
  simp only [mem_inter,mem_inside]
  exact ⟨fun h => ⟨h.1,h.2.1,fun i m => (mem_insert.mp (h.2.2 m)).resolve_left
    (fun e => n (subset_verts h.1 (e ▸ m)))⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.trans (subset_insert ..)⟩⟩

theorem Best.flip (q : D.Best X x A B) (d : hdeg (leftOver E X) x = 4) (n : x ∉ verts D.marked) :
    D.Best X x B A := by
  refine ⟨q.toTight.flip d,?_⟩
  intro Y t J K h
  have r := q.min Y t J K h
  unfold cost at *
  rw [skip n,add_comm]
  rw [skip n] at r
  exact r
end Basis
end BK9.F.Inner

end

/-! ## Spread -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (swapX)
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {A B X : Finset V} {x t p q : V}

theorem leftDrop (E : Finset (Finset V)) (X : Finset V) :
    leftOver E X = Walk.dropX E X := by
  ext g
  rw [leftOver,mem_inside,Walk.dropX,mem_filter]
  exact ⟨fun h => ⟨h.1,disjoint_left.mpr fun i m => (mem_sdiff.mp (h.2 m)).2⟩,
    fun h => ⟨h.1,fun i m => mem_sdiff.mpr ⟨subset_verts h.1 m,disjoint_left.mp h.2 m⟩⟩⟩

theorem support : verts (leftOver E X) ⊆ verts E \ X := by
  rw [leftDrop]
  exact Walk.verts_sub

structure Spread (E : Finset (Finset V)) (X : Finset V) (x : V) (A B : Finset V) : Prop where
  live : x ∈ verts (leftOver E X)
  cover : A ∪ B = (verts E \ X).erase x
  dis : Disjoint A B
  ca : HCol (inside E A) 2
  cb : HCol (inside E B) 2

theorem Spread.flip (s : Spread E X x A B) : Spread E X x B A :=
  ⟨s.live,by rw [union_comm,s.cover],s.dis.symm,s.cb,s.ca⟩

theorem Spread.left (s : Spread E X x A B) : A ⊆ (verts E \ X).erase x :=
  s.cover ▸ subset_union_left

theorem trim {S : Finset V} (h : S ⊆ verts E \ X) :
    inside (leftOver E X) (S ∩ verts (leftOver E X)) = inside E S := by
  rw [leftDrop]
  exact Walk.trim h

theorem Spread.side (s : Spread E X x A B) :
    inside (leftOver E X) (A ∩ verts (leftOver E X)) = inside E A :=
  trim (s.left.trans (erase_subset ..))

theorem Spread.add (s : Spread E X x A B) :
    inside (leftOver E X) (insert x (A ∩ verts (leftOver E X))) = inside E (insert x A) := by
  rw [← trim (X := X) (insert_subset (support s.live) (s.left.trans (erase_subset ..))),
    insert_inter_of_mem s.live]

theorem Spread.split (s : Spread E X x A B) :
    Split (leftOver E X) x (A ∩ verts (leftOver E X)) (B ∩ verts (leftOver E X)) := by
  refine ⟨s.live,?_,s.dis.mono inter_subset_left inter_subset_left,by rw [s.side]; exact s.ca,
    by rw [s.flip.side]; exact s.cb⟩
  rw [← union_inter_distrib_right,s.cover]
  ext v
  simp only [mem_inter,mem_erase]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,support h.2⟩,h.2⟩⟩

theorem expand (s : Split (leftOver E X) x A B) :
    ∃ J K, Spread E X x J K ∧ J ∩ verts (leftOver E X) = A ∧ K ∩ verts (leftOver E X) = B := by
  let Z := verts (leftOver E X)
  let R := (verts E \ X) \ Z
  have xz : x ∈ Z := s.1
  have az : A ⊆ Z := by change A ⊆ verts _; rw [← s.insert_union]; exact
    (subset_insert ..).trans subset_union_left
  have bz : B ⊆ Z := by change B ⊆ verts _; rw [← s.insert_union]; exact subset_union_right
  have br : (B ∪ R) ∩ Z = B := by
    ext u
    simp only [mem_inter,mem_union,R,mem_sdiff]
    have := @bz u
    tauto
  refine ⟨A,B ∪ R,⟨s.1,?_,?_,?_,?_⟩,inter_eq_left.mpr az,br⟩
  · rw [← union_assoc,s.2.1]
    ext i
    change i ∈ Z.erase x ∪ R ↔ _
    simp only [mem_union,R,mem_sdiff,mem_erase]
    have h : i ∈ Z → i ∈ verts E ∧ i ∉ X := fun a => mem_sdiff.mp (support a)
    grind
  · exact disjoint_union_right.mpr ⟨s.2.2.1,disjoint_left.mpr (fun u a b => (mem_sdiff.mp b).2 (az a))⟩
  · rw [← trim (az.trans support),inter_eq_left.mpr az]; exact s.2.2.2.1
  · rw [← trim (union_subset (bz.trans support) (sdiff_subset (s := verts E \ X) (t := Z))),br]
    exact s.2.2.2.2

theorem Spread.move (s : Spread E X x A B) (m : p ∈ insert x A)
    (h : Split (leftOver E X) p (((insert x A).erase p) ∩ verts (leftOver E X))
      (B ∩ verts (leftOver E X))) : Spread E X p ((insert x A).erase p) B := by
  have xb : x ∉ B := fun v => (mem_erase.mp (s.flip.left v)).1 rfl
  have ext : insert x A ∪ B = verts E \ X := by
    rw [insert_union,s.cover,insert_erase (support s.live)]
  have dis := disjoint_insert_left.mpr ⟨xb,s.dis⟩
  have yb := disjoint_left.mp dis m
  have u : (insert x A).erase p ⊆ verts E \ X := by
    rw [← ext]; exact (erase_subset ..).trans subset_union_left
  refine ⟨h.1,by rw [← ext,erase_union_distrib,erase_eq_of_notMem yb],dis.mono_left
    (erase_subset ..),?_,s.cb⟩
  rw [← trim u]; exact h.2.2.2.1

theorem Spread.trade (s : Spread E X p A B) (qa : q ∈ A)
    (tx : t ∈ X) (tq : ({t,q} : Finset V) ∈ E) : Spread E (swapX X p t) t A B := by
  have pn := (mem_sdiff.mp (support s.live)).2
  have h := mem_erase.mp (s.left qa)
  have c : t ∉ swapX X p t := by
    have : t ≠ p := fun k => pn (k ▸ tx)
    simp [swapX,this]
  have qn : q ∉ swapX X p t :=
    fun v => (mem_insert.mp v).elim h.1 (fun m => (mem_sdiff.mp h.2).2 (mem_erase.mp m).2)
  refine ⟨?_,?_,s.dis,s.ca,s.cb⟩
  · rw [leftDrop]
    exact mem_verts.mpr ⟨_,mem_filter.mpr ⟨tq,by simp [disjoint_insert_left,c,qn]⟩,mem_insert_self ..⟩
  rw [s.cover]
  ext v
  simp only [swapX,mem_erase,mem_sdiff,mem_insert]
  grind
end BK9.F.Inner

end

/-! ## UBest -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
namespace Basis
open Walk (score count Triangle add_count swapX)
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {A B X J K Y : Finset V}
  {x p q t : V} {D : Basis E}

structure Win (D : Basis E) (X : Finset V) (x : V) (A B : Finset V) : Prop
    extends Spread E X x A B where
  opt : D.Best X x (A ∩ verts (leftOver E X)) (B ∩ verts (leftOver E X))

theorem Win.tight (u : D.Win X x A B) : Walk.Tight E x A := by
  obtain ⟨h,i,j,k⟩ := u.opt.mark
  unfold smark at k
  rw [u.add] at h i j k
  exact ⟨h,i,j,k⟩

theorem Win.eq (u : D.Win X x A B) :
    smark (leftOver E X) x (A ∩ verts (leftOver E X)) = smark E x A := by
  unfold smark
  rw [u.add]

theorem Win.move (u : D.Win X x A B) (m : p ∈ smark E x A) :
    D.Win X p ((insert x A).erase p) B := by
  have v := u.opt.move (u.eq.symm ▸ m)
  have eq : (insert x A).erase p ∩ verts (leftOver E X) =
      (insert x (A ∩ verts (leftOver E X))).erase p := by
    rw [erase_inter,insert_inter_of_mem u.live]
  rw [← eq] at v
  exact ⟨u.toSpread.move (smark_subset m) v.sp,v⟩

theorem Win.cheap (u : D.Win X x A B) (s : Spread E Y p A B) (g : D.Good Y) :
    D.Prime Y p (A ∩ verts (leftOver E Y)) (B ∩ verts (leftOver E Y)) := by
  refine ⟨g,s.split,?_⟩
  intro W h i J K t
  have v := u.opt.best W h i J K t
  unfold scost at v ⊢
  rw [u.side,u.toSpread.flip.side] at v
  rw [s.side,s.flip.side]
  exact v

theorem Win.forced (u : D.Win X x A B) (s : Spread E Y p A B) (g : D.Good Y)
    (cheap : D.cost E p B A < D.cost E x A B) :
    Walk.Tight E p A ∧ hdeg (inside E (insert p B)) p = 3 ∧ hdeg (leftOver E Y) p = 5 := by
  have pr := u.cheap s g
  have d := g.four
  have nt : hdeg (inside (leftOver E Y) (insert p (B ∩ verts (leftOver E Y)))) p ≠ 2 := by
    intro eq
    have min := u.opt.min _ _ _ _ ⟨pr.rev,eq⟩
    unfold cost score at min
    rw [u.add,u.toSpread.flip.side,s.flip.add,s.side] at min
    exact cheap.not_ge min
  have left := pr.sp.two_le_side d.wf d.ncol
  have right := pr.sp.symm.two_le_side d.wf d.ncol
  have size := pr.sp.side_add_le d.wf
  have cap := d.deg5 _ pr.sp.rem
  have tt : D.Tight Y p (A ∩ verts (leftOver E Y)) (B ∩ verts (leftOver E Y)) := ⟨pr,by omega⟩
  obtain ⟨a,b,c,h⟩ := tt.mark
  unfold smark at h
  rw [s.add] at a b c h
  exact ⟨⟨a,b,c,h⟩,by rw [← s.flip.add]; omega,by omega⟩

theorem Win.compare (u : D.Win X p A B) (qa : q ∈ A) (tx : t ∈ X)
    (pq : p ≠ q) (tq : OAdj E t q)
    (tag : Triangle D.marked p q t) (tag' : Triangle D.marked t q p) :
    D.cost E p B A < D.cost E p A B ∧ D.cost E t B A < D.cost E p A B := by
  have px := (mem_sdiff.mp (support u.live)).2
  have pt : p ≠ t := fun h => px (h.symm ▸ tx)
  have qb := disjoint_left.mp u.dis qa
  have off (J K) (s : Spread E X p J K) : p ∉ J ∧ t ∉ J :=
    ⟨fun m => (mem_erase.mp (s.left m)).1 rfl,fun m =>
      (mem_sdiff.mp (mem_erase.mp (s.left m)).2).2 tx⟩
  have sub : D.marked ⊆ E := Walk.marks_sub
  have a := add_count sub tag A (off _ _ u.toSpread).1 (off _ _ u.toSpread).2 pq pt
  have b := add_count sub tag B (off _ _ u.toSpread.flip).1 (off _ _ u.toSpread.flip).2 pq pt
  have c := add_count sub tag' B (off _ _ u.toSpread.flip).2 (off _ _ u.toSpread.flip).1 tq.1 pt.symm
  simp only [qa,qb,ite_true,ite_false] at a b c
  unfold cost
  omega

theorem Win.block (u : D.Win X p A B) (qa : q ∈ A) (tx : t ∈ X)
    (tri : Walk.Trio E D.base p q t) (hit : Walk.touch D.Y p q t) :
    hdeg (inside E (insert p B)) p = 3 ∧ hdeg (leftOver E X) p = 5 ∧
    Walk.Tight E t A ∧ hdeg (inside E (insert t B)) t = 3 := by
  have l := D.M.chain.lines
  have tc : Walk.touch D.Y t q p := by unfold Walk.touch at *; tauto
  have cc := u.compare qa tx tri.ab.1 tri.bc.symm (tri.tag l Walk.ground_sub hit)
    (tri.rot.flip.tag l Walk.ground_sub tc)
  obtain ⟨_,three,five⟩ := u.forced u.toSpread u.opt.good cc.1
  have qx := (mem_sdiff.mp (mem_erase.mp (u.left qa)).2).2
  have next := Picked.trade u.opt.good l D.M tri ⟨u.opt.sp.rem,five⟩ qx
  obtain ⟨tight,three',_⟩ := u.forced (u.toSpread.trade qa tx tri.bc.symm.2) next cc.2
  exact ⟨three,five,tight,three'⟩
end Basis
end BK9.F.Inner

end

/-! ## Contacts -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {A B X S : Finset V}
  {p q t v i x : V}

theorem all_exterior (h : OClique E S) (sz : S.card = 4) (off : Disjoint S B) (is : i ∈ S)
    (cap : hdeg E i ≤ hdeg (inside E (insert i B)) i + 3)
    (g) (ge : g ∈ E) (ig : i ∈ g) (u) (ug : u ∈ g) (us : u ∉ S) : u ∈ B := by
  have eq : (inside E (insert i B)).filter (fun e => i ∈ e) = qrest E S i := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨e',ie⟩ := mem_filter.mp he
      obtain ⟨k,j⟩ := mem_inside.mp e'
      refine mem_qrest.mpr ⟨k,ie,?_⟩
      intro a am n d
      have ae : a ∈ e := by rw [d]; simp
      exact disjoint_left.mp off am ((mem_insert.mp (j ae)).resolve_left n)
    have := qrest_card h is
    unfold hdeg at *
    omega
  have hit : g ∈ qrest E S i := by
    refine mem_qrest.mpr ⟨ge,ig,?_⟩
    intro a m _ eq
    exact us ((show g ⊆ S by rw [eq]; exact pair_subset_of_mem is m) ug)
  rw [← eq] at hit
  exact (mem_insert.mp ((mem_inside.mp (mem_filter.mp hit).1).2 ug)).resolve_left (fun e => us (e ▸ is))

theorem Exc.fourClique (h : Exc E p q t v) : OClique E (insert v {p,q,t}) := by
  have edge : ∀ i ∈ ({p,q,t} : Finset V), OAdj E v i := by
    intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact h.wa
    · exact h.wb
    exact h.wc
  intro i mi j mj n
  rcases mem_insert.mp mi with rfl|a
  · exact (edge _ ((mem_insert.mp mj).resolve_left n.symm)).2
  rcases mem_insert.mp mj with rfl|b
  · exact (edge _ a).symm.2
  exact h.clique _ a _ b n

theorem Exc.out (h : Exc E p q t v) : v ∉ ({p,q,t} : Finset V) :=
  by simp [h.wa.1,h.wb.1,h.wc.1]

theorem Exc.fourCard (h : Exc E p q t v) : (insert v ({p,q,t} : Finset V)).card = 4 :=
  by rw [card_insert_of_notMem h.out,h.size]

/-- Exterior of the entire four-set, including the parts of larger edges. -/
def Dyed (E : Finset (Finset V)) (S : Finset V) : Prop :=
  ∃ c : V → ℕ, (∀ i, c i < 5) ∧
    (∀ g ∈ E, ∀ i ∈ S, i ∈ g → ∀ j ∈ g, j ∉ S → c j < 2) ∧
    ∀ g ∈ Walk.dropX E S, ∃ a ∈ g, ∃ b ∈ g, c a ≠ c b

theorem Dyed.paint (d : Dyed E (insert v {p,q,t})) (m : Hyp E) (h : Cluster E)
    (a : Exc E p q t v) : Walk.Paint E {p,q,t} (others E v) v := by
  obtain ⟨c,dc,ext,ok⟩ := d
  refine ⟨c,dc,?_,?_,ok⟩
  · intro i im
    obtain ⟨iv,x,y,z,u⟩ := mem_others.mp im
    apply ext _ (h a u iv.symm) _ (mem_insert_self ..) (mem_insert_self ..) i (by simp)
    intro z
    have := (a.high ((mem_insert.mp z).resolve_left iv)).2
    have := m.low u
    omega
  intro j jm i off ji
  exact ext _ ji _ (mem_insert_of_mem jm) (mem_insert_self ..) _ (by simp) off

namespace Basis
variable {D : Basis E}

theorem Win.shaded (u : D.Win X x A B) : Walk.Shaded (del E x) B := by
  have ind := u.opt.good.cand.2.1
  have ax : Disjoint A X := disjoint_left.mpr fun i h => (mem_sdiff.mp (mem_erase.mp (u.left h)).2).2
  have bx : Disjoint B X := disjoint_left.mpr fun i h =>
    (mem_sdiff.mp (mem_erase.mp (u.toSpread.flip.left h)).2).2
  let F := Walk.dropX (del E x) X
  refine Walk.combine (X := X) (E := F) (fun g h => ind _ (mem_del.mp h).1)
    bx (fun g m d => mem_filter.mpr ⟨m,d⟩) ?_ u.dis u.dis ax bx (u.ca.mono ?_) (u.cb.mono ?_)
  · intro g m i h
    rw [u.cover]
    obtain ⟨a,b⟩ := mem_filter.mp m
    obtain ⟨k,n⟩ := mem_del.mp a
    exact mem_erase.mpr ⟨fun e => n (e ▸ h),mem_sdiff.mpr ⟨subset_verts k h,disjoint_left.mp b h⟩⟩
  all_goals
    intro g m
    exact mem_inside.mpr ⟨(mem_del.mp (Walk.drop_sub (mem_inside.mp m).1)).1,(mem_inside.mp m).2⟩

theorem Win.dyed (u : D.Win X v A B) (a : Exc E p q t v)
    (off : Disjoint (insert v ({p,q,t} : Finset V)) B)
    (hp : hdeg (inside E (insert p B)) p = 3)
    (hq : hdeg (inside E (insert q B)) q = 3)
    (ht : hdeg (inside E (insert t B)) t = 3) : Dyed E (insert v {p,q,t}) := by
  obtain ⟨c,dc,b,ok⟩ := u.shaded
  have cap (i) (im : i ∈ insert v ({p,q,t} : Finset V)) :
      hdeg E i ≤ hdeg (inside E (insert i B)) i + 3 := by
    simp only [mem_insert,mem_singleton] at im
    rcases im with rfl|rfl|rfl|rfl
    · have lo := u.opt.sp.symm.two_le_side u.opt.good.four.wf u.opt.good.four.ncol
      rw [u.toSpread.flip.add] at lo
      rw [D.M.low a]
      omega
    · rw [a.a.2,hp]
    · rw [a.b.2,hq]
    rw [a.c.2,ht]
  refine ⟨c,dc,fun g ge i im ig j jg offj =>
    b j (all_exterior a.fourClique a.fourCard off im (cap i im) g ge ig j jg offj),?_⟩
  intro g hg
  obtain ⟨ge,free⟩ := mem_filter.mp hg
  exact ok g (mem_del.mpr ⟨ge,disjoint_right.mp free (mem_insert_self ..)⟩)
end Basis
end BK9.F.Inner

end

/-! ## Signal -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner.Basis
open Walk (ground_sub mem_highs)
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {A B X : Finset V}
  {p q t v i x : V} {D : Basis E}

structure Signal (E : Finset (Finset V)) (X : Finset V) (x : V) (A : Finset V)
    (p q t v : V) : Prop where
  exc : Exc E p q t v
  tx : t ∈ X
  pm : p ∈ smark (leftOver E X) x A
  qm : q ∈ smark (leftOver E X) x A
  vm : v ∈ smark (leftOver E X) x A
  dye : Dyed E (insert v {p,q,t})

theorem Best.signal (u : D.Best X x A B)
    (pm : p ∈ smark (leftOver E X) x A) (qm : q ∈ smark (leftOver E X) x A)
    (tri : Walk.Trio E D.base p q t) (touch : Walk.touch D.Y p q t) (tx : t ∈ X) :
    ∃ v, Signal E X x A p q t v := by
  obtain ⟨J,K,s,rfl,rfl⟩ := expand u.sp
  have g : D.Win X x J K := ⟨s,u⟩
  have mp := g.eq ▸ pm
  have mq := g.eq ▸ qm
  have tj : t ∉ insert x J := by
    intro h
    rcases mem_insert.mp h with rfl|m
    · exact (mem_sdiff.mp (support s.live)).2 tx
    exact (mem_sdiff.mp (mem_erase.mp (s.left m)).2).2 tx
  have qj := mem_erase.mpr ⟨tri.ab.1.symm,smark_subset mq⟩
  have pj := mem_erase.mpr ⟨tri.ab.1,smark_subset mp⟩
  have touch' : Walk.touch D.Y q p t := by unfold Walk.touch at *; tauto
  obtain ⟨dp,_,ht,dt⟩ := (g.move mp).block qj tx tri touch
  obtain ⟨dq,_,ht',_⟩ := (g.move mq).block pj tx tri.rev touch'
  obtain ⟨v,mv,pv,qv,tv⟩ := Walk.pair_close g.tight mp mq tri.ab.1 tj
    tri.ab.2 tri.ac.symm.2 tri.bc.symm.2 ht ht'
  have gv := g.move mv
  have r := rem_lift gv.opt.good.cand.2.1 gv.opt.sp.rem
  have ed {i j} (e : ({i,j} : Finset V) ∈ E) : OAdj E j i :=
    OAdj.symm ⟨ne_of_pair_mem D.M.wf e,e⟩
  have exc : Exc E p q t v :=
    ⟨mem_highs.mp (ground_sub tri.a),mem_highs.mp (ground_sub tri.b),mem_highs.mp (ground_sub tri.c),
      tri.ab,tri.ac,tri.bc,ed pv,ed qv,ed tv,r⟩
  have off : Disjoint (insert v ({p,q,t} : Finset V)) K := by
    have n := disjoint_left.mp (disjoint_insert_left.mpr
      ⟨show x ∉ K from fun h => (mem_erase.mp (s.flip.left h)).1 rfl,s.dis⟩)
    have tk : t ∉ K := fun m => (mem_sdiff.mp (mem_erase.mp (s.flip.left m)).2).2 tx
    simp [disjoint_insert_left,n (smark_subset mv),n (smark_subset mp),n (smark_subset mq),tk]
  exact ⟨_,exc,tx,pm,qm,g.eq.symm ▸ mv,gv.dyed exc off dp dq dt⟩

def Clear (D : Basis E) (X : Finset V) (i : V) := Low (leftOver E X) i ∧ i ∉ verts D.marked

theorem markedHigh (h : i ∈ verts D.marked) : High E i := by
  obtain ⟨a,b,g,_⟩ := Walk.marked.mp h
  exact mem_highs.mp (ground_sub g.a)

theorem Good.clear (u : D.Good X) (r : Rem (leftOver E X) 4 i)
    (l : hdeg E i = 5) : D.Clear X i := by
  have a := u.four.four_le r
  have b := hdeg_side_succ D.M u.cand.2.1 r
  change hdeg (leftOver E X) i + 1 ≤ _ at b
  exact ⟨⟨r,by omega⟩,fun h => by have := (markedHigh h).2; omega⟩

theorem Signal.clear (u : D.Best X x A B) (s : Signal E X x A p q t v) : D.Clear X v :=
  u.good.clear (u.move s.vm).sp.rem (D.M.low s.exc)

theorem Best.step (u : D.Best X x A B)
    (h : ¬ ∃ p q t v, Signal E X x A p q t v) :
    ∃ p ∈ smark (leftOver E X) x A, ∃ q ∈ smark (leftOver E X) x A,
      D.Clear X p ∧ D.Clear X q ∧ p ≠ q ∧ ({p,q} : Finset V) ∈ leftOver E X := by
  refine u.mark.parity (D.Clear X) ?_
  intro p pm q qm ne ed
  by_contra! no
  have info (i) (im : i ∈ smark (leftOver E X) x A) (k : ¬ D.Clear X i) :
      i ∈ Walk.highs E ∧ i ∉ X ∧ (i ∉ verts D.marked → Vacant E X i) := by
    have r := (u.move im).sp.rem
    have n := (mem_sdiff.mp (u.good.mem r)).2
    have v (m : i ∉ verts D.marked) : Vacant E X i := by
      have := u.good.four.four_le r
      have := u.good.four.deg5 _ r
      have w : hdeg (leftOver E X) i ≠ 4 := fun eq => k ⟨⟨r,eq⟩,m⟩
      exact ⟨r,by omega⟩
    refine ⟨mem_highs.mpr ?_,n,v⟩
    by_cases m : i ∈ verts D.marked
    · exact markedHigh m
    exact u.good.high r (v m).2
  obtain ⟨ph,px,hp⟩ := info p pm no.1
  obtain ⟨qh,qx,hq⟩ := info q qm no.2
  have e : OAdj E p q := ⟨ne,(mem_inside.mp ed).1⟩
  have l := D.M.chain.lines
  have same := (show Picked E D.seed D.Y X from u.good).2
  by_cases m : p ∈ verts D.marked
  · obtain ⟨t,tx,g,y⟩ := Walk.match_tag l ground_sub same m qh e px qx
    obtain ⟨v,b⟩ := u.signal pm qm g y tx
    exact h ⟨_,_,_,_,b⟩
  by_cases n : q ∈ verts D.marked
  · obtain ⟨t,tx,g,y⟩ := Walk.match_tag l ground_sub same n ph e.symm qx px
    obtain ⟨v,b⟩ := u.signal qm pm g y tx
    exact h ⟨_,_,_,_,b⟩
  exact Picked.separate u.good D.cl l D.M (hp m) (hq n) ph qh e m n
end BK9.F.Inner.Basis

end
