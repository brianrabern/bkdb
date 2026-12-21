import HighSeven.Six

/-! ## Exchange.B.Stars -/

section
namespace V5.B.Stars

open Finset BK9.Hyper
open BK9.Branch (Bound Patch rest_card)

variable {V : Type} [DecidableEq V] {E F : Finset (Finset V)} {X Y Q T P : Finset V}
  {x y z w : V}

def Hub (E : Finset (Finset V)) (v : V) : Prop :=
  High E v ∧ ∃ u w, High E u ∧ High E w ∧ OAdj E v u ∧ OAdj E v w ∧ u ≠ w

structure Star (E : Finset (Finset V)) : Prop extends Bound E where
  sep : ∀ {x y}, Hub E x → Hub E y → OAdj E x y → False

def Induct (E : Finset (Finset V)) : Prop :=
  ∀ F : Finset (Finset V), (verts F).card < (verts E).card → Star F → HasK6 F

theorem Star.transfer (s : Star E) (hi : ∀ x, High F x → High E x)
    (old : ∀ x y, High F x → High F y → OAdj F x y → OAdj E x y)
    {x y} (a : Hub F x) (b : Hub F y) (e : OAdj F x y) : False := by
  have up (i) (m : Hub F i) : Hub E i := by
    obtain ⟨h,u,v,r,t,p,q,n⟩ := m
    exact ⟨hi _ h,u,v,hi _ r,hi _ t,old _ _ h r p,old _ _ h t q,n⟩
  exact s.sep (up _ a) (up _ b) (old _ _ a.1 b.1 e)

theorem Star.tri (s : Star E) (a : High E x) (b : High E y) (c : High E z)
    (p : OAdj E x y) (q : OAdj E x z) (r : OAdj E y z) : False :=
  s.sep ⟨a,y,z,b,c,p,q,r.1⟩ ⟨b,x,z,a,c,p.symm,r,q.1⟩ p

open Classical in
noncomputable def priority (E : Finset (Finset V)) (Y : Finset V) (C : V → Prop) :=
  (verts E).filter fun v => if ∃ e ∈ Active E Y, v ∈ e then v ∉ Y else C v

theorem priority_exchange {C : V → Prop} {e : Finset V} {v w : V}
    (hvD : v ∈ verts E \ X) (he : e ∈ E) (hv : v ∈ e) (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v)
    (eq : Active E X = Active E Y)
    (same : Active E (insert v (X.erase w)) = Active E X)
    (best : ((insert v (X.erase w)) ∩ priority E Y C).card ≤ (X ∩ priority E Y C).card)
    (short : OAdj E v w → C v ∧ ¬ C w) : v ∈ Y := by
  classical
  have wx := hs (mem_erase.mpr ⟨hwv,hw⟩)
  have vx := (mem_sdiff.mp hvD).2
  have act {f : Finset V} (m : f ∈ Active E X) (i : v ∈ f) : f = e := by
    obtain ⟨a,l,k⟩ := mem_filter.mp m
    by_contra n
    rw [inter_eq_left.mpr (hoth f a i n)] at k
    omega
  have aw {f : Finset V} (m : f ∈ Active E X) (i : w ∈ f) : f = e := by
    have sw := mem_filter.mp (show f ∈ Active E (insert v (X.erase w)) by rwa [same])
    have k := (mem_filter.mp m).2.2
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (f ∩ (verts E \ X)).card by omega)
    obtain ⟨uf,ud⟩ := mem_inter.mp hu
    have ux := (mem_sdiff.mp ud).2
    by_cases a : u = v
    · exact act m (a ▸ uf)
    have small := card_le_one.mp sw.2.2.le
    have uw : u = w := small _
      (mem_inter.mpr ⟨uf,mem_sdiff.mpr ⟨(mem_sdiff.mp ud).1,fun r =>
        ux (mem_erase.mp ((mem_insert.mp r).resolve_left a)).2⟩⟩) _
      (mem_inter.mpr ⟨i,mem_sdiff.mpr ⟨subset_verts sw.1 i,by simp [hwv]⟩⟩)
    exact (ux (uw.symm ▸ wx)).elim
  have av : (∃ f ∈ Active E Y, v ∈ f) ↔ e ∈ Active E X := by
    rw [← eq]
    exact ⟨fun ⟨_,m,i⟩ => act m i ▸ m,fun h => ⟨_,h,hv⟩⟩
  have aw' : (∃ f ∈ Active E Y, w ∈ f) ↔ e ∈ Active E X := by
    rw [← eq]
    exact ⟨fun ⟨_,m,i⟩ => aw m i ▸ m,fun h => ⟨_,h,hw⟩⟩
  by_contra vy
  have p : v ∈ priority E Y C ∧ w ∉ priority E Y C := by
    simp only [priority,mem_filter,av,aw',(mem_sdiff.mp hvD).1,subset_verts he hw,true_and]
    by_cases m : e ∈ Active E X
    · have len := (mem_filter.mp (show e ∈ Active E Y from eq ▸ m)).2.2
      have wy : w ∈ Y := by
        by_contra n
        exact hwv (card_le_one.mp len.le _
          (mem_inter.mpr ⟨hw,mem_sdiff.mpr ⟨subset_verts he hw,n⟩⟩) _
          (mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨subset_verts he hv,vy⟩⟩))
      simp [m,wy,vy]
    have size : e.card ≤ 2 := by
      by_contra! l
      exact m (mem_filter.mpr ⟨he,l,by rw [inter_eq_singleton hv hvD hs,card_singleton]⟩)
    have pair := eq_of_subset_of_card_le
      (insert_subset hv (singleton_subset_iff.mpr hw)) (by rw [card_pair hwv.symm]; exact size)
    simpa only [m,ite_false] using short ⟨hwv.symm,pair.symm ▸ he⟩
  have sub : insert v (X ∩ priority E Y C) ⊆ insert v (X.erase w) ∩ priority E Y C := by
    apply insert_subset (mem_inter.mpr ⟨mem_insert_self ..,p.1⟩)
    intro a ha
    obtain ⟨ax,ap⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun r => p.2 (r ▸ ap),ax⟩),ap⟩
  have le := (card_le_card sub).trans best
  rw [card_insert_of_notMem (fun i => vx (mem_inter.mp i).1)] at le
  omega

theorem exists_candStar (hM : Star E) : ∃ X, Cand E X := by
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

theorem ncol_sideStar (hM : Star E) {X : Finset V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) : ¬ HCol (inside E (verts E \ X)) 4 := by
  intro h
  refine hM.ncol (hcol_add (a := 4) (b := 1) h (hcol_one_of_indep hind) ?_ sdiff_disjoint
    (by norm_num))
  intro e he
  rw [sdiff_union_of_subset hsub]
  exact subset_verts he

theorem edge_of_remStar (hM : Star E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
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

theorem rem_memStar (hM : Star E) {X : Finset V} {v : V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) (hr : Rem (inside E (verts E \ X)) 4 v) : v ∈ verts E \ X := by
  have h4 := le_hdeg_of_rem (hM.wf.mono (inside_subset _ _)) (ncol_sideStar hM hsub hind) hr
  obtain ⟨e, he, hve⟩ := mem_verts.mp (hdeg_pos_iff.mp (lt_of_lt_of_le (by norm_num) h4))
  exact (mem_inside.mp he).2 hve

theorem hdeg_side_succStar (hM : Star E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) 4 v) :
    hdeg (inside E (verts E \ X)) v + 1 ≤ hdeg E v := by
  obtain ⟨e, he, hv, hs⟩ := edge_of_remStar hM hind hr
  exact hdeg_succ_le (inside_subset _ _) he
    (fun h => edge_not_inside hM.wf he hv hs (mem_inside.mp h).2) hv

theorem trade_edgeStar (hM : Star E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) 4 v) (hd : hdeg (inside E (verts E \ X)) v = 5) :
    hdeg E v = 6 ∧ ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X ∧
      ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X := by
  have h6 : hdeg E v = 6 := by
    have h1 := hdeg_side_succStar hM hind hr
    have h2 := hM.deg6 v (rem_lift hind hr)
    omega
  obtain ⟨e, he, hv, hs⟩ := edge_of_remStar hM hind hr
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

theorem trade_candStar (hM : Star E) {X e : Finset V} {v w : V} (hsub : X ⊆ verts E)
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

theorem exists_cl3Star (hM : Star E) : ∃ X, Cl3 E X := by
  have h1 : ∃ X, Cl1 E X :=
    exists_max_of (P := Cand E) card (verts E) (fun X h => h.1) (exists_candStar hM)
  have h2 : ∃ X, Cl2 E X :=
    exists_max_of (P := Cl1 E) (hcount E) (verts E) (fun X h => h.1.1) h1
  exact exists_min_of (P := Cl2 E) (fun X => (Active E X).card) (verts E)
    (fun X h => h.1.1.1) h2

theorem trade_cl2Star (hM : Star E) {X e : Finset V} {v w : V} (hX : Cl2 E X)
    (hr : Rem (inside E (verts E \ X)) 4 v) (hd : hdeg (inside E (verts E \ X)) v = 5)
    (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v) :
    High E w ∧ Cl2 E (insert v (X.erase w)) := by
  have hsub := hX.1.1.1
  have hind := hX.1.1.2.1
  have hvD := rem_memStar hM hsub hind hr
  have hvH : High E v := ⟨rem_lift hind hr, (trade_edgeStar hM hind hr hd).1⟩
  obtain ⟨hc, hcard⟩ := trade_candStar hM hsub hind hr hvD hs hoth hw hwv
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

theorem trade_cl3Star (hM : Star E) {X e : Finset V} {v w : V} (hX : Cl3 E X)
    (hr : Rem (inside E (verts E \ X)) 4 v) (hd : hdeg (inside E (verts E \ X)) v = 5)
    (he : e ∈ E) (hv : v ∈ e) (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v)
    :
    Cl3 E (insert v (X.erase w)) ∧ Active E (insert v (X.erase w)) = Active E X := by
  have hsub := hX.1.1.1.1
  have hind := hX.1.1.1.2.1
  have hvD := rem_memStar hM hsub hind hr
  have hc2 := (trade_cl2Star hM hX.1 hr hd hs hoth hw hwv).2
  have hsubA := BK9.Branch.trade_active hind hvD he hv hs hoth hw hwv
  have heq := eq_of_subset_of_card_le hsubA (hX.2 _ hc2)
  exact ⟨⟨hc2, fun Y hY => by rw [heq]; exact hX.2 Y hY⟩, heq⟩

theorem exists_xselStar (hM : Star E) : ∃ X, XSel E X := by
  obtain ⟨X₀, hX₀⟩ := exists_cl3Star hM
  obtain ⟨X, ⟨hX,hAct⟩, hmax⟩ :=
    exists_max_of (P := fun X => Cl3 E X ∧ Active E X = Active E X₀)
      (fun X => (X ∩ priority E X₀ (Hub E)).card) (verts E)
      (fun X h => h.1.1.1.1.1) ⟨X₀,hX₀,rfl⟩
  have hsub := hX.1.1.1.1
  have hind := hX.1.1.1.2.1
  have hhigh : ∀ v, Rem (inside E (verts E \ X)) 4 v →
      hdeg (inside E (verts E \ X)) v = 5 → High E v :=
    fun v hr hd => ⟨rem_lift hind hr, (trade_edgeStar hM hind hr hd).1⟩
  have own {v u : V} (hr : Rem (inside E (verts E \ X)) 4 v)
      (hd : hdeg (inside E (verts E \ X)) v = 5)
      (hh : High E u) (a : OAdj E v u) (off : u ∉ X) : v ∈ X₀ := by
    obtain ⟨-, e, he, hv, hs, hoth⟩ := trade_edgeStar hM hind hr hd
    obtain ⟨w,hw,ne⟩ : ∃ w, w ∈ e ∧ w ≠ v := ⟨_,pick_spec (hM.wf e he) hv⟩
    have wx := hs (mem_erase.mpr ⟨ne,hw⟩)
    obtain ⟨cl,eq⟩ := trade_cl3Star hM hX hr hd he hv hs hoth hw ne
    have best := hmax _ ⟨cl,eq.trans hAct⟩
    apply priority_exchange (rem_memStar hM hsub hind hr) he hv hs hoth hw ne hAct eq best
    intro adj
    have wh := (trade_cl2Star hM hX.1 hr hd hs hoth hw ne).1
    have hub : Hub E v := ⟨hhigh _ hr hd,u,w,hh,wh,a,adj,fun e => off (e.symm ▸ wx)⟩
    exact ⟨hub,fun r => hM.sep hub r adj⟩
  refine ⟨X, hsub, hind, ⟨hM.wf.mono (inside_subset _ _), ncol_sideStar hM hsub hind, ?_, ?_⟩,
    hX.1.1.1.2.2, fun v hr => rem_lift hind hr, fun v hr => edge_of_remStar hM hind hr, ?_⟩
  · intro v hr
    have h1 := hdeg_side_succStar hM hind hr
    have h2 := hM.deg6 v (rem_lift hind hr)
    omega
  · intro u v hu hv hdu hdv hadj
    have hpair := mem_inside.mp hadj.2
    have huD : u ∈ verts E \ X := hpair.2 (mem_insert_self _ _)
    have hvD : v ∈ verts E \ X := hpair.2 (mem_insert_of_mem (mem_singleton_self _))
    have hadjE : OAdj E u v := ⟨hadj.1, hpair.1⟩
    have hu0 := own hu hdu (hhigh v hv hdv) hadjE (mem_sdiff.mp hvD).2
    have hv0 := own hv hdv (hhigh u hu hdu) hadjE.symm (mem_sdiff.mp huD).2
    refine hX₀.1.1.1.2.1 _ hpair.1 fun x hx => ?_
    rcases mem_insert.mp hx with hxu | hx
    · rw [hxu]
      exact hu0
    · rw [mem_singleton.mp hx]
      exact hv0
  · intro v hr hd
    obtain ⟨h6, e, he, hv, hs, hoth⟩ := trade_edgeStar hM hind hr hd
    exact ⟨h6, e, he, hv, hs,
      fun w hw hwv => (trade_cl2Star hM hX.1 hr hd hs hoth hw hwv).1⟩
theorem rem_degStar (hM : Star E) {u : V} (hr : Rem E 5 u) : hdeg E u = 5 ∨ hdeg E u = 6 := by
  have h1 := le_hdeg_of_rem hM.wf hM.ncol hr
  have h2 := hM.deg6 u hr
  omega

theorem Star.patch (hM : Star E) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) (_sz : 4 ≤ Q.card) : Patch E Q := by
  refine ⟨?_,fun u hu _ => hQ u hu⟩
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
  simp only [mem_filter] at ha hb hc
  exact hM.tri ⟨hQr _ ha.1,ha.2⟩ ⟨hQr _ hb.1,hb.2⟩ ⟨hQr _ hc.1,hc.2⟩
    ⟨ab,hQ a ha.1 b hb.1 ab⟩ ⟨ac,hQ a ha.1 c hc.1 ac⟩ ⟨bc,hQ b hb.1 c hc.1 bc⟩

theorem clique_low_of_cardStar (hM : Star E) {Q : Finset V} (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {K' : Finset V} (hK : K' ⊆ Q) (h3 : 3 ≤ K'.card) :
    ∃ u ∈ K', hdeg E u = 5 := by
  by_contra hno
  have hsub : K' ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    refine mem_filter.mpr ⟨hK hu, (rem_degStar hM (hQr u (hK hu))).resolve_left fun h5 => ?_⟩
    exact hno ⟨u, hu, h5⟩
  have h1 := card_le_card hsub
  have h2 := hQ.few
  omega

theorem clique_three_lowStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : 3 ≤ (Q.filter fun u => hdeg E u = 5).card := by
  have h1 := hQ.few
  have h2 : (Q.filter fun u => ¬ hdeg E u = 5) ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huQ, (rem_degStar hM (hQr u huQ)).resolve_left hu5⟩
  have h3 := card_le_card h2
  have h4 := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 5)
  omega

theorem patch_blockedStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E)
    (c : V → ℕ) {u : V} (hu : u ∈ Q) :
    2 ≤ (range 5 \ blockedAt E₁ Q c u).card ∧
      (hdeg E u = 5 → 4 ≤ (range 5 \ blockedAt E₁ Q c u).card) := by
  have hsub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd => mem_range.mpr (mem_blockedAt.mp hd).1
  have l := card_sdiff_add_card_eq_card hsub
  rw [card_range] at l
  have bound (S : Finset V) (s : S ⊆ Q) (m : u ∈ S)
      (full : ∀ v ∈ S, u ≠ v → ({u,v} : Finset V) ∈ E) :
      (blockedAt E₁ Q c u).card + S.card ≤ hdeg E u + 1 := by
    have hsub : blockedAt E₁ Q c u ⊆
        ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)) := by
      intro d hd
      obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
      obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) (mem_of_inter_eq heQ)
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heQ⟩, hall _ hp1 hp2⟩
    have hsub2 : (E₁.filter fun e => e ∩ Q = {u}) ⊆ qrest E S u := by
      intro e he
      obtain ⟨he, heQ⟩ := mem_filter.mp he
      refine mem_qrest_of_inter (h₁ he) ?_
      have t : e ∩ S ⊆ e ∩ Q := inter_subset_inter Subset.rfl s
      rw [heQ] at t
      exact Subset.antisymm t (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_inter_eq heQ,m⟩))
    have h1 := card_le_card hsub
    have h2 : ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)).card
        ≤ (E₁.filter fun e => e ∩ Q = {u}).card := card_image_le
    have h3 := card_le_card hsub2
    have h4 := rest_card m full
    omega
  by_cases d : hdeg E u = 5
  · have := bound Q Subset.rfl hu (hQ.full u hu d)
    omega
  let A := Q.filter fun v => hdeg E v = 5
  have sz : 3 ≤ A.card := clique_three_lowStar hM hQc hQ hQr
  have n : u ∉ A := by simp [A,d]
  have k := bound (insert u A) (insert_subset hu (filter_subset ..)) (mem_insert_self ..) (by
    intro v hv ne
    obtain ⟨a,b⟩ := mem_filter.mp ((mem_insert.mp hv).resolve_left ne.symm)
    rw [pair_comm]
    exact hQ.full v a b u hu ne.symm)
  rw [card_insert_of_notMem n] at k
  have := hM.deg6 u (hQr u hu)
  omega

theorem clique_extendStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5) (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    (hno : ¬ ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d) :
    HCol E₁ 5 := by

  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := by
    intro K' hK
    have hle := card_le_card hK
    rw [hQc] at hle
    have hone : ∀ u ∈ K', (range 5 \ blockedAt E₁ Q c u).card
        ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem (fun u => range 5 \ blockedAt E₁ Q c u) hu)
    rcases Nat.lt_or_ge K'.card 5 with h5 | h5
    · rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simp
      · by_cases h3 : K'.card ≤ 2
        · have := hone u hu
          have := (patch_blockedStar hM hQc hQ hQr h₁ c (hK hu)).1
          have := hM.deg6 u (hQr u (hK hu))
          omega
        · obtain ⟨w, hw, hw5⟩ := clique_low_of_cardStar hM hQ hQr hK (by omega)
          have := hone w hw
          have := (patch_blockedStar hM hQc hQ hQr h₁ c (hK hw)).2 hw5
          omega
    · have hKQ : K' = Q := eq_of_subset_of_card_le hK (by omega)
      rw [hKQ, hQc]
      have hsub : range 5 ⊆ Q.biUnion fun u => range 5 \ blockedAt E₁ Q c u := by
        intro d hd
        by_contra hnot
        refine hno ⟨d, mem_range.mp hd, fun u hu => ?_⟩
        by_contra hnb
        exact hnot (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hd, fun hb =>
          hnb (mem_blockedAt.mp hb).2⟩⟩)
      have := card_le_card hsub
      rw [card_range] at this
      exact this
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ u ∈ Q, γ u < 5 ∧ γ u ∉ blockedAt E₁ Q c u := by
    intro u hu
    have := hγ1 u hu
    simp only [mem_sdiff, mem_range] at this
    exact this
  refine ⟨fun v => if v ∈ Q then γ v else c v, fun v => ?_, fun e he => ?_⟩
  · by_cases hv : v ∈ Q
    · simp only [hv, ite_true]
      exact (hγ v hv).1
    · simp only [hv, ite_false]
      exact hc1 v
  · by_cases hd : Disjoint e Q
    · obtain ⟨a, ha, b, hb, hab⟩ := hc2 e he hd
      refine ⟨a, ha, b, hb, ?_⟩
      have haQ : a ∉ Q := fun h => disjoint_left.mp hd ha h
      have hbQ : b ∉ Q := fun h => disjoint_left.mp hd hb h
      simp only [haQ, hbQ, ite_false]
      exact hab
    · obtain ⟨u, hue, huQ⟩ := not_disjoint_iff.mp hd
      by_cases h2 : ∃ u' ∈ e, u' ∈ Q ∧ u' ≠ u
      ·
        obtain ⟨u', hu'e, hu'Q, hne⟩ := h2
        refine ⟨u', hu'e, u, hue, ?_⟩
        simp only [hu'Q, huQ, ite_true]
        exact fun h => hne (hγ2 (mem_coe.mpr hu'Q) (mem_coe.mpr huQ) h)
      ·
        have h2' : ∀ x ∈ e, x ∈ Q → x = u := by
          intro x hx hxQ
          by_contra hxu
          exact h2 ⟨x, hx, hxQ, hxu⟩
        have heQ : e ∩ Q = {u} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hx, hxQ⟩
            exact h2' x hx hxQ
          · rintro rfl
            exact ⟨hue, huQ⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) hue
        have hpQ : pick u e ∉ Q := fun h => hp2 (h2' _ hp1 h)
        by_cases hall' : ∀ s ∈ e, s ≠ u → c s = c (pick u e)
        · refine ⟨u, hue, pick u e, hp1, ?_⟩
          simp only [huQ, hpQ, ite_true, ite_false]
          intro h
          exact (hγ u huQ).2 (mem_blockedAt.mpr ⟨(hγ u huQ).1, e, he, heQ, fun s hs hsu =>
            (hall' s hs hsu).trans h.symm⟩)
        · have hex : ∃ s ∈ e, s ≠ u ∧ c s ≠ c (pick u e) := by
            by_contra hnex
            refine hall' fun s hs hsu => ?_
            by_contra hcs
            exact hnex ⟨s, hs, hsu, hcs⟩
          obtain ⟨s, hs, hsu, hcs⟩ := hex
          have hsQ : s ∉ Q := fun h => hsu (h2' s hs h)
          refine ⟨s, hs, pick u e, hp1, ?_⟩
          simp only [hsQ, hpQ, ite_false]
          exact hcs

theorem clique_blockedStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  by_contra hno
  exact hM.ncol (clique_extendStar hM hQc hQ hQr (Subset.refl E) hc1 hc2 hno)

theorem clique_exists_colStar (_hM : Star E) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Rem E 5 u) :
    ∃ c : V → ℕ, (∀ v, c v < 5) ∧ ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b := by
  have hne : Q.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u, hu⟩ := hne
  obtain ⟨c, hc1, hc2⟩ := hQr u hu
  exact ⟨c, hc1, fun e he hd => hc2 e (mem_del.mpr ⟨he, fun hue => disjoint_left.mp hd hue hu⟩)⟩

theorem clique_low_edgeStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (hlow : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  have hcard := rest_card hu (hQ.full u hu hlow)
  have h1 : (qrest E Q u).card = 1 := by omega
  obtain ⟨e, he⟩ := card_eq_one.mp h1
  obtain ⟨c, hc1, hc2⟩ := clique_exists_colStar hM hQc hQr
  obtain ⟨d, -, hd⟩ := clique_blockedStar hM hQc hQ hQr hc1 hc2
  obtain ⟨e', he', heQ', -⟩ := hd u hu
  have hee : e' = e := by
    have := mem_qrest_of_inter he' heQ'
    rw [he, mem_singleton] at this
    exact this
  refine ⟨e', he', heQ', fun g hg hug => ?_⟩
  rcases qrest_or (Q := Q) hg hug with h | h
  · rw [he, mem_singleton] at h
    exact Or.inl (h.trans hee.symm)
  · exact Or.inr h
theorem tails_remStar (hM : Star E) {Q : Finset V} (hQr : ∀ u ∈ Q, Rem E 5 u) {s : V}
    (hs : s ∈ tails E Q) : Rem E 5 s := by
  obtain ⟨u, hu, h5, e, he, hQ, hse, hsu⟩ := mem_tails.mp hs
  exact rem_of_edge hM.wf hM.ncol (hQr u hu) h5.le he (mem_of_inter_eq hQ) hse hsu

theorem tails_of_lowStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (h5 : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ (e.erase u).Nonempty ∧ e.erase u ⊆ tails E Q ∧
      (∀ g ∈ E, g ∩ Q = {u} → g = e) ∧
      ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  obtain ⟨e, he, heQ, huniq⟩ := clique_low_edgeStar hM hQc hQ hQr hu h5
  have hue := mem_of_inter_eq heQ
  refine ⟨e, he, heQ, ?_, ?_, ?_, huniq⟩
  · rw [← card_pos, card_erase_of_mem hue]
    have := hM.wf e he
    omega
  · intro s hs
    exact mem_tails.mpr ⟨u, hu, h5, e, he, heQ, (mem_erase.mp hs).2, (mem_erase.mp hs).1⟩
  · intro g hg hgQ
    rcases huniq g hg (mem_of_inter_eq hgQ) with h | ⟨u', hu', hne, rfl⟩
    · exact h
    · exfalso
      have : u' ∈ ({u, u'} : Finset V) ∩ Q := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgQ, mem_singleton] at this
      exact hne this

theorem tails_nonemptyStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : (tails E Q).Nonempty := by
  have h3 := clique_three_lowStar hM hQc hQ hQr
  obtain ⟨u, hu⟩ : (Q.filter fun u => hdeg E u = 5).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨huQ, h5⟩ := mem_filter.mp hu
  obtain ⟨e, -, -, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_lowStar hM hQc hQ hQr huQ h5
  exact ⟨s, hsub hs⟩

theorem tails_monoStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ (∀ s ∈ tails E Q, c s = d) ∧
      ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  obtain ⟨d, hd, hall⟩ := clique_blockedStar hM hQc hQ hQr hc1 hc2
  refine ⟨d, hd, fun s hs => ?_, hall⟩
  obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
  obtain ⟨e', he', he'Q, hcol⟩ := hall u hu
  obtain ⟨e₀, -, -, -, -, key, -⟩ := tails_of_lowStar hM hQc hQ hQr hu h5
  have h1 := key e he heQ
  have h2 := key e' he' he'Q
  rw [h1] at hse
  rw [h2] at hcol
  exact hcol s hse hsu

theorem b1_wfStar (hM : Star E) {Q : Finset V} (h2 : 2 ≤ (tails E Q).card) : WF (b1_J E Q) := by
  intro e he
  rcases b1_mem_J.mp he with rfl | ⟨he, -⟩
  · exact h2
  · exact hM.wf e he

theorem b1_ncolStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : ¬ HCol (b1_J E Q) 5 := by
  rintro ⟨c, hc1, hc2⟩
  obtain ⟨d, -, hd, -⟩ := tails_monoStar hM hQc hQ hQr hc1
    (fun e he hdis => hc2 e (b1_mem_J.mpr (Or.inr ⟨he, hdis⟩)))
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (b1_mem_J.mpr (Or.inl rfl))
  exact hab ((hd a ha).trans (hd b hb).symm)

theorem b1_rem_tailStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {s : V} (hs : s ∈ tails E Q) : Rem (b1_J E Q) 5 s := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_colStar hM hQc hQr
  refine ⟨c, hc1, fun e he => ?_⟩
  obtain ⟨heJ, hse⟩ := mem_del.mp he
  rcases b1_mem_J.mp heJ with rfl | ⟨he, hdis⟩
  · exact absurd hs hse
  · exact hc2 e he hdis

theorem b1_liftStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V} (hw : Rem (b1_J E Q) 5 w) : Rem E 5 w := by
  obtain ⟨c, hc1, hc2⟩ := hw
  refine clique_extendStar hM hQc hQ hQr (E₁ := del E w) (fun e he => (mem_del.mp he).1) hc1 ?_ ?_
  · intro e he hdis
    obtain ⟨heE, hwe⟩ := mem_del.mp he
    exact hc2 e (mem_del.mpr ⟨b1_mem_J.mpr (Or.inr ⟨heE, hdis⟩), hwe⟩)
  · rintro ⟨d, -, hd⟩
    have key : ∀ s ∈ tails E Q, c s = d ∧ s ≠ w := by
      intro s hs
      obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
      obtain ⟨e', he', he'Q, hcol⟩ := hd u hu
      obtain ⟨he'E, hwe'⟩ := mem_del.mp he'
      obtain ⟨e₀, -, -, -, -, uniq, -⟩ := tails_of_lowStar hM hQc hQ hQr hu h5
      have h1 : e = e₀ := uniq e he heQ
      have h2 : e' = e₀ := uniq e' he'E he'Q
      have hse' : s ∈ e' := by
        rw [h2, ← h1]
        exact hse
      exact ⟨hcol s hse' hsu, fun h : s = w => hwe' (h ▸ hse')⟩
    have hwS : w ∉ tails E Q := fun h => (key w h).2 rfl
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨b1_mem_J.mpr (Or.inl rfl), hwS⟩)
    exact hab ((key a ha).1.trans (key b hb).1.symm)

theorem b1_pair_falseStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {p q : V} (hS : tails E Q = {p, q})
    (hp : hdeg E p ≤ hdeg (b1_J E Q) p) (hq : hdeg E q ≤ hdeg (b1_J E Q) q) : False := by
  have h3 := clique_three_lowStar hM hQc hQ hQr
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    two_lt_card_iff.mp (by omega : 2 < (Q.filter fun u => hdeg E u = 5).card)
  simp only [mem_filter] at ha hb hc
  have hedge : ∀ u ∈ Q, hdeg E u = 5 →
      (∃ e ∈ E, e ∩ Q = {u} ∧ p ∈ e) ∨ (∃ e ∈ E, e ∩ Q = {u} ∧ q ∈ e) := by
    intro u hu h5
    obtain ⟨e, he, heQ, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_lowStar hM hQc hQ hQr hu h5
    have hsS := hsub hs
    rw [hS, mem_insert, mem_singleton] at hsS
    have hse := (mem_erase.mp hs).2
    rcases hsS with h | h
    · exact Or.inl ⟨e, he, heQ, h ▸ hse⟩
    · exact Or.inr ⟨e, he, heQ, h ▸ hse⟩
  have hshare : ∀ x ∈ tails E Q, hdeg E x ≤ hdeg (b1_J E Q) x → ∀ u ∈ Q, ∀ u' ∈ Q, u ≠ u' →
      (∃ e ∈ E, e ∩ Q = {u} ∧ x ∈ e) → (∃ e ∈ E, e ∩ Q = {u'} ∧ x ∈ e) → False := by
    rintro x hx hx6 u hu u' hu' hne ⟨e, he, heQ, hxe⟩ ⟨e', he', heQ', hxe'⟩
    have hee : e ≠ e' := by
      rintro rfl
      rw [heQ] at heQ'
      exact hne (singleton_injective heQ')
    have h1 := b1_hdeg_two (Q := Q) he he' hee hxe hxe'
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ) hu)
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ') hu')
    have h2 := hM.deg6 x (tails_remStar hM hQr hx)
    omega
  have hpS : p ∈ tails E Q := by
    rw [hS]
    simp
  have hqS : q ∈ tails E Q := by
    rw [hS]
    simp
  have Pp := hshare p hpS hp
  have Pq := hshare q hqS hq
  rcases hedge a ha.1 ha.2 with h1 | h1 <;> rcases hedge b hb.1 hb.2 with h2 | h2 <;>
    rcases hedge c hc.1 hc.2 with h3 | h3
  all_goals first
    | exact Pp a ha.1 b hb.1 hab h1 h2
    | exact Pp a ha.1 c hc.1 hac h1 h3
    | exact Pp b hb.1 c hc.1 hbc h2 h3
    | exact Pq a ha.1 b hb.1 hab h1 h2
    | exact Pq a ha.1 c hc.1 hac h1 h3
    | exact Pq b hb.1 c hc.1 hbc h2 h3

theorem b1_mhypStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) (h2 : 2 ≤ (tails E Q).card) : Star (b1_J E Q) := by
  have lift6 : ∀ v, Rem (b1_J E Q) 5 v → hdeg (b1_J E Q) v = 6 →
      Rem E 5 v ∧ hdeg E v = 6 := by
    intro v hr h6
    have hr' := b1_liftStar hM hQc hQ hQr hr
    have h1 := hM.deg6 v hr'
    have h2 := b1_hdeg_le (E := E) (Q := Q) v
    exact ⟨hr', by omega⟩
  refine ⟨⟨b1_wfStar hM h2, b1_ncolStar hM hQc hQ hQr, ?_, ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := tails_nonemptyStar hM hQc hQ hQr
    exact ⟨s, b1_rem_tailStar hM hQc hQr hs⟩
  · intro v hr
    exact (b1_hdeg_le v).trans (hM.deg6 v (b1_liftStar hM hQc hQ hQr hr))
  · let J := b1_J E Q
    have hi (x : V) (h : High J x) : High E x := lift6 _ h.1 h.2
    have old (x y : V) (a : High J x) (b : High J y) (e : OAdj J x y) : OAdj E x y := by
      rcases b1_mem_J.mp e.2 with h | h
      · exact False.elim (b1_pair_falseStar hM hQc hQ hQr h.symm
          ((hi x a).2.trans a.2.symm).le ((hi y b).2.trans b.2.symm).le)
      exact ⟨e.1,h.1⟩
    exact fun {x y} => hM.transfer hi old (x := x) (y := y)

theorem b1_verts_ltStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
    (verts (b1_J E Q)).card < (verts E).card := by
  obtain ⟨u, hu, l⟩ := clique_low_of_cardStar hM hQ hQr (Subset.refl _) (by omega)
  obtain ⟨u', hu', hne⟩ := exists_mem_ne (by omega : 1 < Q.card) u
  refine card_lt_card ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
    rcases b1_mem_J.mp he with rfl | ⟨he, -⟩
    · obtain ⟨-, -, -, e, he, -, hxe', -⟩ := mem_tails.mp hxe
      exact mem_verts.mpr ⟨e, he, hxe'⟩
    · exact mem_verts.mpr ⟨e, he, hxe⟩
  · intro hsub
    have hmem : u ∈ verts (b1_J E Q) :=
      hsub (mem_verts.mpr ⟨{u, u'}, hQ.full u hu l u' hu' hne.symm, by simp⟩)
    obtain ⟨e, he, hue⟩ := mem_verts.mp hmem
    exact b1_notMem_of_mem_J he hu hue

theorem b1_all_remStar {G : Finset (Finset V)} (hMG : Star G) {K : Finset V} (hKc : K.card = 6)
    (hK : OClique G K) {w : V} (hw : w ∈ K) (hr : Rem G 5 w) : ∀ x ∈ K, Rem G 5 x := by
  classical
  have hNc : (K.filter fun x => ¬ Rem G 5 x).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    by_contra hab
    have haw : a ≠ w := by
      rintro rfl
      exact ha.2 hr
    have hbw : b ≠ w := by
      rintro rfl
      exact hb.2 hr
    rcases b1_mates hMG.wf hKc hK hw hr (hMG.deg6 w hr) ha.1 hb.1 haw hbw hab with h | h
    · exact ha.2 h
    · exact hb.2 h
  have hsum := card_filter_add_card_filter_not (s := K) (fun x => Rem G 5 x)
  have hRK : (K.filter fun x => Rem G 5 x) ⊆ K := filter_subset _ _
  have hRcl : OClique G (K.filter fun x => Rem G 5 x) := fun u hu v hv huv =>
    hK u (hRK hu) v (hRK hv) huv
  have hRr : ∀ u ∈ K.filter fun x => Rem G 5 x, Rem G 5 u := fun u hu => (mem_filter.mp hu).2
  obtain ⟨r, hrR, hr5⟩ := clique_low_of_cardStar hMG (hMG.patch hRcl hRr (by omega)) hRr (Subset.refl _) (by omega)
  intro x hx
  by_cases hxr : x = r
  · subst hxr
    exact hRr x hrR
  · exact rem_of_edge hMG.wf hMG.ncol (hRr r hrR) hr5.le (hK r (hRK hrR) x hx (Ne.symm hxr))
      (by simp) (by simp) hxr

theorem b1_colourStar (hM : Star E) {K : Finset V} (hKc : K.card = 6) {w z : V} (hw : w ∈ K)
    (hz : z ∈ K) (hwz : w ≠ z) (hnE : ({w, z} : Finset V) ∉ E)
    (hpair : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} → ({u, v} : Finset V) ∈ E)
    (hKr : ∀ x ∈ K, Rem E 5 x) : HCol E 5 := by
  classical
  have hpair' : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ¬ (u = w ∧ v = z) → ¬ (u = z ∧ v = w) →
      ({u, v} : Finset V) ∈ E := by
    intro u hu v hv huv h1 h2
    refine hpair u hu v hv huv fun heq => ?_
    have hu' : u ∈ ({w, z} : Finset V) := by
      rw [← heq]
      simp
    have hv' : v ∈ ({w, z} : Finset V) := by
      rw [← heq]
      simp
    rw [mem_insert, mem_singleton] at hu' hv'
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
    · exact huv (hu'.trans hv'.symm)
    · exact h1 ⟨hu', hv'⟩
    · exact h2 ⟨hu', hv'⟩
    · exact huv (hu'.trans hv'.symm)

  obtain ⟨F, hFdef⟩ : ∃ F : Finset V, F = (K.erase w).erase z := ⟨_, rfl⟩
  have hFmem : ∀ x, x ∈ F ↔ x ∈ K ∧ x ≠ w ∧ x ≠ z := by
    intro x
    rw [hFdef, mem_erase, mem_erase]
    tauto
  have hFc : F.card = 4 := by
    rw [hFdef, card_erase_of_mem (mem_erase.mpr ⟨hwz.symm, hz⟩), card_erase_of_mem hw, hKc]
  have hKcase : ∀ x ∈ K, x = w ∨ x = z ∨ x ∈ F := by
    intro x hx
    by_cases h1 : x = w
    · exact Or.inl h1
    · by_cases h2 : x = z
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((hFmem x).mpr ⟨hx, h1, h2⟩))

  have hKz : OClique E (K.erase z) := by
    intro u hu v hv huv
    obtain ⟨huz, huK⟩ := mem_erase.mp hu
    obtain ⟨hvz, hvK⟩ := mem_erase.mp hv
    exact hpair' u huK v hvK huv (fun h => hvz h.2) (fun h => huz h.1)
  have hKw : OClique E (K.erase w) := by
    intro u hu v hv huv
    obtain ⟨huw, huK⟩ := mem_erase.mp hu
    obtain ⟨hvw, hvK⟩ := mem_erase.mp hv
    exact hpair' u huK v hvK huv (fun h => huw h.1) (fun h => hvw h.2)
  have hKzc : (K.erase z).card = 5 := by rw [card_erase_of_mem hz, hKc]
  have hKwc : (K.erase w).card = 5 := by rw [card_erase_of_mem hw, hKc]
  have hFcl : OClique E F := by
    intro u hu v hv huv
    obtain ⟨huK, huw, -⟩ := (hFmem u).mp hu
    obtain ⟨hvK, hvw, -⟩ := (hFmem v).mp hv
    exact hKw u (mem_erase.mpr ⟨huw, huK⟩) v (mem_erase.mpr ⟨hvw, hvK⟩) huv
  have hFr : ∀ f ∈ F, Rem E 5 f := fun f hf => hKr f ((hFmem f).mp hf).1
  have hdw := hM.deg6 w (hKr w hw)
  have hdz := hM.deg6 z (hKr z hz)

  obtain ⟨X, hXdef⟩ : ∃ X : Finset (Finset V),
      X = E.filter (fun g => (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z) := ⟨_, rfl⟩
  have hXmem : ∀ g, g ∈ X ↔ g ∈ E ∧ (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z := by
    intro g
    rw [hXdef, mem_filter]
  have hXc : X.card ≤ 4 := by
    have hsub : X ⊆ qrest E (K.erase z) w ∪ qrest E (K.erase w) z := by
      intro g hg
      obtain ⟨hgE, hwz', hall⟩ := (hXmem g).mp hg
      rcases hwz' with h | h
      · refine mem_union_left _ (mem_qrest.mpr ⟨hgE, h, fun u' hu' hne heq => ?_⟩)
        obtain ⟨hu'z, hu'K⟩ := mem_erase.mp hu'
        have hu'g : u' ∈ g := by
          rw [heq]
          simp
        rcases hall u' hu'g hu'K with h' | h'
        · exact hne h'
        · exact hu'z h'
      · refine mem_union_right _ (mem_qrest.mpr ⟨hgE, h, fun u' hu' hne heq => ?_⟩)
        obtain ⟨hu'w, hu'K⟩ := mem_erase.mp hu'
        have hu'g : u' ∈ g := by
          rw [heq]
          simp
        rcases hall u' hu'g hu'K with h' | h'
        · exact hu'w h'
        · exact hne h'
    have h1 := qrest_card hKz (mem_erase.mpr ⟨hwz, hw⟩)
    have h2 := qrest_card hKw (mem_erase.mpr ⟨hwz.symm, hz⟩)
    have h3 := (card_le_card hsub).trans (card_union_le _ _)
    omega

  have ht : ∀ g ∈ X, ∃ t, t ∈ g ∧ t ≠ w ∧ t ≠ z := by
    intro g hg
    obtain ⟨hgE, -, -⟩ := (hXmem g).mp hg
    by_contra hno
    have hsub : g ⊆ {w, z} := by
      intro t ht
      rw [mem_insert, mem_singleton]
      by_cases h : t = w
      · exact Or.inl h
      · by_cases h' : t = z
        · exact Or.inr h'
        · exact absurd ⟨t, ht, h, h'⟩ hno
    have hcard := hM.wf g hgE
    have hgeq : g = {w, z} := eq_of_subset_of_card_le hsub (by
      rw [card_pair hwz]
      exact hcard)
    exact hnE (hgeq ▸ hgE)
  have : Nonempty V := ⟨w⟩
  choose! t ht1 ht2 ht3 using ht
  obtain ⟨c₀, hc1, hc2⟩ := hKr w hw

  obtain ⟨α, hα, hαn⟩ : ∃ α ∈ range 5, α ∉ X.image (fun g => c₀ (t g)) := by
    apply exists_mem_notMem_of_card_lt_card
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (by omega)
  rw [mem_range] at hα

  obtain ⟨L, hLdef⟩ : ∃ L : V → Finset ℕ, ∀ f, L f = ((range 5).erase α) \
      ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)) := ⟨_, fun _ => rfl⟩
  have hLc : ∀ f ∈ F, 9 ≤ (L f).card + hdeg E f := by
    intro f hf
    obtain ⟨hfK, hfw, hfz⟩ := (hFmem f).mp hf
    have hsub : qpairs K f ∪ (E.filter fun g => g ∩ K = {f}) ⊆ E.filter fun e => f ∈ e := by
      intro g hg
      rcases mem_union.mp hg with h | h
      · obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp h
        exact mem_filter.mpr ⟨hpair' f hfK u' hu' hne.symm (fun h => hfw h.1)
          (fun h => hfz h.1), by simp⟩
      · obtain ⟨hgE, hgK⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hgE, mem_of_inter_eq hgK⟩
    have hdisj : Disjoint (qpairs K f) (E.filter fun g => g ∩ K = {f}) := by
      rw [disjoint_left]
      intro g hg hg'
      obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
      have hgK := (mem_filter.mp hg').2
      have hmem : u' ∈ ({f, u'} : Finset V) ∩ K := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgK, mem_singleton] at hmem
      exact hne hmem
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at h1
    have h2 := qpairs_card (Q := K) hfK
    have h3 : ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)).card
        ≤ (E.filter fun g => g ∩ K = {f}).card := card_image_le
    have h4 := le_card_sdiff ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g))
      ((range 5).erase α)
    rw [card_erase_of_mem (mem_range.mpr hα), card_range] at h4
    have h5 : hdeg E f = (E.filter fun e => f ∈ e).card := rfl
    rw [hLdef f]
    omega

  have hall : ∀ K' ⊆ F, K'.card ≤ (K'.biUnion L).card := by
    intro K' hK'
    have hle := card_le_card hK'
    rw [hFc] at hle
    have hone : ∀ u ∈ K', (L u).card ≤ (K'.biUnion L).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem L hu)
    rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · by_cases h3 : K'.card ≤ 3
      · have := hone u hu
        have := hLc u (hK' hu)
        have := hM.deg6 u (hFr u (hK' hu))
        omega
      · obtain ⟨x, hx, hx5⟩ := clique_low_of_cardStar hM (hM.patch hFcl hFr (by omega)) hFr hK' (by omega)
        have := hone x hx
        have := hLc x (hK' hx)
        omega
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ f ∈ F, γ f < 5 ∧ γ f ≠ α ∧ ∀ g ∈ E, g ∩ K = {f} → c₀ (pick f g) ≠ γ f := by
    intro f hf
    have hmem := hγ1 f hf
    rw [hLdef f, mem_sdiff, mem_erase, mem_range] at hmem
    exact ⟨hmem.1.2, hmem.1.1, fun g hg hgK heq =>
      hmem.2 (mem_image.mpr ⟨g, mem_filter.mpr ⟨hg, hgK⟩, heq⟩)⟩

  obtain ⟨col, hcol⟩ : ∃ col : V → ℕ, ∀ v, col v =
      if v = w ∨ v = z then α else if v ∈ F then γ v else c₀ v := ⟨_, fun _ => rfl⟩
  have hcw : col w = α := by
    rw [hcol]
    simp
  have hcz : col z = α := by
    rw [hcol]
    simp
  have hcF : ∀ f ∈ F, col f = γ f := by
    intro f hf
    obtain ⟨-, hfw, hfz⟩ := (hFmem f).mp hf
    rw [hcol]
    simp only [hfw, hfz, or_self, hf, ite_false, ite_true]
  have hcO : ∀ x, x ∉ K → col x = c₀ x := by
    intro x hx
    have hxw : x ≠ w := by
      rintro rfl
      exact hx hw
    have hxz : x ≠ z := by
      rintro rfl
      exact hx hz
    have hxF : x ∉ F := fun h => hx ((hFmem x).mp h).1
    rw [hcol]
    simp only [hxw, hxz, or_self, hxF, ite_false]
  refine ⟨col, fun v => ?_, fun g hg => ?_⟩
  · rw [hcol]
    split_ifs with h1 h2
    · exact hα
    · exact (hγ v h2).1
    · exact hc1 v
  · by_cases hf : ∃ f ∈ g, f ∈ F
    · obtain ⟨f, hfg, hfF⟩ := hf
      obtain ⟨hfK, hfw, hfz⟩ := (hFmem f).mp hfF
      by_cases hx : ∃ x ∈ g, x ∈ K ∧ x ≠ f
      · obtain ⟨x, hxg, hxK, hxf⟩ := hx
        refine ⟨x, hxg, f, hfg, ?_⟩
        rw [hcF f hfF]
        rcases hKcase x hxK with h | h | hxF
        · rw [h, hcw]
          exact (hγ f hfF).2.1.symm
        · rw [h, hcz]
          exact (hγ f hfF).2.1.symm
        · rw [hcF x hxF]
          exact fun h => hxf (hγ2 (mem_coe.mpr hxF) (mem_coe.mpr hfF) h)
      · have hgK : g ∩ K = {f} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hxg, hxK⟩
            by_contra hxf
            exact hx ⟨x, hxg, hxK, hxf⟩
          · rintro rfl
            exact ⟨hfg, hfK⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf g hg) hfg
        have hpK : pick f g ∉ K := fun h => hx ⟨_, hp1, h, hp2⟩
        refine ⟨pick f g, hp1, f, hfg, ?_⟩
        rw [hcO _ hpK, hcF f hfF]
        exact (hγ f hfF).2.2 g hg hgK
    · have hnoF : ∀ x ∈ g, x ∈ K → x = w ∨ x = z := by
        intro x hxg hxK
        rcases hKcase x hxK with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd ⟨x, hxg, h⟩ hf
      by_cases hwzg : w ∈ g ∨ z ∈ g
      · have hgX : g ∈ X := (hXmem g).mpr ⟨hg, hwzg, hnoF⟩
        have htK : t g ∉ K := fun h =>
          (hnoF _ (ht1 g hgX) h).elim (ht2 g hgX) (ht3 g hgX)
        have hne : c₀ (t g) ≠ α := fun h => hαn (mem_image.mpr ⟨g, hgX, h⟩)
        rcases hwzg with h | h
        · refine ⟨t g, ht1 g hgX, w, h, ?_⟩
          rw [hcO _ htK, hcw]
          exact hne
        · refine ⟨t g, ht1 g hgX, z, h, ?_⟩
          rw [hcO _ htK, hcz]
          exact hne
      · have hwg : w ∉ g := fun h => hwzg (Or.inl h)
        have hzg : z ∉ g := fun h => hwzg (Or.inr h)
        obtain ⟨a, ha, b, hb, hab⟩ := hc2 g (mem_del.mpr ⟨hg, hwg⟩)
        have hout : ∀ x ∈ g, x ∉ K := fun x hxg hxK =>
          (hnoF x hxg hxK).elim (fun h : x = w => hwg (h ▸ hxg)) (fun h : x = z => hzg (h ▸ hxg))
        refine ⟨a, ha, b, hb, ?_⟩
        rw [hcO a (hout a ha), hcO b (hout b hb)]
        exact hab

theorem tails_card_le_oneStar (hM : Star E) (hK6 : ¬ HasK6 E) (IH : Induct E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : Patch E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
    (tails E Q).card ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ (tails E Q).card := by omega
  have hMJ := b1_mhypStar hM hQc hQ hQr h2
  obtain ⟨K, hKc, hK⟩ := IH (b1_J E Q) (b1_verts_ltStar hM hQc hQ hQr) hMJ
  by_cases h : ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ ({u, v} : Finset V) = tails E Q
  · obtain ⟨w, hw, z, hz, hwz, hS⟩ := h
    have hother : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} →
        ({u, v} : Finset V) ∈ E := by
      intro u hu v hv huv hne
      rcases b1_mem_J.mp (hK u hu v hv huv) with h | h
      · exact absurd (h.trans hS.symm) hne
      · exact h.1
    have hnE : ({w, z} : Finset V) ∉ E := by
      intro hE
      refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
      by_cases hne : ({u, v} : Finset V) = {w, z}
      · rw [hne]
        exact hE
      · exact hother u hu v hv huv hne
    have hwS : w ∈ tails E Q := by
      rw [← hS]
      simp
    have hKrJ := b1_all_remStar hMJ hKc hK hw (b1_rem_tailStar hM hQc hQr hwS)
    have hKr : ∀ x ∈ K, Rem E 5 x := fun x hx => b1_liftStar hM hQc hQ hQr (hKrJ x hx)
    exact hM.ncol (b1_colourStar hM hKc hw hz hwz hnE hother hKr)
  · refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
    rcases b1_mem_J.mp (hK u hu v hv huv) with h' | h'
    · exact absurd ⟨u, hu, v, hv, huv, h'⟩ h
    · exact h'.1

theorem b2_lowStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V} (hS : tails E Q = {w}) {u : V} (hu : u ∈ Q)
    (h5 : hdeg E u = 5) :
    ({u, w} : Finset V) ∈ E ∧ ∀ g ∈ E, g ∩ Q = {u} → g = {u, w} := by
  obtain ⟨e, he, heQ, hne, hsub, huniq, -⟩ := tails_of_lowStar hM hQc hQ hQr hu h5
  rw [hS] at hsub
  have h1 : e.erase u = {w} := (Finset.Nonempty.subset_singleton_iff hne).mp hsub
  have h2 : insert u (e.erase u) = e := insert_erase (mem_of_inter_eq heQ)
  rw [h1] at h2
  refine ⟨?_, fun g hg hgQ => (huniq g hg hgQ).trans h2.symm⟩
  rw [h2]
  exact he

theorem b2_inter_cardStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {a : V} (ha : a ∈ Q) :
    (E.filter fun e => e ∩ Q = {a}).card ≤ 2 := by
  have hsub : (E.filter fun e => e ∩ Q = {a}) ⊆ qrest E Q a := by
    intro e he
    exact mem_qrest_of_inter (mem_filter.mp he).1 (mem_filter.mp he).2
  have h1 := card_le_card hsub
  have h2 := qrest_card hQ ha
  have h3 := hM.deg6 a (hQr a ha)
  omega

theorem b2_optsStar (hM : Star E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V} (hS : tails E Q = {w}) {a : V} (ha : a ∈ Q)
    (haw : ({a, w} : Finset V) ∉ E) :
    5 ≤ ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card +
      (E.filter fun e => e ∩ Q = {a}).card := by
  obtain ⟨c₀, h01, h02⟩ := clique_exists_colStar hM hQc hQr
  have hwT : w ∈ tails E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMem hwT
  have haw' : a ≠ w := fun h => hwQ (h ▸ ha)
  have hsub : range 5 ⊆
      (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image fun g => c₀ (pick w g)) ∪
        ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g)) := by
    intro α hα
    rw [mem_union]
    by_contra hno
    obtain ⟨hbad, hserve⟩ := not_or.mp hno
    have hα5 : α < 5 := mem_range.mp hα
    have hc1 : ∀ v, Function.update c₀ w α v < 5 := by
      intro x
      by_cases h : x = w
      · subst h
        rw [Function.update_self]
        exact hα5
      · rw [Function.update_of_ne h]
        exact h01 x
    have hc2 : ∀ e ∈ E, Disjoint e Q →
        ∃ x ∈ e, ∃ y ∈ e, Function.update c₀ w α x ≠ Function.update c₀ w α y := by
      intro e he hd
      by_cases hwe : w ∈ e
      · obtain ⟨h1, h2⟩ := pick_spec (hM.wf e he) hwe
        refine ⟨pick w e, h1, w, hwe, ?_⟩
        rw [Function.update_of_ne h2, Function.update_self]
        exact fun h => hbad (mem_image.mpr
          ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, hwe⟩, hd⟩, h⟩)
      · obtain ⟨x, hx, y, hy, hxy⟩ := h02 e he hd
        refine ⟨x, hx, y, hy, ?_⟩
        rw [Function.update_of_ne (fun h : x = w => hwe (h ▸ hx)),
          Function.update_of_ne (fun h : y = w => hwe (h ▸ hy))]
        exact hxy
    obtain ⟨d, -, hd1, hd2⟩ := tails_monoStar hM hQc (hM.patch hQ hQr (by omega)) hQr hc1 hc2
    have hdα : α = d := by
      rw [← hd1 w hwT, Function.update_self]
    obtain ⟨g, hg, hgQ, hall⟩ := hd2 a ha
    obtain ⟨h1, h2, h3⟩ := b2_pick2_spec hM.wf hg (mem_of_inter_eq hgQ) haw'
      (fun h => haw (h ▸ hg))
    have hcol := hall (b2_pick2 a w g) h1 h2
    rw [Function.update_of_ne h3, ← hdα] at hcol
    exact hserve (mem_image.mpr ⟨g, mem_filter.mpr ⟨hg, hgQ⟩, hcol⟩)
  have h1 := card_le_card hsub
  rw [card_range] at h1
  have h2 := card_union_le
    (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image fun g => c₀ (pick w g))
    ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g))
  have h3 : (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image
      fun g => c₀ (pick w g)).card ≤
      ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card := card_image_le
  have h4 : ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g)).card ≤
      (E.filter fun e => e ∩ Q = {a}).card := card_image_le
  omega

structure CfgStar (E : Finset (Finset V)) (Q : Finset V) (w a : V) : Prop where
  hM : Star E
  hQc : Q.card = 5
  hQ : OClique E Q
  hQr : ∀ u ∈ Q, Rem E 5 u
  hwQ : w ∉ Q
  haQ : a ∈ Q
  low : ∃ u ∈ Q, ∀ g ∈ E, g ∩ Q = {u} → g = {u, w}
  high : ∀ g ∈ E, g ∩ Q = {a} → w ∉ g
  wh : High E w
  ah : High E a
  Dw3 : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card = 3

theorem b2_partAStar (hM : Star E) (hK6 : ¬ HasK6 E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V}
    (hS : tails E Q = {w}) :
    Rem E 5 w ∧ hdeg E w = 6 ∧ ∃ a b, a ≠ b ∧ hdeg E a = 6 ∧ hdeg E b = 6 ∧
      CfgStar E Q w a ∧ CfgStar E Q w b := by
  have hwT : w ∈ tails E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMem hwT
  have hwr : Rem E 5 w := tails_remStar hM hQr hwT
  have hw6 : (E.filter fun e => w ∈ e).card ≤ 6 := hM.deg6 w hwr
  have h3 := clique_three_lowStar hM hQc (hM.patch hQ hQr (by omega)) hQr

  have hLsub : ((Q.filter fun u => hdeg E u = 5).image fun u => ({u, w} : Finset V)) ⊆
      (E.filter fun e => w ∈ e).filter fun e => ¬ Disjoint e Q := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(b2_lowStar hM hQc (hM.patch hQ hQr (by omega)) hQr hS huQ hu5).1, by simp⟩, ?_⟩
    rw [not_disjoint_iff]
    exact ⟨u, by simp, huQ⟩
  have hLcard : ((Q.filter fun u => hdeg E u = 5).image fun u => ({u, w} : Finset V)).card
      = (Q.filter fun u => hdeg E u = 5).card := by
    apply card_image_of_injOn
    intro u hu u' _ h
    have huQ : u ∈ Q := (mem_filter.mp (mem_coe.mp hu)).1
    have h' : ({w, u} : Finset V) = {w, u'} := by
      rw [pair_comm w u, pair_comm w u']
      exact h
    exact b2_pair_inj (fun h'' : u = w => hwQ (h'' ▸ huQ)) h'
  have hsplit := card_filter_add_card_filter_not (s := E.filter fun e => w ∈ e)
    (fun e => Disjoint e Q)

  have hex : ∃ a ∈ Q, ({a, w} : Finset V) ∉ E := by
    by_contra hno
    have hall : ∀ u ∈ Q, ({u, w} : Finset V) ∈ E := by
      intro u hu
      by_contra hn
      exact hno ⟨u, hu, hn⟩
    refine hK6 ⟨insert w Q, ?_, ?_⟩
    · rw [card_insert_of_notMem hwQ, hQc]
    · intro u hu v hv huv
      rcases mem_insert.mp hu with hu | hu
      · rcases mem_insert.mp hv with hv | hv
        · exact absurd (hu.trans hv.symm) huv
        · rw [hu, pair_comm]
          exact hall v hv
      · rcases mem_insert.mp hv with hv | hv
        · rw [hv]
          exact hall u hu
        · exact hQ u hu v hv huv
  obtain ⟨a₀, ha₀, ha₀w⟩ := hex
  have hopt := b2_optsStar hM hQc hQ hQr hS ha₀ ha₀w
  have hG := b2_inter_cardStar hM hQc hQ hQr ha₀
  have h4 := card_le_card hLsub
  rw [hLcard] at h4
  have hDw : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card = 3 := by omega
  have hL3 : (Q.filter fun u => hdeg E u = 5).card = 3 := by omega
  have hw6' : hdeg E w = 6 := by
    show (E.filter fun e => w ∈ e).card = 6
    omega
  have hMeq := eq_of_subset_of_card_le hLsub (by
    rw [hLcard]
    omega)
  obtain ⟨u₀, hu₀⟩ : (Q.filter fun u => hdeg E u = 5).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨hu₀Q, hu₀5⟩ := mem_filter.mp hu₀
  have hcfg : ∀ h ∈ Q, ¬ hdeg E h = 5 → CfgStar E Q w h := by
    intro h hh hh5
    refine ⟨hM, hQc, hQ, hQr, hwQ, hh, ⟨u₀, hu₀Q, (b2_lowStar hM hQc (hM.patch hQ hQr (by omega)) hQr hS hu₀Q hu₀5).2⟩,
      ?_, ⟨hwr,hw6'⟩, ⟨hQr h hh,(rem_degStar hM (hQr h hh)).resolve_left hh5⟩, hDw⟩
    intro g hg hgQ hwg
    have hhg := mem_of_inter_eq hgQ
    have hgM : g ∈ (E.filter fun e => w ∈ e).filter fun e => ¬ Disjoint e Q :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hg, hwg⟩, not_disjoint_iff.mpr ⟨h, hhg, hh⟩⟩
    rw [← hMeq] at hgM
    obtain ⟨u', hu', hgeq⟩ := mem_image.mp hgM
    obtain ⟨-, hu'5⟩ := mem_filter.mp hu'
    rw [← hgeq, mem_insert, mem_singleton] at hhg
    rcases hhg with h1 | h1
    · exact hh5 (h1 ▸ hu'5)
    · exact hwQ (h1 ▸ hh)
  have hHc : (Q.filter fun u => ¬ hdeg E u = 5).card = 2 := by
    have := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 5)
    omega
  obtain ⟨a, b, hab, hH⟩ := card_eq_two.mp hHc
  have haH : a ∈ Q.filter fun u => ¬ hdeg E u = 5 := by
    rw [hH]
    simp
  have hbH : b ∈ Q.filter fun u => ¬ hdeg E u = 5 := by
    rw [hH]
    simp
  obtain ⟨haQ, ha5⟩ := mem_filter.mp haH
  obtain ⟨hbQ, hb5⟩ := mem_filter.mp hbH
  exact ⟨hwr, hw6', a, b, hab, (rem_degStar hM (hQr a haQ)).resolve_left ha5,
    (rem_degStar hM (hQr b hbQ)).resolve_left hb5, hcfg a haQ ha5, hcfg b hbQ hb5⟩

variable {Q : Finset V} {w a : V}

theorem b2_J_disjStar (cfg : CfgStar E Q w a) {g : Finset V} (hg : g ∈ b2_J E Q w a) :
    Disjoint g Q := by
  rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
  · exact h.2
  · rw [disjoint_left]
    intro x hx hxQ
    rw [hge] at hx
    rcases mem_insert.mp hx with hx | hx
    · exact cfg.hwQ (hx ▸ hxQ)
    · have hmem : x ∈ e ∩ Q := mem_inter.mpr ⟨(mem_erase.mp hx).2, hxQ⟩
      rw [heQ, mem_singleton] at hmem
      exact (mem_erase.mp hx).1 hmem

theorem b2_J_wfStar (cfg : CfgStar E Q w a) : WF (b2_J E Q w a) := by
  intro g hg
  rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
  · exact cfg.hM.wf g h.1
  · have hwe := cfg.high e he heQ
    rw [hge, card_insert_of_notMem (fun h => hwe (mem_erase.mp h).2),
      card_erase_of_mem (mem_of_inter_eq heQ)]
    have := cfg.hM.wf e he
    omega

theorem b2_liftStar (cfg : CfgStar E Q w a) {X : Finset V} (hwX : w ∉ X) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ g ∈ b2_J E Q w a, Disjoint g X → ∃ x ∈ g, ∃ y ∈ g, c x ≠ c y) :
    HCol (E.filter fun e => Disjoint e X) 5 := by
  refine clique_extendStar cfg.hM cfg.hQc (cfg.hM.patch cfg.hQ cfg.hQr (by rw [cfg.hQc]; decide)) cfg.hQr (filter_subset _ _) hc1 ?_ ?_
  · intro e he hd
    obtain ⟨heE, heX⟩ := mem_filter.mp he
    exact hc2 e (b2_mem_J.mpr (Or.inl ⟨heE, hd⟩)) heX
  · rintro ⟨d, -, hall⟩
    obtain ⟨u, hu, hlow⟩ := cfg.low
    obtain ⟨e, he, heQ, hcol⟩ := hall u hu
    have heq := hlow e (mem_filter.mp he).1 heQ
    have hwu : w ≠ u := fun h => cfg.hwQ (h ▸ hu)
    have hcw : c w = d := hcol w (by rw [heq]; simp) hwu
    obtain ⟨g, hg, hgQ, hgcol⟩ := hall a cfg.haQ
    obtain ⟨hgE, hgX⟩ := mem_filter.mp hg
    have hJ : insert w (g.erase a) ∈ b2_J E Q w a :=
      b2_mem_J.mpr (Or.inr ⟨g, hgE, hgQ, rfl⟩)
    have hdis : Disjoint (insert w (g.erase a)) X := by
      rw [disjoint_left]
      intro x hx hxX
      rcases mem_insert.mp hx with hx | hx
      · exact hwX (hx ▸ hxX)
      · exact disjoint_left.mp hgX (mem_erase.mp hx).2 hxX
    obtain ⟨x, hx, y, hy, hxy⟩ := hc2 _ hJ hdis
    have hall' : ∀ p ∈ insert w (g.erase a), c p = d := by
      intro p hp
      rcases mem_insert.mp hp with hp | hp
      · rw [hp]
        exact hcw
      · exact hgcol p (mem_erase.mp hp).2 (mem_erase.mp hp).1
    exact hxy ((hall' x hx).trans (hall' y hy).symm)

theorem b2_J_ncolStar (cfg : CfgStar E Q w a) : ¬ HCol (b2_J E Q w a) 5 := by
  rintro ⟨c, hc1, hc2⟩
  have h := b2_liftStar cfg (X := ∅) (notMem_empty w) hc1 (fun g hg _ => hc2 g hg)
  refine cfg.hM.ncol (h.mono ?_)
  intro e he
  exact mem_filter.mpr ⟨he, disjoint_empty_right e⟩

theorem b2_J_remStar (cfg : CfgStar E Q w a) {v : V} (hv : v ≠ w)
    (hr : Rem (b2_J E Q w a) 5 v) : Rem E 5 v := by
  obtain ⟨c, hc1, hc2⟩ := hr
  have h := b2_liftStar cfg (X := {v}) (fun h => hv (mem_singleton.mp h).symm) hc1
    (fun g hg hd => hc2 g (mem_del.mpr ⟨hg, disjoint_singleton_right.mp hd⟩))
  show HCol (del E v) 5
  refine h.mono ?_
  intro e he
  obtain ⟨heE, hve⟩ := mem_del.mp he
  exact mem_filter.mpr ⟨heE, disjoint_singleton_right.mpr hve⟩

theorem b2_J_rem_wStar (cfg : CfgStar E Q w a) : Rem (b2_J E Q w a) 5 w := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_colStar cfg.hM cfg.hQc cfg.hQr
  refine ⟨c, hc1, fun g hg => ?_⟩
  obtain ⟨hgJ, hwg⟩ := mem_del.mp hg
  obtain ⟨hgE, hgd⟩ := b2_J_now hgJ hwg
  exact hc2 g hgE hgd

theorem b2_J_deg_wStar (cfg : CfgStar E Q w a) : hdeg (b2_J E Q w a) w = 5 := by
  have h1 : 5 ≤ ((b2_J E Q w a).filter fun e => w ∈ e).card :=
    le_hdeg_of_rem (b2_J_wfStar cfg) (b2_J_ncolStar cfg) (b2_J_rem_wStar cfg)
  have hsub : ((b2_J E Q w a).filter fun e => w ∈ e) ⊆
      ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q) ∪
        (E.filter fun e => e ∩ Q = {a}).image fun e => insert w (e.erase a) := by
    intro g hg
    obtain ⟨hgJ, hwg⟩ := mem_filter.mp hg
    rcases b2_mem_J.mp hgJ with h | ⟨e, he, heQ, hge⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h.1, hwg⟩, h.2⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heQ⟩, hge.symm⟩)
  have h2 := card_le_card hsub
  have h3 := card_union_le ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q)
    ((E.filter fun e => e ∩ Q = {a}).image fun e => insert w (e.erase a))
  have h4 : ((E.filter fun e => e ∩ Q = {a}).image fun e => insert w (e.erase a)).card ≤
      (E.filter fun e => e ∩ Q = {a}).card := card_image_le
  have h5 := b2_inter_cardStar cfg.hM cfg.hQc cfg.hQ cfg.hQr cfg.haQ
  have h6 := cfg.Dw3
  show ((b2_J E Q w a).filter fun e => w ∈ e).card = 5
  omega

theorem b2_J_deg_leStar (cfg : CfgStar E Q w a) {v : V} (hv : v ≠ w) :
    hdeg (b2_J E Q w a) v ≤ hdeg E v := by
  have hsub : ((b2_J E Q w a).filter fun e => v ∈ e) ⊆
      ((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e) ∪
        ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).image
          fun e => insert w (e.erase a) := by
    intro g hg
    obtain ⟨hgJ, hvg⟩ := mem_filter.mp hg
    rcases b2_mem_J.mp hgJ with h | ⟨e, he, heQ, hge⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr h, hvg⟩)
    · refine mem_union_right _ (mem_image.mpr
        ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, heQ⟩, ?_⟩, hge.symm⟩)
      rw [hge] at hvg
      exact (mem_erase.mp ((mem_insert.mp hvg).resolve_left hv)).2
  have h2 := card_le_card hsub
  have h3 := card_union_le ((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e)
    (((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).image
      fun e => insert w (e.erase a))
  have h4 : (((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).image
      fun e => insert w (e.erase a)).card ≤
      ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).card := card_image_le
  have hdisj : Disjoint ((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e)
      ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e) := by
    rw [disjoint_left]
    intro e h1 h2
    have hd := (mem_filter.mp (mem_filter.mp h1).1).2
    have hQa := (mem_filter.mp (mem_filter.mp h2).1).2
    exact disjoint_left.mp hd (mem_of_inter_eq hQa) cfg.haQ
  have h5 : (((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e) ∪
      ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e)).card ≤
      (E.filter fun e => v ∈ e).card := by
    apply card_le_card
    intro e he
    rcases mem_union.mp he with h | h
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
  rw [card_union_of_disjoint hdisj] at h5
  show ((b2_J E Q w a).filter fun e => v ∈ e).card ≤ (E.filter fun e => v ∈ e).card
  omega

theorem b2_sourceStar (cfg : CfgStar E Q w a) {k : V} (hkw : k ≠ w)
    (ed : ({w,k} : Finset V) ∈ b2_J E Q w a) :
    ({w,k} : Finset V) ∈ E ∨ ({a,k} : Finset V) ∈ E := by
  rcases b2_mem_J.mp ed with h | ⟨e, he, heQ, heq⟩
  · exact Or.inl h.1
  · right
    have hwe := cfg.high e he heQ
    have hL : ({w, k} : Finset V).erase w = {k} :=
      erase_insert (fun h => hkw (mem_singleton.mp h).symm)
    have hR : (insert w (e.erase a)).erase w = e.erase a :=
      erase_insert (fun h => hwe (mem_erase.mp h).2)
    have h1 : e.erase a = {k} := by
      rw [← hR, ← heq, hL]
    have h2 : insert a (e.erase a) = e := insert_erase (mem_of_inter_eq heQ)
    rw [h1] at h2
    rw [h2]
    exact he

theorem b2_J_mhypStar (cfg : CfgStar E Q w a) : Star (b2_J E Q w a) := by
  have hw5 := b2_J_deg_wStar cfg
  have key : ∀ v, Rem (b2_J E Q w a) 5 v → hdeg (b2_J E Q w a) v = 6 →
      v ≠ w ∧ Rem E 5 v ∧ hdeg E v = 6 := by
    intro v hr h6
    have hvw : v ≠ w := by
      intro h
      rw [h] at h6
      omega
    have hrE := b2_J_remStar cfg hvw hr
    have h1 := b2_J_deg_leStar cfg hvw
    have h2 := cfg.hM.deg6 v hrE
    exact ⟨hvw, hrE, by omega⟩
  refine ⟨⟨b2_J_wfStar cfg, b2_J_ncolStar cfg, ⟨w, b2_J_rem_wStar cfg⟩, ?_⟩, ?_⟩
  · intro v hr
    by_cases hvw : v = w
    · rw [hvw, hw5]
      norm_num
    · have h1 := b2_J_deg_leStar cfg hvw
      have h2 := cfg.hM.deg6 v (b2_J_remStar cfg hvw hr)
      omega
  · let J := b2_J E Q w a
    have hi (x : V) (h : High J x) : High E x := (key x h.1 h.2).2
    have nw (x : V) (h : High J x) : x ≠ w := (key x h.1 h.2).1
    have old (x y : V) (h : High J x) (k : High J y) (e : OAdj J x y) : OAdj E x y :=
      ⟨e.1,b2_J_pair e.2 (nw _ h) (nw _ k)⟩
    exact fun {x y} => cfg.hM.transfer hi old (x := x) (y := y)

theorem b2_J_vertsStar (cfg : CfgStar E Q w a) :
    (verts (b2_J E Q w a)).card < (verts E).card := by
  have haV : a ∈ verts E := by
    apply hdeg_pos_iff.mp
    have := le_hdeg_of_rem cfg.hM.wf cfg.hM.ncol (cfg.hQr a cfg.haQ)
    omega
  have hwV : w ∈ verts E := by
    obtain ⟨g, hg⟩ : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).Nonempty := by
      rw [← card_pos, cfg.Dw3]
      norm_num
    obtain ⟨hg1, -⟩ := mem_filter.mp hg
    exact mem_verts.mpr ⟨g, (mem_filter.mp hg1).1, (mem_filter.mp hg1).2⟩
  have hsub : verts (b2_J E Q w a) ⊆ (verts E).erase a := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := mem_verts.mp hx
    refine mem_erase.mpr
      ⟨fun h : x = a => disjoint_left.mp (b2_J_disjStar cfg hg) hxg (h ▸ cfg.haQ), ?_⟩
    rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
    · exact mem_verts.mpr ⟨g, h.1, hxg⟩
    · rw [hge] at hxg
      rcases mem_insert.mp hxg with hxw | hxe
      · rw [hxw]
        exact hwV
      · exact mem_verts.mpr ⟨e, he, (mem_erase.mp hxe).2⟩
  exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem haV)

theorem b2_reduceStar (cfg : CfgStar E Q w a) (hK6 : ¬ HasK6 E) (IH : Induct E) :
    ∃ K : Finset V, K.card = 5 ∧ OClique E K ∧ (∀ k ∈ K, Rem E 5 k ∧ k ∉ Q ∧ k ≠ w) ∧
      (∀ y, y ∉ Q → ({w, y} : Finset V) ∈ E → y ∈ K) ∧
      ((K.filter fun y => ({w,y} : Finset V) ∈ E).card = 3) ∧
      ∀ k ∈ K, ({w, k} : Finset V) ∈ E ∨ ({a, k} : Finset V) ∈ E := by
  obtain ⟨K, hKc, hK⟩ := IH _ (b2_J_vertsStar cfg) (b2_J_mhypStar cfg)
  have hwK : w ∈ K := by
    by_contra hwK
    exact hK6 ⟨K, hKc, fun u hu v hv huv => b2_J_pair (hK u hu v hv huv)
      (fun h : u = w => hwK (h ▸ hu)) (fun h : v = w => hwK (h ▸ hv))⟩
  have hK'c : (K.erase w).card = 5 := by
    rw [card_erase_of_mem hwK, hKc]
  have hwK' : w ∉ K.erase w := notMem_erase w K
  have hstar : ∀ k ∈ K.erase w, ({w, k} : Finset V) ∈ b2_J E Q w a := fun k hk =>
    hK w hwK k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
  have hall : ∀ g ∈ b2_J E Q w a, w ∈ g → ∃ k ∈ K.erase w, g = {w, k} := fun g hg hwg =>
    b2_star_eq hwK' hstar (by rw [b2_J_deg_wStar cfg, hK'c]) hg hwg
  have hDw : ∀ g ∈ (E.filter fun e => w ∈ e).filter fun e => Disjoint e Q,
      ∃ k ∈ K.erase w, g = {w, k} := by
    intro g hg
    obtain ⟨hg1, hgd⟩ := mem_filter.mp hg
    obtain ⟨hgE, hwg⟩ := mem_filter.mp hg1
    exact hall g (b2_mem_J.mpr (Or.inl ⟨hgE, hgd⟩)) hwg
  let Y := (K.erase w).filter fun y => ({w,y} : Finset V) ∈ E
  have hY : (Y.image fun k => ({w,k} : Finset V)) =
      (E.filter fun e => w ∈ e).filter fun e => Disjoint e Q := by
    ext g
    constructor
    · intro hg
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
      obtain ⟨hk,ed⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ed,by simp⟩,b2_J_disjStar cfg (hstar k hk)⟩
    · intro hg
      obtain ⟨k,hk,e⟩ := hDw g hg
      subst g
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,(mem_filter.mp (mem_filter.mp hg).1).1⟩,rfl⟩
  have wy : w ∉ Y := fun h => hwK' (mem_filter.mp h).1
  have eq := congrArg card hY
  rw [b2_star_card wy,cfg.Dw3] at eq
  refine ⟨K.erase w, hK'c, ?_, ?_, ?_, eq, ?_⟩
  · intro u hu v hv huv
    exact b2_J_pair (hK u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv) (mem_erase.mp hu).1
      (mem_erase.mp hv).1
  · intro k hk
    have hkw := (mem_erase.mp hk).1
    refine ⟨b2_J_remStar cfg hkw (rem_of_edge (b2_J_wfStar cfg) (b2_J_ncolStar cfg) (b2_J_rem_wStar cfg)
      (b2_J_deg_wStar cfg).le (hstar k hk) (by simp) (by simp) hkw), ?_, hkw⟩
    intro hkQ
    exact disjoint_left.mp (b2_J_disjStar cfg (hstar k hk)) (by simp) hkQ
  · intro y hyQ hy
    have hd : Disjoint ({w, y} : Finset V) Q := by
      rw [disjoint_left]
      intro x hx hxQ
      rw [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx
      · exact cfg.hwQ (hx ▸ hxQ)
      · exact hyQ (hx ▸ hxQ)
    obtain ⟨k, hk, hkeq⟩ := hDw _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hy, by simp⟩, hd⟩)
    have hyw : y ≠ w := by
      intro h
      have h2 := cfg.hM.wf _ hy
      rw [h] at h2
      simp at h2
    rw [b2_pair_inj hyw hkeq]
    exact hk
  · exact fun k hk => b2_sourceStar cfg (mem_erase.mp hk).1 (hstar k hk)

theorem tails_single_falseStar (hM : Star E) (hK6 : ¬ HasK6 E) (IH : Induct E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V}
    (hS : tails E Q = {w}) : False := by
  obtain ⟨-, -, a, b, hab, ha6, hb6, cfga, cfgb⟩ := b2_partAStar hM hK6 hQc hQ hQr hS
  obtain ⟨K₁, hK₁c, hK₁, hK₁r, -, s, hK₁a⟩ := b2_reduceStar cfga hK6 IH
  obtain ⟨K₂, hK₂c, hK₂, hK₂r, hK₂Y, t, hK₂b⟩ := b2_reduceStar cfgb hK6 IH
  obtain ⟨y₁,y₂,y₃,m,n,o,u,v,r⟩ := two_lt_card_iff.mp (show
    2 < (K₁.filter fun y => ({w,y} : Finset V) ∈ E).card by omega)
  simp only [mem_filter] at m n o
  have hy : ∃ y ∈ K₁, ({w, y} : Finset V) ∈ E ∧ hdeg E y = 5 := by
    by_contra h
    have hh (i) (l : i ∈ K₁ ∧ ({w,i} : Finset V) ∈ E) : High E i ∧ OAdj E w i :=
      ⟨⟨(hK₁r i l.1).1,(rem_degStar hM (hK₁r i l.1).1).resolve_left
       (fun f => h ⟨i,l.1,l.2,f⟩)⟩,(hK₁r i l.1).2.2.symm,l.2⟩
    exact hM.tri (hh _ m).1 (hh _ n).1 (hh _ o).1 ⟨u,hK₁ _ m.1 _ n.1 u⟩
      ⟨v,hK₁ _ m.1 _ o.1 v⟩ ⟨r,hK₁ _ n.1 _ o.1 r⟩
  have haQ := cfga.haQ
  have hbQ := cfgb.haQ
  obtain ⟨y, hy, hwy, hy5⟩ := hy
  have hyQ := (hK₁r y hy).2.1
  have hyw := (hK₁r y hy).2.2
  have hyK₂ : y ∈ K₂ := hK₂Y y hyQ hwy
  have high (z : V) (hz : z ∈ K₂) (hwz : ({w,z} : Finset V) ∉ E) :
      High E z ∧ OAdj E z a ∧ OAdj E z b := by
    have hzy : z ≠ y := by
      intro h
      rw [h] at hwz
      exact hwz hwy
    have hyz : ({y, z} : Finset V) ∈ E := hK₂ y hyK₂ z hz hzy.symm

    have hSy : y ∉ insert w (K₁.erase y) := by
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨hyw, fun h => h.1 rfl⟩
    have hSE : ∀ k ∈ insert w (K₁.erase y), ({y, k} : Finset V) ∈ E := by
      intro k hk
      rcases mem_insert.mp hk with hk | hk
      · rw [hk, pair_comm]
        exact hwy
      · exact hK₁ y hy k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
    have hSc : (insert w (K₁.erase y)).card = 5 := by
      have h1 : w ∉ K₁.erase y := fun h => (hK₁r w (mem_erase.mp h).2).2.2 rfl
      have h2 := card_insert_of_notMem h1
      have h3 := card_erase_of_mem hy
      omega
    obtain ⟨k, hk, hkeq⟩ := b2_star_eq hSy hSE (by rw [hSc, hy5]) hyz (by simp)
    have hzk : z = k := b2_pair_inj hzy hkeq
    have hzK₁ : z ∈ K₁ := by
      rw [← hzk] at hk
      rcases mem_insert.mp hk with h | h
      · exact absurd h (hK₂r z hz).2.2
      · exact (mem_erase.mp h).2
    have hzQ := (hK₂r z hz).2.1
    have haz : ({a, z} : Finset V) ∈ E := (hK₁a z hzK₁).resolve_left hwz
    have hbz : ({b, z} : Finset V) ∈ E := (hK₂b z hz).resolve_left hwz
    have hza : z ≠ a := fun h => hzQ (h ▸ haQ)
    have hzb : z ≠ b := fun h => hzQ (h ▸ hbQ)
    have hza' : ({z, a} : Finset V) ∈ E := by
      rw [pair_comm]
      exact haz
    have hzb' : ({z, b} : Finset V) ∈ E := by
      rw [pair_comm]
      exact hbz

    have hS'z : z ∉ insert a (insert b (K₁.erase z)) := by
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨hza, hzb, fun h => h.1 rfl⟩
    have hS'E : ∀ k ∈ insert a (insert b (K₁.erase z)), ({z, k} : Finset V) ∈ E := by
      intro k hk
      rcases mem_insert.mp hk with hk | hk
      · rw [hk]
        exact hza'
      · rcases mem_insert.mp hk with hk | hk
        · rw [hk]
          exact hzb'
        · exact hK₁ z hzK₁ k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
    have hS'c : (insert a (insert b (K₁.erase z))).card = 6 := by
      have h1 : b ∉ K₁.erase z := fun h => (hK₁r b (mem_erase.mp h).2).2.1 hbQ
      have h2 : a ∉ insert b (K₁.erase z) := by
        intro h
        rcases mem_insert.mp h with h | h
        · exact hab h
        · exact (hK₁r a (mem_erase.mp h).2).2.1 haQ
      have h3 := card_insert_of_notMem h2
      have h4 := card_insert_of_notMem h1
      have h5 := card_erase_of_mem hzK₁
      omega
    have h6 := b2_star_le hS'z hS'E
    have h6' := hM.deg6 z (hK₂r z hz).1
    have hz6 : hdeg E z = 6 := by omega
    exact ⟨⟨(hK₂r z hz).1,hz6⟩,⟨hza,hza'⟩,hzb,hzb'⟩
  have sum := card_filter_add_card_filter_not (s := K₂) (fun y => ({w,y} : Finset V) ∈ E)
  obtain ⟨z,hz,q,hq,ne⟩ := one_lt_card.mp (show
    1 < (K₂.filter fun y => ({w,y} : Finset V) ∉ E).card by omega)
  simp only [mem_filter] at hz hq
  obtain ⟨zh,za,zb⟩ := high _ hz.1 hz.2
  exact hM.tri zh ⟨hQr _ haQ,ha6⟩ ⟨hQr _ hbQ,hb6⟩ za zb ⟨hab,hQ _ haQ _ hbQ hab⟩

theorem singletonStar (hM : Star E) (hK6 : ¬ HasK6 E) (IH : Induct E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : Patch E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
    ∃ w, tails E Q = {w} := by
  apply card_eq_one.mp
  have p := tails_card_le_oneStar hM hK6 IH hQc hQ hQr
  have q := card_pos.mpr (tails_nonemptyStar hM hQc hQ hQr)
  omega

theorem no_fiveStar (hM : Star E) (hK6 : ¬ HasK6 E) (IH : Induct E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) : False := by
  obtain ⟨_,eq⟩ := singletonStar hM hK6 IH hQc (hM.patch hQ hQr (by omega)) hQr
  exact tails_single_falseStar hM hK6 IH hQc hQ hQr eq
theorem fillStar (hM : Star E) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E)
    {Q P : Finset V} (sz : Q.card = 3) (dj : Disjoint Q P)
    (adj : ∀ u ∈ Q, ∀ v ∈ Q ∪ P, u ≠ v → ({u,v} : Finset V) ∈ E)
    (rem : ∀ u ∈ Q, Rem E 5 u) (low : ∃ u ∈ Q, hdeg E u = 5)
    {c : V → ℕ} (hc1 : ∀ v, c v < 5) (rep : (P.image c).card < P.card)
    (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    HCol E₁ 5 := by
  have bound (u) (hu : u ∈ Q) : 8 ≤ (range 5 \ blockedAt E₁ Q c u).card + hdeg E u := by
    have sub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd => mem_range.mpr (mem_blockedAt.mp hd).1
    have l := card_sdiff_add_card_eq_card sub
    rw [card_range] at l
    have h : blockedAt E₁ Q c u ⊆ P.image c ∪ ((qrest E (Q ∪ P) u).image fun e => c (pick u e)) := by
      intro d hd
      obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
      by_cases t : Disjoint e P
      · apply mem_union_right
        obtain ⟨hp1,hp2⟩ := pick_spec (hM.wf _ (h₁ he)) (mem_of_inter_eq heQ)
        refine mem_image.mpr ⟨e,mem_qrest_of_inter (h₁ he) ?_,hall _ hp1 hp2⟩
        rw [inter_union_distrib_left,heQ,disjoint_iff_inter_eq_empty.mp t,union_empty]
      · obtain ⟨v,m,n⟩ := not_disjoint_iff.mp t
        exact mem_union_left _ (mem_image.mpr ⟨v,n,hall v m (fun e => disjoint_left.mp dj hu (e ▸ n))⟩)
    have a := (card_le_card h).trans (card_union_le _ _)
    have b := card_image_le (s := qrest E (Q ∪ P) u) (f := fun e => c (pick u e))
    have d := rest_card (mem_union_left P hu) (adj u hu)
    rw [card_union_of_disjoint dj] at d
    omega
  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := by
    intro K hK
    have hle := card_le_card hK
    have one (u) (hu : u ∈ K) := (bound _ (hK hu)).trans (Nat.add_le_add_right
      (card_le_card (subset_biUnion_of_mem (fun u => range 5 \ blockedAt E₁ Q c u) hu)) _)
    by_cases e : Q.card ≤ K.card
    · obtain ⟨u,m,n⟩ := low
      have := one u (by rw [eq_of_subset_of_card_le hK e]; exact m)
      omega
    rcases K.eq_empty_or_nonempty with rfl|⟨u,hu⟩
    · simp
    have := one _ hu
    have := hM.deg6 _ (rem u (hK hu))
    omega
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ u ∈ Q, γ u < 5 ∧ γ u ∉ blockedAt E₁ Q c u := by
    intro u hu
    have := hγ1 u hu
    simp only [mem_sdiff, mem_range] at this
    exact this
  refine ⟨fun v => if v ∈ Q then γ v else c v, fun v => ?_, fun e he => ?_⟩
  · by_cases hv : v ∈ Q
    · simp only [hv, ite_true]
      exact (hγ v hv).1
    · simp only [hv, ite_false]
      exact hc1 v
  · by_cases hd : Disjoint e Q
    · obtain ⟨a, ha, b, hb, hab⟩ := hc2 e he hd
      refine ⟨a, ha, b, hb, ?_⟩
      have haQ : a ∉ Q := fun h => disjoint_left.mp hd ha h
      have hbQ : b ∉ Q := fun h => disjoint_left.mp hd hb h
      simp only [haQ, hbQ, ite_false]
      exact hab
    · obtain ⟨u, hue, huQ⟩ := not_disjoint_iff.mp hd
      by_cases h2 : ∃ u' ∈ e, u' ∈ Q ∧ u' ≠ u
      ·
        obtain ⟨u', hu'e, hu'Q, hne⟩ := h2
        refine ⟨u', hu'e, u, hue, ?_⟩
        simp only [hu'Q, huQ, ite_true]
        exact fun h => hne (hγ2 (mem_coe.mpr hu'Q) (mem_coe.mpr huQ) h)
      ·
        have h2' : ∀ x ∈ e, x ∈ Q → x = u := by
          intro x hx hxQ
          by_contra hxu
          exact h2 ⟨x, hx, hxQ, hxu⟩
        have heQ : e ∩ Q = {u} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hx, hxQ⟩
            exact h2' x hx hxQ
          · rintro rfl
            exact ⟨hue, huQ⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) hue
        have hpQ : pick u e ∉ Q := fun h => hp2 (h2' _ hp1 h)
        by_cases hall' : ∀ s ∈ e, s ≠ u → c s = c (pick u e)
        · refine ⟨u, hue, pick u e, hp1, ?_⟩
          simp only [huQ, hpQ, ite_true, ite_false]
          intro h
          exact (hγ u huQ).2 (mem_blockedAt.mpr ⟨(hγ u huQ).1, e, he, heQ, fun s hs hsu =>
            (hall' s hs hsu).trans h.symm⟩)
        · have hex : ∃ s ∈ e, s ≠ u ∧ c s ≠ c (pick u e) := by
            by_contra hnex
            refine hall' fun s hs hsu => ?_
            by_contra hcs
            exact hnex ⟨s, hs, hsu, hcs⟩
          obtain ⟨s, hs, hsu, hcs⟩ := hex
          have hsQ : s ∉ Q := fun h => hsu (h2' s hs h)
          refine ⟨s, hs, pick u e, hp1, ?_⟩
          simp only [hsQ, hpQ, ite_false]
          exact hcs

theorem tripleStar (hM : Star E) (sz : T.card = 3) (ps : P.card = 3) (dj : Disjoint T P)
    (adj : ∀ u ∈ T, ∀ v ∈ T ∪ P, u ≠ v → ({u,v} : Finset V) ∈ E)
    (rem : ∀ u ∈ T, Rem E 5 u ∧ hdeg E u = 5) (rp : ∀ u ∈ P, Rem E 5 u)
    (ind : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ({u,v} : Finset V) ∉ E) : False := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨c,hc,ok⟩ := (rem _ ht).1
  let f (e : Finset V) := if h : (e \ P).Nonempty then h.choose else t
  let A (u) := E.filter fun e => u ∈ e ∧ Disjoint e T
  let L (u) := range 5 \ (A u).image fun e => c (f e)
  have size (u) (hu : u ∈ P) : 2 ≤ (L u).card := by
    have h := card_avoid_add_le (disjoint_right.mp dj hu) (E := E) (by
      intro l hl
      rw [pair_comm]
      exact adj l hl u (mem_union_right _ hu) (fun eq => disjoint_right.mp dj hu (eq ▸ hl)))
    have a : (A u).card ≤ 3 := by
      have := hM.deg6 _ (rp _ hu)
      unfold A
      omega
    have b := card_sdiff_add_card_inter (range 5) ((A u).image fun e => c (f e))
    rw [card_range] at b
    have d : (range 5 ∩ ((A u).image fun e => c (f e))).card ≤ (A u).card :=
      (card_le_card inter_subset_right).trans card_image_le
    unfold L
    omega
  have share : ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∃ z ∈ L a, z ∈ L b := by
    by_contra no
    have d : (P : Set V).PairwiseDisjoint L := by
      intro a ha b hb ab
      exact disjoint_left.mpr fun z hz hz' => no ⟨a,ha,b,hb,ab,z,hz,hz'⟩
    have s : P.biUnion L ⊆ range 5 := by
      intro z hz
      obtain ⟨u,_,m⟩ := mem_biUnion.mp hz
      exact (mem_sdiff.mp m).1
    have l := card_le_card s
    rw [card_biUnion d,card_range] at l
    have k := sum_le_sum size
    simp [ps] at k
    omega
  obtain ⟨a,ha,b,hb,ab,z,za,zb⟩ := share
  obtain ⟨r,hr,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < P.card by rw [card_pair ab,ps]; decide)
  obtain ⟨d,dr,dz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z} : Finset ℕ).card < (L r).card by rw [card_singleton]; exact size _ hr)
  have peq : P = {r,a,b} := by
    refine (eq_of_subset_of_card_le (insert_subset hr (insert_subset ha (singleton_subset_iff.mpr hb))) ?_).symm
    rw [card_insert_of_notMem ne, card_pair ab,ps]
  let g (i : V) := if i = r then d else if i ∈ P then z else c i
  have gr : g r = d := by simp [g]
  have ga : g a = z := by simp [g,ha,show a ≠ r from fun e => ne (by rw [← e]; simp)]
  have gb : g b = z := by simp [g,hb,show b ≠ r from fun e => ne (by rw [← e]; simp)]
  have out (u) (hu : u ∉ P) : g u = c u := by
    simp [g,hu,show u ≠ r from fun e => hu (e ▸ hr)]
  have inside (u) (hu : u ∈ P) : g u ∈ L u := by
    rw [peq,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · rwa [gr]
    · rwa [ga]
    · rwa [gb]
  apply hM.ncol
  refine fillStar hM Subset.rfl sz dj adj (fun u m => (rem u m).1) ⟨t,ht,(rem t ht).2⟩
    (c := g) ?_ ?_ ?_
  · intro u
    by_cases m : u ∈ P
    · exact mem_range.mp (mem_sdiff.mp (inside u m)).1
    rw [out u m]
    exact hc u
  · have s : P.image g ⊆ {d,z} := by
      intro i hi
      obtain ⟨u,m,rfl⟩ := mem_image.mp hi
      rw [peq,mem_insert,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl <;> simp [gr,ga,gb]
    exact lt_of_le_of_lt ((card_le_card s).trans card_le_two) (by omega)
  intro e he hd
  by_cases n : Disjoint e P
  · obtain ⟨i,im,j,jm,ij⟩ := ok e (mem_del.mpr ⟨he,fun m => disjoint_left.mp hd m ht⟩)
    exact ⟨i,im,j,jm,by rwa [out i (disjoint_left.mp n im),out j (disjoint_left.mp n jm)]⟩
  obtain ⟨u,ue,up⟩ := not_disjoint_iff.mp n
  by_cases n : (e \ P).Nonempty
  · have m : f e ∈ e \ P := by simp only [f,dite_eq_left n]; exact n.choose_spec
    refine ⟨u,ue,f e,(mem_sdiff.mp m).1,?_⟩
    rw [out _ (mem_sdiff.mp m).2]
    exact fun eq => (mem_sdiff.mp (inside u up)).2
      (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,ue,hd⟩,eq.symm⟩)
  have s : e ⊆ P := fun i m => by
    by_contra l
    exact n ⟨i,mem_sdiff.mpr ⟨m,l⟩⟩
  have k := hM.wf _ he
  by_cases v : e.card = 2
  · obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp v
    exact False.elim <| ind i (s (by simp)) j (s (by simp)) ij he
  have eq := eq_of_subset_of_card_le s (by omega)
  subst e
  exact ⟨r,hr,a,ha,by rw [gr,ga]; exact fun e => dz (mem_singleton.mpr e)⟩

theorem no_pairStar (hM : Star E) (nk : ¬ HasK6 E) (ih : Induct E) (sz : T.card = 3)
    (cl : OClique E T) (r : ∀ u ∈ T, Rem E 5 u)
    (rx : Rem E 5 x) (ry : Rem E 5 y)
    (ex : ∀ u ∈ T, OAdj E u x) (ey : ∀ u ∈ T, OAdj E u y) (xy : OAdj E x y) : False := by
  have nx : x ∉ T := fun m => (ex _ m).1 rfl
  have ny : y ∉ T := fun m => (ey _ m).1 rfl
  apply no_fiveStar hM nk ih (Q := insert x (insert y T))
  · rw [card_insert_of_notMem (by simp [nx,xy.1]),card_insert_of_notMem ny,sz]
  · intro u hu v hv ne
    simp only [mem_insert] at hu hv
    rcases hu with rfl|rfl|hu <;> rcases hv with rfl|rfl|hv
    · exact False.elim (ne rfl)
    · exact xy.2
    · exact (ex _ hv).symm.2
    · exact xy.symm.2
    · exact False.elim (ne rfl)
    · exact (ey _ hv).symm.2
    · exact (ex _ hu).2
    · exact (ey _ hu).2
    · exact cl u hu v hv ne
  · intro u hu
    simp only [mem_insert] at hu
    rcases hu with rfl|rfl|hu
    · exact rx
    · exact ry
    · exact r _ hu

structure Spur (E : Finset (Finset V)) (T : Finset V) (x y : V) : Prop where
  M : Star E
  nk : ¬ HasK6 E
  ih : Induct E
  sz : T.card = 3
  cl : OClique E T
  rem : ∀ u ∈ T, Rem E 5 u
  hx : High E x
  hy : High E y
  ex : ∀ u ∈ T, OAdj E u x
  ey : ∀ u ∈ T, OAdj E u y
  ne : x ≠ y

theorem Spur.nx (f : Spur E T x y) : x ∉ T := fun m => (f.ex _ m).1 rfl
theorem Spur.ny (f : Spur E T x y) : y ∉ T := fun m => (f.ey _ m).1 rfl
theorem Spur.miss (f : Spur E T x y) : ({x,y} : Finset V) ∉ E := fun ed =>
  no_pairStar f.M f.nk f.ih f.sz f.cl f.rem f.hx.1 f.hy.1 f.ex f.ey ⟨f.ne,ed⟩

theorem Spur.low (f : Spur E T x y) : ∃ u ∈ T, hdeg E u = 5 := by
  by_contra h
  obtain ⟨a,b,c,ma,mb,mc,ab,ac,bc⟩ := two_lt_card_iff.mp (show 2 < T.card by rw [f.sz]; decide)
  have hh (u) (m : u ∈ T) : High E u := ⟨f.rem _ m,(rem_degStar f.M (f.rem _ m)).resolve_left
    (fun d => h ⟨u,m,d⟩)⟩
  exact f.M.tri (hh _ ma) (hh _ mb) (hh _ mc)
    ⟨ab,f.cl _ ma _ mb ab⟩ ⟨ac,f.cl _ ma _ mc ac⟩ ⟨bc,f.cl _ mb _ mc bc⟩

theorem Spur.high (f : Spur E T x y) : ∃ h ∈ T, High E h := by
  by_contra none
  have lo (u) (m : u ∈ T) : hdeg E u = 5 :=
    (rem_degStar f.M (f.rem _ m)).resolve_right fun l => none ⟨u,m,f.rem _ m,l⟩
  let Q := insert x (insert y T)
  have sz : Q.card = 5 := by
    unfold Q
    rw [card_insert_of_notMem (by simp [f.nx,f.ne]),card_insert_of_notMem f.ny,f.sz]
  have rt (u) (m : u ∈ T) : u ∈ Q := mem_insert_of_mem (mem_insert_of_mem m)
  have rem (u) (m : u ∈ Q) : Rem E 5 u := by
    simp only [Q,mem_insert] at m
    rcases m with rfl|rfl|m
    · exact f.hx.1
    · exact f.hy.1
    · exact f.rem _ m
  have p : Patch E Q := by
    constructor
    · refine (card_le_card (t := {x,y}) ?_).trans card_le_two
      intro u m
      simp only [mem_filter,Q,mem_insert] at m
      rcases m with ⟨rfl|rfl|m,d⟩
      · simp
      · simp
      · have := lo _ m
        omega
    · intro u m l v n ne
      have t : u ∈ T := by
        simp only [Q,mem_insert] at m
        rcases m with rfl|rfl|m
        · have := f.hx.2
          omega
        · have := f.hy.2
          omega
        exact m
      simp only [Q,mem_insert] at n
      rcases n with rfl|rfl|n
      · exact (f.ex _ t).2
      · exact (f.ey _ t).2
      exact f.cl _ t _ n ne
  obtain ⟨w,e⟩ := singletonStar f.M f.nk f.ih sz p rem
  have wt : w ∈ tails E Q := by rw [e]; simp
  have wn := tails_notMem wt
  have wr := tails_remStar f.M rem wt
  have we (u) (m : u ∈ T) : OAdj E u w :=
    ⟨fun eq => wn (eq ▸ rt u m),(b2_lowStar f.M sz p rem e (rt u m) (lo u m)).1⟩
  let P := insert w ({x,y} : Finset V)
  have wn' : w ∉ ({x,y} : Finset V) := by
    simp only [Q,mem_insert,not_or] at wn
    simp [wn.1,wn.2.1]
  have info (v) (n : v ∈ P) : Rem E 5 v ∧ ∀ u ∈ T, OAdj E u v := by
    simp only [P,mem_insert,mem_singleton] at n
    rcases n with rfl|rfl|rfl
    · exact ⟨wr,we⟩
    · exact ⟨f.hx.1,f.ex⟩
    exact ⟨f.hy.1,f.ey⟩
  apply tripleStar f.M f.sz (P := P) (by unfold P; rw [card_insert_of_notMem wn',card_pair f.ne])
    _ _ (fun u m => ⟨f.rem _ m,lo _ m⟩) (fun v n => (info _ n).1)
  · intro u m v n uv ed
    exact no_pairStar f.M f.nk f.ih f.sz f.cl f.rem (info _ m).1 (info _ n).1
      (info _ m).2 (info _ n).2 ⟨uv,ed⟩
  · exact disjoint_left.mpr fun u m n => ((info _ n).2 u m).1 rfl
  · intro u m v n uv
    rcases mem_union.mp n with a|a
    · exact f.cl _ m _ a uv
    exact ((info _ a).2 _ m).2

theorem Spur.valid (f : Spur E T x y) : WF (ident E T x y) := by
  intro g hg
  obtain ⟨e,he,_,rfl⟩ := mem_ident.mp hg
  by_cases d : x ∈ e ∧ y ∈ e
  · by_contra! s
    have t : e ⊆ {x,y} := by
      intro u hu
      by_cases m : u = y
      · simp [m]
      have l : u ∈ sig x y e := by
        rw [sig_of_mem d.2]
        exact mem_insert_of_mem (mem_erase.mpr ⟨m,hu⟩)
      exact mem_insert.mpr (Or.inl (card_le_one.mp (by omega : (sig x y e).card ≤ 1)
        _ l _ (p_mem_sig.mpr (Or.inl d.1))))
    have eq := eq_of_subset_of_card_le t (by rw [card_pair f.ne]; exact f.M.wf e he)
    exact f.miss (eq ▸ he)
  rw [card_sig d]
  exact f.M.wf e he

theorem Spur.lift (f : Spur E T x y) {F : Finset (Finset V)} (sub : F ⊆ E) {g : V → ℕ} (lt : ∀ v, g v < 5)
    (ok : ∀ e ∈ F, Disjoint e T → ∃ u ∈ sig x y e, ∃ v ∈ sig x y e, g u ≠ g v) :
    HCol F 5 := by
  let d (i) := if i = y then g x else g i
  refine fillStar f.M sub f.sz (P := {x,y}) ?_ ?_ f.rem f.low (c := d) ?_ ?_ ?_
  · exact disjoint_right.mpr fun u m => by
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl | rfl
      · exact f.nx
      exact f.ny
  · intro u m v n ne
    simp only [mem_union,mem_insert,mem_singleton] at n
    rcases n with n|rfl|rfl
    · exact f.cl _ m _ n ne
    · exact (f.ex _ m).2
    exact (f.ey _ m).2
  · intro i
    unfold d
    split <;> apply lt
  · rw [card_pair f.ne]
    simp [d,f.ne]
  · intro e he hd
    have back (i) (m : i ∈ sig x y e) : ∃ j ∈ e, d j = g i := by
      by_cases n : y ∈ e
      · rw [sig_of_mem n] at m
        rcases mem_insert.mp m with rfl|m
        · exact ⟨y,n,by simp [d]⟩
        exact ⟨i,(mem_erase.mp m).2,by simp [d,(mem_erase.mp m).1]⟩
      rw [sig_of_notMem n] at m
      exact ⟨i,m,by simp [d,show i ≠ y from fun h => n (h ▸ m)]⟩
    obtain ⟨u,hu,v,hv,l⟩ := ok e he hd
    obtain ⟨a,ha,ia⟩ := back _ hu
    obtain ⟨b,hb,ib⟩ := back _ hv
    exact ⟨a,ha,b,hb,by rwa [ia,ib]⟩

theorem Spur.noncol (f : Spur E T x y) : ¬ HCol (ident E T x y) 5 := by
  rintro ⟨g,lt,ok⟩
  exact f.M.ncol (f.lift Subset.rfl lt fun _ he hd => ok _ (sig_mem_ident he hd))

theorem Spur.rx (f : Spur E T x y) : Rem (ident E T x y) 5 x := by
  obtain ⟨u,m,_⟩ := f.low
  apply (f.rem u m).mono
  intro e he
  obtain ⟨p,q⟩ := mem_del.mp he
  obtain ⟨a,b,_⟩ := mem_of_mem_ident p q
  exact mem_del.mpr ⟨a,fun h => disjoint_left.mp b h m⟩

theorem Spur.back (f : Spur E T x y) (r : Rem (ident E T x y) 5 w) (n : w ≠ x) : Rem E 5 w ∧ w ∉ T ∧ w ≠ y := by
  have l := le_hdeg_of_rem f.valid f.noncol r
  obtain ⟨e,m,u⟩ := mem_verts.mp (hdeg_pos_iff.mp (show 0 < hdeg (ident E T x y) w by omega))
  obtain ⟨a,b⟩ := notMem_of_mem_ident f.nx f.ne m u
  refine ⟨?_,a,b⟩
  obtain ⟨g,lt,ok⟩ := r
  refine f.lift (filter_subset _ _) lt fun e he d => ?_
  obtain ⟨k,s⟩ := mem_del.mp he
  exact ok _ (mem_del.mpr ⟨sig_mem_ident k d,fun h => s ((mem_sig_of_ne n b).mp h)⟩)

theorem Spur.hi (f : Spur E T x y) (r : High (ident E T x y) w) : High E w := by
  by_cases n : w = x
  · subst w
    exact f.hx
  obtain ⟨p,_,q⟩ := f.back r.1 n
  have a := hdeg_ident_le (E := E) (L := T) n q
  have b := f.M.deg6 _ p
  have := r.2
  exact ⟨p,by omega⟩

theorem Spur.smaller (f : Spur E T x y) : (verts (ident E T x y)).card < (verts E).card := by
  obtain ⟨t,ht,_⟩ := f.low
  have e := (f.ex _ ht).2
  have tx : t ∈ verts E := mem_verts.mpr ⟨_,e,by simp⟩
  refine lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem tx)
  intro v hv
  obtain ⟨g,m,n⟩ := mem_verts.mp hv
  refine mem_erase.mpr ⟨fun eq => (notMem_of_mem_ident f.nx f.ne m n).1 (eq ▸ ht),?_⟩
  obtain ⟨u,k,_,rfl⟩ := mem_ident.mp m
  rcases mem_insert.mp (sig_subset n) with rfl|a
  · exact mem_verts.mpr ⟨_,e,by simp⟩
  exact mem_verts.mpr ⟨_,k,a⟩

theorem Spur.charge (f : Spur E T x y) : hdeg (ident E T x y) x + (BK9.Branch.Fork.extAt E T x ∩ BK9.Branch.Fork.extAt E T y).card ≤ 6 := by
  have p := card_avoid_add_le f.nx (fun _ l => (f.ex _ l).symm.2)
  have q := card_avoid_add_le f.ny (fun _ l => (f.ey _ l).symm.2)
  rw [f.sz,f.hx.2] at p
  rw [f.sz,f.hy.2] at q
  have s : (((ident E T x y)).filter fun e => x ∈ e) ⊆ (BK9.Branch.Fork.extAt E T x ∪ BK9.Branch.Fork.extAt E T y).image (sig x y) := by
    intro e he
    obtain ⟨m,n⟩ := mem_filter.mp he
    obtain ⟨a,b,d,rfl⟩ := mem_ident.mp m
    refine mem_image.mpr ⟨a,?_,rfl⟩
    rcases p_mem_sig.mp n with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨b,u,d⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨b,u,d⟩)
  have := (card_le_card s).trans card_image_le
  have := card_union_add_card_inter (BK9.Branch.Fork.extAt E T x) (BK9.Branch.Fork.extAt E T y)
  unfold BK9.Branch.Fork.extAt at *
  unfold hdeg
  omega

theorem Spur.bound (f : Spur E T x y) : Bound (ident E T x y) := by
  refine ⟨f.valid,f.noncol,⟨x,f.rx⟩,?_⟩
  intro w r
  by_cases n : w = x
  · subst w
    exact le_trans (Nat.le_add_right _ _) f.charge
  obtain ⟨m,_,p⟩ := f.back r n
  exact (hdeg_ident_le n p).trans (f.M.deg6 _ m)

theorem Spur.origin (f : Spur E T x y) (e : OAdj (ident E T x y) x w) : BK9.Branch.Fork.Side E x y w ∨
    ∃ g ∈ BK9.Branch.Fork.extAt E T x ∩ BK9.Branch.Fork.extAt E T y, sig x y g = {x,w} := by
  obtain ⟨g,m,d,eq⟩ := mem_ident.mp e.2
  by_cases n : y ∈ g
  · by_cases l : x ∈ g
    · exact Or.inr ⟨g,mem_inter.mpr ⟨mem_filter.mpr ⟨m,l,d⟩,mem_filter.mpr ⟨m,n,d⟩⟩,eq⟩
    have t := eq_pair_of_sig n l e.1.symm eq
    rw [t] at m
    exact Or.inl (Or.inr ⟨ne_of_pair_mem f.M.wf m,m⟩)
  rw [sig_of_notMem n] at eq
  exact Or.inl (Or.inl ⟨e.1,eq ▸ m⟩)

theorem Spur.side (f : Spur E T x y) (r : High (ident E T x y) x) (e : OAdj (ident E T x y) x w) : BK9.Branch.Fork.Side E x y w := by
  rcases f.origin e with t|⟨g,m,_⟩
  · exact t
  have := card_pos.mpr (show (BK9.Branch.Fork.extAt E T x ∩ BK9.Branch.Fork.extAt E T y).Nonempty from ⟨g,m⟩)
  have := f.charge
  have := r.2
  omega

theorem Spur.isolate (f : Spur E T x y) (r : High (ident E T x y) x) (s : High (ident E T x y) w) (e : OAdj (ident E T x y) x w) : False := by
  obtain ⟨h,m,hh⟩ := f.high
  have wh : w ≠ h := fun eq => (f.back s.1 e.1.symm).2.1 (eq.symm ▸ m)
  have c : Hub E h := ⟨hh,x,y,f.hx,f.hy,f.ex _ m,f.ey _ m,f.ne⟩
  rcases f.side r e with a|b
  · exact f.M.sep c ⟨f.hx,w,h,f.hi s,hh,a,(f.ex _ m).symm,wh⟩ (f.ex _ m)
  exact f.M.sep c ⟨f.hy,w,h,f.hi s,hh,b,(f.ey _ m).symm,wh⟩ (f.ey _ m)

theorem Spur.impossible (f : Spur E T x y) : False := by
  have old (i j) (r : High (ident E T x y) i) (s : High (ident E T x y) j) (e : OAdj (ident E T x y) i j) : OAdj E i j := by
    by_cases eq : i = x
    · subst i; exact (f.isolate r s e).elim
    by_cases eq' : j = x
    · subst j; exact (f.isolate s r e.symm).elim
    exact ⟨e.1,(mem_of_mem_ident e.2 (by simp [Ne.symm eq,Ne.symm eq'])).1⟩
  have m : Star (ident E T x y) := ⟨f.bound, fun i j e => f.M.transfer (fun _ => f.hi) old i j e⟩
  obtain ⟨K,sz,cl⟩ := f.ih (ident E T x y) f.smaller m
  have hx : x ∈ K := by
    by_contra n
    exact f.nk ⟨K,sz,oclique_of_ident cl n⟩
  have r := b1_all_remStar m sz cl hx f.rx
  have cl' : OClique (ident E T x y) (K.erase x) :=
    fun i mi j mj => cl _ (mem_erase.mp mi).2 _ (mem_erase.mp mj).2
  apply no_fiveStar f.M f.nk f.ih (Q := K.erase x) (by rw [card_erase_of_mem hx,sz])
    (oclique_of_ident cl' (notMem_erase x K))
  intro i mi
  obtain ⟨n,l⟩ := mem_erase.mp mi
  exact (f.back (r _ l) n).1

theorem forbid {a b t : V} (q : XSel E X) (m : Star E) (nk : ¬ HasK6 E) (ih : Induct E)
    (c : K5Minus (inside E (verts E \ X)) a b t x y) : False := by
  obtain ⟨ra,rb,rt,rx,dx,ry,dy,ne,ab,at',bt,ax,bx,tx,ay,by',ty⟩ := c
  have edge (i j : V) (m : ({i,j} : Finset V) ∈ inside E (verts E \ X)) : OAdj E i j :=
    ⟨ne_of_pair_mem q.ctx.wf m,(mem_inside.mp m).1⟩
  have l := edge _ _ ab
  have r := edge _ _ at'
  have s := edge _ _ bt
  apply Spur.impossible (E := E) (x := x) (y := y) (T := {a,b,t})
  refine ⟨m,nk,ih,card_eq_three.mpr ⟨a,b,t,l.1,r.1,s.1,rfl⟩,?_,?_,
    ⟨q.remJ _ rx,(q.contact _ rx dx).1⟩,⟨q.remJ _ ry,(q.contact _ ry dy).1⟩,?_,?_,ne⟩
  · intro i m j n d
    simp only [mem_insert,mem_singleton] at m n
    rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl
    · exact False.elim (d rfl)
    · exact l.2
    · exact r.2
    · exact l.symm.2
    · exact False.elim (d rfl)
    · exact s.2
    · exact r.symm.2
    · exact s.symm.2
    exact False.elim (d rfl)
  · intro i m
    apply rem_lift q.indep
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact ra.1
    · exact rb.1
    exact rt.1
  · intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact edge _ _ ax
    · exact edge _ _ bx
    exact edge _ _ tx
  · intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact edge _ _ ay
    · exact edge _ _ by'
    exact edge _ _ ty

theorem five (m : Star E) : HasK6 E := by
  induction E using (measure fun I : Finset (Finset V) => (verts I).card).wf.induction with
  | h E ih =>
    by_contra nk
    obtain ⟨X,h⟩ := exists_xselStar m
    rcases k5minus_of_retInput h.ctx (exists_retInput h.ctx h.exR) with k|⟨_,_,_,_,_,r⟩
    · obtain ⟨Q,n,c,r⟩ := k5_all_removable h k
      exact no_fiveStar m nk ih n c r
    exact forbid h m nk ih r

open BK9 BK9.K6Free

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : Finset V}

theorem centers (m : BK9.F.Projected G L) :
    ∃ x ∈ highs G L, ∃ y ∈ highs G L, G.Adj x y ∧
      2 ≤ degIn G (highs G L) x ∧ 2 ≤ degIn G (highs G L) y := by
  by_contra no
  have hi (x) (h : High (edgeFam G L) x) : x ∈ highs G L := by
    obtain ⟨xl,xr⟩ := (rem_edgeFam_iff m.bad).mp h.1
    exact mem_highs.mpr ⟨xl,xr,(hdeg_edgeFam xl).symm.trans h.2⟩
  have count (x) (h : Hub (edgeFam G L) x) : 2 ≤ degIn G (highs G L) x := by
    obtain ⟨_,u,v,hu,hv,xu,xv,ne⟩ := h
    have sub : ({u,v} : Finset V) ⊆ anchors G (highs G L) x :=
      insert_subset (mem_anchors.mpr ⟨hi _ hu,(oadj_edgeFam_iff.mp xu).2.2⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr ⟨hi _ hv,(oadj_edgeFam_iff.mp xv).2.2⟩))
    exact (card_pair ne) ▸ card_le_card sub
  obtain ⟨v,hv⟩ := m.hole
  have prop : Star (edgeFam G L) := by
    refine ⟨⟨wf_edgeFam _,fun h => m.bad (colOn_of_hcol_edgeFam h),
      ⟨v,(rem_edgeFam_iff m.bad).mpr (mem_removable.mp hv)⟩,?_⟩,?_⟩
    · intro u r
      have ur := (rem_edgeFam_iff m.bad).mp r
      rw [hdeg_edgeFam ur.1]
      exact m.deg _ (mem_removable.mpr ur)
    intro x y a b e
    exact no ⟨x,hi _ a.1,y,hi _ b.1,(oadj_edgeFam_iff.mp e).2.2,count _ a,count _ b⟩
  obtain ⟨Q,n,c⟩ := five prop
  obtain ⟨s,k⟩ := isNClique_of_oclique_edgeFam n c
  exact m.free _ s k

end V5.B.Stars

end
