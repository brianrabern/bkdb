import DisjointSix.Identification

/-! ## Branch.Cycle -/

section
/-! A minimum-degree-two set through a specified high vertex must contain its triangle. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

theorem Chain.force (k : Chain E) (u : High E h) (v : High E x) (w : High E y)
    (p : OAdj E h x) (q : OAdj E h y) (ne : x ≠ y)
    (S : Finset V) (m : h ∈ S) (hi : ∀ a ∈ S, High E a) (d : ∀ a ∈ S, Two E S a) :
    OAdj E x y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc⟩ := k.cycles S ⟨h,m⟩ hi d
    have hit (i j : V) (ri : High E i) (rj : High E j) (l : OAdj E h i)
        (r : OAdj E h j) (t : OAdj E i j) : OAdj E x y := by
      have ends (z) (rz : High E z) (e : OAdj E h z) : z = i ∨ z = j := by
        by_contra! no
        exact k.two u rz ri rj e l r no.1 no.2 t.1
      rcases ends _ v p with rfl|rfl <;> rcases ends _ w q with eq|eq
      · exact False.elim (ne eq.symm)
      · rwa [eq]
      · rw [eq]
        exact t.symm
      · exact False.elim (ne eq.symm)
    by_cases na : h = a
    · subst a
      exact hit _ _ (hi _ mb) (hi _ mc) ab ac bc
    by_cases nb : h = b
    · subst b
      exact hit _ _ (hi _ ma) (hi _ mc) ab.symm bc ac
    by_cases nc : h = c
    · subst c
      exact hit _ _ (hi _ ma) (hi _ mb) ac.symm bc.symm ab
    let R := S \ {a,b,c}
    have sub : R ⊆ S := sdiff_subset
    refine ih R ⟨sub,fun l => (mem_sdiff.mp (l ma)).2 (by simp)⟩
      (mem_sdiff.mpr ⟨m,by simp [na,nb,nc]⟩) (fun i mi => hi _ (sub mi)) ?_
    intro i mi
    have l := (mem_sdiff.mp mi).2
    simp only [mem_insert,mem_singleton,not_or] at l
    have keep (j) (mj : j ∈ S) (e : OAdj E i j) : j ∈ R := by
      refine mem_sdiff.mpr ⟨mj,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact k.two (hi _ ma) (hi _ (sub mi)) (hi _ mb) (hi _ mc) e.symm ab ac l.2.1 l.2.2 bc.1
      · exact k.two (hi _ mb) (hi _ (sub mi)) (hi _ ma) (hi _ mc) e.symm ab.symm bc l.1 l.2.2 ac.1
      exact k.two (hi _ mc) (hi _ (sub mi)) (hi _ ma) (hi _ mb) e.symm ac.symm bc.symm l.1 l.2.1 ab.1
    obtain ⟨j,mj,z,mz,n,s,t⟩ := d _ (sub mi)
    exact ⟨j,keep _ mj s,z,keep _ mz t,n,s,t⟩

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

theorem outside (S : Finset V) (hi : ∀ a ∈ S, High J a)
    (d : ∀ a ∈ S, Two J S a) : x ∉ S := by
  intro m
  obtain ⟨h,mh,hh⟩ := f.high
  obtain ⟨a,ma,b,mb,ne,p,q⟩ := d x m
  let R := insert h (insert y S)
  have sub : S ⊆ R := fun _ l => mem_insert_of_mem (mem_insert_of_mem l)
  have ri (i) (mi : i ∈ R) : High E i := by
    simp only [R,mem_insert] at mi
    rcases mi with rfl|rfl|mi
    · exact hh
    · exact f.hy
    exact f.hi (hi _ mi)
  have split := f.split (hi _ m) (hi _ ma) (hi _ mb) p q ne
  have ox : ∃ t ∈ S, t ≠ x ∧ OAdj E x t := by
    rcases split with s|s
    · exact ⟨a,ma,p.1.symm,s.1⟩
    exact ⟨b,mb,q.1.symm,s.1⟩
  have oy : ∃ t ∈ S, t ≠ x ∧ OAdj E y t := by
    rcases split with s|s
    · exact ⟨b,mb,q.1.symm,s.2⟩
    exact ⟨a,ma,p.1.symm,s.2⟩
  have rm : h ∈ R := mem_insert_self ..
  have ry : y ∈ R := mem_insert_of_mem (mem_insert_self ..)
  apply f.miss
  refine (f.M.chain.force hh f.hx f.hy (f.ex _ mh) (f.ey _ mh) f.ne R rm ri ?_).2
  intro i mi
  simp only [R,mem_insert] at mi
  rcases mi with rfl|rfl|mi
  · exact ⟨x,sub m,y,ry,f.ne,f.ex _ mh,f.ey _ mh⟩
  · obtain ⟨t,l,n,e⟩ := oy
    exact ⟨t,sub l,h,rm,fun eq => (f.back (hi _ l).1 n).2.1 (eq ▸ mh),e,(f.ey _ mh).symm⟩
  by_cases n : i = x
  · subst i
    obtain ⟨t,l,n,e⟩ := ox
    exact ⟨t,sub l,h,rm,fun eq => (f.back (hi _ l).1 n).2.1 (eq ▸ mh),e,(f.ex _ mh).symm⟩
  obtain ⟨j,mj,z,mz,jz,ij,iz⟩ := d _ mi
  have swap (t) (mt : t ∈ S) (nt : t ≠ x) (it : OAdj J i t) (ix : OAdj J i x) :
      Two E R i := by
    rcases f.side (hi _ m) ix.symm with e|e
    · exact ⟨t,sub mt,x,sub m,nt,old n nt it,e.symm⟩
    exact ⟨t,sub mt,y,ry,(f.back (hi _ mt).1 nt).2.2,old n nt it,e.symm⟩
  by_cases l : j = x
  · subst j
    exact swap _ mz jz.symm iz ij
  by_cases r : z = x
  · subst z
    exact swap _ mj jz ij iz
  exact ⟨j,sub mj,z,sub mz,jz,old n l ij,old n r iz⟩

end Fork
end BK9.Branch

end

/-! ## Branch.NoFork -/

section
/-! Preservation of the path and triangle conditions, followed by the induction step. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

theorem chain : Chain J := by
  refine ⟨fun i j k l => f.two i j k l,?_,?_⟩
  · intro a b c w ra rb rc ab ac bc wa wb wc
    have n : x ∉ ({a,b,c} : Finset V) := by
      apply f.outside
      · intro v m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl <;> assumption
      intro v m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact ⟨b,by simp,c,by simp,bc.1,ab,ac⟩
      · exact ⟨a,by simp,c,by simp,ac.1,ab.symm,bc⟩
      exact ⟨a,by simp,b,by simp,ab.1,ac.symm,bc.symm⟩
    simp only [mem_insert,mem_singleton,not_or,← ne_eq] at n
    obtain ⟨na,nb,nc⟩ := n
    by_cases nw : w = x
    · subst w
      rcases f.eitherSide wa wb ab.1 with h|h
      · exact f.noThird ra rb rc na.symm nb.symm nc.symm ab ac bc.1 h
      exact f.noThird rb ra rc nb.symm na.symm nc.symm ab.symm bc ac.1 h
    exact f.M.chain.fan (f.hi ra) (f.hi rb) (f.hi rc)
      (old na.symm nb.symm ab) (old na.symm nc.symm ac) (old nb.symm nc.symm bc)
      (old nw na.symm wa) (old nw nb.symm wb) (old nw nc.symm wc)
  intro S nonempty hi d
  have n := f.outside S hi d
  have out (i) (mi : i ∈ S) : i ≠ x := fun h => n (h ▸ mi)
  have up (i) (mi : i ∈ S) (j) (mj : j ∈ S) (e : OAdj J i j) := old (out _ mi) (out _ mj) e
  have hi' (i) (m : i ∈ S) := f.hi (hi i m)
  have d' (i) (m : i ∈ S) : Two E S i := by
    obtain ⟨b,mb,c,mc,bc,ib,ic⟩ := d i m
    exact ⟨b,mb,c,mc,bc,up _ m _ mb ib,up _ m _ mc ic⟩
  obtain ⟨a,ma⟩ := nonempty
  obtain ⟨b,mb,c,mc,bc,ab,ac⟩ := d _ ma
  have e := f.M.chain.force (hi' _ ma) (hi' _ mb) (hi' _ mc)
    (up _ ma _ mb ab) (up _ ma _ mc ac) bc S ma hi' d'
  refine ⟨a,ma,b,mb,c,mc,ab,ac,?_⟩
  obtain ⟨i,mi,j,mj,ij,bi,bj⟩ := d _ mb
  by_cases l : c = i
  · rwa [l]
  by_cases r : c = j
  · rwa [r]
  exact False.elim (f.M.chain.two (hi' _ mb) (hi' _ mc) (hi' _ mi) (hi' _ mj)
    e (up _ mb _ mi bi) (up _ mb _ mj bj) l r ij)

theorem impossible : False := by
  have m : Hyp J := ⟨f.bound,f.chain⟩
  obtain ⟨K,sz,cl⟩ := f.ih J f.smaller m
  have hx : x ∈ K := by
    by_contra n
    exact f.nk ⟨K,sz,oclique_of_ident cl n⟩
  have r := b1_all_rem m sz cl hx f.rx
  have cl' : OClique J (K.erase x) :=
    fun i mi j mj => cl _ (mem_erase.mp mi).2 _ (mem_erase.mp mj).2
  apply no_five f.M f.nk f.ih (Q := K.erase x) (by rw [card_erase_of_mem hx,sz])
    (oclique_of_ident cl' (notMem_erase x K))
  intro i mi
  obtain ⟨n,l⟩ := mem_erase.mp mi
  exact (f.back (r _ l) n).1

end Fork
end BK9.Branch

end

/-! ## Branch.Select -/

section
/-! Independent-set trades. Adapted from lean-a021/Hyper/XSelect to allow ordinary bindings. -/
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

end

/-! ## Branch.Flow -/

section
/-! Bookkeeping for the intervals of nested-012-v2. An exchange outside R carries one unit on an ordinary high edge. Only the local balance at degree-two vertices is needed. -/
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

end

/-! ## Branch.Base -/

section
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

end

/-! ## Branch.Binding -/

section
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

end

/-! ## Branch.Ends -/

section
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

end

/-! ## Branch.Plan -/

section
/-! Remove any group with a position free of remaining links. The final rank is reserved for the groups that remain. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

variable {G : Finset (Finset V)} {r : V → ℕ} {N : ℕ}

structure Order (D : Base E) (G : Finset (Finset V)) (N : ℕ) (r : V → ℕ) : Prop where
  top : 0 < N
  bounds : ∀ g ∈ G, ∀ u ∈ g, 0 < r u ∧ r u ≤ N
  same : ∀ g ∈ G, ∀ u ∈ g, ∀ v ∈ g, r u = r v
  unique : ∀ g ∈ G, ∀ u ∈ g, ∀ e ∈ G, ∀ v ∈ e, r u < N → r u = r v → g = e
  core : ∀ g ∈ G, ∀ u ∈ g, r u = N → ∃ v, D.Link u v ∧ v ∈ G.biUnion id ∧ r v = N
  free : ∀ g ∈ G, ∀ u ∈ g, r u < N → ∃ s ∈ g, ∀ v, D.Link s v → v ∈ G.biUnion id → r v < r u

theorem order_exists (h : ∀ g ∈ G, D.Group g) : ∃ N r, D.Order G N r := by
  classical
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases stop : ∀ g ∈ G, ∀ u ∈ g, ∃ v, D.Link u v ∧ v ∈ G.biUnion id
    · refine ⟨1,fun _ => 1,by decide,fun _ _ _ _ => ⟨by decide,le_rfl⟩,
        fun _ _ _ _ _ _ => rfl,?_,?_,?_⟩
      · intro _ _ _ _ _ _ _ _ l
        contradiction
      · intro g m u n _
        obtain ⟨v,p,l⟩ := stop _ m _ n
        exact ⟨v,p,l,rfl⟩
      intro _ _ _ _ l
      contradiction
    push Not at stop
    obtain ⟨g,m,s,a,b⟩ := stop
    obtain ⟨N,r,o⟩ := ih (G.erase g) (erase_ssubset m) (fun i mi => h _ (mem_erase.mp mi).2)
    let t (u : V) := if u ∈ g then 1 else r u + 1
    have dis (e) (k : e ∈ G.erase g) (u) (n : u ∈ e) : u ∉ g :=
      fun l => (mem_erase.mp k).1 ((h _ (mem_erase.mp k).2).eq (h _ m) n l)
    have high (e) (k : e ∈ G.erase g) (u) (n : u ∈ e) : t u = r u + 1 := by
      simp [t,dis _ k _ n]
    have split (e) (me : e ∈ G) : e = g ∨ e ∈ G.erase g :=
      or_iff_not_imp_left.mpr fun l => mem_erase.mpr ⟨l,me⟩
    have hn := o.top
    refine ⟨N+1,t,by omega,?_,?_,?_,?_,?_⟩
    · intro e me u n
      rcases split _ me with rfl|k
      · simp [t,n]
      rw [high _ k _ n]
      have := o.bounds _ k _ n
      omega
    · intro e me u n v l
      rcases split _ me with rfl|k
      · simp [t,n,l]
      rw [high _ k _ n,high _ k _ l,o.same _ k _ n _ l]
    · intro e me u n z mz v l d eq
      rcases split _ me with rfl|k <;> rcases split _ mz with rfl|i
      · rfl
      · rw [high _ i _ l] at eq
        have := o.bounds _ i _ l
        simp [t,n] at eq
        omega
      · rw [high _ k _ n] at eq
        have := o.bounds _ k _ n
        simp [t,l] at eq
        omega
      rw [high _ k _ n,high _ i _ l] at eq
      rw [high _ k _ n] at d
      exact o.unique _ k _ n _ i _ l (by omega) (by omega)
    · intro e me u n d
      rcases split _ me with rfl|k
      · simp [t,n] at d
        omega
      rw [high _ k _ n] at d
      obtain ⟨v,p,l,y⟩ := o.core _ k _ n (by omega)
      obtain ⟨z,mz,vz⟩ := mem_biUnion.mp l
      exact ⟨v,p,mem_biUnion.mpr ⟨z,(mem_erase.mp mz).2,vz⟩,by rw [high _ mz _ vz,y]⟩
    · intro e me u n d
      rcases split _ me with rfl|k
      · exact ⟨s,a,fun v p l => False.elim (b v p l)⟩
      rw [high _ k _ n] at d
      obtain ⟨w,j,c⟩ := o.free _ k _ n (by omega)
      refine ⟨w,j,?_⟩
      intro v p l
      obtain ⟨z,mz,vz⟩ := mem_biUnion.mp l
      change v ∈ z at vz
      rw [high _ k _ n]
      rcases split _ mz with rfl|i
      · have := o.bounds _ k _ n
        simp [t,vz]
        omega
      rw [high _ i _ vz]
      have := c v p (mem_biUnion.mpr ⟨z,i,vz⟩)
      omega

open Classical in
noncomputable def groups (D : Base E) := D.active.filter D.Group

theorem group_iff : g ∈ D.groups ↔ D.Group g := by
  simp only [groups,mem_filter]
  exact ⟨And.right,fun h => ⟨h.mem,h⟩⟩

structure Plan (D : Base E) where
  N : ℕ
  r : V → ℕ
  order : D.Order D.groups N r

theorem plan (D : Base E) : Nonempty D.Plan := by
  obtain ⟨n,r,p⟩ := order_exists (D := D) (G := D.groups) (fun _ m => group_iff.mp m)
  exact ⟨n,r,p⟩

theorem Pos.mem (m : D.Pos u) : u ∈ D.groups.biUnion id := by
  obtain ⟨g,k,l⟩ := m
  exact mem_biUnion.mpr ⟨g,group_iff.mpr k,l⟩

namespace Plan
variable (p : D.Plan)

theorem bounds (l : D.Pos u) : 0 < p.r u ∧ p.r u ≤ p.N := by
  obtain ⟨g,h,i⟩ := l
  exact p.order.bounds _ (group_iff.mpr h) _ i

theorem different (l : D.Link u v) (d : p.r u < p.N) : p.r u ≠ p.r v := by
  obtain ⟨g,k,i⟩ := l.1
  obtain ⟨e,h,j⟩ := l.2.1
  intro eq
  have := p.order.unique _ (group_iff.mpr k) _ i _ (group_iff.mpr h) _ j d eq
  subst e
  exact l.separate k i j

end Plan
end Base
end BK9.Branch

end

/-! ## Branch.Core -/

section
/-! Capacity in the remaining groups. Two links per selected position leave none available for a second selected endpoint. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

theorem Plan.tight (p : D.Plan) (q : D.Good X) (l : D.Link x y) (a : x ∉ X)
    (b : y ∉ X) (i : p.r x = p.N) (_j : p.r y = p.N) : False := by
  classical
  let G := D.groups.filter fun g => ∃ u ∈ g, p.r u = p.N
  let S := G.biUnion id
  have group (g) (m : g ∈ G) := group_iff.mp (mem_filter.mp m).1
  have dis : (G : Set (Finset V)).PairwiseDisjoint id := by
    intro g m e n ne
    exact disjoint_left.mpr fun _ h k => ne ((group _ m).eq (group _ n) h k)
  have count : 3 * G.card ≤ S.card := by
    unfold S
    rw [card_biUnion dis]
    have s := sum_le_sum (s := G) (f := fun _ => 3) (g := fun g => g.card)
      (fun g m => (group g m).sz)
    simpa [mul_comm] using s
  have few : (S \ X).card ≤ G.card := by
    have sub : S \ X ⊆ G.biUnion (fun g => g \ X) := by
      intro u h
      obtain ⟨m,n⟩ := mem_sdiff.mp h
      obtain ⟨g,k,t⟩ := mem_biUnion.mp m
      exact mem_biUnion.mpr ⟨g,k,mem_sdiff.mpr ⟨t,n⟩⟩
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    have z : ∀ g ∈ G, (g \ X).card ≤ 1 := by
      intro g m
      exact card_le_one.mpr fun _ u _ v => q.solo (group _ m).mem (mem_sdiff.mp u).1
        (mem_sdiff.mp v).1 (mem_sdiff.mp u).2 (mem_sdiff.mp v).2
    simpa using (sum_le_sum z)
  have here (u) (m : D.Pos u) (h : p.r u = p.N) : u ∈ S := by
    obtain ⟨g,k,l⟩ := m
    exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨group_iff.mpr k,u,l,h⟩,l⟩
  let L (u) := (S ∩ X).filter (D.Link u)
  have covers : S ∩ X ⊆ (S \ X).biUnion L := by
    intro u m
    obtain ⟨v,w⟩ := mem_inter.mp m
    obtain ⟨g,k,n⟩ := mem_biUnion.mp v
    obtain ⟨h,z,t,top⟩ := mem_filter.mp k
    obtain ⟨c,uc,_,mc⟩ := p.order.core _ h u n ((p.order.same _ h _ n _ t).trans top)
    exact mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨here c uc.2.1 mc,uc.2.2.1 X q w⟩,
      mem_filter.mpr ⟨m,uc.rev⟩⟩
  have le (u) (_ : u ∈ S \ X) : (L u).card ≤ 2 := by
    by_contra! d
    obtain ⟨v,w,t,m,n,o,vw,vt,wt⟩ := two_lt_card_iff.mp d
    exact wt ((mem_filter.mp m).2.two (mem_filter.mp n).2 (mem_filter.mp o).2 vw vt)
  have strict : (L x).card < 2 := by
    by_contra! d
    obtain ⟨v,m,w,n,ne⟩ := one_lt_card.mp d
    have out (z) (h : z ∈ L x) : y ≠ z :=
      fun e => b (e ▸ (mem_inter.mp (mem_filter.mp h).1).2)
    exact ne (l.two (mem_filter.mp m).2 (mem_filter.mp n).2 (out _ m) (out _ n))
  have d := sum_lt_sum le ⟨x,mem_sdiff.mpr ⟨here x l.1 i,a⟩,strict⟩
  have c := lt_of_le_of_lt ((card_le_card covers).trans card_biUnion_le) d
  simp only [sum_const,smul_eq_mul] at c
  have := card_sdiff_add_card_inter S X
  omega

end Base
end BK9.Branch

end

/-! ## Branch.Weight -/

section
/-! A removed link costs 6^i at its first edge and twice that on every other edge. Tied advances suffice on the interior. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

namespace Base
variable {D : Base E} {e g : Finset V}

namespace Plan
variable {p : D.Plan}

structure Route (p : D.Plan) (a b u v : V) : Prop where
  rail : Rail E a b
  start : D.Ends b a u
  finish : D.Ends a b v
  link : D.Link u v
  lt : p.r u < p.r v

def First (p : D.Plan) (a b : V) := ∃ v, p.Route a b a v

theorem Route.unique (h : p.Route a b u v) (k : p.Route x y w t)
    (eq : ({a,b} : Finset V) = {x,y}) : a = x ∧ b = y ∧ u = w ∧ v = t := by
  have m : a ∈ ({x,y} : Finset V) := eq ▸ mem_insert_self ..
  rcases mem_insert.mp m with rfl|m
  · have := b2_pair_inj h.rail.ne.symm eq
    subst y
    exact ⟨rfl,rfl,h.start.eq h.rail.rev k.start,h.finish.eq h.rail k.finish⟩
  · have := mem_singleton.mp m
    subst y
    rw [pair_comm x] at eq
    have := b2_pair_inj h.rail.ne.symm eq
    subst x
    have i := h.start.eq h.rail.rev k.finish
    have j := h.finish.eq h.rail k.start
    subst t w
    have := h.lt
    have := k.lt
    omega

def Scale (p : D.Plan) (a u : V) := if a ∈ D.fixed then 6 ^ p.r u else 2 * 6 ^ p.r u

def Assign (p : D.Plan) (e : Finset V) (n : ℕ) :=
  ∃ a b u v, p.Route a b u v ∧ e = {a,b} ∧ n = p.Scale a u

open Classical in
noncomputable def weight (p : D.Plan) (e : Finset V) :=
  if h : ∃ n, p.Assign e n then h.choose else 1

theorem Route.value (l : p.Route a b u v) : p.weight {a,b} = p.Scale a u := by
  have h : ∃ n, p.Assign {a,b} n := ⟨_,a,b,u,v,l,rfl,rfl⟩
  rw [weight,dite_eq_left h]
  obtain ⟨i,j,k,z,m,e,r⟩ := h.choose_spec
  obtain ⟨rfl,rfl,rfl,rfl⟩ := l.unique m e
  exact r

theorem choices (p : D.Plan) (a b : V) :
    (∃ u v, p.Route a b u v) ∨ (∃ u v, p.Route b a u v) ∨ p.weight {a,b} = 1 := by
  unfold weight
  split
  · rename_i h
    obtain ⟨_,i,j,u,v,t,e,_⟩ := h
    have m : i ∈ ({a,b} : Finset V) := by rw [e]; simp
    rcases mem_insert.mp m with rfl|m
    · have := b2_pair_inj t.rail.ne.symm e.symm
      subst j
      exact Or.inl ⟨_,_,t⟩
    have := mem_singleton.mp m
    subst b
    rw [pair_comm a] at e
    have := b2_pair_inj t.rail.ne.symm e.symm
    subst j
    exact Or.inr (Or.inl ⟨_,_,t⟩)
  exact Or.inr (Or.inr rfl)

theorem Route.large (l : p.Route a b u v) : 1 < p.weight {a,b} := by
  have h : 1 < 6 ^ p.r u := one_lt_pow₀ (by decide) (p.bounds l.link.1).1.ne'
  rw [l.value,Scale]
  split <;> omega

theorem positive (p : D.Plan) (a b : V) : 0 < p.weight {a,b} := by
  rcases p.choices a b with ⟨_,_,h⟩|⟨_,_,h⟩|e
  · exact lt_trans (by decide) h.large
  · rw [pair_comm]
    exact lt_trans (by decide) h.large
  omega

theorem First.cost (h : p.First a b) : p.weight {a,b} = 6 ^ p.r a := by
  obtain ⟨_,l⟩ := h
  rw [l.value,Scale,ite_eq_left l.link.1.fix]

theorem First.oneWay (h : p.First a b) (k : p.First b a) : False := by
  obtain ⟨_,l⟩ := h
  obtain ⟨_,m⟩ := k
  exact l.rail.ne (l.unique m (pair_comm ..)).1

theorem Ends.forward (m : D.Ends a b v) (i : Rail E a b) (j : Rail E b t)
    (n : b ∉ D.fixed) (d : a ≠ t) : D.Ends b t v := by
  cases m with
  | stop h => exact False.elim (n h)
  | step _ k e l =>
    have := Rail.eq D.M.chain i.rev j k d e
    subst_vars
    exact l

structure Jump (D : Base E) (a b t c : V) : Prop where
  first : Rail E a b
  mid : Rail E b t
  last : Rail E t c
  bfree : b ∉ D.fixed
  tfree : t ∉ D.fixed
  at' : a ≠ t
  bc : b ≠ c

theorem Jump.rev (j : Jump D a b t c) : Jump D c t b a :=
  ⟨j.last.rev,j.mid.rev,j.first.rev,j.tfree,j.bfree,j.bc.symm,j.at'.symm⟩

theorem Route.next (l : p.Route a b u v) (j : Jump D a b t c) : p.Route t c u v :=
  ⟨j.last,.step j.tfree j.mid.rev j.bc.symm (.step j.bfree j.first.rev j.at'.symm l.start),
    Ends.forward (Ends.forward l.finish j.first j.mid j.bfree j.at') j.mid j.last j.tfree j.bc,
    l.link,l.lt⟩

theorem Route.prev (l : p.Route b a u v) (j : Jump D a b t c) : p.Route c t u v :=
  ⟨j.last.rev,
    Ends.forward (Ends.forward l.start j.first j.mid j.bfree j.at') j.mid j.last j.tfree j.bc,
    .step j.tfree j.mid.rev j.bc.symm (.step j.bfree j.first.rev j.at'.symm l.finish),l.link,l.lt⟩

theorem Jump.unit (j : Jump D a b t c) (l : p.weight {a,b} = 1) : p.weight {t,c} = 1 := by
  rcases p.choices t c with ⟨u,v,k⟩|⟨u,v,k⟩|e
  · have := (k.prev j.rev).large
    omega
  · have := (k.next j.rev).large
    rw [pair_comm b] at this
    omega
  exact e

theorem Route.drop (l : p.Route b a u v) (j : Jump D a b t c)
    (k : p.weight {a,b} ≤ p.weight {t,c}) :
    c ∉ D.fixed ∧ p.weight {t,c} = p.weight {a,b} := by
  rw [pair_comm a,pair_comm t,l.value,(l.prev j).value,Scale,Scale,ite_eq_right j.bfree] at *
  have : 0 < 6 ^ p.r u := by positivity
  split at k
  · omega
  rename_i n
  exact ⟨n,by rw [ite_eq_right n]⟩

theorem below {i j : ℕ} (l : i < j) : 3 * (2 * 6 ^ i) ≤ 6 ^ j := by
  have h : 6 ^ (i+1) ≤ 6 ^ j := Nat.pow_le_pow_right (by decide) l
  rw [pow_succ] at h
  omega

theorem incident (p : D.Plan) (hx : D.Pos x) (y : V) :
    p.First x y ∨ 3 * p.weight {x,y} ≤ 6 ^ p.r x := by
  rcases p.choices x y with ⟨u,v,l⟩|⟨u,v,l⟩|e
  · have eq := l.start.point hx.fix
    subst u
    exact Or.inl ⟨_,l⟩
  · have eq := l.finish.point hx.fix
    subst v
    right
    have := below l.lt
    rw [pair_comm,l.value,Scale]
    split <;> omega
  right
  have := below (p.bounds hx).1
  rw [e]
  omega

theorem spare (h : p.First x y) (k : D.Group g) (m : x ∈ g) :
    ∃ s ∈ g, s ≠ x ∧ ∀ t, 3 * p.weight {s,t} ≤ 6 ^ p.r x := by
  obtain ⟨v,l⟩ := h
  have n := group_iff.mpr k
  obtain ⟨s,a,f⟩ := p.order.free _ n _ m (l.lt.trans_le (p.bounds l.link.2.1).2)
  have eq := p.order.same _ n _ a _ m
  refine ⟨s,a,?_,?_⟩
  · intro b
    subst s
    exact (lt_asymm l.lt (f _ l.link l.link.2.1.mem))
  intro t
  rcases p.incident (k.pos a) t with ⟨w,r⟩|b
  · have := f _ r.link r.link.2.1.mem
    have := r.lt
    omega
  rwa [eq] at b

end Plan
end Base
end BK9.Branch

end
