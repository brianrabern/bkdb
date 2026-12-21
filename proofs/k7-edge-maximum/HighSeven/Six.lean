import HighSeven.Rows
import HighSeven.InnerReduction

/-! ## Residual -/

section
open Finset
namespace BK9.F
open Reverse MuleLemmas MuleLists
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K Q : Finset V} {a b : V}

theorem Near.high (u : Near G K a b) (m : Minimum G) : Full G K := by
  have proper : rest K a b ≠ univ := fun h => by
    have x : a ∈ rest K a b := h.symm ▸ mem_univ a
    simp [rest] at x
  obtain ⟨c,hc⟩ := m.childMinimal.colOn proper
  obtain ⟨B,sz,all⟩ := u.rows m (c := c) hc
  intro v hv
  have h := card_seen_le (G := G) c (rest K a b) v
  rw [all v hv,sz] at h
  have := u.count hv
  have := m.degree_le v
  omega

theorem classify (m : Minimum G) (h : G.IsNClique 7 Q) :
    Pure G Q ∨ (∃ K, G.IsNClique 8 K) ∨
      ∃ K a b, Q = insert a K ∧ Near G K a b ∧ Full G K := by
  by_cases p : Pure G Q
  · exact .inl p
  unfold Pure at p
  push Not at p
  obtain ⟨y,hy,d⟩ := p
  by_cases all : ∀ v ∈ Q, G.Adj y v
  · exact .inr (.inl ⟨_,h.insert all⟩)
  push Not at all
  obtain ⟨x,hx,nx⟩ := all
  have u : Near G (Q.erase x) x y := by
    refine ⟨⟨?_,by rw [card_erase_of_mem hx,h.card_eq]⟩,fun e => nx e.symm,
      fun e => hy (e ▸ hx),?_⟩
    · exact fun _ i _ j => h.isClique (mem_erase.mp i).2 (mem_erase.mp j).2
    intro v hv
    obtain ⟨ne,vq⟩ := mem_erase.mp hv
    exact ⟨h.isClique hx vq ne.symm,by_contra fun n => ne (two_misses m h hy d vq hx n nx)⟩
  exact .inr (.inr ⟨_,x,y,(insert_erase hx).symm,u,u.high m⟩)

theorem pure_disjoint (m : Minimum G) (k : G.IsNClique 7 K) (p : Pure G K)
    (q : G.IsNClique 7 Q) (ne : K ≠ Q) : Disjoint K Q := by
  obtain ⟨z,zq,zk⟩ : ∃ z ∈ Q, z ∉ K :=
    not_subset.mp fun sub => ne (eq_of_subset_of_card_le sub (by rw [k.card_eq,q.card_eq])).symm
  have bound : (K ∩ Q).card ≤ 3 :=
    (le_degIn_of_subset (G := G) inter_subset_left (fun i hi =>
      q.isClique zq (mem_inter.mp hi).2 (fun eq => zk (eq.symm ▸ (mem_inter.mp hi).1)))).trans
      (p z zk)
  rw [disjoint_left]
  intro x xk xq
  have d := le_degIn_of_subset (G := G) (v := x) (subset_univ ((K ∪ Q).erase x)) (by
    intro v hv
    obtain ⟨vx,vh⟩ := mem_erase.mp hv
    exact (mem_union.mp vh).elim (fun t => k.isClique xk t vx.symm)
      (fun t => q.isClique xq t vx.symm))
  rw [degIn_univ,card_erase_of_mem (mem_union_left _ xk)] at d
  have := m.degree_le x
  have f := card_union_add_card_inter K Q
  rw [k.card_eq,q.card_eq] at f
  omega

theorem low_of_pure (m : Minimum G) (neg : ¬ Alternative G) (k : G.IsNClique 7 K)
    (p : Pure G K) : ∃ v ∈ K, G.degree v = 8 := by
  by_contra! n
  apply neg
  refine .inr ⟨_,k,p,?_⟩
  intro v hv
  have d := m.crit.le_degIn (mem_univ v)
  rw [degIn_univ] at d
  have := m.degree_le v
  have := n v hv
  omega

/-- Uses the edge tie in G, before any projection. -/
theorem pure_limit (m : Mule G) (neg : ¬ Alternative G) (S : Finset (Finset V))
    (all : ∀ Q ∈ S, G.IsNClique 7 Q ∧ Pure G Q) : S.card ≤ 3 := by
  classical
  have g := minimum_of_mule m
  have pick (Q : S) := low_of_pure g neg (all Q Q.property).1 (all Q Q.property).2
  choose f mem deg using pick
  have dis (i j : S) (ne : i ≠ j) : f j ∉ i.val := by
    have h := pure_disjoint g (all _ i.property).1 (all _ i.property).2 (all _ j.property).1
      (fun e => ne (Subtype.ext e))
    exact disjoint_right.mp h (mem j)
  have inj : Function.Injective f := by
    intro i j e
    exact by_contra fun ne => dis i j ne (e ▸ mem i)
  rcases S.eq_empty_or_nonempty with rfl|⟨Q,hq⟩
  · simp
  let i : S := ⟨Q,hq⟩
  have u : ∀ j ∈ univ.erase i, G.Adj (f i) (f j) :=
    fun j hj => m.low_adj (deg i) (deg j) (fun e => (mem_erase.mp hj).1 (inj e.symm))
  have l := card_le_card_of_injOn (t := anchors G (univ \ i.val) (f i)) (s := univ.erase i) f
    (fun j hj => mem_anchors.mpr ⟨mem_sdiff.mpr
      ⟨mem_univ _,dis i j (mem_erase.mp hj).1.symm⟩,u j hj⟩) inj.injOn
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_coe] at l
  have d := outer (all _ i.property).1 (mem i)
  rw [deg i,degIn] at d
  omega

/-- Unconditional baseline sharpening with explicit residual cases. -/
theorem residual (m : Mule G) : Alternative G ∨
    ((∃ K a b, Near G K a b ∧ Full G K) ∨
      (∃ Q, G.IsNClique 7 Q ∧ Pure G Q ∧ ∃ v ∈ Q, G.degree v = 8)) ∧
    ∀ S : Finset (Finset V), (∀ Q ∈ S, G.IsNClique 7 Q ∧ Pure G Q) → S.card ≤ 3 := by
  by_cases alt : Alternative G
  · exact .inl alt
  have g := minimum_of_mule m
  obtain ⟨Q,q⟩ := minimum_seven g
  refine .inr ⟨?_,pure_limit m alt⟩
  rcases classify g q with p|k|⟨K,a,b,_,u,f⟩
  · exact .inr ⟨Q,q,p,low_of_pure g alt q p⟩
  · exact (alt (.inl k)).elim
  exact .inl ⟨K,a,b,u,f⟩
end BK9.F

end

/-! ## V5.Routes -/

section
open BK9 BK9.Reverse BK9.F

namespace V5

theorem via_cases (seven : Excludes 7) (eight : Excludes 8) : BK9.Statement :=
  remaining.mpr ⟨seven, eight⟩

def FullSevenImpossible : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Mule G → ∀ Q, G.IsNClique 7 Q → Full G Q → False

theorem via_full_seven (outer : Construction) (exclude : FullSevenImpossible) :
    BK9.Statement := by
  apply via_minimality
  intro V _ _ G _ m
  obtain ⟨Q, hQ, h⟩ := high_of_construction outer m
  exact exclude V G m Q hQ h

def ExcludePure : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Mule G → G.CliqueFree 8 → ∀ Q, G.IsNClique 7 Q → Pure G Q → Full G Q → False

def ExcludeEight : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Mule G → ∀ Q, G.IsNClique 8 Q → (∃ K, G.IsNClique 6 K ∧ Disjoint Q K) → False

end V5

end

/-! ## V5.Questions -/

section
open Finset BK9 BK9.Hyper BK9.F BK9.Reverse

namespace V5.Questions

def HighSix {V : Type} [DecidableEq V] (E : Finset (Finset V)) (x : V) : Prop :=
  Rem E 6 x ∧ hdeg E x = 7

structure SixInput {V : Type} [DecidableEq V] (E : Finset (Finset V)) : Prop where
  wellFormed : WF E
  failure : ¬ HCol E 6
  removable : ∃ v, Rem E 6 v
  bound : ∀ v, Rem E 6 v → hdeg E v ≤ 7
  two : ∀ p x y z, HighSix E p → HighSix E x → HighSix E y → HighSix E z →
    OAdj E p x → OAdj E p y → OAdj E p z → x ≠ y → x ≠ z → y ≠ z → False

def SixColours : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (E : Finset (Finset V)),
    SixInput E → ∃ Q, Q.card = 7 ∧ OClique E Q

def ThreeSevens : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Minimum G → G.CliqueFree 8 →
    ∃ S : Finset (Finset V), S.card = 3 ∧ (S : Set (Finset V)).PairwiseDisjoint id ∧
      ∀ Q ∈ S, G.IsNClique 7 Q ∧ Pure G Q ∧ (Q.filter fun v => G.degree v = 9).card ≥ 6

def DisjointSeven : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Minimum G → ∀ Q, G.IsNClique 8 Q → ∃ K, G.IsNClique 7 K ∧ Disjoint Q K

def ForcedPair {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset V) [Fintype V] : Prop :=
  ∃ F L : Finset V, F ∪ L = univ \ Q ∧ Disjoint F L ∧ ColOn G F 3 ∧ ColOn G L 5 ∧
    ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ ¬ G.Adj x y ∧
      (∃ u ∈ Q, G.Adj u x) ∧ (∃ v ∈ Q, G.Adj v y) ∧
      ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj),
        (∀ a b, J.Adj a b ↔ G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧
        Projected J L

def ExteriorFive : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Minimum G → ∀ Q, (G.IsNClique 8 Q ∨ (G.IsNClique 7 Q ∧ Pure G Q ∧ Full G Q)) →
      ForcedPair G Q

end V5.Questions

end

/-! ## Exchange.B.Six -/

section
namespace V5.B.Six

open Finset BK9.Hyper V5.Questions

variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

def Seven (E : Finset (Finset V)) : Prop := ∃ Q, Q.card = 7 ∧ OClique E Q

def IH (E : Finset (Finset V)) : Prop :=
  ∀ F : Finset (Finset V), (verts F).card < (verts E).card → SixInput F → Seven F

def CandSix (E : Finset (Finset V)) (X : Finset V) : Prop :=
  X ⊆ verts E ∧ (∀ e ∈ E, ¬ e ⊆ X) ∧ ∃ d, Rem (inside E (verts E \ X)) 5 d

theorem exists_candSix (hM : SixInput E) : ∃ X, CandSix E X := by
  obtain ⟨v, c, hc1, hc2⟩ := hM.removable
  refine ⟨((verts E).erase v).filter (fun u => c u = 5), ?_, ?_, v, ?_⟩
  · exact (filter_subset _ _).trans (erase_subset _ _)
  · intro e he hsub
    have hv : v ∉ e := fun hv => (mem_erase.mp (mem_filter.mp (hsub hv)).1).1 rfl
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 e (mem_del.mpr ⟨he, hv⟩)
    exact hab ((mem_filter.mp (hsub ha)).2.trans (mem_filter.mp (hsub hb)).2.symm)
  · unfold Rem
    rw [del_inside]
    refine ⟨fun u => if c u < 5 then c u else 0, fun u => ?_, fun e he => ?_⟩
    · by_cases h : c u < 5
      · simp only [h, ite_true]
      · simp only [h, ite_false]
        norm_num
    · obtain ⟨heE, hsub⟩ := mem_inside.mp he
      have hlt : ∀ x ∈ e, c x < 5 := by
        intro x hx
        have h1 := mem_erase.mp (hsub hx)
        have h2 := mem_sdiff.mp h1.2
        have h3 : c x ≠ 5 := fun h => h2.2 (mem_filter.mpr ⟨mem_erase.mpr ⟨h1.1, h2.1⟩, h⟩)
        have := hc1 x
        omega
      have hv : v ∉ e := fun hv => (mem_erase.mp (hsub hv)).1 rfl
      obtain ⟨a, ha, b, hb, hab⟩ := hc2 e (mem_del.mpr ⟨heE, hv⟩)
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [hlt a ha, hlt b hb, ite_true]
      exact hab

theorem ncol_sideSix (hM : SixInput E) {X : Finset V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) : ¬ HCol (inside E (verts E \ X)) 5 := by
  intro h
  refine hM.failure (hcol_add (a := 5) (b := 1) h (hcol_one_of_indep hind) ?_ sdiff_disjoint
    (by norm_num))
  intro e he
  rw [sdiff_union_of_subset hsub]
  exact subset_verts he

theorem rem_liftSix {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) 5 v) : Rem E 6 v := by
  unfold Rem at hr ⊢
  rw [del_inside] at hr
  refine hcol_add (a := 5) (b := 1) (X := (verts E \ X).erase v) (Y := X) (hr.mono ?_) ?_ ?_ ?_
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

theorem edge_of_remSix (hM : SixInput E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) 5 v) : ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X := by
  by_contra hno
  have hno' : ∀ e ∈ E, v ∈ e → ¬ e.erase v ⊆ X := fun e he hv hs => hno ⟨e, he, hv, hs⟩
  unfold Rem at hr
  rw [del_inside] at hr
  refine hM.failure (hcol_add (a := 5) (b := 1) (X := (verts E \ X).erase v) (Y := insert v X) hr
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

theorem rem_memSix (hM : SixInput E) {X : Finset V} {v : V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) (hr : Rem (inside E (verts E \ X)) 5 v) : v ∈ verts E \ X := by
  have h4 := le_hdeg_of_rem (hM.wellFormed.mono (inside_subset _ _)) (ncol_sideSix hM hsub hind) hr
  obtain ⟨e, he, hve⟩ := mem_verts.mp (hdeg_pos_iff.mp (lt_of_lt_of_le (by norm_num) h4))
  exact (mem_inside.mp he).2 hve

theorem hdeg_side_succSix (hM : SixInput E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) 5 v) :
    hdeg (inside E (verts E \ X)) v + 1 ≤ hdeg E v := by
  obtain ⟨e, he, hv, hs⟩ := edge_of_remSix hM hind hr
  exact hdeg_succ_le (inside_subset _ _) he
    (fun h => edge_not_inside hM.wellFormed he hv hs (mem_inside.mp h).2) hv

theorem trade_edgeSix (hM : SixInput E) {X : Finset V} {v : V} (hind : ∀ e ∈ E, ¬ e ⊆ X)
    (hr : Rem (inside E (verts E \ X)) 5 v) (hd : hdeg (inside E (verts E \ X)) v = 6) :
    hdeg E v = 7 ∧ ∃ e ∈ E, v ∈ e ∧ e.erase v ⊆ X ∧
      ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X := by
  have h6 : hdeg E v = 7 := by
    have h1 := hdeg_side_succSix hM hind hr
    have h2 := hM.bound v (rem_liftSix hind hr)
    omega
  obtain ⟨e, he, hv, hs⟩ := edge_of_remSix hM hind hr
  refine ⟨h6, e, he, hv, hs, fun g hg hvg hge => ?_⟩
  by_contra hns
  have hsubset : (inside E (verts E \ X)).filter (fun f => v ∈ f)
      ⊆ ((E.filter fun f => v ∈ f).erase e).erase g := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
    obtain ⟨hfE, hfs⟩ := mem_inside.mp hf1
    exact mem_erase.mpr ⟨fun h : f = g => hns (h ▸ hfs),
      mem_erase.mpr ⟨fun h : f = e => edge_not_inside hM.wellFormed he hv hs (h ▸ hfs),
        mem_filter.mpr ⟨hfE, hf2⟩⟩⟩
  have hcard := card_le_card hsubset
  have hge' : g ∈ (E.filter fun f => v ∈ f).erase e :=
    mem_erase.mpr ⟨hge, mem_filter.mpr ⟨hg, hvg⟩⟩
  rw [card_erase_of_mem hge', card_erase_of_mem (mem_filter.mpr ⟨he, hv⟩)] at hcard
  unfold hdeg at hd h6
  omega

theorem trade_candSix (hM : SixInput E) {X e : Finset V} {v w : V} (hsub : X ⊆ verts E)
    (hind : ∀ e ∈ E, ¬ e ⊆ X) (hr : Rem (inside E (verts E \ X)) 5 v)
    (hvD : v ∈ verts E \ X) (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v) :
    CandSix E (insert v (X.erase w)) ∧ (insert v (X.erase w)).card = X.card := by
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
      · obtain ⟨h1, h2⟩ := pick_spec (hM.wellFormed e' he') hve'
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

noncomputable def hcountSix (E : Finset (Finset V)) (X : Finset V) : ℕ :=
  (X.filter fun v => HighSix E v).card

theorem hcount_swap_eqSix {X : Finset V} {v w : V} (hvX : v ∉ X) (hwX : w ∈ X) (hv : HighSix E v)
    (hw : HighSix E w) : hcountSix E (insert v (X.erase w)) = hcountSix E X := by
  classical
  unfold hcountSix
  have hwm : w ∈ X.filter fun u => HighSix E u := mem_filter.mpr ⟨hwX, hw⟩
  have hvm : v ∉ (X.filter fun u => HighSix E u).erase w :=
    fun h => hvX (mem_filter.mp (mem_erase.mp h).2).1
  rw [filter_insert, ite_eq_left hv, filter_erase, card_insert_of_notMem hvm, card_erase_of_mem hwm]
  have := card_pos.mpr ⟨w, hwm⟩
  omega

theorem hcount_swap_ltSix {X : Finset V} {v w : V} (hvX : v ∉ X) (hv : HighSix E v)
    (hw : ¬ HighSix E w) : hcountSix E X < hcountSix E (insert v (X.erase w)) := by
  classical
  unfold hcountSix
  have hwm : w ∉ X.filter fun u => HighSix E u := fun h => hw (mem_filter.mp h).2
  have hvm : v ∉ X.filter fun u => HighSix E u := fun h => hvX (mem_filter.mp h).1
  rw [filter_insert, ite_eq_left hv, filter_erase, erase_eq_of_notMem hwm, card_insert_of_notMem hvm]
  omega

def Cl1Six (E : Finset (Finset V)) (X : Finset V) : Prop :=
  CandSix E X ∧ ∀ Y, CandSix E Y → Y.card ≤ X.card

def Cl2Six (E : Finset (Finset V)) (X : Finset V) : Prop :=
  Cl1Six E X ∧ ∀ Y, Cl1Six E Y → hcountSix E Y ≤ hcountSix E X

def Cl3Six (E : Finset (Finset V)) (X : Finset V) : Prop :=
  Cl2Six E X ∧ ∀ Y, Cl2Six E Y → (Active E X).card ≤ (Active E Y).card
theorem exists_cl3Six (hM : SixInput E) : ∃ X, Cl3Six E X := by
  have h1 : ∃ X, Cl1Six E X :=
    exists_max_of (P := CandSix E) card (verts E) (fun X h => h.1) (exists_candSix hM)
  have h2 : ∃ X, Cl2Six E X :=
    exists_max_of (P := Cl1Six E) (hcountSix E) (verts E) (fun X h => h.1.1) h1
  exact exists_min_of (P := Cl2Six E) (fun X => (Active E X).card) (verts E)
    (fun X h => h.1.1.1) h2

theorem trade_cl2Six (hM : SixInput E) {X e : Finset V} {v w : V} (hX : Cl2Six E X)
    (hr : Rem (inside E (verts E \ X)) 5 v) (hd : hdeg (inside E (verts E \ X)) v = 6)
    (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v) :
    HighSix E w ∧ Cl2Six E (insert v (X.erase w)) := by
  have hsub := hX.1.1.1
  have hind := hX.1.1.2.1
  have hvD := rem_memSix hM hsub hind hr
  have hvH : HighSix E v := ⟨rem_liftSix hind hr, (trade_edgeSix hM hind hr hd).1⟩
  obtain ⟨hc, hcard⟩ := trade_candSix hM hsub hind hr hvD hs hoth hw hwv
  have hwX : w ∈ X := hs (mem_erase.mpr ⟨hwv, hw⟩)
  have hvX : v ∉ X := (mem_sdiff.mp hvD).2
  have hc1 : Cl1Six E (insert v (X.erase w)) :=
    ⟨hc, fun Y hY => by rw [hcard]; exact hX.1.2 Y hY⟩
  have hwH : HighSix E w := by
    by_contra hn
    have h1 := hcount_swap_ltSix (X := X) hvX hvH hn
    have h2 := hX.2 _ hc1
    omega
  exact ⟨hwH, hc1, fun Y hY => by rw [hcount_swap_eqSix hvX hwX hvH hwH]; exact hX.2 Y hY⟩

theorem trade_cl3Six (hM : SixInput E) {X e : Finset V} {v w : V} (hX : Cl3Six E X)
    (hr : Rem (inside E (verts E \ X)) 5 v) (hd : hdeg (inside E (verts E \ X)) v = 6)
    (he : e ∈ E) (hv : v ∈ e) (hs : e.erase v ⊆ X)
    (hoth : ∀ g ∈ E, v ∈ g → g ≠ e → g ⊆ verts E \ X) (hw : w ∈ e) (hwv : w ≠ v)
    (h3 : 3 ≤ e.card) :
    Cl3Six E (insert v (X.erase w)) ∧ Active E (insert v (X.erase w)) = Active E X := by
  have hsub := hX.1.1.1.1
  have hind := hX.1.1.1.2.1
  have hvD := rem_memSix hM hsub hind hr
  have hc2 := (trade_cl2Six hM hX.1 hr hd hs hoth hw hwv).2
  have hsubA := trade_active hind hvD he hv hs hoth hw hwv h3
  have heq := eq_of_subset_of_card_le hsubA (hX.2 _ hc2)
  exact ⟨⟨hc2, fun Y hY => by rw [heq]; exact hX.2 Y hY⟩, heq⟩

theorem key_memSix (hM : SixInput E) {X X₀ : Finset V} {v v' : V} (hX : Cl3Six E X)
    (hAct : Active E X = Active E X₀)
    (hmax : ∀ Y, Cl3Six E Y ∧ Active E Y = Active E X₀ →
      ((verts E \ Y) ∩ X₀).card ≤ ((verts E \ X) ∩ X₀).card)
    (hr : Rem (inside E (verts E \ X)) 5 v) (hd : hdeg (inside E (verts E \ X)) v = 6)
    (hv' : HighSix E v') (hadj : OAdj E v v') (hv'X : v' ∉ X)
    {t : V} (ht : HighSix E t) (at' : OAdj E v t) (tx : t ∉ X) (vt : v' ≠ t) : v ∈ X₀ := by
  have hsub := hX.1.1.1.1
  have hind := hX.1.1.1.2.1
  have hvD := rem_memSix hM hsub hind hr
  obtain ⟨h6, e, he, hv, hs, hoth⟩ := trade_edgeSix hM hind hr hd
  have hvH : HighSix E v := ⟨rem_liftSix hind hr, h6⟩
  obtain ⟨w, hw1, hwv⟩ : ∃ w, w ∈ e ∧ w ≠ v := ⟨_, pick_spec (hM.wellFormed e he) hv⟩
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
    obtain ⟨hc3, hA'⟩ := trade_cl3Six hM hX hr hd he hv hs hoth hw1 hwv h3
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
    have h2 := hM.wellFormed e he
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
    have hwH := (trade_cl2Six hM hX.1 hr hd hs hoth hw1 hwv).1
    have hadj2 : OAdj E v w := ⟨hwv.symm, by rw [hee]; exact he⟩
    exact hM.two v w v' t hvH hwH hv' ht hadj2 hadj at' (fun e => hv'X (e ▸ hwX))
      (fun e => tx (e ▸ hwX)) vt

theorem selectSix [Fintype V] (hM : SixInput E) :
    ∃ Q, Q.card = 6 ∧ OClique E Q ∧ ∀ u ∈ Q, Rem E 6 u := by
  obtain ⟨X₀, hX₀⟩ := exists_cl3Six hM
  obtain ⟨X, ⟨hX, hAct⟩, hmax⟩ :=
    exists_max_of (P := fun X => Cl3Six E X ∧ Active E X = Active E X₀)
      (fun X => ((verts E \ X) ∩ X₀).card) (verts E) (fun X h => h.1.1.1.1.1) ⟨X₀, hX₀, rfl⟩
  have hmax' : ∀ Y, Cl3Six E Y ∧ Active E Y = Active E X₀ →
      ((verts E \ Y) ∩ X₀).card ≤ ((verts E \ X) ∩ X₀).card := hmax
  have hsub := hX.1.1.1.1
  have hind := hX.1.1.1.2.1
  have hhigh : ∀ v, Rem (inside E (verts E \ X)) 5 v →
      hdeg (inside E (verts E \ X)) v = 6 → HighSix E v :=
    fun v hr hd => ⟨rem_liftSix hind hr, (trade_edgeSix hM hind hr hd).1⟩
  let L := inside E (verts E \ X)
  have hi : ∀ {v}, High L v → HighSix E v := fun {v} h => hhigh v h.1 h.2
  have adj : ∀ {v u}, OAdj L v u → OAdj E v u :=
    fun h => ⟨h.1,(mem_inside.mp h.2).1⟩
  have off : ∀ {v u}, OAdj L v u → u ∉ X :=
    fun h => (mem_sdiff.mp ((mem_inside.mp h.2).2 (mem_insert_of_mem (mem_singleton_self _)))).2
  have pin : ∀ {v a b}, High L v → High L a → High L b →
      OAdj L v a → OAdj L v b → a ≠ b → v ∈ X₀ :=
    fun hv ha hb va vb ab =>
      key_memSix hM hX hAct hmax' hv.1 hv.2 (hi ha) (adj va) (off va) (hi hb) (adj vb) (off vb) ab
  have sep : ∀ {u v}, u ∈ X₀ → v ∈ X₀ → OAdj L u v → False := by
    intro u v hu hv huv
    exact hX₀.1.1.1.2.1 _ (adj huv).2 (insert_subset hu (singleton_subset_iff.mpr hv))
  have hyp : BK9.Branch.Hyp L := by
    refine ⟨⟨hM.wellFormed.mono (inside_subset _ _), ncol_sideSix hM hsub hind, hX.1.1.1.2.2,
      ?_⟩, ?_, ?_, ?_⟩
    · intro v hr
      exact Nat.le_of_succ_le_succ ((hdeg_side_succSix hM hind hr).trans (hM.bound v (rem_liftSix hind hr)))
    · intro p a b c hp ha hb hc pa pb pc
      exact hM.two p a b c (hi hp) (hi ha) (hi hb) (hi hc) (adj pa) (adj pb) (adj pc)
    · intro a b c w ha hb hc ab ac bc _ _ _
      exact sep (pin ha hb hc ab ac bc.1) (pin hb ha hc ab.symm bc ac.1) ab
    · intro S ne highs deg
      have sub : S ⊆ X₀ := by
        intro v hv
        obtain ⟨a,ha,b,hb,ab,va,vb⟩ := deg v hv
        exact pin (highs v hv) (highs a ha) (highs b hb) va vb ab
      obtain ⟨v,hv⟩ := ne
      obtain ⟨a,ha,_,_,_,va,_⟩ := deg v hv
      exact (sep (sub hv) (sub ha) va).elim
  obtain ⟨Q,n,k⟩ := BK9.Branch.five V L hyp
  obtain ⟨d,hd⟩ := hyp.exR
  have dq : d ∈ Q := by
    by_contra nd
    obtain ⟨c,lt,ok⟩ := hd
    have inj : Set.InjOn c (Q : Set V) := by
      intro u hu v hv e
      by_contra hne
      exact pair_col ok (k u hu v hv hne) (fun h => nd (h ▸ hu)) (fun h => nd (h ▸ hv)) e
    have le := card_le_card_of_injOn c (fun u _ => mem_range.mpr (lt u)) inj
    rw [card_range, n] at le
    omega
  exact ⟨Q,n,fun u hu v hv ne => (mem_inside.mp (k u hu v hv ne)).1,
    fun u hu => rem_liftSix hind (BK9.Branch.b1_all_rem hyp n k dq hd u hu)⟩

theorem rem_degSix (hM : SixInput E) {u : V} (hr : Rem E 6 u) : hdeg E u = 6 ∨ hdeg E u = 7 := by
  have h1 := le_hdeg_of_rem hM.wellFormed hM.failure hr
  have h2 := hM.bound u hr
  omega

theorem clique_high_leSix (hM : SixInput E) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) : (Q.filter fun u => hdeg E u = 7).card ≤ 3 := by
  let S := Q.filter fun u => hdeg E u = 7
  by_contra h
  have n : 3 < S.card := Nat.lt_of_not_le h
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ :=
    two_lt_card_iff.mp (show 2 < (S.erase p).card by rw [card_erase_of_mem hp]; omega)
  simp only [S, mem_erase, mem_filter] at hp ha hb hc
  exact hM.two p a b c ⟨hQr p hp.1,hp.2⟩ ⟨hQr a ha.2.1,ha.2.2⟩
    ⟨hQr b hb.2.1,hb.2.2⟩ ⟨hQr c hc.2.1,hc.2.2⟩
    ⟨ha.1.symm,hQ p hp.1 a ha.2.1 ha.1.symm⟩
    ⟨hb.1.symm,hQ p hp.1 b hb.2.1 hb.1.symm⟩
    ⟨hc.1.symm,hQ p hp.1 c hc.2.1 hc.1.symm⟩ ab ac bc

theorem clique_low_of_cardSix (hM : SixInput E) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {K' : Finset V} (hK : K' ⊆ Q) (h3 : 4 ≤ K'.card) :
    ∃ u ∈ K', hdeg E u = 6 := by
  by_contra hno
  have hsub : K' ⊆ Q.filter fun u => hdeg E u = 7 := by
    intro u hu
    refine mem_filter.mpr ⟨hK hu, (rem_degSix hM (hQr u (hK hu))).resolve_left fun h5 => ?_⟩
    exact hno ⟨u, hu, h5⟩
  have h1 := card_le_card hsub
  have h2 := clique_high_leSix hM hQ hQr
  omega

theorem clique_three_lowSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) : 3 ≤ (Q.filter fun u => hdeg E u = 6).card := by
  have h1 := clique_high_leSix hM hQ hQr
  have h2 : (Q.filter fun u => ¬ hdeg E u = 6) ⊆ Q.filter fun u => hdeg E u = 7 := by
    intro u hu
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huQ, (rem_degSix hM (hQr u huQ)).resolve_left hu5⟩
  have h3 := card_le_card h2
  have h4 := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 6)
  omega

open Classical in

noncomputable def blockedAtSix (E₁ : Finset (Finset V)) (Q : Finset V) (c : V → ℕ) (u : V) :
    Finset ℕ :=
  (range 6).filter fun d => ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d

theorem mem_blockedAtSix {E₁ : Finset (Finset V)} {Q : Finset V} {c : V → ℕ} {u : V} {d : ℕ} :
    d ∈ blockedAtSix E₁ Q c u ↔
      d < 6 ∧ ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  simp only [blockedAtSix, mem_filter, mem_range]

theorem blockedAt_cardSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) (c : V → ℕ) {u : V} (hu : u ∈ Q) :
    (blockedAtSix E₁ Q c u).card + 5 ≤ hdeg E u := by
  have hsub : blockedAtSix E₁ Q c u ⊆
      ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)) := by
    intro d hd
    obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAtSix.mp hd
    obtain ⟨hp1, hp2⟩ := pick_spec (hM.wellFormed e (h₁ he)) (mem_of_inter_eq heQ)
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heQ⟩, hall _ hp1 hp2⟩
  have hsub2 : (E₁.filter fun e => e ∩ Q = {u}) ⊆ qrest E Q u := by
    intro e he
    obtain ⟨he, heQ⟩ := mem_filter.mp he
    exact mem_qrest_of_inter (h₁ he) heQ
  have h1 := card_le_card hsub
  have h2 : ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)).card
      ≤ (E₁.filter fun e => e ∩ Q = {u}).card := card_image_le
  have h3 := card_le_card hsub2
  have h4 := qrest_card hQ hu
  omega

theorem clique_extendSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) {c : V → ℕ}
    (hc1 : ∀ v, c v < 6) (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    (hno : ¬ ∃ d, d < 6 ∧ ∀ u ∈ Q, ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d) :
    HCol E₁ 6 := by

  have hLc : ∀ u ∈ Q, 11 ≤ (range 6 \ blockedAtSix E₁ Q c u).card + hdeg E u := by
    intro u hu
    have hsub : blockedAtSix E₁ Q c u ⊆ range 6 := fun d hd =>
      mem_range.mpr (mem_blockedAtSix.mp hd).1
    have h1 := card_sdiff_add_card_eq_card hsub
    rw [card_range] at h1
    have h2 := blockedAt_cardSix hM hQc hQ h₁ c hu
    omega

  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 6 \ blockedAtSix E₁ Q c u).card := by
    intro K' hK
    have hle := card_le_card hK
    rw [hQc] at hle
    have hone : ∀ u ∈ K', (range 6 \ blockedAtSix E₁ Q c u).card
        ≤ (K'.biUnion fun u => range 6 \ blockedAtSix E₁ Q c u).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem (fun u => range 6 \ blockedAtSix E₁ Q c u) hu)
    rcases Nat.lt_or_ge K'.card 6 with h5 | h5
    · rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simp
      · by_cases h3 : K'.card ≤ 4
        · have := hone u hu
          have := hLc u (hK hu)
          have := hM.bound u (hQr u (hK hu))
          omega
        · obtain ⟨w, hw, hw5⟩ := clique_low_of_cardSix hM hQ hQr hK (by omega)
          have := hone w hw
          have := hLc w (hK hw)
          omega
    · have hKQ : K' = Q := eq_of_subset_of_card_le hK (by omega)
      rw [hKQ, hQc]
      have hsub : range 6 ⊆ Q.biUnion fun u => range 6 \ blockedAtSix E₁ Q c u := by
        intro d hd
        by_contra hnot
        refine hno ⟨d, mem_range.mp hd, fun u hu => ?_⟩
        by_contra hnb
        exact hnot (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hd, fun hb =>
          hnb (mem_blockedAtSix.mp hb).2⟩⟩)
      have := card_le_card hsub
      rw [card_range] at this
      exact this
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ u ∈ Q, γ u < 6 ∧ γ u ∉ blockedAtSix E₁ Q c u := by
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
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wellFormed e (h₁ he)) hue
        have hpQ : pick u e ∉ Q := fun h => hp2 (h2' _ hp1 h)
        by_cases hall' : ∀ s ∈ e, s ≠ u → c s = c (pick u e)
        · refine ⟨u, hue, pick u e, hp1, ?_⟩
          simp only [huQ, hpQ, ite_true, ite_false]
          intro h
          exact (hγ u huQ).2 (mem_blockedAtSix.mpr ⟨(hγ u huQ).1, e, he, heQ, fun s hs hsu =>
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

theorem clique_blockedSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {c : V → ℕ} (hc1 : ∀ v, c v < 6)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 6 ∧ ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  by_contra hno
  exact hM.failure (clique_extendSix hM hQc hQ hQr (Subset.refl E) hc1 hc2 hno)

theorem clique_exists_colSix (_hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6)
    (hQr : ∀ u ∈ Q, Rem E 6 u) :
    ∃ c : V → ℕ, (∀ v, c v < 6) ∧ ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b := by
  have hne : Q.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u, hu⟩ := hne
  obtain ⟨c, hc1, hc2⟩ := hQr u hu
  exact ⟨c, hc1, fun e he hd => hc2 e (mem_del.mpr ⟨he, fun hue => disjoint_left.mp hd hue hu⟩)⟩

theorem clique_low_edgeSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {u : V} (hu : u ∈ Q) (hlow : hdeg E u = 6) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  have hcard := qrest_card hQ hu
  have h1 : (qrest E Q u).card = 1 := by omega
  obtain ⟨e, he⟩ := card_eq_one.mp h1
  obtain ⟨c, hc1, hc2⟩ := clique_exists_colSix hM hQc hQr
  obtain ⟨d, -, hd⟩ := clique_blockedSix hM hQc hQ hQr hc1 hc2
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

open Classical in

noncomputable def tailsSix (E : Finset (Finset V)) (Q : Finset V) : Finset V :=
  (verts E).filter fun s => ∃ u ∈ Q, hdeg E u = 6 ∧ ∃ e ∈ E, e ∩ Q = {u} ∧ s ∈ e ∧ s ≠ u

theorem mem_tailsSix {Q : Finset V} {s : V} :
    s ∈ tailsSix E Q ↔ ∃ u ∈ Q, hdeg E u = 6 ∧ ∃ e ∈ E, e ∩ Q = {u} ∧ s ∈ e ∧ s ≠ u := by
  simp only [tailsSix, mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨u, hu, h5, e, he, hQ, hs, hsu⟩
    exact ⟨mem_verts.mpr ⟨e, he, hs⟩, u, hu, h5, e, he, hQ, hs, hsu⟩

theorem tails_notMemSix {Q : Finset V} {s : V} (hs : s ∈ tailsSix E Q) : s ∉ Q := by
  obtain ⟨u, -, -, e, -, hQ, hse, hsu⟩ := mem_tailsSix.mp hs
  intro hsQ
  have : s ∈ e ∩ Q := mem_inter.mpr ⟨hse, hsQ⟩
  rw [hQ, mem_singleton] at this
  exact hsu this

theorem tails_remSix (hM : SixInput E) {Q : Finset V} (hQr : ∀ u ∈ Q, Rem E 6 u) {s : V}
    (hs : s ∈ tailsSix E Q) : Rem E 6 s := by
  obtain ⟨u, hu, h5, e, he, hQ, hse, hsu⟩ := mem_tailsSix.mp hs
  exact rem_of_edge hM.wellFormed hM.failure (hQr u hu) h5.le he (mem_of_inter_eq hQ) hse hsu

theorem tails_of_lowSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {u : V} (hu : u ∈ Q) (h5 : hdeg E u = 6) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ (e.erase u).Nonempty ∧ e.erase u ⊆ tailsSix E Q ∧
      (∀ g ∈ E, g ∩ Q = {u} → g = e) ∧
      ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  obtain ⟨e, he, heQ, huniq⟩ := clique_low_edgeSix hM hQc hQ hQr hu h5
  have hue := mem_of_inter_eq heQ
  refine ⟨e, he, heQ, ?_, ?_, ?_, huniq⟩
  · rw [← card_pos, card_erase_of_mem hue]
    have := hM.wellFormed e he
    omega
  · intro s hs
    exact mem_tailsSix.mpr ⟨u, hu, h5, e, he, heQ, (mem_erase.mp hs).2, (mem_erase.mp hs).1⟩
  · intro g hg hgQ
    rcases huniq g hg (mem_of_inter_eq hgQ) with h | ⟨u', hu', hne, rfl⟩
    · exact h
    · exfalso
      have : u' ∈ ({u, u'} : Finset V) ∩ Q := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgQ, mem_singleton] at this
      exact hne this

theorem tails_nonemptySix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) : (tailsSix E Q).Nonempty := by
  have h3 := clique_three_lowSix hM hQc hQ hQr
  obtain ⟨u, hu⟩ : (Q.filter fun u => hdeg E u = 6).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨huQ, h5⟩ := mem_filter.mp hu
  obtain ⟨e, -, -, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_lowSix hM hQc hQ hQr huQ h5
  exact ⟨s, hsub hs⟩

theorem tails_monoSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {c : V → ℕ} (hc1 : ∀ v, c v < 6)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 6 ∧ (∀ s ∈ tailsSix E Q, c s = d) ∧
      ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  obtain ⟨d, hd, hall⟩ := clique_blockedSix hM hQc hQ hQr hc1 hc2
  refine ⟨d, hd, fun s hs => ?_, hall⟩
  obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tailsSix.mp hs
  obtain ⟨e', he', he'Q, hcol⟩ := hall u hu
  obtain ⟨e₀, -, -, -, -, key, -⟩ := tails_of_lowSix hM hQc hQ hQr hu h5
  have h1 := key e he heQ
  have h2 := key e' he' he'Q
  rw [h1] at hse
  rw [h2] at hcol
  exact hcol s hse hsu

noncomputable def b1_JSix (E : Finset (Finset V)) (Q : Finset V) : Finset (Finset V) :=
  insert (tailsSix E Q) (b1_D E Q)

theorem b1_mem_JSix {Q e : Finset V} :
    e ∈ b1_JSix E Q ↔ e = tailsSix E Q ∨ (e ∈ E ∧ Disjoint e Q) := by
  simp only [b1_JSix, mem_insert, b1_mem_D]

theorem b1_notMem_of_mem_JSix {Q e : Finset V} (he : e ∈ b1_JSix E Q) {u : V} (hu : u ∈ Q) :
    u ∉ e := by
  rcases b1_mem_JSix.mp he with rfl | ⟨-, hdis⟩
  · exact fun h => tails_notMemSix h hu
  · exact fun h => disjoint_left.mp hdis h hu

theorem b1_wfSix (hM : SixInput E) {Q : Finset V} (h2 : 2 ≤ (tailsSix E Q).card) : WF (b1_JSix E Q) := by
  intro e he
  rcases b1_mem_JSix.mp he with rfl | ⟨he, -⟩
  · exact h2
  · exact hM.wellFormed e he

theorem b1_ncolSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) : ¬ HCol (b1_JSix E Q) 6 := by
  rintro ⟨c, hc1, hc2⟩
  obtain ⟨d, -, hd, -⟩ := tails_monoSix hM hQc hQ hQr hc1
    (fun e he hdis => hc2 e (b1_mem_JSix.mpr (Or.inr ⟨he, hdis⟩)))
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (b1_mem_JSix.mpr (Or.inl rfl))
  exact hab ((hd a ha).trans (hd b hb).symm)

theorem b1_rem_tailSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {s : V} (hs : s ∈ tailsSix E Q) : Rem (b1_JSix E Q) 6 s := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_colSix hM hQc hQr
  refine ⟨c, hc1, fun e he => ?_⟩
  obtain ⟨heJ, hse⟩ := mem_del.mp he
  rcases b1_mem_JSix.mp heJ with rfl | ⟨he, hdis⟩
  · exact absurd hs hse
  · exact hc2 e he hdis

theorem b1_liftSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {w : V} (hw : Rem (b1_JSix E Q) 6 w) : Rem E 6 w := by
  obtain ⟨c, hc1, hc2⟩ := hw
  refine clique_extendSix hM hQc hQ hQr (E₁ := del E w) (fun e he => (mem_del.mp he).1) hc1 ?_ ?_
  · intro e he hdis
    obtain ⟨heE, hwe⟩ := mem_del.mp he
    exact hc2 e (mem_del.mpr ⟨b1_mem_JSix.mpr (Or.inr ⟨heE, hdis⟩), hwe⟩)
  · rintro ⟨d, -, hd⟩
    have key : ∀ s ∈ tailsSix E Q, c s = d ∧ s ≠ w := by
      intro s hs
      obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tailsSix.mp hs
      obtain ⟨e', he', he'Q, hcol⟩ := hd u hu
      obtain ⟨he'E, hwe'⟩ := mem_del.mp he'
      obtain ⟨e₀, -, -, -, -, uniq, -⟩ := tails_of_lowSix hM hQc hQ hQr hu h5
      have h1 : e = e₀ := uniq e he heQ
      have h2 : e' = e₀ := uniq e' he'E he'Q
      have hse' : s ∈ e' := by
        rw [h2, ← h1]
        exact hse
      exact ⟨hcol s hse' hsu, fun h : s = w => hwe' (h ▸ hse')⟩
    have hwS : w ∉ tailsSix E Q := fun h => (key w h).2 rfl
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨b1_mem_JSix.mpr (Or.inl rfl), hwS⟩)
    exact hab ((key a ha).1.trans (key b hb).1.symm)

theorem b1_hdeg_J_leSix {Q : Finset V} (v : V) :
    hdeg (b1_JSix E Q) v ≤ hdeg (b1_D E Q) v + 1 := by
  unfold hdeg b1_JSix
  rw [filter_insert]
  split_ifs
  · exact card_insert_le _ _
  · omega

theorem b1_hdeg_J_notMemSix {Q : Finset V} {v : V} (hv : v ∉ tailsSix E Q) :
    hdeg (b1_JSix E Q) v ≤ hdeg (b1_D E Q) v := by
  unfold hdeg b1_JSix
  rw [filter_insert]
  simp only [hv, ite_false]
  exact le_rfl

theorem b1_hdeg_leSix {Q : Finset V} (v : V) : hdeg (b1_JSix E Q) v ≤ hdeg E v := by
  by_cases hv : v ∈ tailsSix E Q
  · obtain ⟨u, hu, -, e, he, heQ, hve, -⟩ := mem_tailsSix.mp hv
    have h1 := b1_hdeg_J_leSix (E := E) (Q := Q) v
    have h2 := b1_hdeg_D_add (E := E) (Q := Q) (v := v) (T := {e}) (by
      intro e' he'
      rw [mem_singleton] at he'
      subst he'
      exact ⟨he, hve, fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ) hu⟩)
    rw [card_singleton] at h2
    omega
  · exact (b1_hdeg_J_notMemSix hv).trans (hdeg_mono b1_D_sub v)

theorem b1_hdeg_twoSix {Q : Finset V} {v : V} {e₁ e₂ : Finset V} (h1 : e₁ ∈ E) (h2 : e₂ ∈ E)
    (hne : e₁ ≠ e₂) (hv1 : v ∈ e₁) (hv2 : v ∈ e₂) (hd1 : ¬ Disjoint e₁ Q)
    (hd2 : ¬ Disjoint e₂ Q) : hdeg (b1_JSix E Q) v + 1 ≤ hdeg E v := by
  have h1' := b1_hdeg_J_leSix (E := E) (Q := Q) v
  have h2' := b1_hdeg_D_add (E := E) (Q := Q) (v := v) (T := {e₁, e₂}) (by
    intro e he
    rw [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨h1, hv1, hd1⟩
    · exact ⟨h2, hv2, hd2⟩)
  rw [card_pair hne] at h2'
  omega

theorem b1_pair_falseSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {p q : V} (hS : tailsSix E Q = {p, q})
    (hp : hdeg (b1_JSix E Q) p = 7) (hq : hdeg (b1_JSix E Q) q = 7) : False := by
  have h3 := clique_three_lowSix hM hQc hQ hQr
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    two_lt_card_iff.mp (by omega : 2 < (Q.filter fun u => hdeg E u = 6).card)
  simp only [mem_filter] at ha hb hc
  have hedge : ∀ u ∈ Q, hdeg E u = 6 →
      (∃ e ∈ E, e ∩ Q = {u} ∧ p ∈ e) ∨ (∃ e ∈ E, e ∩ Q = {u} ∧ q ∈ e) := by
    intro u hu h5
    obtain ⟨e, he, heQ, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_lowSix hM hQc hQ hQr hu h5
    have hsS := hsub hs
    rw [hS, mem_insert, mem_singleton] at hsS
    have hse := (mem_erase.mp hs).2
    rcases hsS with h | h
    · exact Or.inl ⟨e, he, heQ, h ▸ hse⟩
    · exact Or.inr ⟨e, he, heQ, h ▸ hse⟩
  have hshare : ∀ x ∈ tailsSix E Q, hdeg (b1_JSix E Q) x = 7 → ∀ u ∈ Q, ∀ u' ∈ Q, u ≠ u' →
      (∃ e ∈ E, e ∩ Q = {u} ∧ x ∈ e) → (∃ e ∈ E, e ∩ Q = {u'} ∧ x ∈ e) → False := by
    rintro x hx hx6 u hu u' hu' hne ⟨e, he, heQ, hxe⟩ ⟨e', he', heQ', hxe'⟩
    have hee : e ≠ e' := by
      rintro rfl
      rw [heQ] at heQ'
      exact hne (singleton_injective heQ')
    have h1 := b1_hdeg_twoSix (Q := Q) he he' hee hxe hxe'
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ) hu)
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ') hu')
    have h2 := hM.bound x (tails_remSix hM hQr hx)
    omega
  have hpS : p ∈ tailsSix E Q := by
    rw [hS]
    simp
  have hqS : q ∈ tailsSix E Q := by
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

theorem b1_mhypSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) (h2 : 2 ≤ (tailsSix E Q).card) : SixInput (b1_JSix E Q) := by
  have lift6 : ∀ v, Rem (b1_JSix E Q) 6 v → hdeg (b1_JSix E Q) v = 7 →
      Rem E 6 v ∧ hdeg E v = 7 := by
    intro v hr h6
    have hr' := b1_liftSix hM hQc hQ hQr hr
    have h1 := hM.bound v hr'
    have h2 := b1_hdeg_leSix (E := E) (Q := Q) v
    exact ⟨hr', by omega⟩
  refine ⟨b1_wfSix hM h2, b1_ncolSix hM hQc hQ hQr, ?_, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := tails_nonemptySix hM hQc hQ hQr
    exact ⟨s, b1_rem_tailSix hM hQc hQr hs⟩
  · intro v hr
    exact (b1_hdeg_leSix v).trans (hM.bound v (b1_liftSix hM hQc hQ hQr hr))
  · intro v a b c hv ha hb hc va vb vc
    have adj {x y} (hx : HighSix (b1_JSix E Q) x) (hy : HighSix (b1_JSix E Q) y)
        (ad : OAdj (b1_JSix E Q) x y) : OAdj E x y := by
      rcases b1_mem_JSix.mp ad.2 with h|h
      · exact (b1_pair_falseSix hM hQc hQ hQr h.symm hx.2 hy.2).elim
      exact ⟨ad.1,h.1⟩
    exact hM.two v a b c (lift6 _ hv.1 hv.2) (lift6 _ ha.1 ha.2) (lift6 _ hb.1 hb.2)
      (lift6 _ hc.1 hc.2) (adj hv ha va) (adj hv hb vb) (adj hv hc vc)

theorem b1_verts_ltSix {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q) :
    (verts (b1_JSix E Q)).card < (verts E).card := by
  obtain ⟨u, hu⟩ : Q.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u', hu', hne⟩ := exists_mem_ne (by omega : 1 < Q.card) u
  refine card_lt_card ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
    rcases b1_mem_JSix.mp he with rfl | ⟨he, -⟩
    · obtain ⟨-, -, -, e, he, -, hxe', -⟩ := mem_tailsSix.mp hxe
      exact mem_verts.mpr ⟨e, he, hxe'⟩
    · exact mem_verts.mpr ⟨e, he, hxe⟩
  · intro hsub
    have hmem : u ∈ verts (b1_JSix E Q) :=
      hsub (mem_verts.mpr ⟨{u, u'}, hQ u hu u' hu' hne.symm, by simp⟩)
    obtain ⟨e, he, hue⟩ := mem_verts.mp hmem
    exact b1_notMem_of_mem_JSix he hu hue

theorem b1_matesSix {G : Finset (Finset V)} (hwf : WF G) {K : Finset V} (hKc : K.card = 7)
    (hK : OClique G K) {w : V} (hw : w ∈ K) (hr : Rem G 6 w) (hd : hdeg G w ≤ 7) {m₁ m₂ : V}
    (h1 : m₁ ∈ K) (h2 : m₂ ∈ K) (h1w : m₁ ≠ w) (h2w : m₂ ≠ w) (h12 : m₁ ≠ m₂) :
    Rem G 6 m₁ ∨ Rem G 6 m₂ := by
  obtain ⟨c, hc1, hc2⟩ := hr

  have hdiff : ∀ x ∈ K, ∀ y ∈ K, x ≠ w → y ≠ w → x ≠ y → c x ≠ c y := by
    intro x hx y hy hxw hyw hxy
    have hmem : ({x, y} : Finset V) ∈ del G w := by
      refine mem_del.mpr ⟨hK x hx y hy hxy, ?_⟩
      rw [mem_insert, mem_singleton]
      rintro (h | h)
      · exact hxw h.symm
      · exact hyw h.symm
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ hmem
    rw [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hab
    · exact hab.symm
    · exact absurd rfl hab

  have hgood : ∀ m, (¬ ∃ g ∈ G, w ∈ g ∧ m ∉ g ∧ ∀ s ∈ g, s ≠ w → c s = c m) → Rem G 6 m := by
    intro m hno
    refine ⟨Function.update c w (c m), fun x => ?_, fun g hg => ?_⟩
    · by_cases h : x = w
      · subst h
        rw [Function.update_self]
        exact hc1 m
      · rw [Function.update_of_ne h]
        exact hc1 x
    · obtain ⟨hgG, hmg⟩ := mem_del.mp hg
      by_cases hwg : w ∈ g
      · by_contra hcon
        refine hno ⟨g, hgG, hwg, hmg, fun s hs hsw => ?_⟩
        by_contra hne
        refine hcon ⟨s, hs, w, hwg, ?_⟩
        rw [Function.update_of_ne hsw, Function.update_self]
        exact hne
      · obtain ⟨x, hx, y, hy, hxy⟩ := hc2 g (mem_del.mpr ⟨hgG, hwg⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        rw [Function.update_of_ne (fun h : x = w => hwg (h ▸ hx)),
          Function.update_of_ne (fun h : y = w => hwg (h ▸ hy))]
        exact hxy
  by_contra hcon
  have hn1 : ¬ Rem G 6 m₁ := fun h => hcon (Or.inl h)
  have hn2 : ¬ Rem G 6 m₂ := fun h => hcon (Or.inr h)
  have hb1 : ∃ g ∈ G, w ∈ g ∧ m₁ ∉ g ∧ ∀ s ∈ g, s ≠ w → c s = c m₁ := by
    by_contra h
    exact hn1 (hgood m₁ h)
  have hb2 : ∃ g ∈ G, w ∈ g ∧ m₂ ∉ g ∧ ∀ s ∈ g, s ≠ w → c s = c m₂ := by
    by_contra h
    exact hn2 (hgood m₂ h)
  obtain ⟨g₁, hg₁, hwg₁, hm₁, hall₁⟩ := hb1
  obtain ⟨g₂, hg₂, hwg₂, hm₂, hall₂⟩ := hb2

  have hq : ∀ m ∈ K, m ≠ w → ∀ g ∈ G, w ∈ g → m ∉ g → (∀ s ∈ g, s ≠ w → c s = c m) →
      g ∈ qrest G K w := by
    intro m hm hmw g hg hwg hmg hall
    refine mem_qrest.mpr ⟨hg, hwg, fun u' hu' hne heq => ?_⟩
    have hu'g : u' ∈ g := by
      rw [heq]
      simp
    have hu'm : u' ≠ m := by
      rintro rfl
      exact hmg hu'g
    exact hdiff u' hu' m hm hne hmw hu'm (hall u' hu'g hne)
  have hcard := qrest_card hK hw
  have hle : (qrest G K w).card ≤ 1 := by omega
  have heq : g₁ = g₂ := card_le_one.mp hle g₁ (hq m₁ h1 h1w g₁ hg₁ hwg₁ hm₁ hall₁) g₂
    (hq m₂ h2 h2w g₂ hg₂ hwg₂ hm₂ hall₂)
  obtain ⟨hp1, hp2⟩ := pick_spec (hwf g₁ hg₁) hwg₁
  have e1 := hall₁ _ hp1 hp2
  have e2 := hall₂ (pick w g₁) (heq ▸ hp1) hp2
  exact hdiff m₁ h1 m₂ h2 h1w h2w h12 (e1.symm.trans e2)

theorem b1_all_remSix {G : Finset (Finset V)} (hMG : SixInput G) {K : Finset V} (hKc : K.card = 7)
    (hK : OClique G K) {w : V} (hw : w ∈ K) (hr : Rem G 6 w) : ∀ x ∈ K, Rem G 6 x := by
  classical
  have hNc : (K.filter fun x => ¬ Rem G 6 x).card ≤ 1 := by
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
    rcases b1_matesSix hMG.wellFormed hKc hK hw hr (hMG.bound w hr) ha.1 hb.1 haw hbw hab with h | h
    · exact ha.2 h
    · exact hb.2 h
  have hsum := card_filter_add_card_filter_not (s := K) (fun x => Rem G 6 x)
  have hRK : (K.filter fun x => Rem G 6 x) ⊆ K := filter_subset _ _
  have hRcl : OClique G (K.filter fun x => Rem G 6 x) := fun u hu v hv huv =>
    hK u (hRK hu) v (hRK hv) huv
  have hRr : ∀ u ∈ K.filter fun x => Rem G 6 x, Rem G 6 u := fun u hu => (mem_filter.mp hu).2
  obtain ⟨r, hrR, hr5⟩ := clique_low_of_cardSix hMG hRcl hRr (Subset.refl _) (by omega)
  intro x hx
  by_cases hxr : x = r
  · subst hxr
    exact hRr x hrR
  · exact rem_of_edge hMG.wellFormed hMG.failure (hRr r hrR) hr5.le (hK r (hRK hrR) x hx (Ne.symm hxr))
      (by simp) (by simp) hxr

theorem b1_colourSix (hM : SixInput E) {K : Finset V} (hKc : K.card = 7) {w z : V} (hw : w ∈ K)
    (hz : z ∈ K) (hwz : w ≠ z) (hnE : ({w, z} : Finset V) ∉ E)
    (hpair : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} → ({u, v} : Finset V) ∈ E)
    (hKr : ∀ x ∈ K, Rem E 6 x) : HCol E 6 := by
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
  have hFc : F.card = 5 := by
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
  have hKzc : (K.erase z).card = 6 := by rw [card_erase_of_mem hz, hKc]
  have hKwc : (K.erase w).card = 6 := by rw [card_erase_of_mem hw, hKc]
  have hFcl : OClique E F := by
    intro u hu v hv huv
    obtain ⟨huK, huw, -⟩ := (hFmem u).mp hu
    obtain ⟨hvK, hvw, -⟩ := (hFmem v).mp hv
    exact hKw u (mem_erase.mpr ⟨huw, huK⟩) v (mem_erase.mpr ⟨hvw, hvK⟩) huv
  have hFr : ∀ fSix ∈ F, Rem E 6 fSix := fun fSix hf => hKr fSix ((hFmem fSix).mp hf).1
  have hdw := hM.bound w (hKr w hw)
  have hdz := hM.bound z (hKr z hz)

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
    have hcard := hM.wellFormed g hgE
    have hgeq : g = {w, z} := eq_of_subset_of_card_le hsub (by
      rw [card_pair hwz]
      exact hcard)
    exact hnE (hgeq ▸ hgE)
  have : Nonempty V := ⟨w⟩
  choose! t ht1 ht2 ht3 using ht
  obtain ⟨c₀, hc1, hc2⟩ := hKr w hw

  obtain ⟨α, hα, hαn⟩ : ∃ α ∈ range 6, α ∉ X.image (fun g => c₀ (t g)) := by
    apply exists_mem_notMem_of_card_lt_card
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (by omega)
  rw [mem_range] at hα

  obtain ⟨L, hLdef⟩ : ∃ L : V → Finset ℕ, ∀ fSix, L fSix = ((range 6).erase α) \
      ((E.filter fun g => g ∩ K = {fSix}).image fun g => c₀ (pick fSix g)) := ⟨_, fun _ => rfl⟩
  have hLc : ∀ fSix ∈ F, 11 ≤ (L fSix).card + hdeg E fSix := by
    intro fSix hf
    obtain ⟨hfK, hfw, hfz⟩ := (hFmem fSix).mp hf
    have hsub : qpairs K fSix ∪ (E.filter fun g => g ∩ K = {fSix}) ⊆ E.filter fun e => fSix ∈ e := by
      intro g hg
      rcases mem_union.mp hg with h | h
      · obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp h
        exact mem_filter.mpr ⟨hpair' fSix hfK u' hu' hne.symm (fun h => hfw h.1)
          (fun h => hfz h.1), by simp⟩
      · obtain ⟨hgE, hgK⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hgE, mem_of_inter_eq hgK⟩
    have hdisj : Disjoint (qpairs K fSix) (E.filter fun g => g ∩ K = {fSix}) := by
      rw [disjoint_left]
      intro g hg hg'
      obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
      have hgK := (mem_filter.mp hg').2
      have hmem : u' ∈ ({fSix, u'} : Finset V) ∩ K := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgK, mem_singleton] at hmem
      exact hne hmem
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at h1
    have h2 := qpairs_card (Q := K) hfK
    have h3 : ((E.filter fun g => g ∩ K = {fSix}).image fun g => c₀ (pick fSix g)).card
        ≤ (E.filter fun g => g ∩ K = {fSix}).card := card_image_le
    have h4 := le_card_sdiff ((E.filter fun g => g ∩ K = {fSix}).image fun g => c₀ (pick fSix g))
      ((range 6).erase α)
    rw [card_erase_of_mem (mem_range.mpr hα), card_range] at h4
    have h5 : hdeg E fSix = (E.filter fun e => fSix ∈ e).card := rfl
    rw [hLdef fSix]
    omega

  have hall : ∀ K' ⊆ F, K'.card ≤ (K'.biUnion L).card := by
    intro K' hK'
    have hle := card_le_card hK'
    rw [hFc] at hle
    have hone : ∀ u ∈ K', (L u).card ≤ (K'.biUnion L).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem L hu)
    rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · by_cases h3 : K'.card ≤ 4
      · have := hone u hu
        have := hLc u (hK' hu)
        have := hM.bound u (hFr u (hK' hu))
        omega
      · obtain ⟨x, hx, hx5⟩ := clique_low_of_cardSix hM hFcl hFr hK' (by omega)
        have := hone x hx
        have := hLc x (hK' hx)
        omega
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ fSix ∈ F, γ fSix < 6 ∧ γ fSix ≠ α ∧ ∀ g ∈ E, g ∩ K = {fSix} → c₀ (pick fSix g) ≠ γ fSix := by
    intro fSix hf
    have hmem := hγ1 fSix hf
    rw [hLdef fSix, mem_sdiff, mem_erase, mem_range] at hmem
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
  have hcF : ∀ fSix ∈ F, col fSix = γ fSix := by
    intro fSix hf
    obtain ⟨-, hfw, hfz⟩ := (hFmem fSix).mp hf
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
  · by_cases hf : ∃ fSix ∈ g, fSix ∈ F
    · obtain ⟨fSix, hfg, hfF⟩ := hf
      obtain ⟨hfK, hfw, hfz⟩ := (hFmem fSix).mp hfF
      by_cases hx : ∃ x ∈ g, x ∈ K ∧ x ≠ fSix
      · obtain ⟨x, hxg, hxK, hxf⟩ := hx
        refine ⟨x, hxg, fSix, hfg, ?_⟩
        rw [hcF fSix hfF]
        rcases hKcase x hxK with h | h | hxF
        · rw [h, hcw]
          exact (hγ fSix hfF).2.1.symm
        · rw [h, hcz]
          exact (hγ fSix hfF).2.1.symm
        · rw [hcF x hxF]
          exact fun h => hxf (hγ2 (mem_coe.mpr hxF) (mem_coe.mpr hfF) h)
      · have hgK : g ∩ K = {fSix} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hxg, hxK⟩
            by_contra hxf
            exact hx ⟨x, hxg, hxK, hxf⟩
          · rintro rfl
            exact ⟨hfg, hfK⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wellFormed g hg) hfg
        have hpK : pick fSix g ∉ K := fun h => hx ⟨_, hp1, h, hp2⟩
        refine ⟨pick fSix g, hp1, fSix, hfg, ?_⟩
        rw [hcO _ hpK, hcF fSix hfF]
        exact (hγ fSix hfF).2.2 g hg hgK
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

theorem tails_card_le_oneSix (hM : SixInput E) (hK6 : ¬ Seven E) (IH : IH E) {Q : Finset V}
    (hQc : Q.card = 6) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 6 u) :
    (tailsSix E Q).card ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ (tailsSix E Q).card := by omega
  have hMJ := b1_mhypSix hM hQc hQ hQr h2
  obtain ⟨K, hKc, hK⟩ := IH (b1_JSix E Q) (b1_verts_ltSix hQc hQ) hMJ
  by_cases h : ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ ({u, v} : Finset V) = tailsSix E Q
  · obtain ⟨w, hw, z, hz, hwz, hS⟩ := h
    have hother : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} →
        ({u, v} : Finset V) ∈ E := by
      intro u hu v hv huv hne
      rcases b1_mem_JSix.mp (hK u hu v hv huv) with h | h
      · exact absurd (h.trans hS.symm) hne
      · exact h.1
    have hnE : ({w, z} : Finset V) ∉ E := by
      intro hE
      refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
      by_cases hne : ({u, v} : Finset V) = {w, z}
      · rw [hne]
        exact hE
      · exact hother u hu v hv huv hne
    have hwS : w ∈ tailsSix E Q := by
      rw [← hS]
      simp
    have hKrJ := b1_all_remSix hMJ hKc hK hw (b1_rem_tailSix hM hQc hQr hwS)
    have hKr : ∀ x ∈ K, Rem E 6 x := fun x hx => b1_liftSix hM hQc hQ hQr (hKrJ x hx)
    exact hM.failure (b1_colourSix hM hKc hw hz hwz hnE hother hKr)
  · refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
    rcases b1_mem_JSix.mp (hK u hu v hv huv) with h' | h'
    · exact absurd ⟨u, hu, v, hv, huv, h'⟩ h
    · exact h'.1

theorem b2_lowSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {w : V} (hS : tailsSix E Q = {w}) {u : V} (hu : u ∈ Q)
    (h5 : hdeg E u = 6) :
    ({u, w} : Finset V) ∈ E ∧ ∀ g ∈ E, g ∩ Q = {u} → g = {u, w} := by
  obtain ⟨e, he, heQ, hne, hsub, huniq, -⟩ := tails_of_lowSix hM hQc hQ hQr hu h5
  rw [hS] at hsub
  have h1 : e.erase u = {w} := (Finset.Nonempty.subset_singleton_iff hne).mp hsub
  have h2 : insert u (e.erase u) = e := insert_erase (mem_of_inter_eq heQ)
  rw [h1] at h2
  refine ⟨?_, fun g hg hgQ => (huniq g hg hgQ).trans h2.symm⟩
  rw [h2]
  exact he

theorem b2_inter_cardSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {a : V} (ha : a ∈ Q) :
    (E.filter fun e => e ∩ Q = {a}).card ≤ 2 := by
  have hsub : (E.filter fun e => e ∩ Q = {a}) ⊆ qrest E Q a := by
    intro e he
    exact mem_qrest_of_inter (mem_filter.mp he).1 (mem_filter.mp he).2
  have h1 := card_le_card hsub
  have h2 := qrest_card hQ ha
  have h3 := hM.bound a (hQr a ha)
  omega

theorem b2_optsSix (hM : SixInput E) {Q : Finset V} (hQc : Q.card = 6) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 6 u) {w : V} (hS : tailsSix E Q = {w}) {a : V} (ha : a ∈ Q)
    (haw : ({a, w} : Finset V) ∉ E) :
    6 ≤ ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card +
      (E.filter fun e => e ∩ Q = {a}).card := by
  obtain ⟨c₀, h01, h02⟩ := clique_exists_colSix hM hQc hQr
  have hwT : w ∈ tailsSix E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMemSix hwT
  have haw' : a ≠ w := fun h => hwQ (h ▸ ha)
  have hsub : range 6 ⊆
      (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image fun g => c₀ (pick w g)) ∪
        ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g)) := by
    intro α hα
    rw [mem_union]
    by_contra hno
    obtain ⟨hbad, hserve⟩ := not_or.mp hno
    have hα6 : α < 6 := mem_range.mp hα
    have hc1 : ∀ v, Function.update c₀ w α v < 6 := by
      intro x
      by_cases h : x = w
      · subst h
        rw [Function.update_self]
        exact hα6
      · rw [Function.update_of_ne h]
        exact h01 x
    have hc2 : ∀ e ∈ E, Disjoint e Q →
        ∃ x ∈ e, ∃ y ∈ e, Function.update c₀ w α x ≠ Function.update c₀ w α y := by
      intro e he hd
      by_cases hwe : w ∈ e
      · obtain ⟨h1, h2⟩ := pick_spec (hM.wellFormed e he) hwe
        refine ⟨pick w e, h1, w, hwe, ?_⟩
        rw [Function.update_of_ne h2, Function.update_self]
        exact fun h => hbad (mem_image.mpr
          ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, hwe⟩, hd⟩, h⟩)
      · obtain ⟨x, hx, y, hy, hxy⟩ := h02 e he hd
        refine ⟨x, hx, y, hy, ?_⟩
        rw [Function.update_of_ne (fun h : x = w => hwe (h ▸ hx)),
          Function.update_of_ne (fun h : y = w => hwe (h ▸ hy))]
        exact hxy
    obtain ⟨d, -, hd1, hd2⟩ := tails_monoSix hM hQc hQ hQr hc1 hc2
    have hdα : α = d := by
      rw [← hd1 w hwT, Function.update_self]
    obtain ⟨g, hg, hgQ, hall⟩ := hd2 a ha
    obtain ⟨h1, h2, h3⟩ := b2_pick2_spec hM.wellFormed hg (mem_of_inter_eq hgQ) haw'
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

structure b2_CfgSix (E : Finset (Finset V)) (Q : Finset V) (w a : V) : Prop where
  hM : SixInput E
  hQc : Q.card = 6
  hQ : OClique E Q
  hQr : ∀ u ∈ Q, Rem E 6 u
  hwQ : w ∉ Q
  haQ : a ∈ Q
  low : ∃ u ∈ Q, ∀ g ∈ E, g ∩ Q = {u} → g = {u, w}
  high : ∀ g ∈ E, g ∩ Q = {a} → w ∉ g
  Dw4 : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card = 4

theorem b2_partASix (hM : SixInput E) (hK6 : ¬ Seven E) {Q : Finset V}
    (hQc : Q.card = 6) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 6 u) {w : V}
    (hS : tailsSix E Q = {w}) :
    Rem E 6 w ∧ hdeg E w = 7 ∧ ∃ a b, a ≠ b ∧ hdeg E a = 7 ∧ hdeg E b = 7 ∧
      b2_CfgSix E Q w a ∧ b2_CfgSix E Q w b := by
  have hwT : w ∈ tailsSix E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMemSix hwT
  have hwr : Rem E 6 w := tails_remSix hM hQr hwT
  have hw6 : (E.filter fun e => w ∈ e).card ≤ 7 := hM.bound w hwr
  have h3 := clique_three_lowSix hM hQc hQ hQr

  have hLsub : ((Q.filter fun u => hdeg E u = 6).image fun u => ({u, w} : Finset V)) ⊆
      (E.filter fun e => w ∈ e).filter fun e => ¬ Disjoint e Q := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(b2_lowSix hM hQc hQ hQr hS huQ hu5).1, by simp⟩, ?_⟩
    rw [not_disjoint_iff]
    exact ⟨u, by simp, huQ⟩
  have hLcard : ((Q.filter fun u => hdeg E u = 6).image fun u => ({u, w} : Finset V)).card
      = (Q.filter fun u => hdeg E u = 6).card := by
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
  have hopt := b2_optsSix hM hQc hQ hQr hS ha₀ ha₀w
  have hG := b2_inter_cardSix hM hQc hQ hQr ha₀
  have h4 := card_le_card hLsub
  rw [hLcard] at h4
  have hDw : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card = 4 := by omega
  have hL3 : (Q.filter fun u => hdeg E u = 6).card = 3 := by omega
  have hw6' : hdeg E w = 7 := by
    show (E.filter fun e => w ∈ e).card = 7
    omega
  have hMeq := eq_of_subset_of_card_le hLsub (by
    rw [hLcard]
    omega)
  obtain ⟨u₀, hu₀⟩ : (Q.filter fun u => hdeg E u = 6).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨hu₀Q, hu₀6⟩ := mem_filter.mp hu₀
  have hcfg : ∀ h ∈ Q, ¬ hdeg E h = 6 → b2_CfgSix E Q w h := by
    intro h hh hh5
    refine ⟨hM, hQc, hQ, hQr, hwQ, hh, ⟨u₀, hu₀Q, (b2_lowSix hM hQc hQ hQr hS hu₀Q hu₀6).2⟩,
      ?_, hDw⟩
    intro g hg hgQ hwg
    have hhg := mem_of_inter_eq hgQ
    have hgM : g ∈ (E.filter fun e => w ∈ e).filter fun e => ¬ Disjoint e Q :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hg, hwg⟩, not_disjoint_iff.mpr ⟨h, hhg, hh⟩⟩
    rw [← hMeq] at hgM
    obtain ⟨u', hu', hgeq⟩ := mem_image.mp hgM
    obtain ⟨-, hu'6⟩ := mem_filter.mp hu'
    rw [← hgeq, mem_insert, mem_singleton] at hhg
    rcases hhg with h1 | h1
    · exact hh5 (h1 ▸ hu'6)
    · exact hwQ (h1 ▸ hh)
  have hHc : (Q.filter fun u => ¬ hdeg E u = 6).card = 3 := by
    have := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 6)
    omega
  obtain ⟨a,haH,b,hbH,hab⟩ := one_lt_card.mp (show
    1 < (Q.filter fun u => ¬ hdeg E u = 6).card by omega)
  obtain ⟨haQ, ha5⟩ := mem_filter.mp haH
  obtain ⟨hbQ, hb5⟩ := mem_filter.mp hbH
  exact ⟨hwr, hw6', a, b, hab, (rem_degSix hM (hQr a haQ)).resolve_left ha5,
    (rem_degSix hM (hQr b hbQ)).resolve_left hb5, hcfg a haQ ha5, hcfg b hbQ hb5⟩

variable {Q : Finset V} {w a : V}

theorem b2_J_disjSix (cfg : b2_CfgSix E Q w a) {g : Finset V} (hg : g ∈ b2_J E Q w a) :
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

theorem b2_J_wfSix (cfg : b2_CfgSix E Q w a) : WF (b2_J E Q w a) := by
  intro g hg
  rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
  · exact cfg.hM.wellFormed g h.1
  · have hwe := cfg.high e he heQ
    rw [hge, card_insert_of_notMem (fun h => hwe (mem_erase.mp h).2),
      card_erase_of_mem (mem_of_inter_eq heQ)]
    have := cfg.hM.wellFormed e he
    omega

theorem b2_liftSix (cfg : b2_CfgSix E Q w a) {X : Finset V} (hwX : w ∉ X) {c : V → ℕ}
    (hc1 : ∀ v, c v < 6)
    (hc2 : ∀ g ∈ b2_J E Q w a, Disjoint g X → ∃ x ∈ g, ∃ y ∈ g, c x ≠ c y) :
    HCol (E.filter fun e => Disjoint e X) 6 := by
  refine clique_extendSix cfg.hM cfg.hQc cfg.hQ cfg.hQr (filter_subset _ _) hc1 ?_ ?_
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

theorem b2_J_ncolSix (cfg : b2_CfgSix E Q w a) : ¬ HCol (b2_J E Q w a) 6 := by
  rintro ⟨c, hc1, hc2⟩
  have h := b2_liftSix cfg (X := ∅) (notMem_empty w) hc1 (fun g hg _ => hc2 g hg)
  refine cfg.hM.failure (h.mono ?_)
  intro e he
  exact mem_filter.mpr ⟨he, disjoint_empty_right e⟩

theorem b2_J_remSix (cfg : b2_CfgSix E Q w a) {v : V} (hv : v ≠ w)
    (hr : Rem (b2_J E Q w a) 6 v) : Rem E 6 v := by
  obtain ⟨c, hc1, hc2⟩ := hr
  have h := b2_liftSix cfg (X := {v}) (fun h => hv (mem_singleton.mp h).symm) hc1
    (fun g hg hd => hc2 g (mem_del.mpr ⟨hg, disjoint_singleton_right.mp hd⟩))
  show HCol (del E v) 6
  refine h.mono ?_
  intro e he
  obtain ⟨heE, hve⟩ := mem_del.mp he
  exact mem_filter.mpr ⟨heE, disjoint_singleton_right.mpr hve⟩

theorem b2_J_rem_wSix (cfg : b2_CfgSix E Q w a) : Rem (b2_J E Q w a) 6 w := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_colSix cfg.hM cfg.hQc cfg.hQr
  refine ⟨c, hc1, fun g hg => ?_⟩
  obtain ⟨hgJ, hwg⟩ := mem_del.mp hg
  obtain ⟨hgE, hgd⟩ := b2_J_now hgJ hwg
  exact hc2 g hgE hgd

theorem b2_J_deg_wSix (cfg : b2_CfgSix E Q w a) : hdeg (b2_J E Q w a) w = 6 := by
  have h1 : 6 ≤ ((b2_J E Q w a).filter fun e => w ∈ e).card :=
    le_hdeg_of_rem (b2_J_wfSix cfg) (b2_J_ncolSix cfg) (b2_J_rem_wSix cfg)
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
  have h5 := b2_inter_cardSix cfg.hM cfg.hQc cfg.hQ cfg.hQr cfg.haQ
  have h6 := cfg.Dw4
  show ((b2_J E Q w a).filter fun e => w ∈ e).card = 6
  omega

theorem b2_J_deg_leSix (cfg : b2_CfgSix E Q w a) {v : V} (hv : v ≠ w) :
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

theorem b2_J_mhypSix (cfg : b2_CfgSix E Q w a) : SixInput (b2_J E Q w a) := by
  have hw5 := b2_J_deg_wSix cfg
  have key : ∀ v, Rem (b2_J E Q w a) 6 v → hdeg (b2_J E Q w a) v = 7 →
      v ≠ w ∧ Rem E 6 v ∧ hdeg E v = 7 := by
    intro v hr h6
    have hvw : v ≠ w := by
      intro h
      rw [h] at h6
      omega
    have hrE := b2_J_remSix cfg hvw hr
    have h1 := b2_J_deg_leSix cfg hvw
    have h2 := cfg.hM.bound v hrE
    exact ⟨hvw, hrE, by omega⟩
  refine ⟨b2_J_wfSix cfg, b2_J_ncolSix cfg, ⟨w, b2_J_rem_wSix cfg⟩, ?_, ?_⟩
  · intro v hr
    by_cases hvw : v = w
    · rw [hvw, hw5]
      norm_num
    · have h1 := b2_J_deg_leSix cfg hvw
      have h2 := cfg.hM.bound v (b2_J_remSix cfg hvw hr)
      omega
  · intro v x y z hv hx hy hz hvx hvy hvz
    have V' := key v hv.1 hv.2
    have X' := key x hx.1 hx.2
    have Y' := key y hy.1 hy.2
    have Z' := key z hz.1 hz.2
    exact cfg.hM.two v x y z V'.2 X'.2 Y'.2 Z'.2
      ⟨hvx.1,b2_J_pair hvx.2 V'.1 X'.1⟩ ⟨hvy.1,b2_J_pair hvy.2 V'.1 Y'.1⟩
      ⟨hvz.1,b2_J_pair hvz.2 V'.1 Z'.1⟩

theorem b2_J_vertsSix (cfg : b2_CfgSix E Q w a) :
    (verts (b2_J E Q w a)).card < (verts E).card := by
  have haV : a ∈ verts E := by
    apply hdeg_pos_iff.mp
    have := le_hdeg_of_rem cfg.hM.wellFormed cfg.hM.failure (cfg.hQr a cfg.haQ)
    omega
  have hwV : w ∈ verts E := by
    obtain ⟨g, hg⟩ : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).Nonempty := by
      rw [← card_pos, cfg.Dw4]
      norm_num
    obtain ⟨hg1, -⟩ := mem_filter.mp hg
    exact mem_verts.mpr ⟨g, (mem_filter.mp hg1).1, (mem_filter.mp hg1).2⟩
  have hsub : verts (b2_J E Q w a) ⊆ (verts E).erase a := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := mem_verts.mp hx
    refine mem_erase.mpr
      ⟨fun h : x = a => disjoint_left.mp (b2_J_disjSix cfg hg) hxg (h ▸ cfg.haQ), ?_⟩
    rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
    · exact mem_verts.mpr ⟨g, h.1, hxg⟩
    · rw [hge] at hxg
      rcases mem_insert.mp hxg with hxw | hxe
      · rw [hxw]
        exact hwV
      · exact mem_verts.mpr ⟨e, he, (mem_erase.mp hxe).2⟩
  exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem haV)

theorem b2_reduceSix (cfg : b2_CfgSix E Q w a) (hK6 : ¬ Seven E) (IH : IH E) :
    ∃ K : Finset V, K.card = 6 ∧ OClique E K ∧ (∀ k ∈ K, Rem E 6 k ∧ k ∉ Q ∧ k ≠ w) ∧
      (∀ y, y ∉ Q → ({w, y} : Finset V) ∈ E → y ∈ K) ∧
      ((K.filter fun y => ({w,y} : Finset V) ∈ E).card = 4) ∧
      ∀ k ∈ K, ({w, k} : Finset V) ∈ E ∨ ({a, k} : Finset V) ∈ E := by
  obtain ⟨K, hKc, hK⟩ := IH _ (b2_J_vertsSix cfg) (b2_J_mhypSix cfg)
  have hwK : w ∈ K := by
    by_contra hwK
    exact hK6 ⟨K, hKc, fun u hu v hv huv => b2_J_pair (hK u hu v hv huv)
      (fun h : u = w => hwK (h ▸ hu)) (fun h : v = w => hwK (h ▸ hv))⟩
  have hK'c : (K.erase w).card = 6 := by
    rw [card_erase_of_mem hwK, hKc]
  have hwK' : w ∉ K.erase w := notMem_erase w K
  have hstar : ∀ k ∈ K.erase w, ({w, k} : Finset V) ∈ b2_J E Q w a := fun k hk =>
    hK w hwK k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
  have hall : ∀ g ∈ b2_J E Q w a, w ∈ g → ∃ k ∈ K.erase w, g = {w, k} := fun g hg hwg =>
    b2_star_eq hwK' hstar (by rw [b2_J_deg_wSix cfg, hK'c]) hg hwg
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
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ed,by simp⟩,b2_J_disjSix cfg (hstar k hk)⟩
    · intro hg
      obtain ⟨k,hk,e⟩ := hDw g hg
      subst g
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,(mem_filter.mp (mem_filter.mp hg).1).1⟩,rfl⟩
  have wy : w ∉ Y := fun h => hwK' (mem_filter.mp h).1
  have eq := congrArg card hY
  rw [b2_star_card wy,cfg.Dw4] at eq
  refine ⟨K.erase w, hK'c, ?_, ?_, ?_, eq, ?_⟩
  · intro u hu v hv huv
    exact b2_J_pair (hK u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv) (mem_erase.mp hu).1
      (mem_erase.mp hv).1
  · intro k hk
    have hkw := (mem_erase.mp hk).1
    refine ⟨b2_J_remSix cfg hkw (rem_of_edge (b2_J_wfSix cfg) (b2_J_ncolSix cfg) (b2_J_rem_wSix cfg)
      (b2_J_deg_wSix cfg).le (hstar k hk) (by simp) (by simp) hkw), ?_, hkw⟩
    intro hkQ
    exact disjoint_left.mp (b2_J_disjSix cfg (hstar k hk)) (by simp) hkQ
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
      have h2 := cfg.hM.wellFormed _ hy
      rw [h] at h2
      simp at h2
    rw [b2_pair_inj hyw hkeq]
    exact hk
  · intro k hk
    rcases b2_mem_J.mp (hstar k hk) with h | ⟨e, he, heQ, heq⟩
    · exact Or.inl h.1
    · right
      have hwe := cfg.high e he heQ
      have hkw := (mem_erase.mp hk).1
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

theorem tails_single_falseSix (hM : SixInput E) (hK6 : ¬ Seven E) (IH : IH E) {Q : Finset V}
    (hQc : Q.card = 6) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 6 u) {w : V}
    (hS : tailsSix E Q = {w}) : False := by
  obtain ⟨-, -, a, b, hab, ha6, hb6, cfga, cfgb⟩ := b2_partASix hM hK6 hQc hQ hQr hS
  obtain ⟨K₁, hK₁c, hK₁, hK₁r, -, s, hK₁a⟩ := b2_reduceSix cfga hK6 IH
  obtain ⟨K₂, hK₂c, hK₂, hK₂r, hK₂Y, t, hK₂b⟩ := b2_reduceSix cfgb hK6 IH
  obtain ⟨y,hy',hy5⟩ := clique_low_of_cardSix hM hK₁ (fun k hk => (hK₁r k hk).1)
    (filter_subset (fun y => ({w,y} : Finset V) ∈ E) K₁) (by omega)
  obtain ⟨hy,hwy⟩ := mem_filter.mp hy'
  have haQ := cfga.haQ
  have hbQ := cfgb.haQ
  have hyQ := (hK₁r y hy).2.1
  have hyw := (hK₁r y hy).2.2
  have hyK₂ : y ∈ K₂ := hK₂Y y hyQ hwy
  have high (z : V) (hz : z ∈ K₂) (hwz : ({w,z} : Finset V) ∉ E) :
      HighSix E z ∧ OAdj E z a ∧ OAdj E z b := by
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
    have hSc : (insert w (K₁.erase y)).card = 6 := by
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
    have hS'c : (insert a (insert b (K₁.erase z))).card = 7 := by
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
    have h6' := hM.bound z (hK₂r z hz).1
    have hz6 : hdeg E z = 7 := by omega
    exact ⟨⟨(hK₂r z hz).1,hz6⟩,⟨hza,hza'⟩,hzb,hzb'⟩
  have sum := card_filter_add_card_filter_not (s := K₂) (fun y => ({w,y} : Finset V) ∈ E)
  obtain ⟨z,hz,q,hq,ne⟩ := one_lt_card.mp (show
    1 < (K₂.filter fun y => ({w,y} : Finset V) ∉ E).card by omega)
  simp only [mem_filter] at hz hq
  obtain ⟨zh,za,zb⟩ := high _ hz.1 hz.2
  obtain ⟨qh,qa,qb⟩ := high _ hq.1 hq.2
  exact hM.two a b z q ⟨hQr _ haQ,ha6⟩ ⟨hQr _ hbQ,hb6⟩ zh qh
    ⟨hab,hQ _ haQ _ hbQ hab⟩ za.symm qa.symm zb.1.symm qb.1.symm ne

theorem reductionSix (hM : SixInput E) (IH : IH E) {Q : Finset V}
    (hQc : Q.card = 6) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 6 u) : Seven E := by
  by_contra hK6
  have p := tails_card_le_oneSix hM hK6 IH hQc hQ hQr
  have q := card_pos.mpr (tails_nonemptySix hM hQc hQ hQr)
  obtain ⟨_,eq⟩ := card_eq_one.mp (show (tailsSix E Q).card = 1 by omega)
  exact tails_single_falseSix hM hK6 IH hQc hQ hQr eq

theorem six : SixColours := by
  intro V _ _ E hM
  change Seven E
  induction E using (measure fun F : Finset (Finset V) => (verts F).card).wf.induction with
  | h E ih =>
    obtain ⟨Q,n,k,r⟩ := selectSix hM
    exact reductionSix hM ih n k r

end V5.B.Six

end
