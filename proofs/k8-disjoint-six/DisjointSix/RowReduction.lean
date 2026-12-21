import DisjointSix.RowSelection
import DisjointSix.Contacts

/-! ## MoonInner.OreStep -/

section
/- Adapted from Hyper.O5Reduction. -/
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {R : Finset V} {N : V → Finset V}
variable {E : Finset (Finset V)} {X : Finset V} {t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ : V}

local notation "𝒩" => o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂
local notation "𝒪" => o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂

local notation "𝒮" => o5r_S E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) (o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)
local notation "𝒥" => o5r_J E (o5Edges t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) (o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂)

theorem o5r_claim (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {E₁ : Finset (Finset V)}
    (hE₁ : E₁ ⊆ E) {c : V → ℕ} (hc : ∀ v, c v < 5)
    {M : V → Finset V} (hm : ∀ i ∈ R, M i ⊆ N i) (hf : Fit R M 5 c)
    (hcol : ∀ e ∈ E₁, Disjoint e 𝒩 → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    Sol E₁ R M 5 ∨ ∃ d, ∀ u ∈ 𝒩, ∃ g ∈ E₁, u ∈ g ∧ g ∉ 𝒪 ∧ ∀ w ∈ g, w ≠ u → c w = d := by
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
    refine ⟨fun v => if v ∈ 𝒩 then γ v else c v, fun v => ?_, fun e he => ?_,?_⟩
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
    · refine hf.change (fun _ _ => Subset.rfl) ?_
      intro v hv
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
      exact ite_eq_right (fun hvN => (h.rem v hvN).2 (mem_biUnion.mpr ⟨_,hi,hm i hi hv⟩))
  · right
    exact ⟨d, fun u hu => (o5r_mem_blocked.mp (hd u hu)).2⟩

/-- `S` lies inside `X`. -/
theorem o5r_S_sub_X (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {s : V} (hs : s ∈ 𝒮) : s ∈ X := by
  obtain ⟨u, hu, h1, g, hg, hsg, hsu⟩ := o5r_mem_S.mp hs
  exact h.tail u hu h1 g hg (mem_erase.mpr ⟨hsu, hsg⟩)

/-- `S` avoids the nine vertices. -/
theorem o5r_S_notN (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {s : V} (hs : s ∈ 𝒮) : s ∉ 𝒩 :=
  fun hsN => h.notX s hsN (o5r_S_sub_X h hs)

theorem o5r_two_le_S (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : 2 ≤ (𝒮).card := by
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
  have Xh := (h.rem x o5r_x_mem).hot h.hx6
  have Yh := (h.rem y o5r_y_mem).hot h.hy6
  exact o5r_xy h.nodup (h.hM.matching p x y hpr hp6 Xh.1 Xh.2 Yh.1 Yh.2 ax ay)

/-- The reduced hypergraph is well formed. -/
theorem o5r_J_wf (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : WF (𝒥) := by
  intro e he
  rcases o5r_mem_J.mp he with rfl | he
  · exact o5r_two_le_S h
  · exact h.hM.wf e (o5r_mem_Ext.mp he).1

/-- The reduced hypergraph is not 5-colourable. -/
theorem o5r_J_ncol (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : ¬ Sol (𝒥) R N 5 := by
  rintro ⟨c, hc1, hc2,hf⟩
  rcases o5r_claim h (subset_refl E) hc1 (fun _ _ => Subset.rfl) hf (fun e he hdis =>
    hc2 e (o5r_mem_J.mpr (Or.inr (o5r_mem_Ext.mpr ⟨he, hdis⟩)))) with hcol | ⟨d, hd⟩
  · exact h.hM.fail hcol
  · obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (o5r_mem_J.mpr (Or.inl rfl))
    exact hab ((o5r_S_mono (subset_refl E) hd ha).1.trans
      (o5r_S_mono (subset_refl E) hd hb).1.symm)

/-- The members of `S` are removable in the reduced hypergraph. -/
theorem o5r_rem_S (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {s : V} (hs : s ∈ 𝒮) :
    Can (𝒥) R N 5 s := by
  have hclear := h.rem x o5r_x_mem
  obtain ⟨c,hc,he,hf⟩ := hclear.1
  refine ⟨c,hc,fun e he' => he e ?_,(Fit.restore hf hclear.2).drop s⟩
  obtain ⟨heJ,hse⟩ := mem_del.mp he'
  rcases o5r_mem_J.mp heJ with rfl | heE
  · exact absurd hs hse
  · obtain ⟨heE', hdis⟩ := o5r_mem_Ext.mp heE
    exact mem_del.mpr ⟨heE', fun hxe => disjoint_left.mp hdis hxe o5r_x_mem⟩

/-- Removability lifts from the reduced hypergraph to `E`. -/
theorem o5r_lift (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {w : V} (hr : Can (𝒥) R N 5 w) :
    Can E R N 5 w := by
  by_cases hwN : w ∈ 𝒩
  · exact (h.rem w hwN).1
  obtain ⟨c, hc1, hc2,hf⟩ := hr
  have hsub : del E w ⊆ E := fun e he => (mem_del.mp he).1
  rcases o5r_claim h hsub hc1 (fun _ _ => erase_subset _ _) hf (fun e he hdis => hc2 e (mem_del.mpr
    ⟨o5r_mem_J.mpr (Or.inr (o5r_mem_Ext.mpr ⟨(mem_del.mp he).1, hdis⟩)), (mem_del.mp he).2⟩))
    with hcol | ⟨d, hd⟩
  · exact hcol
  · exfalso
    have hwS : w ∉ 𝒮 := fun hw => by
      obtain ⟨-, g, hg, hwg⟩ := o5r_S_mono hsub hd hw
      exact (mem_del.mp hg).2 hwg
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨o5r_mem_J.mpr (Or.inl rfl), hwS⟩)
    exact hab ((o5r_S_mono hsub hd ha).1.trans (o5r_S_mono hsub hd hb).1.symm)

/-- `S` does not have exactly two members. -/
theorem o5r_S_ne_two (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : (𝒮).card ≠ 2 := by
  intro h2
  obtain ⟨s₁, s₂, -, hS⟩ := card_eq_two.mp h2
  have hs₁ : s₁ ∈ 𝒮 := by rw [hS]; simp
  have hs₂ : s₂ ∈ 𝒮 := by rw [hS]; simp
  have hn2 : ∀ s ∈ 𝒮, o5r_n E 𝒩 s ≤ 2 := by
    intro s hs
    have h1 := lower (o5r_J_wf h) h.hM.rows (o5r_J_ncol h) (o5r_rem_S h hs)
    have h3 := h.hM.degree s (o5r_lift h (o5r_rem_S h hs))
    have h4 : hdeg (𝒥) s + o5r_n E 𝒩 s ≤ hdeg E s + 1 := o5r_hdeg_S s
    unfold deg at h1 h3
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
theorem o5r_pair_J (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) {a b : V}
    (hab : ({a, b} : Finset V) ∈ 𝒥) : ({a, b} : Finset V) ∈ E := by
  rcases o5r_mem_J.mp hab with heq | hE
  · exfalso
    have h2 := o5r_two_le_S h
    have h3 := o5r_S_ne_two h
    have h4 : ({a, b} : Finset V).card ≤ 2 := card_le_two
    rw [heq] at h4
    omega
  · exact (o5r_mem_Ext.mp hE).1

theorem o5r_mhyp (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) : Input (𝒥) R N := by
  refine restore_bound h.hM (o5r_J_wf h) (o5r_J_ncol h) ?_ (fun _ => o5r_lift h)
    o5r_hdeg_le (fun _ _ _ _ ha => ⟨ha.1,o5r_pair_J h ha.2⟩)
  obtain ⟨s,hs⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (o5r_two_le_S h))
  exact ⟨s,o5r_rem_S h hs⟩

/-- The reduced hypergraph has fewer vertices. -/
theorem o5r_verts_lt (h : OLoc E R N X t₁ t₂ t₃ x y f₁ f₂ g₁ g₂) :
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
end Moon.InnerProof

end

/-! ## MoonInner.Five -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {X : Finset V} {p v w s : V}

/-- The precise output needed from the four-colour walk. -/
def Outcome (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) : Prop :=
  HasK5 E ∨ ∃ t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, IsO5 E t₁ t₂ t₃ x y f₁ f₂ g₁ g₂ ∧
    ∀ v ∈ o5Verts t₁ t₂ t₃ x y f₁ f₂ g₁ g₂, Can E Q N 4 v

def FourStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (E : Finset (Finset V)) (Q : Finset V)
    (N : V → Finset V), Four E Q N → Outcome E Q N

theorem five [Fintype V] (four : FourStatement) (h : Input E Q N) : HasK6 E := by
  suffices ∀ n : ℕ, ∀ D : Finset (Finset V), (verts D).card = n → Input D Q N → HasK6 D from
    this _ E rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hn hM
    have H : Smaller D Q N := fun D' hlt hM' => ih (verts D').card (hn ▸ hlt) D' rfl hM'
    obtain ⟨Y,hY⟩ := select hM
    rcases four _ _ _ _ hY.four with hk | ⟨t₁,t₂,t₃,x,y,f₁,f₂,g₁,g₂,ho,hc⟩
    · exact forceK6 hM H hY hk
    have loc := o5r_loc hM ⟨hM,hY,hc⟩ ho
    obtain ⟨W,sz,cl⟩ := H _ (o5r_verts_lt loc) (o5r_mhyp loc)
    exact ⟨W,sz,fun u hu v hv ne => o5r_pair_J loc (cl u hu v hv ne)⟩

theorem inner_of_four (four : FourStatement) : Inner := by
  intro V _ _ E Q N h alt
  apply five four
  apply createInput h
  · rcases alt with ⟨hs,_⟩|⟨hs,_⟩|⟨hs,_⟩ <;> omega
  rcases alt with ⟨_,_,hl⟩|⟨_,hl⟩|⟨_,hl⟩
  · exact Or.inl hl
  · exact Or.inl hl
  · exact Or.inr hl

end Moon.InnerProof

end

/-! ## Reduction -/

section
namespace Moon
open Finset BK9 BK9.Reverse BK9.K6Free

theorem disjoint_of_four (four : InnerProof.FourStatement)
    {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (g : Minimum G) {Q : Finset V} (h : G.IsNClique 8 Q) :
    ∃ K, G.IsNClique 6 K ∧ Disjoint Q K :=
  disjoint_of_inner (InnerProof.inner_of_four four) g h

end Moon

end

/-! ## MoonInner.Commons -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {X : Finset V} {p v w s : V}

/-- Low vertices of the four-colour problem. -/
def Low4 (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (x : V) : Prop :=
  Can E Q N 4 x ∧ deg E Q N x = 4

/-- A minimal counterexample has no three contact-free low vertices with
    two common ordinary neighbours. The two neighbours are nonadjacent. -/
def NoTriple (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) : Prop :=
  ∀ a b c p q : V, a ≠ b → a ≠ c → b ≠ c → p ≠ q → ¬ OAdj E p q →
    (∀ x ∈ ({a,b,c} : Finset V), Low4 E Q N x ∧ x ∉ Q.biUnion N ∧
      OAdj E p x ∧ OAdj E q x) → False

def Minimal4 (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) : Prop :=
  Four E Q N ∧ ¬ Outcome E Q N ∧
    ∀ D : Finset (Finset V), (verts D).card < (verts E).card → Four D Q N → Outcome D Q N

end Moon.InnerProof

end

/-! ## MoonCommon.Base -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q T U D : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {p q x y z a b d w : V} {c : V → ℕ} {f : Fin 4 ↪ V}

def Bich (c : V → ℕ) (e : Finset V) := ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b

structure Fork (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (T : Finset V) (p q : V) : Prop where
  base : Minimal4 E Q N
  size : T.card = 3
  ne : p ≠ q
  non : ¬ OAdj E p q
  atT : ∀ x ∈ T, Low4 E Q N x ∧ x ∉ Q.biUnion N ∧ OAdj E p x ∧ OAdj E q x

namespace Fork
variable (h : Fork E Q N T p q)
include h
theorem rev : Fork E Q N T q p :=
  ⟨h.base,h.size,h.ne.symm,fun l => h.non l.symm,fun x m =>
    ⟨(h.atT x m).1,(h.atT x m).2.1,(h.atT x m).2.2.2,(h.atT x m).2.2.1⟩⟩

theorem pt : p ∉ T := fun m => (h.atT _ m).2.2.1.1 rfl
theorem atP (m : x ∈ T) : OAdj E p x := (h.atT _ m).2.2.1
theorem unpin (m : x ∈ T) : x ∉ Q.biUnion N := (h.atT _ m).2.1
theorem count (m : x ∈ T) : hdeg E x = 4 :=
  (unpinned (h.unpin m)).symm.trans (h.atT _ m).1.2

theorem canP : Can E Q N 4 p := by
  obtain ⟨x,m⟩ := card_pos.mp (h.size ▸ (by decide : 0 < 3) : 0 < T.card)
  exact propagate h.base.1.wf h.base.1.rows (h.atT x m).1.1 (h.atT x m).1.2.le
    (h.atP m).2 (by simp) (by simp)

theorem ex : ∃ c : V → ℕ, (∀ v, c v < 4) ∧ Fit Q N 4 c ∧
    ∀ e ∈ E, Disjoint e T → Bich c e := by
  obtain ⟨x,m⟩ := card_pos.mp (by rw [h.size]; decide : 0 < T.card)
  obtain ⟨c,b,r,w⟩ := (h.atT _ m).1.1
  exact ⟨c,b,Fit.restore w (h.unpin m),fun e l k =>
    r _ (mem_del.mpr ⟨l,fun i => disjoint_left.mp k i m⟩)⟩

theorem greedy (s : U ⊆ T) (b : ∀ x, c x < 4) (t : Fit Q N 4 c)
    (r : ∀ e ∈ E, Disjoint e U → Bich c e) (eq : c p = c q) : False := by
  induction U using Finset.induction_on generalizing c with
  | empty => exact h.base.1.fail ⟨c,b,fun e m => r e m (by simp),t⟩
  | @insert x U n ih =>
    obtain ⟨m,l⟩ := insert_subset_iff.mp s
    have xp := (h.atP m).1.symm
    have xq := (h.rev.atP m).1.symm
    let F := (E.filter fun e => x ∈ e).erase {q,x}
    have len : F.card = 3 := by
      rw [show F = _ from rfl,card_erase_of_mem (mem_filter.mpr ⟨(h.rev.atP m).2,by simp⟩)]
      exact congrArg (fun k => k - 1) (h.count m)
    obtain ⟨a,ha,fresh⟩ := exists_mem_notMem_of_card_lt_card
      (show (F.image fun e => c (pick x e)).card < (range 4).card from
        lt_of_le_of_lt card_image_le (by rw [len,card_range]; decide))
    have good (e) (he : e ∈ E) (xe : x ∈ e) (ne : e ≠ {q,x}) :
        ∃ w ∈ e, w ≠ x ∧ c w ≠ a := by
      obtain ⟨i,j⟩ := pick_spec (h.base.1.wf _ he) xe
      exact ⟨_,i,j,fun u => fresh (mem_image.mpr
        ⟨e,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨he,xe⟩⟩,u⟩)⟩
    have diff : c q ≠ a := by
      obtain ⟨w,i,j,f⟩ := good {p,x} (h.atP m).2 (by simp)
        (fun e => h.ne (by have l : p ∈ ({q,x} : Finset V) := e ▸ (by simp : p ∈ ({p,x} : Finset V))
                           simpa [xp.symm] using l))
      simp [j] at i; grind
    let d := Function.update c x a
    have out (v) (nv : v ≠ x) : d v = c v := Function.update_of_ne nv _ _
    have dx : d x = a := Function.update_self _ _ _
    refine ih l (c := d) (fun v => ?_) (t.change (fun _ _ => Subset.rfl) ?_) ?_
      (by rw [out _ xp.symm,out _ xq.symm,eq])
    · by_cases e : v = x
      · rw [e,dx]; exact mem_range.mp ha
      rw [out _ e]; exact b _
    · exact fun w k => out w (by have := h.unpin m; grind)
    intro e he de
    by_cases xe : x ∈ e
    · by_cases qx : e = {q,x}
      · subst e
        exact ⟨q,by simp,x,by simp,by rw [out _ xq.symm,dx]; exact diff⟩
      obtain ⟨w,i,j,f⟩ := good _ he xe qx
      exact ⟨w,i,x,xe,by rw [out _ j,dx]; exact f⟩
    obtain ⟨u,i,v,j,t⟩ := r _ he (by simp [disjoint_insert_right,xe,de])
    exact ⟨u,i,v,j,by rw [out _ (by grind : u ≠ x),out _ (by grind : v ≠ x)]; exact t⟩
end Fork
end Moon.InnerProof

end

/-! ## MoonCommon.Lists -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q T U D : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {p q x y z a b d w : V} {c : V → ℕ} {f : Fin 4 ↪ V}

def remaining (E : Finset (Finset V)) (x : V) (D : Finset V) :=
  E.filter fun e => x ∈ e ∧ Disjoint e D

noncomputable def shade (c : V → ℕ) (U : Finset V) (e : Finset V) :=
  if h : ∃ v ∈ e, v ∉ U then c h.choose else 0

noncomputable def avail (c : V → ℕ) (U : Finset V) (F : Finset (Finset V)) :=
  range 4 \ F.image (shade c U)

theorem avail_size {F : Finset (Finset V)} : 4 ≤ (avail c U F).card + F.card :=
  (card_range 4).symm.le.trans (card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _))

theorem avail_ok {F : Finset (Finset V)} {i : ℕ} {e : Finset V}
    (m : i ∈ avail c U F) (k : e ∈ F) (n : ¬ e ⊆ U) : ∃ v ∈ e, v ∉ U ∧ c v ≠ i := by
  have a := not_subset.mp n
  have l : shade c U e ≠ i := fun eq => (mem_sdiff.mp m).2 (mem_image.mpr ⟨e,k,eq⟩)
  rw [shade,dite_eq_left a] at l
  exact ⟨_,a.choose_spec.1,a.choose_spec.2,l⟩

theorem edge_out {e : Finset V} (wf : WF E) (m : e ∈ E) (l : x ≠ y) (n : ¬ OAdj E x y) :
    ¬ e ⊆ ({x,y} : Finset V) := fun s => n ⟨l,(eq_of_subset_of_card_le s
      ((card_pair l).le.trans (wf _ m))) ▸ m⟩

noncomputable def tips (E : Finset (Finset V)) (T : Finset V) (p q : V)
    (c : V → ℕ) (N : V → Finset V) (f : Fin 4 ↪ V) :=
  avail c {p,q} (remaining E p T) \ ban N f p

structure Fixed (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (T : Finset V) (p q : V) (c : V → ℕ) (f : Fin 4 ↪ V) : Prop extends Fork E Q N T p q where
  bd : ∀ x, c x < 4
  rows : ∀ i, f i ∈ Q
  safe : ∀ i, ∀ x ∈ N (f i), c x ≠ i.val
  col : ∀ e ∈ E, Disjoint e T → Bich c e

namespace Fixed
variable (h : Fixed E Q N T p q c f)
include h
theorem swap : Fixed E Q N T q p c f := ⟨h.rev,h.bd,h.rows,h.safe,h.col⟩
theorem len : 2 ≤ (tips E T p q c N f).card ∧
    (deg E Q N p ≤ 4 → 3 ≤ (tips E T p q c N f).card) := by
  have k : (remaining E p T).card + T.card ≤ hdeg E p :=
    card_avoid_add_le h.pt fun _ m => (h.atP m).2
  rw [h.size] at k
  have a := avail_size (F := remaining E p T) (c := c) (U := {p,q})
  have b := ban_bound h.base.1.rows h.rows p
  have d := h.base.1.degree p h.canP
  have l := card_le_card_sdiff_add_card (s := avail c {p,q} (remaining E p T)) (t := ban N f p)
  unfold tips deg at *
  omega

omit h in
theorem fit {i : ℕ} (m : i ∈ tips E T p q c N f) {j : Fin 4} (k : p ∈ N (f j)) : i ≠ j.val :=
  fun e => (mem_sdiff.mp m).2 (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,k⟩,e.symm⟩)

theorem guardEdge {i : ℕ} (m : i ∈ tips E T p q c N f) {e : Finset V} (l : e ∈ E)
    (d : Disjoint e T) (k : p ∈ e) {g : V → ℕ} (gp : g p = i)
    (eq : ∀ x, x ∉ T → x ≠ p → x ≠ q → g x = c x) : Bich g e := by
  obtain ⟨x,u,b,a⟩ := avail_ok (mem_sdiff.mp m).1 (mem_filter.mpr ⟨l,k,d⟩)
    (edge_out h.base.1.wf l h.ne h.non)
  simp at b
  exact ⟨x,u,p,k,by rw [eq _ (disjoint_left.mp d u) b.1 b.2,gp]; exact a⟩

theorem paint {i j : ℕ} (m : i ∈ tips E T p q c N f) (l : j ∈ tips E T q p c N f)
    {g : V → ℕ} (gp : g p = i) (gq : g q = j)
    (eq : ∀ x, x ∉ T → x ≠ p → x ≠ q → g x = c x) :
    Fit Q N 4 g ∧ ∀ e ∈ E, Disjoint e T → Bich g e := by
  constructor
  · refine ⟨f,h.rows,?_⟩
    intro t x k
    by_cases xp : x = p
    · subst x; rw [gp]; exact fit m k
    by_cases xq : x = q
    · subst x; rw [gq]; exact fit l k
    rw [eq _ (fun u => h.unpin u (mem_biUnion.mpr ⟨_,h.rows t,k⟩)) xp xq]
    exact h.safe t x k
  intro e b d
  by_cases pe : p ∈ e
  · exact h.guardEdge m b d pe gp eq
  by_cases qe : q ∈ e
  · exact h.swap.guardEdge l b d qe gq fun x k u v => eq x k v u
  have same (x) (k : x ∈ e) := eq _ (disjoint_left.mp d k) (by grind) (by grind)
  obtain ⟨x,u,y,v,n⟩ := h.col _ b d
  exact ⟨x,u,y,v,by rw [same _ u,same _ v]; exact n⟩

theorem apart : Disjoint (tips E T p q c N f) (tips E T q p c N f) := by
  rw [disjoint_left]
  intro i m l
  let g := fun x => if x = p ∨ x = q then i else c x
  have gp : g p = i := by simp [g]
  have gq : g q = i := by simp [g]
  obtain ⟨a,b⟩ := h.paint m l gp gq (by simp [g]; grind)
  exact h.greedy (Subset.refl T) (by
    intro x; unfold g; split
    · exact mem_range.mp (mem_sdiff.mp (mem_sdiff.mp m).1).1
    exact h.bd _) a b (gp.trans gq.symm)

theorem high : deg E Q N p = 5 := by
  have s : tips E T p q c N f ∪ tips E T q p c N f ⊆ range 4 :=
    union_subset (sdiff_subset.trans sdiff_subset) (sdiff_subset.trans sdiff_subset)
  have l := card_le_card s
  rw [card_range,card_union_of_disjoint h.apart] at l
  have a := h.len
  have b := h.swap.len
  have := h.base.1.degree p h.canP
  omega
end Fixed
end Moon.InnerProof

end

/-! ## MoonCommon.Paint -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q T U D : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {p q x y z a b d w : V} {c : V → ℕ} {f : Fin 4 ↪ V}

namespace Fixed
variable (h : Fixed E Q N T p q c f)
include h
theorem partition : tips E T p q c N f ∪ tips E T q p c N f = range 4 := by
  refine eq_of_subset_of_card_le (union_subset (sdiff_subset.trans sdiff_subset)
    (sdiff_subset.trans sdiff_subset)) ?_
  rw [card_range,card_union_of_disjoint h.apart]
  exact Nat.add_le_add h.len.1 h.swap.len.1

theorem chooseTwo {i : ℕ} {F : Finset (Finset V)} (l : i < 4) (n : F.card ≤ 1) :
    ∃ u ∈ tips E T p q c N f, ∃ v ∈ tips E T q p c N f,
      (i = u ∨ i = v) ∧ ∃ j ∈ avail c T F, i ≠ j ∧ (j = u ∨ j = v) := by
  have ex {P : Finset ℕ} (k : 2 ≤ P.card) (sub : P ⊆ range 4) : ∃ j ∈ P, j ∈ avail c T F := by
    obtain ⟨j,m,g⟩ := exists_mem_notMem_of_card_lt_card (by
      exact lt_of_le_of_lt (card_image_le.trans n) k : (F.image (shade c T)).card < P.card)
    exact ⟨j,m,mem_sdiff.mpr ⟨sub m,g⟩⟩
  have m := mem_range.mpr l
  rw [← h.partition] at m
  rcases mem_union.mp m with a|a
  · obtain ⟨j,b,r⟩ := ex h.swap.len.1 (sdiff_subset.trans sdiff_subset)
    exact ⟨i,a,j,b,.inl rfl,j,r,fun e => disjoint_left.mp h.apart a (e.symm ▸ b),.inr rfl⟩
  obtain ⟨j,b,r⟩ := ex h.len.1 (sdiff_subset.trans sdiff_subset)
  exact ⟨j,b,i,a,.inr rfl,j,r,fun e => disjoint_left.mp h.apart b (e ▸ a),.inl rfl⟩

theorem fill {u v : ℕ} (mu : u ∈ tips E T p q c N f) (mv : v ∈ tips E T q p c N f)
    (r : V → ℕ) (choices : ∀ x ∈ T, r x = u ∨ r x = v)
    (inside : ∀ e ∈ E, Disjoint e ({p,q} : Finset V) → ¬ Disjoint e T →
      (∃ x ∈ e, x ∈ T ∧ ∃ y ∈ e, y ∈ T ∧ r x ≠ r y) ∨
      ∃ x ∈ e, x ∈ T ∧ ∃ y ∈ e, y ∉ T ∧ r x ≠ c y) : False := by
  obtain ⟨i,mi,iu⟩ := exists_mem_ne h.len.1 u
  obtain ⟨j,mj,jv⟩ := exists_mem_ne h.swap.len.1 v
  have iv : i ≠ v := fun e => disjoint_left.mp h.apart mi (by rwa [e])
  have ju : j ≠ u := fun e => disjoint_left.mp h.apart mu (by rwa [← e])
  let g := fun x => if x ∈ T then r x else if x = p then i else if x = q then j else c x
  have gp : g p = i := by simp [g,h.pt]
  have gq : g q = j := by simp [g,h.rev.pt,h.ne.symm]
  have gt (x) (m : x ∈ T) : g x = r x := by simp [g,m]
  have out (x) (n : x ∉ T) (l : x ≠ p) (k : x ≠ q) : g x = c x := by simp [g,n,l,k]
  obtain ⟨fit,col⟩ := h.paint mi mj gp gq out
  apply h.base.1.fail
  refine ⟨g,?_,?_,fit⟩
  · intro x
    have lu := mem_range.mp (mem_sdiff.mp (mem_sdiff.mp mu).1).1
    have lv := mem_range.mp (mem_sdiff.mp (mem_sdiff.mp mv).1).1
    have li := mem_range.mp (mem_sdiff.mp (mem_sdiff.mp mi).1).1
    have lj := mem_range.mp (mem_sdiff.mp (mem_sdiff.mp mj).1).1
    have := h.bd x
    unfold g; split_ifs <;> grind
  intro e he
  by_cases d : Disjoint e T
  · exact col _ he d
  obtain ⟨x,xe,xt⟩ := not_disjoint_iff.mp d
  have k := choices x xt
  by_cases pe : p ∈ e
  · exact ⟨p,pe,x,xe,by rw [gp,gt _ xt]; grind⟩
  by_cases qe : q ∈ e
  · exact ⟨q,qe,x,xe,by rw [gq,gt _ xt]; grind⟩
  rcases inside e he (by simp [disjoint_insert_right,pe,qe]) d with
    ⟨a,l,m,b,w,z,n⟩|⟨a,l,m,b,w,z,n⟩
  · exact ⟨a,l,b,w,by rw [gt _ m,gt _ z]; exact n⟩
  exact ⟨a,l,b,w,by rw [gt _ m,out _ z (by grind) (by grind)]; exact n⟩
end Fixed
end Moon.InnerProof

end

/-! ## MoonCommon.Cross -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q T U D : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {p q x y z a b d w : V} {c : V → ℕ} {f : Fin 4 ↪ V}

namespace Fixed
variable (h : Fixed E Q N T p q c f)
include h

theorem small (m : x ∈ T) (s : ({p,q} : Finset V) ⊆ U) :
    (remaining E x U).card ≤ 2 := by
  have l := card_avoid_add_le (v := x) (L := {p,q}) (by
    simp [(h.atP m).1.symm,(h.rev.atP m).1.symm]) (E := E) (by
      intro w hw
      simp at hw
      rcases hw with rfl|rfl
      · exact (h.atP m).symm.2
      exact (h.rev.atP m).symm.2)
  rw [h.count m,card_pair h.ne] at l
  have le : remaining E x U ⊆ remaining E x {p,q} := by
    intro e k
    obtain ⟨a,b,d⟩ := mem_filter.mp k
    exact mem_filter.mpr ⟨a,b,d.mono_right s⟩
  exact (card_le_card le).trans (by unfold remaining; omega)

theorem dropOne {e : Finset V} (m : x ∈ T) (s : ({p,q} : Finset V) ⊆ U)
    (k : e ∈ E) (xe : x ∈ e) (d : Disjoint e ({p,q} : Finset V)) (z₁ : z ∈ e) (z₂ : z ∈ U) :
    (remaining E x U).card ≤ 1 := by
  have l : remaining E x U ⊆ (remaining E x {p,q}).erase e := by
    intro i t
    obtain ⟨a,b,r⟩ := mem_filter.mp t
    exact mem_erase.mpr ⟨by rintro rfl; exact disjoint_left.mp r z₁ z₂,
      mem_filter.mpr ⟨a,b,r.mono_right s⟩⟩
  have u := h.small m (Subset.refl _)
  have v := card_le_card l
  rw [card_erase_of_mem (show e ∈ remaining E x {p,q} from mem_filter.mpr ⟨k,xe,d⟩)] at v
  omega

theorem cross {e : Finset V} (mx : x ∈ T) (my : y ∈ T) (mz : z ∈ T)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (n : ¬ OAdj E x y)
    (k : e ∈ E) (xe : x ∈ e) (ze : z ∈ e) (d : Disjoint e ({p,q} : Finset V)) : False := by
  have eq : T = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset mx (insert_subset my (singleton_subset_iff.mpr mz)))
    rw [h.size,card_insert_of_notMem (by simp [xy,xz]),card_pair yz]
  let A : Finset V := insert z {p,q}
  let B : Finset V := insert x (insert y {p,q})
  let F := remaining E x A ∪ remaining E y A
  have sub : ({p,q} : Finset V) ⊆ A := subset_insert _ _
  have le : F.card ≤ 3 := (card_union_le _ _).trans
    (Nat.add_le_add (h.dropOne mx sub k xe d ze (mem_insert_self _ _)) (h.small my sub))
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < (avail c T F).card by
    have w := avail_size (F := F) (c := c) (U := T); omega)
  have sz : (remaining E z B).card ≤ 1 := h.dropOne mz
    ((subset_insert _ _).trans (subset_insert _ _)) k ze d xe (mem_insert_self _ _)
  obtain ⟨u,mu,v,mv,pick,j,mj,ij,pick'⟩ := h.chooseTwo (mem_range.mp (mem_sdiff.mp mi).1) sz
  let r := fun w => if w = z then j else i
  apply h.fill mu mv r (by intro w _; unfold r; split <;> assumption)
  intro a ha da nd
  obtain ⟨w,wa,wt⟩ := not_disjoint_iff.mp nd
  have part (w) (m : w ∈ T) : w = x ∨ w = y ∨ w = z := by simpa [eq] using m
  have diff (w) (m : w ∈ a) (l : w ∈ T) (ne : w ≠ z) (t : z ∈ a) :
      ∃ b ∈ a, b ∈ T ∧ ∃ d ∈ a, d ∈ T ∧ r b ≠ r d :=
    ⟨w,m,l,z,t,mz,by simp [r,ne,ij]⟩
  by_cases za : z ∈ a
  · by_cases aa : ∃ t ∈ a, t ∈ T ∧ t ≠ z
    · obtain ⟨t,b,l,y⟩ := aa
      exact .inl (diff t b l y za)
    have db : Disjoint a B := by
      simp [B,disjoint_insert_right,da]
      exact ⟨fun t => aa ⟨x,t,mx,xz⟩,fun t => aa ⟨y,t,my,yz⟩⟩
    have out : ¬ a ⊆ T := by
      intro s
      have d : a ⊆ {z} := fun v l => mem_singleton.mpr (by_contra fun b => aa ⟨v,l,s l,b⟩)
      have b := (h.base.1.wf _ ha).trans (card_le_card d)
      rw [card_singleton] at b; contradiction
    obtain ⟨v,l,t,ne⟩ := avail_ok mj (mem_filter.mpr ⟨ha,za,db⟩) out
    exact .inr ⟨z,za,mz,v,l,t,by simp [r,Ne.symm ne]⟩
  have nw : w ≠ z := by grind
  have dac : Disjoint a A := by simp [A,disjoint_insert_right,za,da]
  have mem : a ∈ F := by
    rcases part _ wt with rfl|rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,wa,dac⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,wa,dac⟩)
    exact (za wa).elim
  have out : ¬ a ⊆ T := by
    intro s
    apply edge_out h.base.1.wf ha xy n
    intro t l
    have := part _ (s l)
    simp; grind
  obtain ⟨v,l,t,ne⟩ := avail_ok mi mem out
  exact .inr ⟨w,wa,wt,v,l,t,by simp [r,nw,Ne.symm ne]⟩
end Fixed
end Moon.InnerProof

end

/-! ## MoonCommon.Independent -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q T U D : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {p q x y z a b d w : V} {c : V → ℕ} {f : Fin 4 ↪ V}

namespace Fixed
variable (h : Fixed E Q N T p q c f)
include h
theorem freePair : ∃ i ∈ tips E T p q c N f, ∃ j ∈ tips E T q p c N f,
    ∀ w ∈ T, i ∈ avail c T (remaining E w {p,q}) ∨ j ∈ avail c T (remaining E w {p,q}) := by
  let A := tips E T p q c N f
  let B := tips E T q p c N f
  let C := A ×ˢ B
  let Z := fun w => (remaining E w {p,q}).image (shade c T)
  let F := fun w => C.filter fun t => t.1 ∈ Z w ∧ t.2 ∈ Z w
  have one (w) (m : w ∈ T) : (F w).card ≤ 1 := by
    have k : (Z w).card ≤ 2 := card_image_le.trans (h.small m (Subset.refl _))
    have sep (a) (l : a ∈ A) (b) (r : b ∈ B) : a ≠ b :=
      fun t => disjoint_left.mp h.apart l (t.symm ▸ r)
    rw [card_le_one]
    rintro ⟨i,j⟩ l ⟨u,v⟩ r
    obtain ⟨t,mi,mj⟩ := mem_filter.mp l
    obtain ⟨s,mu,mv⟩ := mem_filter.mp r
    obtain ⟨a,b⟩ := mem_product.mp t
    obtain ⟨d,e⟩ := mem_product.mp s
    have eq : Z w = {i,j} := (eq_of_subset_of_card_le
      (insert_subset mi (singleton_subset_iff.mpr mj)) (by rw [card_pair (sep i a j b)]; exact k)).symm
    simp [eq,sep u d j b,(sep i a v e).symm] at mu mv
    exact Prod.ext mu.symm mv.symm
  have lt : (T.biUnion F).card < C.card := by
    have t : (T.biUnion F).card ≤ T.card :=
      card_biUnion_le.trans ((sum_le_sum one).trans (by simp))
    have r : 4 ≤ C.card := by rw [card_product]; exact Nat.mul_le_mul h.len.1 h.swap.len.1
    rw [h.size] at t
    omega
  obtain ⟨⟨i,j⟩,m,n⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨u,v⟩ := mem_product.mp m
  refine ⟨i,u,j,v,fun w l => ?_⟩
  by_cases iz : i ∈ Z w
  · exact .inr (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp v).1).1,
      fun jz => n (mem_biUnion.mpr ⟨w,l,mem_filter.mpr ⟨m,iz,jz⟩⟩)⟩)
  exact .inl (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp u).1).1,iz⟩)

theorem independent (one : ∀ e ∈ E, Disjoint e ({p,q} : Finset V) → ∀ x ∈ e, x ∈ T →
    ∀ y ∈ e, y ∈ T → x = y) : False := by
  obtain ⟨i,u,j,v,t⟩ := h.freePair
  let L := fun w => avail c T (remaining E w {p,q})
  let r := fun w => if i ∈ L w then i else j
  have k (w) (m : w ∈ T) : r w ∈ L w := by
    unfold r; split
    · assumption
    exact (t _ m).resolve_left ‹_›
  apply h.fill u v r (by intro w _; unfold r; split <;> simp)
  intro e l d n
  obtain ⟨x,xe,xt⟩ := not_disjoint_iff.mp n
  have out : ¬ e ⊆ T := by
    intro s
    have w : e ⊆ {x} := fun y m => mem_singleton.mpr (one e l d _ m (s m) x xe xt)
    have := (h.base.1.wf e l).trans (card_le_card w)
    simp at this
  obtain ⟨y,m,b,ne⟩ := avail_ok (k x xt) (mem_filter.mpr ⟨l,xe,d⟩) out
  exact .inr ⟨x,xe,xt,y,m,b,ne.symm⟩

theorem triangle : OClique E T := by
  intro x mx y my xy
  by_contra l
  have n : ¬ OAdj E x y := fun k => l k.2
  obtain ⟨z,mz,zne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset V).card < T.card by rw [h.size,card_pair xy]; decide)
  simp at zne
  obtain ⟨zx,zy⟩ := zne
  change z ≠ x at zx
  change z ≠ y at zy
  have all : T = {x,y,z} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset mx (insert_subset my (singleton_subset_iff.mpr mz)))
    rw [h.size,card_insert_of_notMem (by simp [xy,zx.symm]),card_pair zy.symm]
  have xz : ¬ OAdj E x z := fun k => h.cross mx my mz xy zx.symm zy.symm n k.2 (by simp)
    (by simp) (by simp [disjoint_insert_right,(h.atP mx).1,(h.rev.atP mx).1,
      (h.atP mz).1,(h.rev.atP mz).1])
  apply h.independent
  intro e m d a aa at' b bb bt
  have f : x ∈ e → z ∈ e → False := fun i j => h.cross mx my mz xy zx.symm zy.symm n m i j d
  have g : y ∈ e → z ∈ e → False :=
    fun i j => h.cross my mx mz xy.symm zy.symm zx.symm (fun k => n k.symm) m i j d
  have w : x ∈ e → y ∈ e → False := fun i j => h.cross mx mz my zx.symm xy zy xz m i j d
  simp [all] at at' bt
  grind
end Fixed
end Moon.InnerProof

end

/-! ## MoonCommon.Cup -/

section
/-! The ordinary edge bookkeeping and recolouring are adapted from
V4 Hyper/FourColourStep.lean. The global unpinned context has been
replaced by local degree data and the pinned problem. -/
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V} {E : Finset (Finset V)}
structure Cup (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (l₁ l₂ l₃ p q : V) : Prop where
  fork : Fork E Q N {l₁,l₂,l₃} p q
  h12 : l₁ ≠ l₂
  h13 : l₁ ≠ l₃
  h23 : l₂ ≠ l₃
  h1p : l₁ ≠ p
  h2p : l₂ ≠ p
  h3p : l₃ ≠ p
  h1q : l₁ ≠ q
  h2q : l₂ ≠ q
  h3q : l₃ ≠ q
  hpq : p ≠ q
  rem1 : Rem E 4 l₁
  remp : Rem E 4 p
  degp : hdeg E p = 5
  remq : Rem E 4 q
  degq : hdeg E q = 5
  sub : nine l₁ l₂ l₃ p q ⊆ E
  low : ∀ e ∈ E, ¬ Disjoint e ({l₁, l₂, l₃} : Finset V) → e ∈ nine l₁ l₂ l₃ p q

theorem Cup.of_K5Minus {l₁ l₂ l₃ p q : V} (hC : Fork E Q N {l₁,l₂,l₃} p q) (hK : K5Minus E l₁ l₂ l₃ p q) :
    Cup E Q N l₁ l₂ l₃ p q := by
  obtain ⟨hl1, hl2, hl3, hrp, hdp, hrq, hdq, hpq, e12, e13, e23, e1p, e2p, e3p, e1q, e2q, e3q⟩ := hK
  have h12 := ne_of_pair_mem hC.base.1.wf e12
  have h13 := ne_of_pair_mem hC.base.1.wf e13
  have h23 := ne_of_pair_mem hC.base.1.wf e23
  have h1p := ne_of_pair_mem hC.base.1.wf e1p
  have h2p := ne_of_pair_mem hC.base.1.wf e2p
  have h3p := ne_of_pair_mem hC.base.1.wf e3p
  have h1q := ne_of_pair_mem hC.base.1.wf e1q
  have h2q := ne_of_pair_mem hC.base.1.wf e2q
  have h3q := ne_of_pair_mem hC.base.1.wf e3q
  have e21 : ({l₂, l₁} : Finset V) ∈ E := by rw [pair_comm]; exact e12
  have e31 : ({l₃, l₁} : Finset V) ∈ E := by rw [pair_comm]; exact e13
  have e32 : ({l₃, l₂} : Finset V) ∈ E := by rw [pair_comm]; exact e23
  refine ⟨hC, h12, h13, h23, h1p, h2p, h3p, h1q, h2q, h3q, hpq, hl1.1, hrp, hdp, hrq, hdq, ?_, ?_⟩
  · intro e he
    simp only [nine, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e12
    · exact e13
    · exact e23
    · rw [pair_comm]; exact e1p
    · rw [pair_comm]; exact e2p
    · rw [pair_comm]; exact e3p
    · rw [pair_comm]; exact e1q
    · rw [pair_comm]; exact e2q
    · rw [pair_comm]; exact e3q
  · intro e he hnd
    obtain ⟨l, hle, hlL⟩ := not_disjoint_iff.mp hnd
    simp only [mem_insert, mem_singleton] at hlL
    simp only [nine, mem_insert, mem_singleton]
    rcases hlL with rfl | rfl | rfl
    · have hT : ∀ w ∈ ({l₂, l₃, p, q} : Finset V), ({l, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {l₂, l₃, p, q}) (by simp [h12, h13, h1p, h1q]) hT
        (by rw [hl1.2, card_four h23 h2p h2q h3p h3q hpq]) he hle
      simp only [mem_insert, mem_singleton] at hw
      have c1 := pair_comm l p
      have c2 := pair_comm l q
      rcases hw with rfl | rfl | rfl | rfl <;> tauto
    · have hT : ∀ w ∈ ({l₁, l₃, p, q} : Finset V), ({l, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {l₁, l₃, p, q}) (by simp [h12.symm, h23, h2p, h2q]) hT
        (by rw [hl2.2, card_four h13 h1p h1q h3p h3q hpq]) he hle
      simp only [mem_insert, mem_singleton] at hw
      have c0 := pair_comm l l₁
      have c1 := pair_comm l p
      have c2 := pair_comm l q
      rcases hw with rfl | rfl | rfl | rfl <;> tauto
    · have hT : ∀ w ∈ ({l₁, l₂, p, q} : Finset V), ({l, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {l₁, l₂, p, q})
        (by simp [h13.symm, h23.symm, h3p, h3q]) hT
        (by rw [hl3.2, card_four h12 h1p h1q h2p h2q hpq]) he hle
      simp only [mem_insert, mem_singleton] at hw
      have c0 := pair_comm l l₁
      have c0' := pair_comm l l₂
      have c1 := pair_comm l p
      have c2 := pair_comm l q
      rcases hw with rfl | rfl | rfl | rfl <;> tauto

section Config

variable {l₁ l₂ l₃ p q : V}

theorem Cup.p_notMem (h : Cup E Q N l₁ l₂ l₃ p q) : p ∉ ({l₁, l₂, l₃} : Finset V) := by
  simp [h.h1p.symm, h.h2p.symm, h.h3p.symm]

theorem Cup.q_notMem (h : Cup E Q N l₁ l₂ l₃ p q) : q ∉ ({l₁, l₂, l₃} : Finset V) := by
  simp [h.h1q.symm, h.h2q.symm, h.h3q.symm]

theorem Cup.card_lows (h : Cup E Q N l₁ l₂ l₃ p q) : ({l₁, l₂, l₃} : Finset V).card = 3 :=
  card_eq_three.mpr ⟨l₁, l₂, l₃, h.h12, h.h13, h.h23, rfl⟩

theorem Cup.edge_p (h : Cup E Q N l₁ l₂ l₃ p q) :
    ∀ l ∈ ({l₁, l₂, l₃} : Finset V), ({p, l} : Finset V) ∈ E := by
  intro l hl
  apply h.sub
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> simp [nine]

theorem Cup.edge_q (h : Cup E Q N l₁ l₂ l₃ p q) :
    ∀ l ∈ ({l₁, l₂, l₃} : Finset V), ({q, l} : Finset V) ∈ E := by
  intro l hl
  apply h.sub
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> simp [nine]

/-- None of the nine edges contains both `p` and `q`. -/
theorem Cup.not_pq_nine (h : Cup E Q N l₁ l₂ l₃ p q) {e : Finset V} (he : e ∈ nine l₁ l₂ l₃ p q)
    (hp : p ∈ e) (hq : q ∈ e) : False := by
  have := h.h1p
  have := h.h2p
  have := h.h3p
  have := h.h1q
  have := h.h2q
  have := h.h3q
  have := h.hpq
  simp only [nine, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [mem_insert, mem_singleton] at hp hq; grind)

theorem Cup.card_Rp (h : Cup E Q N l₁ l₂ l₃ p q) :
    (E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)).card ≤ 2 := by
  have h1 := card_avoid_add_le h.p_notMem h.edge_p
  rw [h.card_lows, h.degp] at h1
  omega

theorem Cup.card_Rq (h : Cup E Q N l₁ l₂ l₃ p q) :
    (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)).card ≤ 2 := by
  have h1 := card_avoid_add_le h.q_notMem h.edge_q
  rw [h.card_lows, h.degq] at h1
  omega

theorem Cup.rc_l2 (h : Cup E Q N l₁ l₂ l₃ p q) (c : V → ℕ) (α : ℕ) :
    rc l₁ l₂ l₃ p q c α l₂ = (α + 2) % 4 := by
  simp [rc, h.h12.symm]

theorem Cup.rc_l3 (h : Cup E Q N l₁ l₂ l₃ p q) (c : V → ℕ) (α : ℕ) :
    rc l₁ l₂ l₃ p q c α l₃ = (α + 3) % 4 := by
  simp [rc, h.h13.symm, h.h23.symm]

theorem Cup.rc_p (h : Cup E Q N l₁ l₂ l₃ p q) (c : V → ℕ) (α : ℕ) :
    rc l₁ l₂ l₃ p q c α p = α := by
  simp [rc, h.h1p.symm, h.h2p.symm, h.h3p.symm]

theorem Cup.rc_q (h : Cup E Q N l₁ l₂ l₃ p q) (c : V → ℕ) (α : ℕ) :
    rc l₁ l₂ l₃ p q c α q = α := by
  simp [rc, h.h1q.symm, h.h2q.symm, h.h3q.symm]

theorem Cup.rc_self (h : Cup E Q N l₁ l₂ l₃ p q) (c : V → ℕ) {v : V}
    (hL : v ∉ ({l₁, l₂, l₃} : Finset V)) (hq : v ≠ q) : rc l₁ l₂ l₃ p q c (c p) v = c v := by
  by_cases hp : v = p
  · subst hp
    exact h.rc_p c _
  · exact rc_of_notMem hL hp hq

/-- The recolouring is proper on the nine edges. -/
theorem Cup.rc_nine (h : Cup E Q N l₁ l₂ l₃ p q) (c : V → ℕ) {α : ℕ} (hα : α < 4) {e : Finset V}
    (he : e ∈ nine l₁ l₂ l₃ p q) :
    ∃ a ∈ e, ∃ b ∈ e, rc l₁ l₂ l₃ p q c α a ≠ rc l₁ l₂ l₃ p q c α b := by
  have hα' : α < 4 := hα
  simp only [nine, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨l₁, by simp, l₂, by simp, by rw [rc_l1, h.rc_l2]; omega⟩
  · exact ⟨l₁, by simp, l₃, by simp, by rw [rc_l1, h.rc_l3]; omega⟩
  · exact ⟨l₂, by simp, l₃, by simp, by rw [h.rc_l2, h.rc_l3]; omega⟩
  · exact ⟨p, by simp, l₁, by simp, by rw [rc_l1, h.rc_p]; omega⟩
  · exact ⟨p, by simp, l₂, by simp, by rw [h.rc_l2, h.rc_p]; omega⟩
  · exact ⟨p, by simp, l₃, by simp, by rw [h.rc_l3, h.rc_p]; omega⟩
  · exact ⟨q, by simp, l₁, by simp, by rw [rc_l1, h.rc_q]; omega⟩
  · exact ⟨q, by simp, l₂, by simp, by rw [h.rc_l2, h.rc_q]; omega⟩
  · exact ⟨q, by simp, l₃, by simp, by rw [h.rc_l3, h.rc_q]; omega⟩
theorem Cup.no_pq (h : Cup E Q N l₁ l₂ l₃ p q) {g₀ : Finset V} (hg₀ : g₀ ∈ E) (hp : p ∈ g₀)
    (hq : q ∈ g₀) : False := by
  have hdis : Disjoint g₀ ({l₁, l₂, l₃} : Finset V) := by
    by_contra hnd
    exact h.not_pq_nine (h.low g₀ hg₀ hnd) hp hq

  obtain ⟨c,hc,⟨f,hf,hb⟩,he⟩ := h.fork.ex
  have a : Fixed E Q N {l₁,l₂,l₃} p q c f := ⟨h.fork,hc,hf,hb,he⟩
  have m : shade c {p,q} g₀ ∈ range 4 := by
    apply mem_range.mpr; unfold shade; split; exact hc _; decide
  rw [← a.partition] at m
  rcases mem_union.mp m with l | l
  · exact (mem_sdiff.mp (mem_sdiff.mp l).1).2
      (mem_image.mpr ⟨g₀,mem_filter.mpr ⟨hg₀,hp,hdis⟩,rfl⟩)
  rw [pair_comm p q] at l
  exact (mem_sdiff.mp (mem_sdiff.mp l).1).2
    (mem_image.mpr ⟨g₀,mem_filter.mpr ⟨hg₀,hq,hdis⟩,rfl⟩)

theorem Cup.wf' (h : Cup E Q N l₁ l₂ l₃ p q) : WF (ident E {l₁, l₂, l₃} p q) := by
  intro e' he'
  obtain ⟨e, he, -, rfl⟩ := mem_ident.mp he'
  rw [card_sig fun hpq => h.no_pq he hpq.1 hpq.2]
  exact h.fork.base.1.wf e he

/-- A member of `sig p q e` comes from a member of `e` with the same colour. -/
theorem Cup.rc_back (h : Cup E Q N l₁ l₂ l₃ p q) (c : V → ℕ) {e : Finset V}
    (hd : Disjoint e ({l₁, l₂, l₃} : Finset V)) {a : V} (ha : a ∈ sig p q e) :
    ∃ a' ∈ e, rc l₁ l₂ l₃ p q c (c p) a' = c a := by
  by_cases hq : q ∈ e
  · rw [sig_of_mem hq] at ha
    rcases mem_insert.mp ha with rfl | ha'
    · exact ⟨q, hq, h.rc_q c _⟩
    · exact ⟨a, (mem_erase.mp ha').2,
        h.rc_self c (disjoint_left.mp hd (mem_erase.mp ha').2) (mem_erase.mp ha').1⟩
  · rw [sig_of_notMem hq] at ha
    exact ⟨a, ha, h.rc_self c (disjoint_left.mp hd ha) (fun hh : a = q => hq (hh ▸ ha))⟩

/-- **(b1)** A colouring of the identified family lifts to `E`. -/
theorem Cup.rc_edge (h : Cup E Q N l₁ l₂ l₃ p q) {c : V → ℕ} (hc : ∀ v, c v < 4) {e : Finset V}
    (he : e ∈ E)
    (hgood : Disjoint e ({l₁, l₂, l₃} : Finset V) → ∃ a ∈ sig p q e, ∃ b ∈ sig p q e, c a ≠ c b) :
    ∃ a ∈ e, ∃ b ∈ e, rc l₁ l₂ l₃ p q c (c p) a ≠ rc l₁ l₂ l₃ p q c (c p) b := by
  by_cases hd : Disjoint e ({l₁, l₂, l₃} : Finset V)
  · obtain ⟨a, ha, b, hb, hab⟩ := hgood hd
    obtain ⟨a', ha', hca⟩ := h.rc_back c hd ha
    obtain ⟨b', hb', hcb⟩ := h.rc_back c hd hb
    exact ⟨a', ha', b', hb', by rw [hca, hcb]; exact hab⟩
  · exact h.rc_nine c (hc p) (h.low e he hd)

theorem Cup.hdeg_p' (h : Cup E Q N l₁ l₂ l₃ p q) : hdeg (ident E {l₁, l₂, l₃} p q) p ≤ 4 := by
  have hsub : ((ident E {l₁, l₂, l₃} p q).filter fun e => p ∈ e) ⊆
      ((E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)) ∪
        (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))).image (sig p q) := by
    intro e' he'
    obtain ⟨hm, hp⟩ := mem_filter.mp he'
    obtain ⟨e, he, hd, rfl⟩ := mem_ident.mp hm
    refine mem_image.mpr ⟨e, ?_, rfl⟩
    rcases p_mem_sig.mp hp with hp' | hq'
    · exact mem_union_left _ (mem_filter.mpr ⟨he, hp', hd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he, hq', hd⟩)
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := (E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V)) ∪
        (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))) (f := sig p q)
  have h3 := card_union_le (E.filter fun e => p ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))
        (E.filter fun e => q ∈ e ∧ Disjoint e ({l₁, l₂, l₃} : Finset V))
  have := h.card_Rp
  have := h.card_Rq
  unfold hdeg
  omega

theorem Cup.card_verts' (h : Cup E Q N l₁ l₂ l₃ p q) :
    (verts (ident E {l₁, l₂, l₃} p q)).card < (verts E).card := by
  have hl1 : l₁ ∈ verts E := mem_verts.mpr ⟨{p, l₁}, h.edge_p l₁ (by simp), by simp⟩
  have hpv : p ∈ verts E := mem_verts.mpr ⟨{p, l₁}, h.edge_p l₁ (by simp), by simp⟩
  have hsub : verts (ident E {l₁, l₂, l₃} p q) ⊆ (verts E).erase l₁ := by
    intro v hv
    obtain ⟨e', he', hve'⟩ := mem_verts.mp hv
    have hvL := (notMem_of_mem_ident h.p_notMem h.hpq he' hve').1
    have hv1 : v ≠ l₁ := fun hh => hvL (by simp [hh])
    obtain ⟨e, he, -, rfl⟩ := mem_ident.mp he'
    refine mem_erase.mpr ⟨hv1, ?_⟩
    rcases mem_insert.mp (sig_subset hve') with rfl | hve
    · exact hpv
    · exact mem_verts.mpr ⟨e, he, hve⟩
  exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem hl1)

end Config
end Moon.InnerProof

end

/-! ## MoonCommon.Child -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q T U D : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {p q x y z a b d w : V} {c : V → ℕ} {f : Fin 4 ↪ V}

theorem erasePins {k : ℕ} (a : Can E Q N k x) : Rem E k x := by
  obtain ⟨c,b,r,_⟩ := a; exact ⟨c,b,r⟩

namespace Cup
variable (h : Cup E Q N a b d p q)
include h
theorem highP : deg E Q N p = 5 := le_antisymm (h.fork.base.1.degree p h.fork.canP)
  (h.degp.ge.trans (base_le _ _ _ _))
theorem highQ : deg E Q N q = 5 := le_antisymm (h.fork.base.1.degree q h.fork.rev.canP)
  (h.degq.ge.trans (base_le _ _ _ _))

theorem freeP : p ∉ Q.biUnion N := fun m => by
  have := h.fork.base.1.low p h.fork.canP m; have := h.highP; omega
theorem freeQ : q ∉ Q.biUnion N := fun m => by
  have := h.fork.base.1.low q h.fork.rev.canP m; have := h.highQ; omega

theorem same {M : V → Finset V} (m : ∀ i, M i ⊆ N i) (r : Fit Q M 4 c) :
    Fit Q M 4 (rc a b d p q c (c p)) := by
  apply r.change (fun _ _ => Subset.rfl)
  intro x hx
  obtain ⟨i,l,k⟩ := mem_biUnion.mp hx
  have u : x ∈ Q.biUnion N := mem_biUnion.mpr ⟨i,l,m i k⟩
  exact rc_of_notMem (fun n => h.fork.unpin n u) (by have := h.freeP; grind)
    (by have := h.freeQ; grind)

theorem fail : ¬ Sol (ident E {a,b,d} p q) Q N 4 := by
  rintro ⟨c,l,k,f⟩
  exact h.fork.base.1.fail ⟨rc a b d p q c (c p),rc_lt l (l p),
    fun _ m => h.rc_edge l m fun r => k _ (sig_mem_ident m r),h.same (fun _ => Subset.rfl) f⟩

theorem lift (r : Can (ident E {a,b,d} p q) Q N 4 w) (wp : w ≠ p) :
    Can E Q N 4 w ∧ w ∉ ({a,b,d} : Finset V) ∧ w ≠ q := by
  have pos := lower h.wf' h.fork.base.1.rows h.fail r
  unfold deg at pos
  obtain ⟨e,m,l⟩ := mem_verts.mp (hdeg_pos_iff.mp
    (show 0 < hdeg (ident E {a,b,d} p q) w by split at pos <;> omega))
  obtain ⟨s,n⟩ := notMem_of_mem_ident h.p_notMem h.hpq m l
  obtain ⟨c,bk,k,f⟩ := r
  refine ⟨⟨rc a b d p q c (c p),rc_lt bk (bk p),?_,h.same (fun _ => erase_subset _ _) f⟩,s,n⟩
  intro t ht
  obtain ⟨u,v⟩ := mem_del.mp ht
  exact h.rc_edge bk u fun z => k _ (mem_del.mpr
    ⟨sig_mem_ident u z,fun x => v ((mem_sig_of_ne wp n).mp x)⟩)

theorem remP : Can (ident E {a,b,d} p q) Q N 4 p := by
  obtain ⟨c,l,t,k⟩ := h.fork.ex
  refine ⟨c,l,?_,t.drop p⟩
  intro e m
  obtain ⟨a,b⟩ := mem_del.mp m
  obtain ⟨u,v,_⟩ := mem_of_mem_ident a b
  exact k e u v

theorem atP : deg (ident E {a,b,d} p q) Q N p ≤ 4 := by
  rw [unpinned h.freeP]; exact h.hdeg_p'

omit h in
theorem degree (wp : w ≠ p) (wq : w ≠ q) :
    deg (ident E {a,b,d} p q) Q N w ≤ deg E Q N w :=
  Nat.add_le_add (hdeg_ident_le wp wq) le_rfl

theorem child : Four (ident E {a,b,d} p q) Q N := by
  have g := h.fork.base.1
  have high (x) (cx : Can (ident E {a,b,d} p q) Q N 4 x)
      (dx : deg (ident E {a,b,d} p q) Q N x = 5) :
      x ≠ p ∧ Can E Q N 4 x ∧ deg E Q N x = 5 := by
    have xp : x ≠ p := by rintro rfl; have := h.atP; omega
    obtain ⟨c,_,xq⟩ := h.lift cx xp
    exact ⟨xp,c,le_antisymm (g.degree x c) (dx.ge.trans (degree xp xq))⟩
  refine ⟨g.rows,g.size,h.wf',h.fail,⟨p,h.remP⟩,?_,?_,?_⟩
  · intro x r
    by_cases xp : x = p
    · subst x; exact h.atP.trans (by decide)
    obtain ⟨c,_,xq⟩ := h.lift r xp
    exact (degree xp xq).trans (g.degree x c)
  · intro x y rx ry dx dy e
    obtain ⟨xp,c,b⟩ := high x rx dx
    obtain ⟨yp,f,d⟩ := high y ry dy
    exact g.indep _ _ c f b d ⟨e.1,(mem_of_mem_ident e.2 (by simp [xp.symm,yp.symm])).1⟩
  intro x r m
  have xp : x ≠ p := by rintro rfl; exact h.freeP m
  obtain ⟨c,_,xq⟩ := h.lift r xp
  exact (degree xp xq).trans (g.low x c m)

theorem nbr_p (hpw : ({p,w} : Finset V) ∈ ident E {a,b,d} p q) (wp : w ≠ p) :
    Can E Q N 4 w ∧ hdeg E w ≤ 4 ∧ w ∉ ({a,b,d} : Finset V) ∧ w ≠ q ∧
      (({p,w} : Finset V) ∈ E ∨ ({q,w} : Finset V) ∈ E) := by
  have r := propagate h.wf' h.child.rows h.remP h.atP hpw (by simp) (by simp : w ∈ ({p,w} : Finset V))
  obtain ⟨k,l,n⟩ := h.lift r wp
  have g := h.fork.base.1
  have le := g.degree w k
  have b := base_le w E Q N
  obtain ⟨e,m,_,s⟩ := mem_ident.mp hpw
  by_cases qe : q ∈ e
  · rw [eq_pair_of_sig qe (fun u => h.no_pq m u qe) wp s] at m
    have t : deg E Q N w ≠ 5 := fun z => g.indep _ _ h.fork.rev.canP k h.highQ z ⟨n.symm,m⟩
    exact ⟨k,by omega,l,n,.inr m⟩
  rw [sig_of_notMem qe] at s
  rw [s] at m
  have t : deg E Q N w ≠ 5 := fun z => g.indep _ _ h.fork.canP k h.highP z ⟨wp.symm,m⟩
  exact ⟨k,by omega,l,n,.inl m⟩
end Cup
end Moon.InnerProof

end

/-! ## MoonCommon.Ore -/

section
/-! Adapted from V4 Hyper/FourColourStep.lean, isO5 and hasO5_of_k5.
Here the neighbours can be pinned. We only use an upper bound of four
on their ordinary degree, and retain removability in the output. -/
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V} {E : Finset (Finset V)}
  {l₁ l₂ l₃ p q : V}
/-- Four pairwise adjacent vertices of degree four outside the five, two joined to `p` and two
to `q`, complete an `O₅` component. -/
theorem Cup.isO5 (h : Cup E Q N l₁ l₂ l₃ p q) {f₁ f₂ g₁ g₂ : V} (hf : f₁ ≠ f₂) (hg : g₁ ≠ g₂)
    (h11 : f₁ ≠ g₁) (h12 : f₁ ≠ g₂) (h21 : f₂ ≠ g₁) (h22 : f₂ ≠ g₂)
    (hout : ∀ f ∈ ({f₁, f₂, g₁, g₂} : Finset V),
      hdeg E f ≤ 4 ∧ f ∉ ({l₁, l₂, l₃} : Finset V) ∧ f ≠ p ∧ f ≠ q)
    (hin : ∀ a ∈ ({f₁, f₂, g₁, g₂} : Finset V), ∀ b ∈ ({f₁, f₂, g₁, g₂} : Finset V), a ≠ b →
      ({a, b} : Finset V) ∈ E)
    (hp1 : ({p, f₁} : Finset V) ∈ E) (hp2 : ({p, f₂} : Finset V) ∈ E)
    (hq1 : ({q, g₁} : Finset V) ∈ E) (hq2 : ({q, g₂} : Finset V) ∈ E) :
    IsO5 E l₁ l₂ l₃ p q f₁ f₂ g₁ g₂ := by
  have a12 := h.h12
  have a13 := h.h13
  have a23 := h.h23
  have a1p := h.h1p
  have a2p := h.h2p
  have a3p := h.h3p
  have a1q := h.h1q
  have a2q := h.h2q
  have a3q := h.h3q
  have apq := h.hpq
  obtain ⟨d1, o1, o1p, o1q⟩ := hout f₁ (by simp)
  obtain ⟨d2, o2, o2p, o2q⟩ := hout f₂ (by simp)
  obtain ⟨d3, o3, o3p, o3q⟩ := hout g₁ (by simp)
  obtain ⟨d4, o4, o4p, o4q⟩ := hout g₂ (by simp)
  simp only [mem_insert, mem_singleton, not_or] at o1 o2 o3 o4
  have eff : ({f₁, f₂} : Finset V) ∈ E := hin f₁ (by simp) f₂ (by simp) hf
  have e11 : ({f₁, g₁} : Finset V) ∈ E := hin f₁ (by simp) g₁ (by simp) h11
  have e12 : ({f₁, g₂} : Finset V) ∈ E := hin f₁ (by simp) g₂ (by simp) h12
  have e21 : ({f₂, g₁} : Finset V) ∈ E := hin f₂ (by simp) g₁ (by simp) h21
  have e22 : ({f₂, g₂} : Finset V) ∈ E := hin f₂ (by simp) g₂ (by simp) h22
  have egg : ({g₁, g₂} : Finset V) ∈ E := hin g₁ (by simp) g₂ (by simp) hg
  refine ⟨?_, ?_, ?_⟩
  · simp
    grind
  · intro e he
    simp only [o5Edges, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact h.sub (by simp [nine])
    · exact eff
    · exact e11
    · exact e12
    · exact e21
    · exact e22
    · exact egg
    · exact hp1
    · exact hp2
    · exact hq1
    · exact hq2
  · rintro e he ⟨u, hue, hu⟩
    simp only [o5Verts, mem_insert, mem_singleton] at hu
    have hlow : u ∈ ({l₁, l₂, l₃} : Finset V) → e ∈ o5Edges l₁ l₂ l₃ p q f₁ f₂ g₁ g₂ := fun hL =>
      nine_subset_o5Edges _ _ _ _ (h.low e he (not_disjoint_iff.mpr ⟨u, hue, hL⟩))
    rcases hu with hu | hu | hu | hu | hu | hu | hu | hu | hu
    · exact hlow (by simp [hu])
    · exact hlow (by simp [hu])
    · exact hlow (by simp [hu])
    · rw [hu] at hue
      have hT : ∀ w ∈ ({l₁, l₂, l₃, f₁, f₂} : Finset V), ({p, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw | hw
        · exact h.edge_p w (by simp [hw])
        · exact h.edge_p w (by simp [hw])
        · exact h.edge_p w (by simp [hw])
        · rw [hw]; exact hp1
        · rw [hw]; exact hp2
      have hn : p ∉ ({l₁, l₂, l₃, f₁, f₂} : Finset V) := by
        simp only [mem_insert, mem_singleton]
        grind
      have hc : ({l₁, l₂, l₃, f₁, f₂} : Finset V).card = 5 := by grind
      obtain ⟨w, hw, rfl⟩ := edges_at hn hT (by rw [h.degp, hc]) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [o5Edges]
    · rw [hu] at hue
      have hT : ∀ w ∈ ({l₁, l₂, l₃, g₁, g₂} : Finset V), ({q, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw | hw
        · exact h.edge_q w (by simp [hw])
        · exact h.edge_q w (by simp [hw])
        · exact h.edge_q w (by simp [hw])
        · rw [hw]; exact hq1
        · rw [hw]; exact hq2
      have hn : q ∉ ({l₁, l₂, l₃, g₁, g₂} : Finset V) := by
        simp only [mem_insert, mem_singleton]
        grind
      have hc : ({l₁, l₂, l₃, g₁, g₂} : Finset V).card = 5 := by grind
      obtain ⟨w, hw, rfl⟩ := edges_at hn hT (by rw [h.degq, hc]) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [o5Edges]
    · rw [hu] at hue
      have hT : ∀ w ∈ ({f₂, g₁, g₂, p} : Finset V), ({f₁, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw <;> rw [hw]
        · exact eff
        · exact e11
        · exact e12
        · rw [pair_comm]; exact hp1
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {f₂, g₁, g₂, p}) (by simp [hf, h11, h12, o1p]) hT
        (by rw [card_four h21 h22 o2p hg o3p o4p]; exact d1) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [o5Edges, pair_comm]
    · rw [hu] at hue
      have hT : ∀ w ∈ ({f₁, g₁, g₂, p} : Finset V), ({f₂, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw <;> rw [hw]
        · rw [pair_comm]; exact eff
        · exact e21
        · exact e22
        · rw [pair_comm]; exact hp2
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {f₁, g₁, g₂, p}) (by simp [hf.symm, h21, h22, o2p]) hT
        (by rw [card_four h11 h12 o1p hg o3p o4p]; exact d2) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [o5Edges, pair_comm]
    · rw [hu] at hue
      have hT : ∀ w ∈ ({f₁, f₂, g₂, q} : Finset V), ({g₁, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw <;> rw [hw]
        · rw [pair_comm]; exact e11
        · rw [pair_comm]; exact e21
        · exact egg
        · rw [pair_comm]; exact hq1
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {f₁, f₂, g₂, q})
        (by simp [h11.symm, h21.symm, hg, o3q]) hT
        (by rw [card_four hf h12 o1q h22 o2q o4q]; exact d3) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [o5Edges, pair_comm]
    · rw [hu] at hue
      have hT : ∀ w ∈ ({f₁, f₂, g₁, q} : Finset V), ({g₂, w} : Finset V) ∈ E := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw | hw | hw <;> rw [hw]
        · rw [pair_comm]; exact e12
        · rw [pair_comm]; exact e22
        · rw [pair_comm]; exact egg
        · rw [pair_comm]; exact hq2
      obtain ⟨w, hw, rfl⟩ := edges_at (T := {f₁, f₂, g₁, q})
        (by simp [h12.symm, h22.symm, hg.symm, o4q]) hT
        (by rw [card_four hf h11 o1q h21 o2q o3q]; exact d4) he hue
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [o5Edges, pair_comm]

/-- A five-clique of the identified family through `p` gives an `O₅` component of `E`. -/
theorem Cup.hasO5_of_k5 (h : Cup E Q N l₁ l₂ l₃ p q) {K : Finset V} (hcard : K.card = 5)
    (hQ : OClique (ident E {l₁, l₂, l₃} p q) K) (hpQ : p ∈ K) : Outcome E Q N := by
  have hFs : (K.erase p).card = 4 := by rw [card_erase_of_mem hpQ, hcard]
  have hnb : ∀ f ∈ K.erase p, Can E Q N 4 f ∧ hdeg E f ≤ 4 ∧ f ∉ ({l₁, l₂, l₃} : Finset V) ∧ f ≠ q ∧
      (({p, f} : Finset V) ∈ E ∨ ({q, f} : Finset V) ∈ E) := fun f hf =>
    h.nbr_p (hQ p hpQ f (mem_erase.mp hf).2 (mem_erase.mp hf).1.symm) (mem_erase.mp hf).1
  have hin : ∀ a ∈ K.erase p, ∀ b ∈ K.erase p, a ≠ b → ({a, b} : Finset V) ∈ E := by
    intro a ha b hb hab
    have hp : p ∉ ({a, b} : Finset V) := by
      simp [(mem_erase.mp ha).1.symm, (mem_erase.mp hb).1.symm]
    exact (mem_of_mem_ident (hQ a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hab) hp).1
  obtain ⟨Fp, hFp⟩ : ∃ Fp, Fp = (K.erase p).filter fun f => ({p, f} : Finset V) ∈ E := ⟨_, rfl⟩
  obtain ⟨Fq, hFq⟩ : ∃ Fq, Fq = (K.erase p).filter fun f => ({q, f} : Finset V) ∈ E := ⟨_, rfl⟩
  have hmp : ∀ f, f ∈ Fp ↔ f ∈ K.erase p ∧ ({p, f} : Finset V) ∈ E := by
    intro f
    rw [hFp, mem_filter]
  have hmq : ∀ f, f ∈ Fq ↔ f ∈ K.erase p ∧ ({q, f} : Finset V) ∈ E := by
    intro f
    rw [hFq, mem_filter]
  have hun : Fp ∪ Fq = K.erase p := by
    ext f
    rw [mem_union, hmp, hmq]
    constructor
    · rintro (h1 | h1) <;> exact h1.1
    · intro hf
      rcases (hnb f hf).2.2.2.2 with h1 | h1
      · exact Or.inl ⟨hf, h1⟩
      · exact Or.inr ⟨hf, h1⟩
  have hcp : Fp.card ≤ 2 := by
    have hdis : Disjoint Fp ({l₁, l₂, l₃} : Finset V) := by
      rw [disjoint_left]
      intro f hf
      exact (hnb f ((hmp f).mp hf).1).2.2.1
    have hpn : p ∉ Fp ∪ ({l₁, l₂, l₃} : Finset V) := by
      intro hm
      rcases mem_union.mp hm with h1 | h1
      · exact (mem_erase.mp ((hmp p).mp h1).1).1 rfl
      · exact h.p_notMem h1
    have hT : ∀ w ∈ Fp ∪ ({l₁, l₂, l₃} : Finset V), ({p, w} : Finset V) ∈ E := by
      intro w hw
      rcases mem_union.mp hw with h1 | h1
      · exact ((hmp w).mp h1).2
      · exact h.edge_p w h1
    have h1 := card_le_hdeg hpn hT
    rw [card_union_of_disjoint hdis, h.card_lows, h.degp] at h1
    omega
  have hcq : Fq.card ≤ 2 := by
    have hdis : Disjoint Fq ({l₁, l₂, l₃} : Finset V) := by
      rw [disjoint_left]
      intro f hf
      exact (hnb f ((hmq f).mp hf).1).2.2.1
    have hqn : q ∉ Fq ∪ ({l₁, l₂, l₃} : Finset V) := by
      intro hm
      rcases mem_union.mp hm with h1 | h1
      · exact (hnb q ((hmq q).mp h1).1).2.2.2.1 rfl
      · exact h.q_notMem h1
    have hT : ∀ w ∈ Fq ∪ ({l₁, l₂, l₃} : Finset V), ({q, w} : Finset V) ∈ E := by
      intro w hw
      rcases mem_union.mp hw with h1 | h1
      · exact ((hmq w).mp h1).2
      · exact h.edge_q w h1
    have h1 := card_le_hdeg hqn hT
    rw [card_union_of_disjoint hdis, h.card_lows, h.degq] at h1
    omega
  have h1 := card_union_add_card_inter Fp Fq
  rw [hun, hFs] at h1
  have hp2 : Fp.card = 2 := by omega
  have hq2 : Fq.card = 2 := by omega
  have hdisj : Disjoint Fp Fq := by
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    omega
  obtain ⟨f₁, f₂, hf12, hFp2⟩ := card_eq_two.mp hp2
  obtain ⟨g₁, g₂, hg12, hFq2⟩ := card_eq_two.mp hq2
  have hf1 : f₁ ∈ Fp := by rw [hFp2]; simp
  have hf2 : f₂ ∈ Fp := by rw [hFp2]; simp
  have hg1 : g₁ ∈ Fq := by rw [hFq2]; simp
  have hg2 : g₂ ∈ Fq := by rw [hFq2]; simp
  have hsub : ∀ a ∈ ({f₁, f₂, g₁, g₂} : Finset V), a ∈ K.erase p := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with ha | ha | ha | ha <;> rw [ha]
    · exact ((hmp _).mp hf1).1
    · exact ((hmp _).mp hf2).1
    · exact ((hmq _).mp hg1).1
    · exact ((hmq _).mp hg2).1
  right
  refine ⟨l₁, l₂, l₃, p, q, f₁, f₂, g₁, g₂, h.isO5 hf12 hg12
    (fun hh => disjoint_left.mp hdisj hf1 (by rw [hh]; exact hg1))
    (fun hh => disjoint_left.mp hdisj hf1 (by rw [hh]; exact hg2))
    (fun hh => disjoint_left.mp hdisj hf2 (by rw [hh]; exact hg1))
    (fun hh => disjoint_left.mp hdisj hf2 (by rw [hh]; exact hg2))
    (fun f hf => ?_) (fun a ha b hb hab => hin a (hsub a ha) b (hsub b hb) hab)
    ((hmp _).mp hf1).2 ((hmp _).mp hf2).2 ((hmq _).mp hg1).2 ((hmq _).mp hg2).2,?_⟩
  · obtain ⟨-, hd4, hfL, hfq, -⟩ := hnb f (hsub f hf)
    exact ⟨hd4, hfL, (mem_erase.mp (hsub f hf)).1, hfq⟩
  intro u hu
  have cl : u ∈ ({l₁,l₂,l₃} : Finset V) ∨ u = p ∨ u = q ∨ u ∈ ({f₁,f₂,g₁,g₂} : Finset V) := by
    simp [o5Verts] at hu ⊢; tauto
  rcases cl with m | rfl | rfl | m
  · exact (h.fork.atT u m).1.1
  · exact h.fork.canP
  · exact h.fork.rev.canP
  exact (hnb u (hsub u m)).1

end Moon.InnerProof

end
