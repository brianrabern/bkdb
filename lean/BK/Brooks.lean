/-
BROOKS' THEOREM FOR DEGREE THREE, in the form Lemma 4 needs.  Core Lean 4, no `sorry`.

`Crit adj A C`: `C` is a set of vertices of `A`, closed under adjacency in `A`; every vertex of
`C` has exactly three neighbours in `A`; and for every `v` in `C`, every proper 3-colouring of
`A` without `v` gives distinct colours to distinct neighbours of `v` (so `A` itself is not
3-colourable, and stays so wherever the hole is put).

`brooks3`: then two neighbours of a vertex of `C` are adjacent.  So `C` is a K4.

The proof is the Kempe-chain proof (Mel'nikov–Vizing), with the chains obtained by walking the
hole: `chain` moves the uncoloured vertex from `h` to a neighbour `a` and on along the vertices
coloured `c a`, `c b` alternately; the walk is forced, never meets itself, and can only stop at
`b`.  That gives at once: `b` is in the two-coloured component of `a`; every inner vertex of the
component has two neighbours in it; exchanging the two colours on the component is proper.
-/
import BK.Partition

namespace BK

open Classical

variable {V : Type}

/-! ### Colours -/

/-- The other one of the two colours `α`, `β`. -/
def opp (α β κ : Fin 3) : Fin 3 := if κ = α then β else α

theorem opp_l : ∀ α β : Fin 3, opp α β α = β := by decide
theorem opp_r : ∀ α β : Fin 3, α ≠ β → opp α β β = α := by decide
theorem opp_mem : ∀ α β κ : Fin 3, opp α β κ = α ∨ opp α β κ = β := by decide
theorem opp_inj : ∀ α β κ κ' : Fin 3, α ≠ β → (κ = α ∨ κ = β) → (κ' = α ∨ κ' = β) →
    opp α β κ = opp α β κ' → κ = κ' := by decide
theorem opp_of_ne : ∀ α β κ κ' : Fin 3, (κ = α ∨ κ = β) → (κ' = α ∨ κ' = β) → κ' ≠ κ →
    κ' = opp α β κ := by decide
theorem opp_eq_l : ∀ α β κ : Fin 3, α ≠ β → (κ = α ∨ κ = β) → opp α β κ = α → κ = β := by decide
theorem fin3_cover : ∀ p q r κ : Fin 3, p ≠ q → p ≠ r → q ≠ r → κ = p ∨ κ = q ∨ κ = r := by
  decide

/-- The colouring `c` with `v` recoloured. -/
noncomputable def upd (c : V → Fin 3) (v : V) (κ : Fin 3) (z : V) : Fin 3 :=
  if z = v then κ else c z

theorem upd_same (c : V → Fin 3) (v : V) (κ : Fin 3) : upd c v κ v = κ := if_pos rfl
theorem upd_other (c : V → Fin 3) (v : V) (κ : Fin 3) (z : V) (h : z ≠ v) : upd c v κ z = c z :=
  if_neg h

theorem properOn_congr (adj : V → V → Prop) (P : V → Prop) (f g : V → Fin 3)
    (h : ∀ z, P z → f z = g z) (hf : ProperOn adj P f) : ProperOn adj P g := by
  intro x y hx hy hxy
  rw [← h x hx, ← h y hy]
  exact hf x y hx hy hxy

/-! ### Counting -/

theorem Enum.cnt_pos {α : Type} (E : Enum α) (A : α → Prop) (w : α) (hw : A w) : 0 < E.cnt A :=
  List.length_pos_iff_exists_mem.mpr ⟨w, (E.mem_filter A w).mpr hw⟩

theorem Enum.cnt_lt {α : Type} (E : Enum α) (A A' : α → Prop) (hsub : ∀ z, A' z → A z)
    (w : α) (hw : A w) (hw' : ¬ A' w) : E.cnt A' < E.cnt A := by
  have hmem : w ∈ E.all.filter (fun a => decide (A a)) := (E.mem_filter A w).mpr hw
  have h := length_le_of_nodup_subset (E.all.filter (fun a => decide (A' a)))
    ((E.all.filter (fun a => decide (A a))).erase w) (E.nodup_filter A') (by
      intro x hx
      have hx' : A' x := (E.mem_filter A' x).mp hx
      have hxw : x ≠ w := fun e => hw' (e ▸ hx')
      exact (List.mem_erase_of_ne hxw).mpr ((E.mem_filter A x).mpr (hsub x hx')))
  have hl := List.length_erase_of_mem hmem
  have hpos := E.cnt_pos A w hw
  unfold Enum.cnt at *
  omega

/-! ### The setting -/

/-- A set `C` inside `A`, closed under adjacency in `A`, cubic, and such that every proper
3-colouring of `A` minus a vertex `v` of `C` is injective on the neighbours of `v`. -/
structure Crit (adj : V → V → Prop) (A C : V → Prop) : Prop where
  symm : ∀ x y, adj x y → adj y x
  irrefl : ∀ x, ¬ adj x x
  sub : ∀ v, C v → A v
  closed : ∀ v w, C v → A w → adj v w → C w
  three : ∀ v, C v → ∃ a b e, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ A a ∧ A b ∧ A e ∧
    adj v a ∧ adj v b ∧ adj v e ∧ ∀ w, A w → adj v w → w = a ∨ w = b ∨ w = e
  rainbow : ∀ v, C v → ∀ c : V → Fin 3, ProperOn adj (fun z => A z ∧ z ≠ v) c →
    ∀ a b, A a → A b → adj v a → adj v b → a ≠ b → c a ≠ c b

variable {adj : V → V → Prop} {A C : V → Prop}

/-- Every colour is on a neighbour of the hole. -/
theorem Crit.one_of (K : Crit adj A C) (v : V) (hv : C v) (c : V → Fin 3)
    (hc : ProperOn adj (fun z => A z ∧ z ≠ v) c) (κ : Fin 3) :
    ∃ w, A w ∧ adj v w ∧ c w = κ := by
  obtain ⟨a, b, e, hab, hae, hbe, ha, hb, he, va, vb, ve, _⟩ := K.three v hv
  rcases fin3_cover (c a) (c b) (c e) κ (K.rainbow v hv c hc a b ha hb va vb hab)
    (K.rainbow v hv c hc a e ha he va ve hae) (K.rainbow v hv c hc b e hb he vb ve hbe) with h | h | h
  · exact ⟨a, ha, va, h.symm⟩
  · exact ⟨b, hb, vb, h.symm⟩
  · exact ⟨e, he, ve, h.symm⟩

/-- Two neighbours of the hole with the same colour are the same vertex. -/
theorem Crit.uniq (K : Crit adj A C) (v : V) (hv : C v) (c : V → Fin 3)
    (hc : ProperOn adj (fun z => A z ∧ z ≠ v) c) (a b : V) (ha : A a) (hb : A b)
    (va : adj v a) (vb : adj v b) (h : c a = c b) : a = b := by
  apply Classical.byContradiction
  intro hne
  exact K.rainbow v hv c hc a b ha hb va vb hne h

/-- **Moving the hole.**  The hole `v` takes the colour of its neighbour `x`, and `x` becomes
the hole. -/
theorem Crit.move (K : Crit adj A C) (v : V) (hv : C v) (c : V → Fin 3)
    (hc : ProperOn adj (fun z => A z ∧ z ≠ v) c) (x : V) (hx : A x) (hvx : adj v x) :
    ProperOn adj (fun z => A z ∧ z ≠ x) (upd c v (c x)) := by
  intro p q hp hq hpq
  by_cases hpv : p = v
  · by_cases hqv : q = v
    · rw [hpv, hqv] at hpq
      exact absurd hpq (K.irrefl v)
    · rw [hpv, upd_same, upd_other c v (c x) q hqv]
      rw [hpv] at hpq
      exact K.rainbow v hv c hc x q hx hq.1 hvx hpq (fun e => hq.2 e.symm)
  · by_cases hqv : q = v
    · rw [hqv, upd_same, upd_other c v (c x) p hpv]
      rw [hqv] at hpq
      exact fun e => K.rainbow v hv c hc x p hx hp.1 hvx (K.symm p v hpq) (fun e => hp.2 e.symm) e.symm
    · rw [upd_other c v (c x) p hpv, upd_other c v (c x) q hqv]
      exact hc p q ⟨hp.1, hpv⟩ ⟨hq.1, hqv⟩ hpq

/-- A vertex of `C` does not have four neighbours in `A`. -/
theorem Crit.no_four (K : Crit adj A C) (z : V) (hz : C z) (w1 w2 w3 w4 : V)
    (a1 : A w1) (a2 : A w2) (a3 : A w3) (a4 : A w4)
    (z1 : adj z w1) (z2 : adj z w2) (z3 : adj z w3) (z4 : adj z w4)
    (d12 : w1 ≠ w2) (d13 : w1 ≠ w3) (d14 : w1 ≠ w4) (d23 : w2 ≠ w3) (d24 : w2 ≠ w4)
    (d34 : w3 ≠ w4) : False := by
  obtain ⟨a, b, e, _, _, _, _, _, _, _, _, _, hall⟩ := K.three z hz
  have hnd : [w1, w2, w3, w4].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_nil⟩⟩⟩⟩
    · simp [d12, d13, d14]
    · simp [d23, d24]
    · simp [d34]
    · simp
  have hsub : ∀ x, x ∈ [w1, w2, w3, w4] → x ∈ [a, b, e] := by
    intro x hx
    have hx' : x = w1 ∨ x = w2 ∨ x = w3 ∨ x = w4 := by simpa using hx
    have : x = a ∨ x = b ∨ x = e := by
      rcases hx' with h | h | h | h
      · rw [h]; exact hall w1 a1 z1
      · rw [h]; exact hall w2 a2 z2
      · rw [h]; exact hall w3 a3 z3
      · rw [h]; exact hall w4 a4 z4
    simpa using this
  have := length_le_of_nodup_subset _ _ hnd hsub
  simp at this

/-! ### Two-coloured components -/

/-- The vertices of `A` other than the hole `h` that have colour `α` or `β`. -/
def Two (A : V → Prop) (h : V) (c : V → Fin 3) (α β : Fin 3) (z : V) : Prop :=
  A z ∧ z ≠ h ∧ (c z = α ∨ c z = β)

/-- The component of `x` among the vertices that satisfy `T`. -/
inductive Comp (adj : V → V → Prop) (T : V → Prop) (x : V) : V → Prop
  | refl : Comp adj T x x
  | step {y z : V} : Comp adj T x y → T z → adj y z → Comp adj T x z

theorem Comp.mem {T : V → Prop} {x z : V} (h : Comp adj T x z) : z = x ∨ T z := by
  cases h with
  | refl => exact Or.inl rfl
  | step _ hT _ => exact Or.inr hT

/-- The state of the walk: the vertices visited `S`, the hole `v`, the colouring `f`. -/
structure St (adj : V → V → Prop) (A : V → Prop) (h : V) (c : V → Fin 3) (a : V) (α β : Fin 3)
    (S : V → Prop) (v : V) (f : V → Fin 3) : Prop where
  proper : ProperOn adj (fun z => A z ∧ z ≠ v) f
  fh : f h = α
  off : ∀ z, z ≠ h → ¬ S z → f z = c z
  on : ∀ z, S z → z ≠ v → f z = opp α β (c z)
  comp : ∀ z, S z → Comp adj (Two A h c α β) a z
  cur : S v
  start : S a
  closed : ∀ z, S z → z ≠ v → ∀ w, Two A h c α β w → adj z w → S w
  two : ∀ z, S z → z ≠ v → z ≠ a → ∃ w1 w2, w1 ≠ w2 ∧ S w1 ∧ S w2 ∧ adj z w1 ∧ adj z w2
  pred : v ≠ a → ∃ u, S u ∧ u ≠ v ∧ adj v u

section chain

variable (K : Crit adj A C) (h : V) (hh : C h) (c : V → Fin 3)
  (hc : ProperOn adj (fun z => A z ∧ z ≠ h) c)
  (a b : V) (ha : A a) (hb : A b) (hha : adj h a) (hhb : adj h b) (hab : a ≠ b)

include K hh hc ha hb hha hhb hab

theorem chain_Ta : Two A h c (c a) (c b) a :=
  ⟨ha, fun e => K.irrefl h (by rw [e] at hha; exact hha), Or.inl rfl⟩

theorem chain_T {z : V} (hz : Comp adj (Two A h c (c a) (c b)) a z) : Two A h c (c a) (c b) z := by
  rcases hz.mem with e | e
  · rw [e]
    exact chain_Ta K h hh c hc a b ha hb hha hhb hab
  · exact e

theorem chain_C {z : V} (hz : Comp adj (Two A h c (c a) (c b)) a z) : C z := by
  induction hz with
  | refl => exact K.closed h a hh ha hha
  | step _ hT hadj ih => exact K.closed _ _ ih hT.1 hadj

/-- One step of the walk. -/
theorem chain_step (S : V → Prop) (v : V) (f : V → Fin 3)
    (st : St adj A h c a (c a) (c b) S v f) (hvb : v ≠ b) :
    ∃ w f', ¬ S w ∧ St adj A h c a (c a) (c b) (fun z => S z ∨ z = w) w f' := by
  have hαβ : c a ≠ c b := K.rainbow h hh c hc a b ha hb hha hhb hab
  have hTv := chain_T K h hh c hc a b ha hb hha hhb hab (st.comp v st.cur)
  have hCv := chain_C K h hh c hc a b ha hb hha hhb hab (st.comp v st.cur)
  obtain ⟨w, hw, hvw, hfw⟩ := K.one_of v hCv f st.proper (opp (c a) (c b) (c v))
  have hwv : w ≠ v := fun e => K.irrefl v (by rw [e] at hvw; exact hvw)
  have hwh : w ≠ h := by
    intro e
    rw [e, st.fh] at hfw
    have hcv : c v = c b := opp_eq_l (c a) (c b) (c v) hαβ hTv.2.2 hfw.symm
    have hvh : adj h v := by
      rw [e] at hvw
      exact K.symm v h hvw
    exact hvb (K.uniq h hh c hc v b hTv.1 hb hvh hhb hcv)
  have hnS : ¬ S w := by
    intro hS
    have hTw := chain_T K h hh c hc a b ha hb hha hhb hab (st.comp w hS)
    have h1 := st.on w hS hwv
    rw [hfw] at h1
    have h2 : c v = c w := opp_inj (c a) (c b) (c v) (c w) hαβ hTv.2.2 hTw.2.2 h1
    exact hc v w ⟨hTv.1, hTv.2.1⟩ ⟨hTw.1, hTw.2.1⟩ hvw h2
  have hcw : c w = opp (c a) (c b) (c v) := by
    rw [← st.off w hwh hnS]
    exact hfw
  have hTw : Two A h c (c a) (c b) w := ⟨hw, hwh, by rw [hcw]; exact opp_mem _ _ _⟩
  have hvh : v ≠ h := hTv.2.1
  refine ⟨w, upd f v (f w), hnS, ?_⟩
  refine ⟨K.move v hCv f st.proper w hw hvw, ?_, ?_, ?_, ?_, Or.inr rfl, Or.inl st.start, ?_, ?_, ?_⟩
  · rw [upd_other f v (f w) h (fun e => hvh e.symm)]
    exact st.fh
  · intro z hzh hz
    have hzv : z ≠ v := fun e => hz (Or.inl (e ▸ st.cur))
    rw [upd_other f v (f w) z hzv]
    exact st.off z hzh (fun hS => hz (Or.inl hS))
  · intro z hz hzw
    have hS : S z := hz.resolve_right hzw
    by_cases hzv : z = v
    · rw [hzv, upd_same]
      exact hfw
    · rw [upd_other f v (f w) z hzv]
      exact st.on z hS hzv
  · intro z hz
    rcases hz with hS | e
    · exact st.comp z hS
    · rw [e]
      exact Comp.step (st.comp v st.cur) hTw hvw
  · intro z hz hzw w' hT' hadj
    have hS : S z := hz.resolve_right hzw
    by_cases hzv : z = v
    · rw [hzv] at hadj
      by_cases hS' : S w'
      · exact Or.inl hS'
      · right
        have hne : c w' ≠ c v := fun e => hc v w' ⟨hTv.1, hTv.2.1⟩ ⟨hT'.1, hT'.2.1⟩ hadj e.symm
        have h1 : c w' = opp (c a) (c b) (c v) := opp_of_ne (c a) (c b) (c v) (c w') hTv.2.2 hT'.2.2 hne
        have h2 : f w' = f w := by
          rw [st.off w' hT'.2.1 hS', h1]
          exact hfw.symm
        exact K.uniq v hCv f st.proper w' w hT'.1 hw hadj hvw h2
    · exact Or.inl (st.closed z hS hzv w' hT' hadj)
  · intro z hz hzw hza
    have hS : S z := hz.resolve_right hzw
    by_cases hzv : z = v
    · obtain ⟨u, hu, _, hvu⟩ := st.pred (fun e => hza (hzv.trans e))
      rw [hzv]
      exact ⟨u, w, fun e => hnS (e ▸ hu), Or.inl hu, Or.inr rfl, hvu, hvw⟩
    · obtain ⟨w1, w2, h12, s1, s2, a1, a2⟩ := st.two z hS hzv hza
      exact ⟨w1, w2, h12, Or.inl s1, Or.inl s2, a1, a2⟩
  · intro _
    exact ⟨v, Or.inl st.cur, fun e => hwv e.symm, K.symm v w hvw⟩

/-- The walk reaches `b`. -/
theorem chain_run (E : Enum V) : ∀ (n : Nat) (S : V → Prop) (v : V) (f : V → Fin 3),
    St adj A h c a (c a) (c b) S v f → E.cnt (fun z => ¬ S z) ≤ n →
    ∃ S f, St adj A h c a (c a) (c b) S b f := by
  intro n
  induction n with
  | zero =>
    intro S v f st hn
    by_cases hvb : v = b
    · rw [hvb] at st
      exact ⟨S, f, st⟩
    · obtain ⟨w, _, hw, _⟩ := chain_step K h hh c hc a b ha hb hha hhb hab S v f st hvb
      have := E.cnt_pos (fun z => ¬ S z) w hw
      omega
  | succ n ih =>
    intro S v f st hn
    by_cases hvb : v = b
    · rw [hvb] at st
      exact ⟨S, f, st⟩
    · obtain ⟨w, f', hw, st'⟩ := chain_step K h hh c hc a b ha hb hha hhb hab S v f st hvb
      refine ih (fun z => S z ∨ z = w) w f' st' ?_
      have := E.cnt_lt (fun z => ¬ S z) (fun z => ¬ (S z ∨ z = w))
        (fun z hz hS => hz (Or.inl hS)) w hw (fun hz => hz (Or.inr rfl))
      omega

/-- **The chain.**  `b` is in the component of `a` among the vertices coloured `c a` or `c b`;
every vertex of that component other than `a`, `b` has two neighbours in it; and exchanging the
two colours on the component gives a proper colouring. -/
theorem chain (E : Enum V) :
    Comp adj (Two A h c (c a) (c b)) a b ∧
    (∀ z, Comp adj (Two A h c (c a) (c b)) a z → z ≠ a → z ≠ b →
      ∃ w1 w2, w1 ≠ w2 ∧ Comp adj (Two A h c (c a) (c b)) a w1 ∧
        Comp adj (Two A h c (c a) (c b)) a w2 ∧ adj z w1 ∧ adj z w2) ∧
    ProperOn adj (fun z => A z ∧ z ≠ h)
      (fun z => if Comp adj (Two A h c (c a) (c b)) a z then opp (c a) (c b) (c z) else c z) := by
  have hαβ : c a ≠ c b := K.rainbow h hh c hc a b ha hb hha hhb hab
  have hah : a ≠ h := fun e => K.irrefl h (by rw [e] at hha; exact hha)
  have hbh : b ≠ h := fun e => K.irrefl h (by rw [e] at hhb; exact hhb)
  -- the first move
  have st0 : St adj A h c a (c a) (c b) (fun z => z = a) a (upd c h (c a)) := by
    refine ⟨K.move h hh c hc a ha hha, upd_same c h (c a), ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · intro z hzh _
      exact upd_other c h (c a) z hzh
    · intro z hz hza
      exact absurd hz hza
    · intro z hz
      rw [hz]
      exact Comp.refl
    · intro z hz hza
      exact absurd hz hza
    · intro z hz hza
      exact absurd hz hza
    · intro hne
      exact absurd rfl hne
  obtain ⟨S, f, st⟩ := chain_run K h hh c hc a b ha hb hha hhb hab E _ _ a _ st0 (Nat.le_refl _)
  have hCb : C b := K.closed h b hh hb hhb
  have hTb := chain_T K h hh c hc a b ha hb hha hhb hab (st.comp b st.cur)
  -- the visited set is the whole component
  have hall : ∀ z, Comp adj (Two A h c (c a) (c b)) a z → S z := by
    intro z hz
    induction hz with
    | refl => exact st.start
    | @step y z _ hT hadj ih =>
      by_cases hyb : y = b
      · by_cases hS : S z
        · exact hS
        · exfalso
          rw [hyb] at hadj
          have hne : c z ≠ c b := fun e => hc b z ⟨hb, hbh⟩ ⟨hT.1, hT.2.1⟩ hadj e.symm
          have h1 : c z = c a := by
            rcases hT.2.2 with e | e
            · exact e
            · exact absurd e hne
          have h2 : f z = f h := by
            rw [st.off z hT.2.1 hS, st.fh]
            exact h1
          exact hT.2.1 (K.uniq b hCb f st.proper z h hT.1 (K.sub h hh) hadj (K.symm h b hhb) h2)
      · exact st.closed y ih hyb z hT hadj
  refine ⟨st.comp b st.cur, ?_, ?_⟩
  · intro z hz hza hzb
    obtain ⟨w1, w2, h12, s1, s2, a1, a2⟩ := st.two z (hall z hz) hzb hza
    exact ⟨w1, w2, h12, st.comp w1 s1, st.comp w2 s2, a1, a2⟩
  · have hmove := K.move b hCb f st.proper h (K.sub h hh) (K.symm h b hhb)
    refine properOn_congr adj _ _ _ ?_ hmove
    intro z hz
    by_cases hzb : z = b
    · rw [hzb, upd_same, st.fh, if_pos (st.comp b st.cur)]
      exact (opp_r (c a) (c b) hαβ).symm
    · rw [upd_other f b (f h) z hzb]
      by_cases hS : S z
      · rw [if_pos (st.comp z hS)]
        exact st.on z hS hzb
      · rw [if_neg (fun hC => hS (hall z hC))]
        exact st.off z hz.2 hS

end chain

/-! ### Brooks' theorem for degree three -/

/-- **Two neighbours of a vertex of `C` are adjacent.** -/
theorem brooks3 (K : Crit adj A C) (E : Enum V) (h : V) (hh : C h)
    (hcol : ∃ c : V → Fin 3, ProperOn adj (fun z => A z ∧ z ≠ h) c)
    (x1 x2 : V) (a1 : A x1) (a2 : A x2) (h1 : adj h x1) (h2 : adj h x2) (h12 : x1 ≠ x2) :
    adj x1 x2 := by
  apply Classical.byContradiction
  intro hnadj
  obtain ⟨c, hc⟩ := hcol
  -- the third neighbour
  have hx3 : ∃ x3, A x3 ∧ adj h x3 ∧ x3 ≠ x1 ∧ x3 ≠ x2 := by
    obtain ⟨a, b, e, hab, hae, hbe, ha, hb, he, va, vb, ve, hall⟩ := K.three h hh
    by_cases ha1 : a = x1
    · by_cases hb2 : b = x2
      · exact ⟨e, he, ve, fun e' => hae (ha1.trans e'.symm), fun e' => hbe (hb2.trans e'.symm)⟩
      · exact ⟨b, hb, vb, fun e' => hab (ha1.trans e'.symm), hb2⟩
    · by_cases ha2 : a = x2
      · by_cases hb1 : b = x1
        · exact ⟨e, he, ve, fun e' => hbe (hb1.trans e'.symm), fun e' => hae (ha2.trans e'.symm)⟩
        · exact ⟨b, hb, vb, hb1, fun e' => hab (ha2.trans e'.symm)⟩
      · exact ⟨a, ha, va, ha1, ha2⟩
  obtain ⟨x3, a3, h3, h31, h32⟩ := hx3
  have h13 : x1 ≠ x3 := fun e => h31 e.symm
  have h23 : x2 ≠ x3 := fun e => h32 e.symm
  have h21 : x2 ≠ x1 := fun e => h12 e.symm
  have hij : c x1 ≠ c x2 := K.rainbow h hh c hc x1 x2 a1 a2 h1 h2 h12
  have hik : c x1 ≠ c x3 := K.rainbow h hh c hc x1 x3 a1 a3 h1 h3 h13
  have hjk : c x2 ≠ c x3 := K.rainbow h hh c hc x2 x3 a2 a3 h2 h3 h23
  have hx1h : x1 ≠ h := fun e => K.irrefl h (by rw [e] at h1; exact h1)
  have hx2h : x2 ≠ h := fun e => K.irrefl h (by rw [e] at h2; exact h2)
  have hx3h : x3 ≠ h := fun e => K.irrefl h (by rw [e] at h3; exact h3)
  have hC1 : C x1 := K.closed h x1 hh a1 h1
  -- the chain from x1 to x3, and the colouring c' after the exchange
  obtain ⟨_, int13, hc'⟩ := chain K h hh c hc x1 x3 a1 a3 h1 h3 h13 E
  -- the chain from x2 to x1
  obtain ⟨k21, int21, _⟩ := chain K h hh c hc x2 x1 a2 a1 h2 h1 h21 E
  -- the neighbour y of x1 with the colour of x2
  have hmv := K.move h hh c hc x1 a1 h1
  obtain ⟨y, hy, x1y, fy⟩ := K.one_of x1 hC1 _ hmv (c x2)
  have hyh : y ≠ h := by
    intro e
    rw [e, upd_same] at fy
    exact hij fy
  have cy : c y = c x2 := by
    rw [← upd_other c h (c x1) y hyh]
    exact fy
  have hy1 : y ≠ x1 := fun e => K.irrefl x1 (by rw [e] at x1y; exact x1y)
  have hy2 : y ≠ x2 := fun e => hnadj (by rw [e] at x1y; exact x1y)
  have yuniq : ∀ w, Two A h c (c x2) (c x1) w → adj x1 w → w = y := by
    intro w hT hadj
    have hne : c w ≠ c x1 := fun e => hc x1 w ⟨a1, hx1h⟩ ⟨hT.1, hT.2.1⟩ hadj e.symm
    have hcw : c w = c x2 := by
      rcases hT.2.2 with e | e
      · exact e
      · exact absurd e hne
    have : upd c h (c x1) w = upd c h (c x1) y := by
      rw [upd_other c h (c x1) w hT.2.1, hcw]
      exact fy.symm
    exact K.uniq x1 hC1 _ hmv w y hT.1 hy hadj x1y this
  -- y is reached from x2 without passing x1
  have avoid : ∀ z, Comp adj (Two A h c (c x2) (c x1)) x2 z →
      (z ≠ x1 → Comp adj (fun z => Two A h c (c x2) (c x1) z ∧ z ≠ x1) x2 z) ∧
      (z = x1 → Comp adj (fun z => Two A h c (c x2) (c x1) z ∧ z ≠ x1) x2 y) := by
    intro z hz
    induction hz with
    | refl => exact ⟨fun _ => Comp.refl, fun e => absurd e h21⟩
    | @step w z hw hT hadj ih =>
      constructor
      · intro hz1
        by_cases hw1 : w = x1
        · rw [hw1] at hadj
          rw [yuniq z hT hadj]
          exact ih.2 hw1
        · exact Comp.step (ih.1 hw1) ⟨hT, hz1⟩ hadj
      · intro hz1
        rw [hz1] at hadj
        have hw1 : w ≠ x1 := fun e => K.irrefl x1 (by rw [e] at hadj; exact hadj)
        have hTw : Two A h c (c x2) (c x1) w := by
          rcases hw.mem with e | e
          · rw [e] at hadj
            exact absurd (K.symm x2 x1 hadj) hnadj
          · exact e
        rw [← yuniq w hTw (K.symm w x1 hadj)]
        exact ih.1 hw1
  have yav := (avoid x1 k21).2 rfl
  -- a vertex reached that way is not on the chain from x1 to x3
  have off13 : ∀ z, Comp adj (fun z => Two A h c (c x2) (c x1) z ∧ z ≠ x1) x2 z →
      Comp adj (Two A h c (c x2) (c x1)) x2 z ∧ z ≠ x1 ∧
      ¬ Comp adj (Two A h c (c x1) (c x3)) x1 z := by
    intro z hz
    have hK21 : Comp adj (Two A h c (c x2) (c x1)) x2 z := by
      induction hz with
      | refl => exact Comp.refl
      | step _ hT hadj ih => exact Comp.step ih hT.1 hadj
    have hz1 : z ≠ x1 := by
      rcases hz.mem with e | e
      · rw [e]; exact h21
      · exact e.2
    refine ⟨hK21, hz1, ?_⟩
    intro hK13
    have hT13 : Two A h c (c x1) (c x3) z := by
      rcases hK13.mem with e | e
      · exact absurd e hz1
      · exact e
    have hz2 : z ≠ x2 := by
      intro e
      rw [e] at hT13
      rcases hT13.2.2 with e' | e'
      · exact hij e'.symm
      · exact hjk e'
    have hT21 : Two A h c (c x2) (c x1) z := by
      rcases hK21.mem with e | e
      · exact absurd e hz2
      · exact e
    have hcz : c z = c x1 := by
      rcases hT21.2.2 with e | e
      · rcases hT13.2.2 with e' | e'
        · exact e'
        · exact absurd (e.symm.trans e') hjk
      · exact e
    have hz3 : z ≠ x3 := fun e => hik (by rw [← hcz, e])
    obtain ⟨w1, w2, d12, k1, k2, z1, z2⟩ := int21 z hK21 hz2 hz1
    obtain ⟨w3, w4, d34, k3, k4, z3, z4⟩ := int13 z hK13 hz1 hz3
    have hCz : C z := chain_C K h hh c hc x1 x3 a1 a3 h1 h3 h13 hK13
    -- colours of the neighbours
    have col21 : ∀ w, Comp adj (Two A h c (c x2) (c x1)) x2 w → adj z w → A w ∧ c w = c x2 := by
      intro w hw hadj
      have hTw := chain_T K h hh c hc x2 x1 a2 a1 h2 h1 h21 hw
      refine ⟨hTw.1, ?_⟩
      have hne : c w ≠ c z := fun e => hc z w ⟨hT21.1, hT21.2.1⟩ ⟨hTw.1, hTw.2.1⟩ hadj e.symm
      rcases hTw.2.2 with e | e
      · exact e
      · exact absurd (e.trans hcz.symm) hne
    have col13 : ∀ w, Comp adj (Two A h c (c x1) (c x3)) x1 w → adj z w → A w ∧ c w = c x3 := by
      intro w hw hadj
      have hTw := chain_T K h hh c hc x1 x3 a1 a3 h1 h3 h13 hw
      refine ⟨hTw.1, ?_⟩
      have hne : c w ≠ c z := fun e => hc z w ⟨hT21.1, hT21.2.1⟩ ⟨hTw.1, hTw.2.1⟩ hadj e.symm
      rcases hTw.2.2 with e | e
      · exact absurd (e.trans hcz.symm) hne
      · exact e
    have dd : ∀ w w', c w = c x2 → c w' = c x3 → w ≠ w' := by
      intro w w' e e' ee
      rw [ee] at e
      exact hjk (e.symm.trans e')
    exact K.no_four z hCz w1 w2 w3 w4 (col21 w1 k1 z1).1 (col21 w2 k2 z2).1 (col13 w3 k3 z3).1
      (col13 w4 k4 z4).1 z1 z2 z3 z4 d12
      (dd w1 w3 (col21 w1 k1 z1).2 (col13 w3 k3 z3).2) (dd w1 w4 (col21 w1 k1 z1).2 (col13 w4 k4 z4).2)
      (dd w2 w3 (col21 w2 k2 z2).2 (col13 w3 k3 z3).2) (dd w2 w4 (col21 w2 k2 z2).2 (col13 w4 k4 z4).2)
      d34
  -- the colouring after the exchange on the chain from x1 to x3
  have hc'1 : (fun z => if Comp adj (Two A h c (c x1) (c x3)) x1 z then opp (c x1) (c x3) (c z)
      else c z) x1 = c x3 := by
    show (if Comp adj (Two A h c (c x1) (c x3)) x1 x1 then opp (c x1) (c x3) (c x1) else c x1) = c x3
    rw [if_pos Comp.refl]
    exact opp_l _ _
  have hc'3 : (fun z => if Comp adj (Two A h c (c x1) (c x3)) x1 z then opp (c x1) (c x3) (c z)
      else c z) x3 = c x1 := by
    show (if Comp adj (Two A h c (c x1) (c x3)) x1 x3 then opp (c x1) (c x3) (c x3) else c x3) = c x1
    have := (chain K h hh c hc x1 x3 a1 a3 h1 h3 h13 E).1
    rw [if_pos this]
    exact opp_r _ _ hik
  have keep : ∀ z, c z = c x2 → (fun z => if Comp adj (Two A h c (c x1) (c x3)) x1 z then
      opp (c x1) (c x3) (c z) else c z) z = c z := by
    intro z hz
    show (if Comp adj (Two A h c (c x1) (c x3)) x1 z then opp (c x1) (c x3) (c z) else c z) = c z
    have : ¬ Comp adj (Two A h c (c x1) (c x3)) x1 z := by
      intro hK
      have hT := chain_T K h hh c hc x1 x3 a1 a3 h1 h3 h13 hK
      rcases hT.2.2 with e | e
      · exact hij (e.symm.trans hz)
      · exact hjk (hz.symm.trans e)
    rw [if_neg this]
  have keep' : ∀ z, ¬ Comp adj (Two A h c (c x1) (c x3)) x1 z →
      (fun z => if Comp adj (Two A h c (c x1) (c x3)) x1 z then opp (c x1) (c x3) (c z) else c z) z
        = c z := by
    intro z hz
    show (if Comp adj (Two A h c (c x1) (c x3)) x1 z then opp (c x1) (c x3) (c z) else c z) = c z
    rw [if_neg hz]
  revert hc'1 hc'3 keep keep' hc'
  generalize (fun z => if Comp adj (Two A h c (c x1) (c x3)) x1 z then opp (c x1) (c x3) (c z)
      else c z) = c'
  intro hc' hc'1 hc'3 keep keep'
  have hc'2 : c' x2 = c x2 := keep x2 rfl
  have hc'y : c' y = c x2 := (keep y cy).trans cy
  -- the two chains from x2 under c'
  have ch3 := chain K h hh c' hc' x2 x3 a2 a3 h2 h3 h23 E
  have ch1 := chain K h hh c' hc' x2 x1 a2 a1 h2 h1 h21 E
  rw [hc'2, hc'3] at ch3
  rw [hc'2, hc'1] at ch1
  obtain ⟨_, int3, _⟩ := ch3
  obtain ⟨k1', int1, _⟩ := ch1
  -- y is on the chain from x2 to x3 under c'
  have y3 : Comp adj (Two A h c' (c x2) (c x1)) x2 y := by
    have tr : ∀ z, Comp adj (fun z => Two A h c (c x2) (c x1) z ∧ z ≠ x1) x2 z →
        Comp adj (Two A h c' (c x2) (c x1)) x2 z := by
      intro z hz
      induction hz with
      | refl => exact Comp.refl
      | @step w z hw hT hadj ih =>
        refine Comp.step ih ⟨hT.1.1, hT.1.2.1, ?_⟩ hadj
        have hzav := Comp.step hw hT hadj
        rw [keep' z (off13 z hzav).2.2]
        exact hT.1.2.2
    exact tr y yav
  -- y is on the chain from x2 to x1 under c'
  have y1 : Comp adj (Two A h c' (c x2) (c x3)) x2 y :=
    Comp.step k1' ⟨hy, hyh, Or.inl hc'y⟩ x1y
  have hy3 : y ≠ x3 := by
    intro e
    rw [e, hc'3] at hc'y
    exact hij hc'y
  obtain ⟨w1, w2, d12, k1, k2, z1, z2⟩ := int3 y y3 hy2 hy3
  obtain ⟨w3, w4, d34, k3, k4, z3, z4⟩ := int1 y y1 hy2 hy1
  have hc'x2 : ∀ {κ : Fin 3}, c' x2 = κ → c x2 = κ := fun e => hc'2.symm.trans e
  have col3 : ∀ w, Comp adj (Two A h c' (c x2) (c x1)) x2 w → adj y w → A w ∧ c' w = c x1 := by
    intro w hw hadj
    have hTw : Two A h c' (c x2) (c x1) w := by
      rcases hw.mem with e | e
      · rw [e]
        exact ⟨a2, hx2h, Or.inl hc'2⟩
      · exact e
    refine ⟨hTw.1, ?_⟩
    have hne : c' w ≠ c' y := fun e => hc' y w ⟨hy, hyh⟩ ⟨hTw.1, hTw.2.1⟩ hadj e.symm
    rcases hTw.2.2 with e | e
    · exact absurd (e.trans hc'y.symm) hne
    · exact e
  have col1 : ∀ w, Comp adj (Two A h c' (c x2) (c x3)) x2 w → adj y w → A w ∧ c' w = c x3 := by
    intro w hw hadj
    have hTw : Two A h c' (c x2) (c x3) w := by
      rcases hw.mem with e | e
      · rw [e]
        exact ⟨a2, hx2h, Or.inl hc'2⟩
      · exact e
    refine ⟨hTw.1, ?_⟩
    have hne : c' w ≠ c' y := fun e => hc' y w ⟨hy, hyh⟩ ⟨hTw.1, hTw.2.1⟩ hadj e.symm
    rcases hTw.2.2 with e | e
    · exact absurd (e.trans hc'y.symm) hne
    · exact e
  have dd : ∀ w w', c' w = c x1 → c' w' = c x3 → w ≠ w' := by
    intro w w' e e' ee
    rw [ee] at e
    exact hik (e.symm.trans e')
  have hCy : C y := K.closed x1 y hC1 hy x1y
  exact K.no_four y hCy w1 w2 w3 w4 (col3 w1 k1 z1).1 (col3 w2 k2 z2).1 (col1 w3 k3 z3).1
    (col1 w4 k4 z4).1 z1 z2 z3 z4 d12
    (dd w1 w3 (col3 w1 k1 z1).2 (col1 w3 k3 z3).2) (dd w1 w4 (col3 w1 k1 z1).2 (col1 w4 k4 z4).2)
    (dd w2 w3 (col3 w2 k2 z2).2 (col1 w3 k3 z3).2) (dd w2 w4 (col3 w2 k2 z2).2 (col1 w4 k4 z4).2)
    d34

end BK
