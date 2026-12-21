import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic

/-!
# The transversal lemma used for Theorem A

Source: `the original independence manuscript`, §2, Lemma 3.

Classes `C i` (`i ∈ I`) are disjoint finite sets and `E` is a set of edges joining different
classes.  Either there is a transversal with no edge inside it, or some nonempty family `S` of
classes is dominated by a set `X` of at most `2 (|S| - 1)` vertices, which meets every class of `S`
as soon as `|S| ≥ 2`.
-/

open Finset

namespace BK9

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- `f` picks one vertex from each class of `I`, with no edge of `E` between the picked vertices. -/
def Transversal (I : Finset ι) (C : ι → Finset V) (E : Finset (Sym2 V)) (f : ι → V) : Prop :=
  (∀ i ∈ I, f i ∈ C i) ∧ ∀ i ∈ I, ∀ j ∈ I, s(f i, f j) ∉ E

/-- The dominated family of Lemma 3. -/
def Dominated (S : Finset ι) (C : ι → Finset V) (E : Finset (Sym2 V)) (X : Finset V) : Prop :=
  X ⊆ S.biUnion C ∧ X.card ≤ 2 * (S.card - 1) ∧ (∀ i ∈ S, ∀ u ∈ C i, ∃ x ∈ X, s(u, x) ∈ E) ∧
    (2 ≤ S.card → ∀ i ∈ S, ∃ x ∈ X, x ∈ C i)

omit [DecidableEq ι] [DecidableEq V] in
theorem Transversal.anti {I : Finset ι} {C : ι → Finset V} {E E' : Finset (Sym2 V)} {f : ι → V}
    (h : Transversal I C E f) (hE : E' ⊆ E) : Transversal I C E' f :=
  ⟨h.1, fun i hi j hj hm => h.2 i hi j hj (hE hm)⟩

omit [DecidableEq ι] in
theorem Dominated.mono {S : Finset ι} {C : ι → Finset V} {E E' : Finset (Sym2 V)} {X : Finset V}
    (h : Dominated S C E X) (hE : E ⊆ E') : Dominated S C E' X :=
  ⟨h.1, h.2.1, fun i hi u hu => let ⟨x, hx, hm⟩ := h.2.2.1 i hi u hu; ⟨x, hx, hE hm⟩, h.2.2.2⟩

/-- The inductive form: `I` has no transversal, but `I - i₁` has one. -/
theorem dominated_aux (n : ℕ) : ∀ (I : Finset ι) (C : ι → Finset V) (E : Finset (Sym2 V)) (i₁ : ι),
    I.card = n → (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j)) →
    (∀ i ∈ I, ∀ a ∈ C i, ∀ b ∈ C i, s(a, b) ∉ E) → i₁ ∈ I →
    (¬ ∃ f, Transversal I C E f) → (∃ f, Transversal (I.erase i₁) C E f) →
    ∃ S ⊆ I, i₁ ∈ S ∧ ∃ X, Dominated S C E X := by
  classical
  induction n with
  | zero =>
    intro I C E i₁ hn _ _ hi₁
    rw [card_eq_zero.mp hn] at hi₁
    exact absurd hi₁ (notMem_empty _)
  | succ n ihn =>
    intro I C E
    induction E using Finset.strongInduction with
    | H E ihE =>
    intro i₁ hn hdis hcross hi₁ hno hyes
    by_cases hdel : ∃ e ∈ E, ¬ ∃ f, Transversal I C (E.erase e) f
    · obtain ⟨e, he, hnoe⟩ := hdel
      obtain ⟨f, hf⟩ := hyes
      obtain ⟨S, hS, h1, X, hX⟩ := ihE (E.erase e) (erase_ssubset he) i₁ hn hdis
        (fun i hi a ha b hb hm => hcross i hi a ha b hb (mem_of_mem_erase hm)) hi₁ hnoe
        ⟨f, hf.anti (erase_subset _ _)⟩
      exact ⟨S, hS, h1, X, hX.mono (erase_subset _ _)⟩
    push Not at hdel
    rcases (C i₁).eq_empty_or_nonempty with hemp | ⟨v, hv⟩
    · refine ⟨{i₁}, singleton_subset_iff.mpr hi₁, mem_singleton_self _, ∅, empty_subset _, ?_, ?_, ?_⟩
      · simp
      · intro i hi u hu
        rw [mem_singleton.mp hi, hemp] at hu
        exact absurd hu (notMem_empty _)
      · intro h; rw [card_singleton] at h; omega
    obtain ⟨f₀, hf₀⟩ := hyes
    -- `v` has a neighbour `w` on the transversal of the other classes
    have hw : ∃ j ∈ I, j ≠ i₁ ∧ s(v, f₀ j) ∈ E := by
      by_contra hcon
      push Not at hcon
      apply hno
      refine ⟨fun i => if i = i₁ then v else f₀ i, ?_, ?_⟩
      · intro i hi
        by_cases h : i = i₁
        · simp only [h, ite_true]; exact hv
        · simp only [h, ite_false]; exact hf₀.1 i (mem_erase.mpr ⟨h, hi⟩)
      · intro i hi j hj
        by_cases h1 : i = i₁ <;> by_cases h2 : j = i₁ <;> simp only [h1, h2, ite_true, ite_false]
        · exact hcross i₁ hi₁ v hv v hv
        · exact hcon j hj h2
        · rw [Sym2.eq_swap]; exact hcon i hi h1
        · exact hf₀.2 i (mem_erase.mpr ⟨h1, hi⟩) j (mem_erase.mpr ⟨h2, hj⟩)
    obtain ⟨j, hj, hji, hvw⟩ := hw
    have hwj : f₀ j ∈ C j := hf₀.1 j (mem_erase.mpr ⟨hji, hj⟩)
    generalize f₀ j = w at hvw hwj
    -- uniqueness of the class of a vertex
    have cls : ∀ i ∈ I, ∀ k ∈ I, ∀ u, u ∈ C i → u ∈ C k → i = k := by
      intro i hi k hk u h1 h2
      by_contra hne
      exact Finset.disjoint_left.mp (hdis i hi k hk hne) h1 h2
    -- deleting the edge `vw` creates a transversal, which uses `v` and `w`
    obtain ⟨T, hT⟩ := hdel _ hvw
    have hTvw : T i₁ = v ∧ T j = w := by
      by_contra hcon
      apply hno
      refine ⟨T, hT.1, fun i hi k hk hm => ?_⟩
      have heq : s(T i, T k) = s(v, w) := by
        by_contra hne
        exact hT.2 i hi k hk (mem_erase.mpr ⟨hne, hm⟩)
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := cls i hi i₁ hi₁ v (h1 ▸ hT.1 i hi) hv
        have e2 := cls k hk j hj w (h2 ▸ hT.1 k hk) hwj
        exact hcon ⟨e1 ▸ h1, e2 ▸ h2⟩
      · have e1 := cls i hi j hj w (h1 ▸ hT.1 i hi) hwj
        have e2 := cls k hk i₁ hi₁ v (h2 ▸ hT.1 k hk) hv
        exact hcon ⟨e2 ▸ h2, e1 ▸ h1⟩
    obtain ⟨hTv, hTw⟩ := hTvw
    -- contract
    let P : V → Prop := fun u => s(u, v) ∉ E ∧ s(u, w) ∉ E
    let C' : ι → Finset V := fun i => if i = i₁ then (C i₁ ∪ C j).filter P else (C i).filter P
    have hC'1 : C' i₁ = (C i₁ ∪ C j).filter P := by simp [C']
    have hC' : ∀ i, i ≠ i₁ → C' i = (C i).filter P := fun i hi => by simp [C', hi]
    let E' : Finset (Sym2 V) := E.filter fun e => ¬ ∀ x ∈ e, x ∈ C' i₁
    have hE' : E' ⊆ E := filter_subset _ _
    have memI' : ∀ {i}, i ∈ I.erase j → i ≠ j ∧ i ∈ I := fun hi => mem_erase.mp hi
    have hdis' : ∀ i ∈ I.erase j, ∀ k ∈ I.erase j, i ≠ k → Disjoint (C' i) (C' k) := by
      have key : ∀ k ∈ I.erase j, k ≠ i₁ → Disjoint (C' i₁) (C' k) := by
        intro k hk hk1
        rw [hC'1, hC' k hk1, Finset.disjoint_left]
        intro u hu hu'
        have hu2 := (mem_filter.mp hu').1
        rcases mem_union.mp (mem_filter.mp hu).1 with h | h
        · exact hk1 (cls k (memI' hk).2 i₁ hi₁ u hu2 h)
        · exact (memI' hk).1 (cls k (memI' hk).2 j hj u hu2 h)
      intro i hi k hk hne
      by_cases h1 : i = i₁
      · subst h1; exact key k hk hne.symm
      · by_cases h2 : k = i₁
        · subst h2; exact (key i hi h1).symm
        · rw [hC' i h1, hC' k h2]
          exact disjoint_filter_filter (hdis i (memI' hi).2 k (memI' hk).2 hne)
    have hcross' : ∀ i ∈ I.erase j, ∀ a ∈ C' i, ∀ b ∈ C' i, s(a, b) ∉ E' := by
      intro i hi a ha b hb hm
      by_cases h1 : i = i₁
      · subst h1
        refine (mem_filter.mp hm).2 ?_
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ha
        · exact hb
      · rw [hC' i h1] at ha hb
        exact hcross i (memI' hi).2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (hE' hm)
    have hi₁' : i₁ ∈ I.erase j := mem_erase.mpr ⟨hji.symm, hi₁⟩
    have hP : ∀ i ∈ I.erase j, ∀ u ∈ C' i, P u := by
      intro i _ u hu
      by_cases h1 : i = i₁
      · subst h1; rw [hC'1] at hu; exact (mem_filter.mp hu).2
      · rw [hC' i h1] at hu; exact (mem_filter.mp hu).2
    have hno' : ¬ ∃ f, Transversal (I.erase j) C' E' f := by
      rintro ⟨f, hf⟩
      -- between chosen vertices there is no edge of `E` either
      have hfE : ∀ i ∈ I.erase j, ∀ k ∈ I.erase j, s(f i, f k) ∉ E := by
        intro i hi k hk hm
        by_cases hin : ∀ x ∈ s(f i, f k), x ∈ C' i₁
        · have h1 := hin (f i) (Sym2.mem_mk_left _ _)
          have h2 := hin (f k) (Sym2.mem_mk_right _ _)
          have e1 : i = i₁ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdis' i hi i₁ hi₁' hne) (hf.1 i hi) h1
          have e2 : k = i₁ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdis' k hk i₁ hi₁' hne) (hf.1 k hk) h2
          rw [e1, e2] at hm
          rw [e1, hC'1] at h1
          rcases mem_union.mp (mem_filter.mp h1).1 with h | h
          · exact hcross i₁ hi₁ _ h _ h hm
          · exact hcross j hj _ h _ h hm
        · exact hf.2 i hi k hk (mem_filter.mpr ⟨hm, hin⟩)
      have hfP := fun i hi => hP i hi (f i) (hf.1 i hi)
      have hfC : ∀ i ∈ I.erase j, i ≠ i₁ → f i ∈ C i := by
        intro i hi h1
        have := hf.1 i hi
        rw [hC' i h1] at this
        exact (mem_filter.mp this).1
      have hc := hf.1 i₁ hi₁'
      rw [hC'1] at hc
      rcases mem_union.mp (mem_filter.mp hc).1 with hc | hc
      · -- add `w` in class `j`
        apply hno
        refine ⟨fun i => if i = j then w else f i, ?_, ?_⟩
        · intro i hi
          by_cases h : i = j
          · simp only [h, ite_true]; exact hwj
          · simp only [h, ite_false]
            by_cases h1 : i = i₁
            · subst h1; exact hc
            · exact hfC i (mem_erase.mpr ⟨h, hi⟩) h1
        · intro i hi k hk
          by_cases h1 : i = j <;> by_cases h2 : k = j <;> simp only [h1, h2, ite_true, ite_false]
          · exact hcross j hj w hwj w hwj
          · rw [Sym2.eq_swap]; exact (hfP k (mem_erase.mpr ⟨h2, hk⟩)).2
          · exact (hfP i (mem_erase.mpr ⟨h1, hi⟩)).2
          · exact hfE i (mem_erase.mpr ⟨h1, hi⟩) k (mem_erase.mpr ⟨h2, hk⟩)
      · -- use `f i₁` in class `j` and `v` in class `i₁`
        apply hno
        -- `g` sends `j` to the index `i₁`
        let g : ι → ι := fun i => if i = j then i₁ else i
        have hg : ∀ i ∈ I, g i ∈ I.erase j := by
          intro i hi
          by_cases h : i = j
          · simp only [g, h, ite_true]; exact hi₁'
          · simp only [g, h, ite_false]; exact mem_erase.mpr ⟨h, hi⟩
        refine ⟨fun i => if i = i₁ then v else f (g i), ?_, ?_⟩
        · intro i hi
          by_cases h1 : i = i₁
          · simp only [h1, ite_true]; exact hv
          · simp only [h1, ite_false]
            by_cases h : i = j
            · simp only [g, h, ite_true]; exact hc
            · simp only [g, h, ite_false]; exact hfC i (mem_erase.mpr ⟨h, hi⟩) h1
        · intro i hi k hk
          by_cases h1 : i = i₁ <;> by_cases h2 : k = i₁ <;> simp only [h1, h2, ite_true, ite_false]
          · exact hcross i₁ hi₁ v hv v hv
          · rw [Sym2.eq_swap]; exact (hfP _ (hg k hk)).1
          · exact (hfP _ (hg i hi)).1
          · exact hfE _ (hg i hi) _ (hg k hk)
    have hTE : ∀ i ∈ I, ∀ k ∈ I, i ≠ i₁ → i ≠ j → s(T i, T k) ∉ E := by
      intro i hi k hk h1 h2 hm
      have heq : s(T i, T k) = s(v, w) := by
        by_contra hne
        exact hT.2 i hi k hk (mem_erase.mpr ⟨hne, hm⟩)
      rcases Sym2.eq_iff.mp heq with ⟨e, -⟩ | ⟨e, -⟩
      · exact h1 (cls i hi i₁ hi₁ v (e ▸ hT.1 i hi) hv)
      · exact h2 (cls i hi j hj w (e ▸ hT.1 i hi) hwj)
    have hyes' : ∃ f, Transversal ((I.erase j).erase i₁) C' E' f := by
      refine ⟨T, ?_, ?_⟩
      · intro i hi
        obtain ⟨h1, hi⟩ := mem_erase.mp hi
        obtain ⟨h2, hi⟩ := mem_erase.mp hi
        rw [hC' i h1]
        refine mem_filter.mpr ⟨hT.1 i hi, ?_, ?_⟩
        · rw [← hTv]; exact hTE i hi i₁ hi₁ h1 h2
        · rw [← hTw]; exact hTE i hi j hj h1 h2
      · intro i hi k hk hm
        obtain ⟨h1, hi⟩ := mem_erase.mp hi
        obtain ⟨h2, hi⟩ := mem_erase.mp hi
        exact hTE i hi k (mem_of_mem_erase (mem_of_mem_erase hk)) h1 h2 (hE' hm)
    obtain ⟨S, hS, h1S, X, hX1, hX2, hX3, hX4⟩ := ihn (I.erase j) C' E' i₁
      (by rw [card_erase_of_mem hj, hn]; rfl) hdis' hcross' hi₁' hno' hyes'
    have hjS : j ∉ S := fun h => (mem_erase.mp (hS h)).1 rfl
    have hSpos : 0 < S.card := card_pos.mpr ⟨i₁, h1S⟩
    refine ⟨insert j S, ?_, mem_insert_of_mem h1S, insert v (insert w X), ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hj
      · exact mem_of_mem_erase (hS hi)
    · intro x hx
      rw [mem_biUnion]
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨i₁, mem_insert_of_mem h1S, hv⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨j, mem_insert_self _ _, hwj⟩
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hX1 hx)
      by_cases h1 : i = i₁
      · subst h1
        rw [hC'1] at hxi
        rcases mem_union.mp (mem_filter.mp hxi).1 with h | h
        · exact ⟨i, mem_insert_of_mem hi, h⟩
        · exact ⟨j, mem_insert_self _ _, h⟩
      · rw [hC' i h1] at hxi
        exact ⟨i, mem_insert_of_mem hi, (mem_filter.mp hxi).1⟩
    · rw [card_insert_of_notMem hjS]
      have h1 := card_insert_le v (insert w X)
      have h2 := card_insert_le w X
      omega
    · intro i hi u hu
      by_cases hPu : P u
      · have : ∃ k ∈ S, u ∈ C' k := by
          rcases mem_insert.mp hi with rfl | hi
          · exact ⟨i₁, h1S, by rw [hC'1]; exact mem_filter.mpr ⟨mem_union_right _ hu, hPu⟩⟩
          · by_cases h1 : i = i₁
            · subst h1
              exact ⟨i, hi, by rw [hC'1]; exact mem_filter.mpr ⟨mem_union_left _ hu, hPu⟩⟩
            · exact ⟨i, hi, by rw [hC' i h1]; exact mem_filter.mpr ⟨hu, hPu⟩⟩
        obtain ⟨k, hk, huk⟩ := this
        obtain ⟨x, hx, hm⟩ := hX3 k hk u huk
        exact ⟨x, mem_insert_of_mem (mem_insert_of_mem hx), hE' hm⟩
      · by_cases h1 : s(u, v) ∈ E
        · exact ⟨v, mem_insert_self _ _, h1⟩
        · by_cases h2 : s(u, w) ∈ E
          · exact ⟨w, mem_insert_of_mem (mem_insert_self _ _), h2⟩
          · exact absurd ⟨h1, h2⟩ hPu
    · intro _ i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨w, mem_insert_of_mem (mem_insert_self _ _), hwj⟩
      by_cases h1 : i = i₁
      · subst h1; exact ⟨v, mem_insert_self _ _, hv⟩
      · have h2 : 2 ≤ S.card := by
          rw [← card_pair h1]
          refine card_le_card ?_
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact hi
          · rw [mem_singleton.mp hx]; exact h1S
        obtain ⟨x, hx, hxi⟩ := hX4 h2 i hi
        rw [hC' i h1] at hxi
        exact ⟨x, mem_insert_of_mem (mem_insert_of_mem hx), (mem_filter.mp hxi).1⟩

/-- **Lemma 3 of the proof of Theorem A.** Without a transversal, some nonempty family of classes
is dominated. -/
theorem exists_dominated [Nonempty V] (I : Finset ι) (C : ι → Finset V) (E : Finset (Sym2 V))
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (hcross : ∀ i ∈ I, ∀ a ∈ C i, ∀ b ∈ C i, s(a, b) ∉ E) (hno : ¬ ∃ f, Transversal I C E f) :
    ∃ S ⊆ I, S.Nonempty ∧ ∃ X, Dominated S C E X := by
  classical
  induction I using Finset.strongInduction with
  | H I ih =>
    by_cases h : ∃ i ∈ I, ¬ ∃ f, Transversal (I.erase i) C E f
    · obtain ⟨i, hi, hnoi⟩ := h
      obtain ⟨S, hS, hne, X, hX⟩ := ih (I.erase i) (erase_ssubset hi)
        (fun a ha b hb => hdis a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
        (fun a ha => hcross a (mem_of_mem_erase ha)) hnoi
      exact ⟨S, hS.trans (erase_subset _ _), hne, X, hX⟩
    · push Not at h
      have hne : I.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        subst hemp
        obtain ⟨v⟩ := ‹Nonempty V›
        exact hno ⟨fun _ => v, fun i hi => absurd hi (notMem_empty i),
          fun i hi => absurd hi (notMem_empty i)⟩
      obtain ⟨i₁, hi₁⟩ := hne
      obtain ⟨S, hS, h1, X, hX⟩ := dominated_aux I.card I C E i₁ rfl hdis hcross hi₁ hno (h i₁ hi₁)
      exact ⟨S, hS, ⟨i₁, h1⟩, X, hX⟩

end BK9
