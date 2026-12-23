/-
A MOVE EXISTS.  If the active component has a vertex that may still move, the rules name a
legal move.  Core Lean 4, no `sorry`.

The lemma works with one partition: the parts `l`, the left-out vertex `d`, and the shape of
the active component (`Shape`: a K4 in a 3-part, a cycle that is a whole component in the
bipartite part).

* `rot`           any vertex of the active component can be the left-out one, and the partition
                  is still optimal (exchanges along the component; `Exchange.lean`).
* `fit_K4`        a vertex of an active K4 with more than three neighbours in the other 3-part has
                  at most two in the bipartite part (degree 9 = 3 + 4 + 2).
* `fit_cycle`     a vertex of an active cycle has at most three neighbours in one of the 3-parts
                  (9 − 2 = 7 < 4 + 4).
* `move_choice`   the choice of the vertex and the part by the rules, case by case.
* `Run.shape`, `Run.move_exists`   the same for a run.
-/
import BK.Walk

namespace BK

open Classical

variable {V : Type} {adj : V → V → Prop}

/-! ### Reachability -/

theorem Reach.loc {l : V → Fin 3} {d y : V} (h : Reach adj l d y) : l y = l d := by
  induction h with
  | refl => rfl
  | step _ hl _ ih => exact hl.trans ih

theorem fin3_cases : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2 := by decide

theorem other3 : ∀ p : Fin 3, p ≠ 2 →
    ∃ p' : Fin 3, p' ≠ 2 ∧ p ≠ p' ∧ ∀ q' : Fin 3, q' ≠ 2 → p ≠ q' → q' = p' := by decide

/-- The shape of the active component (Lemma 4, for the partition `l` with `d` left out). -/
structure Shape (adj : V → V → Prop) (l : V → Fin 3) (d : V) : Prop where
  four : ∀ x, Reach adj l d x → l x ≠ 2 →
    ∃ a b c, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ z, Reach adj l d z ↔ (z = x ∨ z = a ∨ z = b ∨ z = c)
  clique : ∀ x y, Reach adj l d x → Reach adj l d y → l x ≠ 2 → x ≠ y → adj x y
  two : ∀ x, Reach adj l d x → l x = 2 →
    ∃ y z, y ≠ z ∧ Reach adj l d y ∧ Reach adj l d z ∧ adj x y ∧ adj x z ∧
      ∀ w, l w = 2 → adj x w → w = y ∨ w = z

/-! ### Optimality does not depend on where the left-out vertex is put -/

theorem optimalFor_congr (l l' : V → Fin 3) (y : V) (h : ∀ z, z ≠ y → l' z = l z)
    (ho : OptimalFor adj l y) : OptimalFor adj l' y := by
  obtain ⟨P, hu, h0, h1, hb, hmin⟩ := ho
  refine ⟨P, hu, ?_, ?_, ?_, hmin⟩
  · intro z
    constructor
    · intro hz
      have := (h0 z).mp hz
      exact ⟨by rw [h z this.2]; exact this.1, this.2⟩
    · intro hz
      exact (h0 z).mpr ⟨by rw [← h z hz.2]; exact hz.1, hz.2⟩
  · intro z
    constructor
    · intro hz
      have := (h1 z).mp hz
      exact ⟨by rw [h z this.2]; exact this.1, this.2⟩
    · intro hz
      exact (h1 z).mpr ⟨by rw [← h z hz.2]; exact hz.1, hz.2⟩
  · intro z
    constructor
    · intro hz
      have := (hb z).mp hz
      exact ⟨by rw [h z this.2]; exact this.1, this.2⟩
    · intro hz
      exact (hb z).mpr ⟨by rw [← h z hz.2]; exact hz.1, hz.2⟩

/-! ### Exchanges -/

theorem rot0 (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (l : V → Fin 3) (y z x2 x3 : V) (hy : l y = 0) (hz : l z = 0) (hzy : z ≠ y)
    (hnb : ∀ v, l v = 0 → adj y v → v = z ∨ v = x2 ∨ v = x3)
    (h12 : adj z x2) (h13 : adj z x3) (h : OptimalFor adj l y) : OptimalFor adj l z := by
  obtain ⟨P, hu, h0, h1, hb, hmin⟩ := h
  have hPz : P.P0 z := (h0 z).mpr ⟨hz, hzy⟩
  obtain ⟨q, qmin, qu, q0, q1, qb⟩ := virtual_move0 P hmin symm irrefl z x2 x3 hPz
    (by
      intro v hv hav
      rw [hu] at hav
      exact hnb v ((h0 v).mp hv).1 hav) h12 h13
  refine ⟨q, qu, ?_, ?_, ?_, qmin⟩
  · intro v
    rw [q0]
    constructor
    · intro hv
      rcases hv with ⟨hv, hne⟩ | hv
      · exact ⟨((h0 v).mp hv).1, hne⟩
      · rw [hv, hu]
        exact ⟨hy, fun e => hzy e.symm⟩
    · intro ⟨hv, hne⟩
      by_cases hvy : v = y
      · exact Or.inr (hvy.trans hu.symm)
      · exact Or.inl ⟨(h0 v).mpr ⟨hv, hvy⟩, hne⟩
  · intro v
    rw [q1]
    constructor
    · intro hv
      have := (h1 v).mp hv
      refine ⟨this.1, fun e => ?_⟩
      rw [e, hz] at this
      exact absurd this.1 (by decide)
    · intro ⟨hv, _⟩
      refine (h1 v).mpr ⟨hv, fun e => ?_⟩
      rw [e, hy] at hv
      exact absurd hv (by decide)
  · intro v
    rw [qb]
    constructor
    · intro hv
      have := (hb v).mp hv
      refine ⟨this.1, fun e => ?_⟩
      rw [e, hz] at this
      exact absurd this.1 (by decide)
    · intro ⟨hv, _⟩
      refine (hb v).mpr ⟨hv, fun e => ?_⟩
      rw [e, hy] at hv
      exact absurd hv (by decide)

theorem rot1 (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (l : V → Fin 3) (y z x2 x3 : V) (hy : l y = 1) (hz : l z = 1) (hzy : z ≠ y)
    (hnb : ∀ v, l v = 1 → adj y v → v = z ∨ v = x2 ∨ v = x3)
    (h12 : adj z x2) (h13 : adj z x3) (h : OptimalFor adj l y) : OptimalFor adj l z := by
  obtain ⟨P, hu, h0, h1, hb, hmin⟩ := h
  have hPz : P.P1 z := (h1 z).mpr ⟨hz, hzy⟩
  obtain ⟨q, qmin, qu, q0, q1, qb⟩ := virtual_move1 P hmin symm irrefl z x2 x3 hPz
    (by
      intro v hv hav
      rw [hu] at hav
      exact hnb v ((h1 v).mp hv).1 hav) h12 h13
  refine ⟨q, qu, ?_, ?_, ?_, qmin⟩
  · intro v
    rw [q0]
    constructor
    · intro hv
      have := (h0 v).mp hv
      refine ⟨this.1, fun e => ?_⟩
      rw [e, hz] at this
      exact absurd this.1 (by decide)
    · intro ⟨hv, _⟩
      refine (h0 v).mpr ⟨hv, fun e => ?_⟩
      rw [e, hy] at hv
      exact absurd hv (by decide)
  · intro v
    rw [q1]
    constructor
    · intro hv
      rcases hv with ⟨hv, hne⟩ | hv
      · exact ⟨((h1 v).mp hv).1, hne⟩
      · rw [hv, hu]
        exact ⟨hy, fun e => hzy e.symm⟩
    · intro ⟨hv, hne⟩
      by_cases hvy : v = y
      · exact Or.inr (hvy.trans hu.symm)
      · exact Or.inl ⟨(h1 v).mpr ⟨hv, hvy⟩, hne⟩
  · intro v
    rw [qb]
    constructor
    · intro hv
      have := (hb v).mp hv
      refine ⟨this.1, fun e => ?_⟩
      rw [e, hz] at this
      exact absurd this.1 (by decide)
    · intro ⟨hv, _⟩
      refine (hb v).mpr ⟨hv, fun e => ?_⟩
      rw [e, hy] at hv
      exact absurd hv (by decide)

/-- An exchange along an edge of a cycle of the bipartite part: `y` is left out, its neighbours
there are `z` and `z'`; `w` is a neighbour of `z` there other than `y`. -/
theorem rotb (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (l : V → Fin 3) (y z z' w : V) (hy : l y = 2) (hz : l z = 2) (hzy : z ≠ y)
    (hnb : ∀ v, l v = 2 → adj y v → v = z ∨ v = z')
    (hw : l w = 2) (hwy : w ≠ y) (hzw : adj z w)
    (h : OptimalFor adj l y) : OptimalFor adj l z := by
  obtain ⟨P, hu, h0, h1, hb, hmin⟩ := h
  have hPz : P.Pb z := (hb z).mpr ⟨hz, hzy⟩
  have hnb' : ∀ v, P.Pb v → v ≠ z → adj P.u v → v = z' := by
    intro v hv hne hav
    rw [hu] at hav
    rcases hnb v ((hb v).mp hv).1 hav with e | e
    · exact absurd e hne
    · exact e
  have hcol := col_exch2 symm irrefl P.Pb P.u z z' P.colb hnb'
  have hmin' := exchb_isMin P hmin symm irrefl z hPz hcol (fun _ => w)
    (fun _ _ _ _ => ⟨(hb w).mpr ⟨hw, hwy⟩, hzw⟩)
    (fun v v' hv hne hav hv' hne' hav' _ => (hnb' v hv hne hav).trans (hnb' v' hv' hne' hav').symm)
  refine ⟨P.exchb z hPz hcol, rfl, ?_, ?_, ?_, hmin'⟩
  · intro v
    show P.P0 v ↔ _
    constructor
    · intro hv
      have := (h0 v).mp hv
      refine ⟨this.1, fun e => ?_⟩
      rw [e, hz] at this
      exact absurd this.1 (by decide)
    · intro ⟨hv, _⟩
      refine (h0 v).mpr ⟨hv, fun e => ?_⟩
      rw [e, hy] at hv
      exact absurd hv (by decide)
  · intro v
    show P.P1 v ↔ _
    constructor
    · intro hv
      have := (h1 v).mp hv
      refine ⟨this.1, fun e => ?_⟩
      rw [e, hz] at this
      exact absurd this.1 (by decide)
    · intro ⟨hv, _⟩
      refine (h1 v).mpr ⟨hv, fun e => ?_⟩
      rw [e, hy] at hv
      exact absurd hv (by decide)
  · intro v
    show Sw P.Pb P.u z v ↔ _
    constructor
    · intro hv
      rcases hv with ⟨hv, hne⟩ | hv
      · exact ⟨((hb v).mp hv).1, hne⟩
      · rw [hv, hu]
        exact ⟨hy, fun e => hzy e.symm⟩
    · intro ⟨hv, hne⟩
      by_cases hvy : v = y
      · exact Or.inr (hvy.trans hu.symm)
      · exact Or.inl ⟨(hb v).mpr ⟨hv, hvy⟩, hne⟩

/-- The exchange in a 3-part, whichever it is. -/
theorem rot3 (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (l : V → Fin 3) (y z x2 x3 : V) (hy : l y ≠ 2) (hz : l z = l y) (hzy : z ≠ y)
    (hnb : ∀ v, l v = l y → adj y v → v = z ∨ v = x2 ∨ v = x3)
    (h12 : adj z x2) (h13 : adj z x3) (h : OptimalFor adj l y) : OptimalFor adj l z := by
  rcases fin3_cases (l y) with e | e | e
  · rw [e] at hz hnb
    exact rot0 symm irrefl l y z x2 x3 e hz hzy hnb h12 h13 h
  · rw [e] at hz hnb
    exact rot1 symm irrefl l y z x2 x3 e hz hzy hnb h12 h13 h
  · exact absurd e hy

/-- **Any vertex of the active component can be the left-out one.** -/
theorem rot (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (l : V → Fin 3) (d : V) (S : Shape adj l d) (hopt : OptimalFor adj l d) :
    ∀ y, Reach adj l d y → OptimalFor adj l y := by
  intro y hr
  induction hr with
  | refl => exact hopt
  | @step y z hry hl ha ih =>
    have hzy : z ≠ y := by
      intro e
      rw [e] at ha
      exact irrefl y ha
    have hrz : Reach adj l d z := Reach.step hry hl ha
    by_cases h2 : l y = 2
    · obtain ⟨z1, z2, _, _, _, _, _, hall⟩ := S.two y hry h2
      have hz2 : l z = 2 := hl.trans h2
      obtain ⟨w1, w2, hne', rw1, rw2, b1, b2, hall'⟩ := S.two z hrz hz2
      have lw : ∀ w, Reach adj l d w → l w = 2 := fun w hw => hw.loc.trans (hry.loc.symm.trans h2)
      -- a neighbour of z other than y
      have hw : ∃ w, l w = 2 ∧ w ≠ y ∧ adj z w := by
        rcases hall' y h2 (symm y z ha) with e | e
        · exact ⟨w2, lw w2 rw2, fun e' => hne' (e'.trans e).symm, b2⟩
        · exact ⟨w1, lw w1 rw1, fun e' => hne' (e.symm.trans e'.symm).symm, b1⟩
      obtain ⟨w, hw2, hwy, hzw⟩ := hw
      rcases hall z hz2 ha with e | e
      · refine rotb symm irrefl l y z z2 w h2 hz2 hzy ?_ hw2 hwy hzw ih
        intro v hv hav
        rcases hall v hv hav with e' | e'
        · exact Or.inl (e'.trans e.symm)
        · exact Or.inr e'
      · refine rotb symm irrefl l y z z1 w h2 hz2 hzy ?_ hw2 hwy hzw ih
        intro v hv hav
        rcases hall v hv hav with e' | e'
        · exact Or.inr e'
        · exact Or.inl (e'.trans e.symm)
    · obtain ⟨a, b, c, hya, hyb, hyc, hab, hac, hbc, hall⟩ := S.four y hry h2
      have ra : Reach adj l d a := (hall a).mpr (Or.inr (Or.inl rfl))
      have rb : Reach adj l d b := (hall b).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have rc : Reach adj l d c := (hall c).mpr (Or.inr (Or.inr (Or.inr rfl)))
      have ln : ∀ w, Reach adj l d w → l w ≠ 2 := fun w hw => by
        rw [hw.loc, ← hry.loc]
        exact h2
      have nb : ∀ v, l v = l y → adj y v → v = a ∨ v = b ∨ v = c := by
        intro v hv hav
        rcases (hall v).mp (Reach.step hry hv hav) with e | e | e | e
        · rw [e] at hav
          exact absurd hav (irrefl y)
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
      rcases nb z hl ha with e | e | e
      · subst e
        exact rot3 symm irrefl l y z b c h2 hl hzy nb
          (S.clique z b ra rb (ln z ra) hab) (S.clique z c ra rc (ln z ra) hac) ih
      · subst e
        refine rot3 symm irrefl l y z a c h2 hl hzy ?_
          (S.clique z a rb ra (ln z rb) (fun e => hab e.symm)) (S.clique z c rb rc (ln z rb) hbc) ih
        intro v hv hav
        rcases nb v hv hav with e | e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inl e
        · exact Or.inr (Or.inr e)
      · subst e
        refine rot3 symm irrefl l y z a b h2 hl hzy ?_
          (S.clique z a rc ra (ln z rc) (fun e => hac e.symm))
          (S.clique z b rc rb (ln z rc) (fun e => hbc e.symm)) ih
        intro v hv hav
        rcases nb v hv hav with e | e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr e)
        · exact Or.inl e

/-! ### The vertex that moves just fails to fit -/

/-- The elements of `L` that satisfy `A`. -/
noncomputable def filt (L : List V) (A : V → Prop) : List V := L.filter (fun a => decide (A a))

theorem mem_filt (L : List V) (A : V → Prop) (z : V) (hz : z ∈ L) (ha : A z) : z ∈ filt L A :=
  List.mem_filter.mpr ⟨hz, decide_eq_true ha⟩

theorem filt3_length (A B C : V → Prop) (hAB : ∀ a, A a → ¬ B a) (hAC : ∀ a, A a → ¬ C a)
    (hBC : ∀ a, B a → ¬ C a) (L : List V) :
    (filt L A).length + (filt L B).length + (filt L C).length ≤ L.length :=
  filter3_length A B C hAB hAC hBC L

theorem fitsFor_next (irrefl : ∀ x, ¬ adj x x) (l : V → Fin 3) (y : V) (q : Fin 3)
    (h : (q ≠ 2 → DegLe3At adj l q y) ∧ (q = 2 → DegLe2At adj l y)) :
    FitsFor adj (nextLoc l y q) y := by
  have e : nextLoc l y q y = q := if_pos rfl
  have off : ∀ z, adj y z → nextLoc l y q z = l z := by
    intro z ha
    have hne : z ≠ y := by
      intro e'
      rw [e'] at ha
      exact irrefl y ha
    exact if_neg hne
  show (nextLoc l y q y ≠ 2 → DegLe3At adj (nextLoc l y q) (nextLoc l y q y) y) ∧
    (nextLoc l y q y = 2 → DegLe2At adj (nextLoc l y q) y)
  rw [e]
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨z1, z2, z3, hz⟩ := h.1 hq
    exact ⟨z1, z2, z3, fun z hl ha => hz z (by rw [← off z ha]; exact hl) ha⟩
  · obtain ⟨z1, z2, hz⟩ := h.2 hq
    exact ⟨z1, z2, fun z hl ha => hz z (by rw [← off z ha]; exact hl) ha⟩

/-- A vertex with three neighbours in the 3-part `p` and more than three in the 3-part `p'` has
at most two in the bipartite part. -/
theorem fit_K4 (l : V → Fin 3) (y a b c : V) (p p' : Fin 3)
    (hdeg : ∃ L : List V, L.length ≤ 9 ∧ ∀ w, adj y w → w ∈ L)
    (hp : p ≠ 2) (hp' : p' ≠ 2) (hpp : p ≠ p')
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (la : l a = p) (lb : l b = p) (lc : l c = p)
    (ya : adj y a) (yb : adj y b) (yc : adj y c)
    (h3 : ¬ DegLe3At adj l p' y) : DegLe2At adj l y := by
  obtain ⟨L, hL, hmem⟩ := hdeg
  have hsum := filt3_length (fun z => l z = p) (fun z => l z = p') (fun z => l z = 2)
    (fun z h1 h2 => hpp (h1.symm.trans h2)) (fun z h1 h2 => hp (h1.symm.trans h2))
    (fun z h1 h2 => hp' (h1.symm.trans h2)) L
  have hin : ∀ (r : Fin 3) z, l z = r → adj y z → z ∈ filt L (fun z => l z = r) :=
    fun r z hz ha => mem_filt L (fun z => l z = r) z (hmem z ha) hz
  have h3p : 3 ≤ (filt L (fun z => l z = p)).length := by
    have hnd : [a, b, c].Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_nil⟩⟩⟩
      · simp [hab, hac]
      · simp [hbc]
      · simp
    have := length_le_of_nodup_subset [a, b, c] _ hnd (by
      intro v hv
      rcases List.mem_cons.mp hv with e | hv
      · rw [e]; exact hin p a la ya
      · rcases List.mem_cons.mp hv with e | hv
        · rw [e]; exact hin p b lb yb
        · have e : v = c := by simpa using hv
          rw [e]; exact hin p c lc yc)
    simpa using this
  have h4 : ¬ (filt L (fun z => l z = p')).length ≤ 3 := by
    intro h
    obtain ⟨z1, z2, z3, hz⟩ := list_le3 y _ h
    exact h3 ⟨z1, z2, z3, fun z hl ha => hz z (hin p' z hl ha)⟩
  have h2 : (filt L (fun z => l z = 2)).length ≤ 2 := by omega
  obtain ⟨z1, z2, hz⟩ := list_le2 y _ h2
  exact ⟨z1, z2, fun z hl ha => hz z (hin 2 z hl ha)⟩

/-- A vertex with two neighbours in the bipartite part has at most three in one of the
3-parts. -/
theorem fit_cycle (l : V → Fin 3) (y y1 y2 : V)
    (hdeg : ∃ L : List V, L.length ≤ 9 ∧ ∀ w, adj y w → w ∈ L)
    (h12 : y1 ≠ y2) (l1 : l y1 = 2) (l2 : l y2 = 2) (a1 : adj y y1) (a2 : adj y y2) :
    DegLe3At adj l 0 y ∨ DegLe3At adj l 1 y := by
  obtain ⟨L, hL, hmem⟩ := hdeg
  have hsum := filt3_length (fun z => l z = 0) (fun z => l z = 1) (fun z => l z = 2)
    (fun z h1 h2 => absurd (h1.symm.trans h2) (by decide))
    (fun z h1 h2 => absurd (h1.symm.trans h2) (by decide))
    (fun z h1 h2 => absurd (h1.symm.trans h2) (by decide)) L
  have hin : ∀ (r : Fin 3) z, l z = r → adj y z → z ∈ filt L (fun z => l z = r) :=
    fun r z hz ha => mem_filt L (fun z => l z = r) z (hmem z ha) hz
  have h2 : 2 ≤ (filt L (fun z => l z = 2)).length := by
    have hnd : [y1, y2].Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_nil⟩⟩
      · simp [h12]
      · simp
    have := length_le_of_nodup_subset [y1, y2] _ hnd (by
      intro v hv
      rcases List.mem_cons.mp hv with e | hv
      · rw [e]; exact hin 2 y1 l1 a1
      · have e : v = y2 := by simpa using hv
        rw [e]; exact hin 2 y2 l2 a2)
    simpa using this
  by_cases h0 : (filt L (fun z => l z = 0)).length ≤ 3
  · obtain ⟨z1, z2, z3, hz⟩ := list_le3 y _ h0
    exact Or.inl ⟨z1, z2, z3, fun z hl ha => hz z (hin 0 z hl ha)⟩
  · have h1 : (filt L (fun z => l z = 1)).length ≤ 3 := by omega
    obtain ⟨z1, z2, z3, hz⟩ := list_le3 y _ h1
    exact Or.inr ⟨z1, z2, z3, fun z hl ha => hz z (hin 1 z hl ha)⟩

/-! ### The choice -/

/-- **A move exists.**  In an optimal partition whose active component has the shape of Lemma 4,
if a vertex of the active component may still move, there are a vertex `y` and a part `q` that
make a legal step following the rules. -/
theorem move_choice (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hdeg : ∀ v, ∃ L : List V, L.length ≤ 9 ∧ ∀ w, adj v w → w ∈ L)
    (l : V → Fin 3) (d : V) (F : V → Prop) (S : Shape adj l d) (hopt : OptimalFor adj l d)
    (x : V) (hx : Reach adj l d x) (hF : F x) :
    ∃ (y : V) (q : Fin 3), Reach adj l d y ∧ F y ∧ q ≠ l y ∧
      OptimalFor adj (nextLoc l y q) y ∧ FitsFor adj (nextLoc l y q) y ∧ StepOK adj l d F y q := by
  -- what remains once the vertex, the part and the rules are settled
  have finish : ∀ (y : V) (q : Fin 3), Reach adj l d y → F y → q ≠ l y →
      ((q ≠ 2 → DegLe3At adj l q y) ∧ (q = 2 → DegLe2At adj l y)) → StepOK adj l d F y q →
      ∃ (y : V) (q : Fin 3), Reach adj l d y ∧ F y ∧ q ≠ l y ∧
        OptimalFor adj (nextLoc l y q) y ∧ FitsFor adj (nextLoc l y q) y ∧ StepOK adj l d F y q := by
    intro y q hr hf hq hfit hstep
    refine ⟨y, q, hr, hf, hq, ?_, fitsFor_next irrefl l y q hfit, hstep⟩
    exact optimalFor_congr l (nextLoc l y q) y (fun z hz => if_neg hz) (rot symm irrefl l d S hopt y hr)
  by_cases hd2 : l d = 2
  · -- the active component is a cycle of the bipartite part
    have ly : ∀ y, Reach adj l d y → l y = 2 := fun y hr => hr.loc.trans hd2
    have fit : ∀ c, Reach adj l d c → DegLe3At adj l 0 c ∨ DegLe3At adj l 1 c := by
      intro c hc
      obtain ⟨y1, y2, h12, r1, r2, a1, a2, _⟩ := S.two c hc (ly c hc)
      exact fit_cycle l c y1 y2 (hdeg c) h12 (ly y1 r1) (ly y2 r2) a1 a2
    have fitq : ∀ c, Reach adj l d c → ∃ q : Fin 3, q ≠ 2 ∧ DegLe3At adj l q c := by
      intro c hc
      rcases fit c hc with h | h
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, h⟩
    -- the parts of the rules that do not concern a cycle
    have s3f : ∀ y q, Reach adj l d y → ∀ p q' : Fin 3, p ≠ 2 → q' ≠ 2 → p ≠ q' → l y = p →
        (∃ g, Reach adj l d g ∧ F g ∧ DegLe3At adj l q' g) → q = q' := by
      intro y q hr p q' hp _ _ hly _
      exact absurd ((ly y hr).symm.trans hly).symm hp
    by_cases hA : ∃ c q', Reach adj l d c ∧ adj d c ∧ F c ∧ q' ≠ 2 ∧ DegLe3At adj l q' c ∧
        ¬ JoinedExit adj l d c q'
    · obtain ⟨c, q', rc, ac, fc, hq', dc, hnj⟩ := hA
      refine finish c q' rc fc (by rw [ly c rc]; exact hq') ⟨fun _ => dc, fun e => absurd e hq'⟩ ?_
      exact ⟨s3f c q' rc, fun h => absurd (ly c rc) h, fun h => absurd (ly c rc) h,
        fun _ _ => ac, fun _ _ _ hj => absurd hj hnj⟩
    · by_cases hB : ∃ c q', Reach adj l d c ∧ adj d c ∧ F c ∧ q' ≠ 2 ∧ DegLe3At adj l q' c
      · obtain ⟨c, q', rc, ac, fc, hq', dc⟩ := hB
        refine finish c q' rc fc (by rw [ly c rc]; exact hq') ⟨fun _ => dc, fun e => absurd e hq'⟩ ?_
        refine ⟨s3f c q' rc, fun h => absurd (ly c rc) h, fun h => absurd (ly c rc) h,
          fun _ _ => ac, ?_⟩
        intro _ _ _ _ c' q'' rc' ac' fc' hq'' dc'
        apply Classical.byContradiction
        intro hn
        exact hA ⟨c', q'', rc', ac', fc', hq'', dc', hn⟩
      · obtain ⟨q, hq, dx⟩ := fitq x hx
        refine finish x q hx hF (by rw [ly x hx]; exact hq) ⟨fun _ => dx, fun e => absurd e hq⟩ ?_
        refine ⟨s3f x q hx, fun h => absurd (ly x hx) h, fun h => absurd (ly x hx) h, ?_, ?_⟩
        · intro _ ⟨c, rc, ac, fc⟩
          obtain ⟨q', hq', dc⟩ := fitq c rc
          exact absurd ⟨c, q', rc, ac, fc, hq', dc⟩ hB
        · intro _ _ _ _ c' q'' rc' ac' fc' hq'' dc'
          exact absurd ⟨c', q'', rc', ac', fc', hq'', dc'⟩ hB
  · -- the active component is a K4 of a 3-part
    obtain ⟨p', hp'2, hpp', huniq⟩ := other3 (l d) hd2
    have ly : ∀ y, Reach adj l d y → l y = l d := fun y hr => hr.loc
    by_cases h1 : ∃ g, Reach adj l d g ∧ F g ∧ DegLe3At adj l p' g
    · obtain ⟨g, rg, fg, dg⟩ := h1
      refine finish g p' rg fg (by rw [ly g rg]; exact fun e => hpp' e.symm)
        ⟨fun _ => dg, fun e => absurd e hp'2⟩ ?_
      refine ⟨?_, fun _ e => absurd e hp'2, fun _ e => absurd e hp'2,
        fun e => absurd e hd2, fun e => absurd e hd2⟩
      intro p q' _ hq' hne hly _
      have : l d ≠ q' := by
        rw [← ly g rg, hly]
        exact hne
      exact (huniq q' hq' this).symm
    · -- every vertex that may still move has two neighbours in the bipartite part
      have fit2 : ∀ g, Reach adj l d g → F g → DegLe2At adj l g := by
        intro g rg fg
        have hg2 : l g ≠ 2 := by rw [ly g rg]; exact hd2
        obtain ⟨a, b, c, hga, hgb, hgc, hab, hac, hbc, hall⟩ := S.four g rg hg2
        have ra : Reach adj l d a := (hall a).mpr (Or.inr (Or.inl rfl))
        have rb : Reach adj l d b := (hall b).mpr (Or.inr (Or.inr (Or.inl rfl)))
        have rc : Reach adj l d c := (hall c).mpr (Or.inr (Or.inr (Or.inr rfl)))
        exact fit_K4 l g a b c (l d) p' (hdeg g) hd2 hp'2 hpp' hab hac hbc (ly a ra) (ly b rb)
          (ly c rc) (S.clique g a rg ra hg2 hga) (S.clique g b rg rb hg2 hgb)
          (S.clique g c rg rc hg2 hgc) (fun h => h1 ⟨g, rg, fg, h⟩)
      have build : ∀ y, Reach adj l d y → F y →
          ((∃ g, Reach adj l d g ∧ F g ∧ ¬ ExhEntry adj l F g) → ¬ ExhEntry adj l F y) →
          ((∃ g, Reach adj l d g ∧ F g ∧ K2Tgt adj l g ∧ ¬ ExhEntry adj l F g) → K2Tgt adj l y) →
          ∃ (y : V) (q : Fin 3), Reach adj l d y ∧ F y ∧ q ≠ l y ∧
            OptimalFor adj (nextLoc l y q) y ∧ FitsFor adj (nextLoc l y q) y ∧
            StepOK adj l d F y q := by
        intro y ry fy hfe hk2
        refine finish y 2 ry fy (by rw [ly y ry]; exact fun e => hd2 e.symm)
          ⟨fun h => absurd rfl h, fun _ => fit2 y ry fy⟩ ?_
        refine ⟨?_, fun _ _ => hfe, fun _ _ => hk2, fun e => absurd e hd2, fun e => absurd e hd2⟩
        intro p q' _ hq' hne hly ⟨g, rg, fg, dg⟩
        have : l d ≠ q' := by
          rw [← ly y ry, hly]
          exact hne
        have e := huniq q' hq' this
        rw [e] at dg
        exact absurd ⟨g, rg, fg, dg⟩ h1
      by_cases hk : ∃ g, Reach adj l d g ∧ F g ∧ K2Tgt adj l g ∧ ¬ ExhEntry adj l F g
      · obtain ⟨g, rg, fg, kg, eg⟩ := hk
        exact build g rg fg (fun _ => eg) (fun _ => kg)
      · by_cases he : ∃ g, Reach adj l d g ∧ F g ∧ ¬ ExhEntry adj l F g
        · obtain ⟨g, rg, fg, eg⟩ := he
          exact build g rg fg (fun _ => eg) (fun h => absurd h hk)
        · exact build x hx hF (fun h => absurd h he) (fun h => absurd h hk)

/-! ### For a run -/

/-- The last partition of a run has the shape of Lemma 4 (from the fields of `Hist`). -/
theorem Run.shape (R : Run adj) : Shape adj (R.W.loc R.W.N) (R.W.toSeq.des R.W.N) := by
  obtain ⟨hN, hloc, _, _, hact⟩ := R.agree
  have key : ∀ x, R.H.act R.H.N x ↔ Reach adj (R.W.loc R.W.N) (R.W.toSeq.des R.W.N) x := by
    intro x
    rw [hN]
    exact hact R.W.N (Nat.le_refl _) x
  have hl : R.H.loc R.H.N = R.W.loc R.W.N := by rw [hloc, hN]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hx2
    obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, hall⟩ :=
      R.H.act_four R.H.N (Nat.le_refl _) x ((key x).mpr hx) (by rw [hl]; exact hx2)
    exact ⟨a, b, c, h1, h2, h3, h4, h5, h6, fun z => (key z).symm.trans (hall z)⟩
  · intro x y hx hy hx2 hxy
    exact R.H.act_clique R.H.N (Nat.le_refl _) x y ((key x).mpr hx) ((key y).mpr hy)
      (by rw [hl]; exact hx2) hxy
  · intro x hx hx2
    obtain ⟨y, z, h1, h2, h3, h4, h5, hall⟩ :=
      R.H.act_two R.H.N (Nat.le_refl _) x ((key x).mpr hx) (by rw [hl]; exact hx2)
    refine ⟨y, z, h1, (key y).mp h2, (key z).mp h3, h4, h5, ?_⟩
    intro w hw
    exact hall w (by rw [hl]; exact hw)

/-- **A move exists, for a run.** -/
theorem Run.move_exists (R : Run adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hdeg : ∀ v, ∃ L : List V, L.length ≤ 9 ∧ ∀ w, adj v w → w ∈ L)
    (x : V) (hx : R.H.act R.H.N x) (hf : Fresh R.H R.H.N x) :
    ∃ (y : V) (q : Fin 3), R.W.toSeq.act R.W.N y ∧ R.W.toSeq.Fresh R.W.N y ∧
      q ≠ R.W.loc R.W.N y ∧
      OptimalFor adj (nextLoc (R.W.loc R.W.N) y q) y ∧
      FitsFor adj (nextLoc (R.W.loc R.W.N) y q) y ∧
      StepOK adj (R.W.loc R.W.N) (R.W.toSeq.des R.W.N) (R.W.toSeq.Fresh R.W.N) y q := by
  obtain ⟨hN, _, hmv, hstart, hact⟩ := R.agree
  have hx' : Reach adj (R.W.loc R.W.N) (R.W.toSeq.des R.W.N) x := by
    have key : R.H.act R.H.N x ↔ Reach adj (R.W.loc R.W.N) (R.W.toSeq.des R.W.N) x := by
      rw [hN]
      exact hact R.W.N (Nat.le_refl _) x
    exact key.mp hx
  have hf' : R.W.toSeq.Fresh R.W.N x := by
    obtain ⟨h1, h2⟩ := hf
    refine ⟨by rw [← hstart]; exact h1, ?_⟩
    intro s hs
    have := h2 s (by rw [hN]; exact hs)
    rw [hmv] at this
    exact this
  exact move_choice symm irrefl hdeg (R.W.loc R.W.N) (R.W.toSeq.des R.W.N) (R.W.toSeq.Fresh R.W.N)
    R.shape (R.W.opt R.W.N (Nat.le_refl _)) x hx' hf'

end BK
