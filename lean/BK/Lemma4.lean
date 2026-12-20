/-
LEMMA 4.  The active component of an optimal partition is a K4 (in a 3-part) or a set in which
every vertex has exactly two neighbours in the part (in the bipartite part).
Core Lean 4, no `sorry`.

Input: the partition is a size-first minimum (`OptimalFor`), the left-out vertex just fails to
fit where it is put (`FitsFor`), and the graph has no 8-colouring (`NoGlue`).

* `Part.low0`, `Part.low1`, `Part.lowb`   the left-out vertex has at least 3, 3, 2 neighbours
                  in the parts (else the graph is 8-colourable).
* `reg0`, `reg1`, `regb`, `reg`   every vertex of the active component can be the left-out one,
                  with the partition still optimal and the vertex still just failing to fit
                  (one exchange at a time; this is where minimality is used).
* `crit_of`       hence, in a 3-part, the active component satisfies `Crit` (`Brooks.lean`).
* `k4`, `shape_of`   so it is a K4 (`brooks3`); in the bipartite part every vertex has exactly
                  two neighbours.  Together: `Shape`.
-/
import BK.Brooks
import BK.Move

namespace BK

open Classical

variable {V : Type} {adj : V → V → Prop}

/-- The graph has no 8-colouring: three properly coloured sets, with 3, 3 and 2 colours, never
cover it. -/
def NoGlue (adj : V → V → Prop) : Prop :=
  ∀ A0 A1 Ab : V → Prop, (∀ z, A0 z ∨ A1 z ∨ Ab z) →
    (∃ c : V → Fin 3, ProperOn adj A0 c) → (∃ c : V → Fin 3, ProperOn adj A1 c) →
    (∃ c : V → Fin 2, ProperOn adj Ab c) → False

/-! ### Small facts about sets given by lists of names -/

theorem two_of (Q : V → Prop) (d : V) (h : ¬ ∃ a1, ∀ z, Q z → z = a1) :
    ∃ a b, a ≠ b ∧ Q a ∧ Q b := by
  apply Classical.byContradiction
  intro hn
  by_cases hex : ∃ a, Q a
  · obtain ⟨a, ha⟩ := hex
    apply h
    refine ⟨a, fun z hz => ?_⟩
    apply Classical.byContradiction
    intro hne
    exact hn ⟨z, a, hne, hz, ha⟩
  · exact h ⟨d, fun z hz => absurd ⟨z, hz⟩ hex⟩

theorem three_of (Q : V → Prop) (d : V) (h : ¬ ∃ a1 a2, ∀ z, Q z → z = a1 ∨ z = a2) :
    ∃ a b e, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ Q a ∧ Q b ∧ Q e := by
  apply Classical.byContradiction
  intro hn
  have h2 : ¬ ∃ a1, ∀ z, Q z → z = a1 := fun ⟨a1, ha⟩ => h ⟨a1, a1, fun z hz => Or.inl (ha z hz)⟩
  obtain ⟨a, b, hab, qa, qb⟩ := two_of Q d h2
  apply h
  refine ⟨a, b, fun z hz => ?_⟩
  apply Classical.byContradiction
  intro hne
  exact hn ⟨a, b, z, hab, fun e => hne (Or.inl e.symm), fun e => hne (Or.inr e.symm), qa, qb, hz⟩

theorem cover2 (Q : V → Prop) (y z a b : V) (h : ∀ w, Q w → w = y ∨ w = z)
    (qa : Q a) (qb : Q b) (hab : a ≠ b) : ∀ w, Q w → w = a ∨ w = b := by
  intro w qw
  apply Classical.byContradiction
  intro hne
  have hnd : [w, a, b].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_nil⟩⟩⟩
    · intro hm
      have : w = a ∨ w = b := by simpa using hm
      exact hne this
    · simp [hab]
    · simp
  have hsub : ∀ x, x ∈ [w, a, b] → x ∈ [y, z] := by
    intro x hx
    have hx' : x = w ∨ x = a ∨ x = b := by simpa using hx
    have : x = y ∨ x = z := by
      rcases hx' with e | e | e
      · rw [e]; exact h w qw
      · rw [e]; exact h a qa
      · rw [e]; exact h b qb
    simpa using this
  have := length_le_of_nodup_subset _ _ hnd hsub
  simp at this

theorem cover3 (Q : V → Prop) (z1 z2 z3 a b e : V) (h : ∀ w, Q w → w = z1 ∨ w = z2 ∨ w = z3)
    (qa : Q a) (qb : Q b) (qe : Q e) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    ∀ w, Q w → w = a ∨ w = b ∨ w = e := by
  intro w qw
  apply Classical.byContradiction
  intro hne
  have hnd : [w, a, b, e].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_nil⟩⟩⟩⟩
    · intro hm
      have : w = a ∨ w = b ∨ w = e := by simpa using hm
      exact hne this
    · simp [hab, hae]
    · simp [hbe]
    · simp
  have hsub : ∀ x, x ∈ [w, a, b, e] → x ∈ [z1, z2, z3] := by
    intro x hx
    have hx' : x = w ∨ x = a ∨ x = b ∨ x = e := by simpa using hx
    have : x = z1 ∨ x = z2 ∨ x = z3 := by
      rcases hx' with k | k | k | k
      · rw [k]; exact h w qw
      · rw [k]; exact h a qa
      · rw [k]; exact h b qb
      · rw [k]; exact h e qe
    simpa using this
  have := length_le_of_nodup_subset _ _ hnd hsub
  simp at this

theorem avoid3 : ∀ p q r : Fin 3, (p = q ∨ p = r ∨ q = r) → ∃ κ : Fin 3, κ ≠ p ∧ κ ≠ q ∧ κ ≠ r := by
  decide

/-! ### Reachability -/

theorem Reach.trans' {l : V → Fin 3} {x y z : V} (h1 : Reach adj l x y) (h2 : Reach adj l y z) :
    Reach adj l x z := by
  induction h2 with
  | refl => exact h1
  | step _ hl ha ih => exact Reach.step ih hl ha

theorem Reach.symm' (symm : ∀ x y, adj x y → adj y x) {l : V → Fin 3} {x y : V}
    (h : Reach adj l x y) : Reach adj l y x := by
  induction h with
  | refl => exact Reach.refl
  | @step y z _ hl ha ih =>
    exact Reach.trans' (Reach.step Reach.refl hl.symm (symm y z ha)) ih

theorem reach_closed (l : V → Fin 3) (d : V) (S : V → Prop) (hd : S d)
    (cl : ∀ w z, S w → l z = l w → adj w z → S z) : ∀ z, Reach adj l d z → S z := by
  intro z hz
  induction hz with
  | refl => exact hd
  | step _ hl ha ih => exact cl _ _ ih hl ha

/-! ### The left-out vertex has enough neighbours in every part -/

theorem Part.low0 (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (p : Part adj) : ¬ ∃ a1 a2, ∀ z, p.P0 z → adj p.u z → z = a1 ∨ z = a2 := by
  intro ⟨a1, a2, ha⟩
  obtain ⟨c0, hc0⟩ := p.col0
  have hext := extend_le_two adj symm irrefl p.P0 c0 hc0 p.u a1 a2 p.u0 ha
    (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  refine hno (fun z => p.P0 z ∨ z = p.u) p.P1 p.Pb ?_ hext p.col1 p.colb
  intro z
  rcases p.cover z with h | h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem Part.low1 (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (p : Part adj) : ¬ ∃ a1 a2, ∀ z, p.P1 z → adj p.u z → z = a1 ∨ z = a2 := by
  intro ⟨a1, a2, ha⟩
  obtain ⟨c1, hc1⟩ := p.col1
  have hext := extend_le_two adj symm irrefl p.P1 c1 hc1 p.u a1 a2 p.u1 ha
    (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
  refine hno p.P0 (fun z => p.P1 z ∨ z = p.u) p.Pb ?_ p.col0 hext p.colb
  intro z
  rcases p.cover z with h | h | h | h
  · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inr h)

theorem Part.lowb (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (p : Part adj) : ¬ ∃ a1, ∀ z, p.Pb z → adj p.u z → z = a1 := by
  intro ⟨a1, ha⟩
  obtain ⟨cb, hcb⟩ := p.colb
  have hext := extend_le_one adj symm irrefl p.Pb cb hcb p.u a1 ha (0 : Fin 2) 1 (by decide)
  refine hno p.P0 p.P1 (fun z => p.Pb z ∨ z = p.u) ?_ p.col0 p.col1 hext
  intro z
  rcases p.cover z with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem low3 (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (l : V → Fin 3) (d : V) (ho : OptimalFor adj l d) (q : Fin 3) (hq : q ≠ 2) :
    ¬ ∃ a1 a2, ∀ z, l z = q → adj d z → z = a1 ∨ z = a2 := by
  obtain ⟨P, hu, h0, h1, _, _⟩ := ho
  intro ⟨a1, a2, ha⟩
  rcases fin3_cases q with e | e | e
  · apply P.low0 hno symm irrefl
    refine ⟨a1, a2, fun z hz hadj => ?_⟩
    rw [hu] at hadj
    exact ha z (by rw [e]; exact ((h0 z).mp hz).1) hadj
  · apply P.low1 hno symm irrefl
    refine ⟨a1, a2, fun z hz hadj => ?_⟩
    rw [hu] at hadj
    exact ha z (by rw [e]; exact ((h1 z).mp hz).1) hadj
  · exact hq e

theorem low2 (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (l : V → Fin 3) (d : V) (ho : OptimalFor adj l d) :
    ¬ ∃ a1, ∀ z, l z = 2 → adj d z → z = a1 := by
  obtain ⟨P, hu, _, _, hb, _⟩ := ho
  intro ⟨a1, ha⟩
  apply P.lowb hno symm irrefl
  refine ⟨a1, fun z hz hadj => ?_⟩
  rw [hu] at hadj
  exact ha z ((hb z).mp hz).1 hadj

/-! ### One exchange -/

theorem iff_sw (l : V → Fin 3) (q : Fin 3) (y z : V) (Pq : V → Prop) (u : V) (hu : u = y)
    (hq : ∀ v, Pq v ↔ (l v = q ∧ v ≠ y)) (hy : l y = q) (hzy : z ≠ y) :
    ∀ v, Sw Pq u z v ↔ (l v = q ∧ v ≠ z) := by
  intro v
  constructor
  · intro hv
    rcases hv with ⟨hv, hne⟩ | hv
    · exact ⟨((hq v).mp hv).1, hne⟩
    · rw [hv, hu]
      exact ⟨hy, fun e => hzy e.symm⟩
  · intro ⟨hv, hne⟩
    by_cases hvy : v = y
    · exact Or.inr (hvy.trans hu.symm)
    · exact Or.inl ⟨(hq v).mpr ⟨hv, hvy⟩, hne⟩

theorem iff_keep (l : V → Fin 3) (q r : Fin 3) (hqr : q ≠ r) (y z : V) (Pr : V → Prop)
    (hr : ∀ v, Pr v ↔ (l v = r ∧ v ≠ y)) (hy : l y = q) (hz : l z = q) :
    ∀ v, Pr v ↔ (l v = r ∧ v ≠ z) := by
  intro v
  constructor
  · intro hv
    have := (hr v).mp hv
    refine ⟨this.1, fun e => ?_⟩
    rw [e, hz] at this
    exact hqr this.1
  · intro ⟨hv, _⟩
    refine (hr v).mpr ⟨hv, fun e => ?_⟩
    rw [e, hy] at hv
    exact hqr hv

/-- **One exchange in the 3-part 0.**  `y` can be left out and has at most three neighbours in
the part; `z` is one of them.  Then `z` can be left out and has at most three neighbours in the
part. -/
theorem reg0 (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hfin : DFin (V × V)) (l : V → Fin 3) (y z : V) (hy : l y = 0) (hz : l z = 0)
    (hyz : adj y z) (ho : OptimalFor adj l y) (hf : DegLe3At adj l 0 y) :
    OptimalFor adj l z ∧ DegLe3At adj l 0 z := by
  have hzy : z ≠ y := fun e => irrefl y (by rw [e] at hyz; exact hyz)
  obtain ⟨P, hu, h0, h1, hb, hmin⟩ := ho
  obtain ⟨z1, z2, z3, hcov⟩ := hf
  have hre : ∃ x2 x3, ∀ v, l v = 0 → adj y v → v = z ∨ v = x2 ∨ v = x3 := by
    rcases hcov z hz hyz with e | e | e
    · exact ⟨z2, z3, fun v hv ha => by rw [e]; exact hcov v hv ha⟩
    · refine ⟨z1, z3, fun v hv ha => ?_⟩
      rcases hcov v hv ha with k | k | k
      · exact Or.inr (Or.inl k)
      · exact Or.inl (k.trans e.symm)
      · exact Or.inr (Or.inr k)
    · refine ⟨z1, z2, fun v hv ha => ?_⟩
      rcases hcov v hv ha with k | k | k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr k)
      · exact Or.inl (k.trans e.symm)
  obtain ⟨x2, x3, hcov'⟩ := hre
  have hPz : P.P0 z := (h0 z).mpr ⟨hz, hzy⟩
  have hnbu : ∀ v, P.P0 v → adj P.u v → v = z ∨ v = x2 ∨ v = x3 := by
    intro v hv ha
    rw [hu] at ha
    exact hcov' v ((h0 v).mp hv).1 ha
  have hnb : ∀ v, P.P0 v → v ≠ z → adj P.u v → v = x2 ∨ v = x3 := by
    intro v hv hne ha
    rcases hnbu v hv ha with k | k | k
    · exact absurd k hne
    · exact Or.inl k
    · exact Or.inr k
  have hcol := col_exch3 symm irrefl P.P0 P.u z x2 x3 P.u0 P.col0 hnb
  -- two neighbours of z in the part, other than y
  have hlow := (P.exch0 z hPz hcol).low0 hno symm irrefl
  obtain ⟨a, b, e, hab, hae, hbe, qa, qb, qe⟩ :=
    three_of (fun v => Sw P.P0 P.u z v ∧ adj z v) y
      (fun ⟨a1, a2, h⟩ => hlow ⟨a1, a2, fun v hv ha => h v ⟨hv, ha⟩⟩)
  have inP : ∀ v, Sw P.P0 P.u z v → v ≠ y → P.P0 v := by
    intro v hv hne
    rcases hv with k | k
    · exact k.1
    · exact absurd (k.trans hu) hne
  have hbb : ∃ b1 b2, b1 ≠ b2 ∧ P.P0 b1 ∧ P.P0 b2 ∧ adj z b1 ∧ adj z b2 := by
    by_cases ha : a = y
    · have hb' : b ≠ y := fun k => hab (ha.trans k.symm)
      have he' : e ≠ y := fun k => hae (ha.trans k.symm)
      exact ⟨b, e, hbe, inP b qb.1 hb', inP e qe.1 he', qb.2, qe.2⟩
    · by_cases hb' : b = y
      · have he' : e ≠ y := fun k => hbe (hb'.trans k.symm)
        exact ⟨a, e, hae, inP a qa.1 ha, inP e qe.1 he', qa.2, qe.2⟩
      · exact ⟨a, b, hab, inP a qa.1 ha, inP b qb.1 hb', qa.2, qb.2⟩
  obtain ⟨b1, b2, d12, hb1, hb2, a1, a2⟩ := hbb
  have hmin' := exch0_isMin P hmin symm irrefl z hPz hcol (pick2 x2 b1 b2)
    (by
      intro v _ _ _
      by_cases hv : v = x2
      · rw [pick2_pos x2 b1 b2 v hv]
        exact ⟨hb1, a1⟩
      · rw [pick2_neg x2 b1 b2 v hv]
        exact ⟨hb2, a2⟩)
    (by
      intro v v' hv hne huv hv' hne' huv' h
      by_cases k : v = x2
      · by_cases k' : v' = x2
        · exact k.trans k'.symm
        · rw [pick2_pos x2 b1 b2 v k, pick2_neg x2 b1 b2 v' k'] at h
          exact absurd h d12
      · by_cases k' : v' = x2
        · rw [pick2_neg x2 b1 b2 v k, pick2_pos x2 b1 b2 v' k'] at h
          exact absurd h.symm d12
        · have e1 : v = x3 := (hnb v hv hne huv).resolve_left k
          have e2 : v' = x3 := (hnb v' hv' hne' huv').resolve_left k'
          exact e1.trans e2.symm)
  refine ⟨⟨P.exch0 z hPz hcol, rfl, iff_sw l 0 y z P.P0 P.u hu h0 hy hzy,
    iff_keep l 0 1 (by decide) y z P.P1 h1 hy hz, iff_keep l 0 2 (by decide) y z P.Pb hb hy hz, hmin'⟩, ?_⟩
  refine ⟨y, b1, b2, fun v hv ha => ?_⟩
  by_cases hvy : v = y
  · exact Or.inl hvy
  · have hPv : P.P0 v := (h0 v).mpr ⟨hv, hvy⟩
    apply Classical.byContradiction
    intro hne
    exact nbr_le_two_0 P hmin symm irrefl hfin z x2 x3 hPz hnbu b1 b2 v hb1 hb2 hPv a1 a2 ha d12
      (fun k => hne (Or.inr (Or.inl k.symm))) (fun k => hne (Or.inr (Or.inr k.symm)))

/-- **One exchange in the 3-part 1.**  `y` can be left out and has at most three neighbours in
the part; `z` is one of them.  Then `z` can be left out and has at most three neighbours in the
part. -/
theorem reg1 (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hfin : DFin (V × V)) (l : V → Fin 3) (y z : V) (hy : l y = 1) (hz : l z = 1)
    (hyz : adj y z) (ho : OptimalFor adj l y) (hf : DegLe3At adj l 1 y) :
    OptimalFor adj l z ∧ DegLe3At adj l 1 z := by
  have hzy : z ≠ y := fun e => irrefl y (by rw [e] at hyz; exact hyz)
  obtain ⟨P, hu, h0, h1, hb, hmin⟩ := ho
  obtain ⟨z1, z2, z3, hcov⟩ := hf
  have hre : ∃ x2 x3, ∀ v, l v = 1 → adj y v → v = z ∨ v = x2 ∨ v = x3 := by
    rcases hcov z hz hyz with e | e | e
    · exact ⟨z2, z3, fun v hv ha => by rw [e]; exact hcov v hv ha⟩
    · refine ⟨z1, z3, fun v hv ha => ?_⟩
      rcases hcov v hv ha with k | k | k
      · exact Or.inr (Or.inl k)
      · exact Or.inl (k.trans e.symm)
      · exact Or.inr (Or.inr k)
    · refine ⟨z1, z2, fun v hv ha => ?_⟩
      rcases hcov v hv ha with k | k | k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr k)
      · exact Or.inl (k.trans e.symm)
  obtain ⟨x2, x3, hcov'⟩ := hre
  have hPz : P.P1 z := (h1 z).mpr ⟨hz, hzy⟩
  have hnbu : ∀ v, P.P1 v → adj P.u v → v = z ∨ v = x2 ∨ v = x3 := by
    intro v hv ha
    rw [hu] at ha
    exact hcov' v ((h1 v).mp hv).1 ha
  have hnb : ∀ v, P.P1 v → v ≠ z → adj P.u v → v = x2 ∨ v = x3 := by
    intro v hv hne ha
    rcases hnbu v hv ha with k | k | k
    · exact absurd k hne
    · exact Or.inl k
    · exact Or.inr k
  have hcol := col_exch3 symm irrefl P.P1 P.u z x2 x3 P.u1 P.col1 hnb
  -- two neighbours of z in the part, other than y
  have hlow := (P.exch1 z hPz hcol).low1 hno symm irrefl
  obtain ⟨a, b, e, hab, hae, hbe, qa, qb, qe⟩ :=
    three_of (fun v => Sw P.P1 P.u z v ∧ adj z v) y
      (fun ⟨a1, a2, h⟩ => hlow ⟨a1, a2, fun v hv ha => h v ⟨hv, ha⟩⟩)
  have inP : ∀ v, Sw P.P1 P.u z v → v ≠ y → P.P1 v := by
    intro v hv hne
    rcases hv with k | k
    · exact k.1
    · exact absurd (k.trans hu) hne
  have hbb : ∃ b1 b2, b1 ≠ b2 ∧ P.P1 b1 ∧ P.P1 b2 ∧ adj z b1 ∧ adj z b2 := by
    by_cases ha : a = y
    · have hb' : b ≠ y := fun k => hab (ha.trans k.symm)
      have he' : e ≠ y := fun k => hae (ha.trans k.symm)
      exact ⟨b, e, hbe, inP b qb.1 hb', inP e qe.1 he', qb.2, qe.2⟩
    · by_cases hb' : b = y
      · have he' : e ≠ y := fun k => hbe (hb'.trans k.symm)
        exact ⟨a, e, hae, inP a qa.1 ha, inP e qe.1 he', qa.2, qe.2⟩
      · exact ⟨a, b, hab, inP a qa.1 ha, inP b qb.1 hb', qa.2, qb.2⟩
  obtain ⟨b1, b2, d12, hb1, hb2, a1, a2⟩ := hbb
  have hmin' := exch1_isMin P hmin symm irrefl z hPz hcol (pick2 x2 b1 b2)
    (by
      intro v _ _ _
      by_cases hv : v = x2
      · rw [pick2_pos x2 b1 b2 v hv]
        exact ⟨hb1, a1⟩
      · rw [pick2_neg x2 b1 b2 v hv]
        exact ⟨hb2, a2⟩)
    (by
      intro v v' hv hne huv hv' hne' huv' h
      by_cases k : v = x2
      · by_cases k' : v' = x2
        · exact k.trans k'.symm
        · rw [pick2_pos x2 b1 b2 v k, pick2_neg x2 b1 b2 v' k'] at h
          exact absurd h d12
      · by_cases k' : v' = x2
        · rw [pick2_neg x2 b1 b2 v k, pick2_pos x2 b1 b2 v' k'] at h
          exact absurd h.symm d12
        · have e1 : v = x3 := (hnb v hv hne huv).resolve_left k
          have e2 : v' = x3 := (hnb v' hv' hne' huv').resolve_left k'
          exact e1.trans e2.symm)
  refine ⟨⟨P.exch1 z hPz hcol, rfl, iff_keep l 1 0 (by decide) y z P.P0 h0 hy hz,
    iff_sw l 1 y z P.P1 P.u hu h1 hy hzy, iff_keep l 1 2 (by decide) y z P.Pb hb hy hz, hmin'⟩, ?_⟩
  refine ⟨y, b1, b2, fun v hv ha => ?_⟩
  by_cases hvy : v = y
  · exact Or.inl hvy
  · have hPv : P.P1 v := (h1 v).mpr ⟨hv, hvy⟩
    apply Classical.byContradiction
    intro hne
    exact nbr_le_two_1 P hmin symm irrefl hfin z x2 x3 hPz hnbu b1 b2 v hb1 hb2 hPv a1 a2 ha d12
      (fun k => hne (Or.inr (Or.inl k.symm))) (fun k => hne (Or.inr (Or.inr k.symm)))

/-- **One exchange in the bipartite part.** -/
theorem regb (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hfin : DFin (V × V)) (l : V → Fin 3) (y z : V) (hy : l y = 2) (hz : l z = 2)
    (hyz : adj y z) (ho : OptimalFor adj l y) (hf : DegLe2At adj l y) :
    OptimalFor adj l z ∧ DegLe2At adj l z := by
  have hzy : z ≠ y := fun e => irrefl y (by rw [e] at hyz; exact hyz)
  have ho' := ho
  obtain ⟨P, hu, h0, h1, hb, hmin⟩ := ho
  obtain ⟨z1, z2, hcov⟩ := hf
  have hre : ∃ z', ∀ v, l v = 2 → adj y v → v = z ∨ v = z' := by
    rcases hcov z hz hyz with e | e
    · exact ⟨z2, fun v hv ha => by rw [e]; exact hcov v hv ha⟩
    · refine ⟨z1, fun v hv ha => ?_⟩
      rcases hcov v hv ha with k | k
      · exact Or.inr k
      · exact Or.inl (k.trans e.symm)
  obtain ⟨z', hcov'⟩ := hre
  have hPz : P.Pb z := (hb z).mpr ⟨hz, hzy⟩
  have hnbu : ∀ v, P.Pb v → adj P.u v → v = z ∨ v = z' := by
    intro v hv ha
    rw [hu] at ha
    exact hcov' v ((hb v).mp hv).1 ha
  have hnb : ∀ v, P.Pb v → v ≠ z → adj P.u v → v = z' := by
    intro v hv hne ha
    rcases hnbu v hv ha with k | k
    · exact absurd k hne
    · exact k
  have hcol := col_exch2 symm irrefl P.Pb P.u z z' P.colb hnb
  have hlow := (P.exchb z hPz hcol).lowb hno symm irrefl
  obtain ⟨a, b, hab, qa, qb⟩ := two_of (fun v => Sw P.Pb P.u z v ∧ adj z v) y
    (fun ⟨a1, h⟩ => hlow ⟨a1, fun v hv ha => h v ⟨hv, ha⟩⟩)
  have inP : ∀ v, Sw P.Pb P.u z v → v ≠ y → P.Pb v := by
    intro v hv hne
    rcases hv with k | k
    · exact k.1
    · exact absurd (k.trans hu) hne
  have hw : ∃ w, P.Pb w ∧ adj z w := by
    by_cases ha : a = y
    · exact ⟨b, inP b qb.1 (fun k => hab (ha.trans k.symm)), qb.2⟩
    · exact ⟨a, inP a qa.1 ha, qa.2⟩
  obtain ⟨w, hPw, hzw⟩ := hw
  have hw2 := (hb w).mp hPw
  refine ⟨rotb symm irrefl l y z z' w hy hz hzy hcov' hw2.1 hw2.2 hzw ho', ?_⟩
  refine ⟨y, w, fun v hv ha => ?_⟩
  by_cases hvy : v = y
  · exact Or.inl hvy
  · have hPv : P.Pb v := (hb v).mpr ⟨hv, hvy⟩
    apply Classical.byContradiction
    intro hne
    exact nbr_le_one_b P hmin symm irrefl hfin z z' hPz hnbu w v hPw hPv hzw ha
      (fun k => hne (Or.inr k.symm))

/-- **Every vertex of the active component can be the left-out one**, with the partition still
optimal and the vertex still just failing to fit. -/
theorem reg (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hfin : DFin (V × V)) (l : V → Fin 3) (d : V) (ho : OptimalFor adj l d)
    (hf : FitsFor adj l d) : ∀ y, Reach adj l d y → OptimalFor adj l y ∧ FitsFor adj l y := by
  intro y hr
  induction hr with
  | refl => exact ⟨ho, hf⟩
  | @step y z _ hl ha ih =>
    rcases fin3_cases (l y) with e | e | e
    · have h3 : DegLe3At adj l 0 y := by
        have := ih.2.1 (by rw [e]; decide)
        rw [e] at this
        exact this
      have hz : l z = 0 := hl.trans e
      obtain ⟨o, f⟩ := reg0 hno symm irrefl hfin l y z e hz ha ih.1 h3
      refine ⟨o, fun _ => ?_, fun k => ?_⟩
      · rw [hz]
        exact f
      · rw [hz] at k
        exact absurd k (by decide)
    · have h3 : DegLe3At adj l 1 y := by
        have := ih.2.1 (by rw [e]; decide)
        rw [e] at this
        exact this
      have hz : l z = 1 := hl.trans e
      obtain ⟨o, f⟩ := reg1 hno symm irrefl hfin l y z e hz ha ih.1 h3
      refine ⟨o, fun _ => ?_, fun k => ?_⟩
      · rw [hz]
        exact f
      · rw [hz] at k
        exact absurd k (by decide)
    · have hz : l z = 2 := hl.trans e
      obtain ⟨o, f⟩ := regb hno symm irrefl hfin l y z e hz ha ih.1 (ih.2.2 e)
      exact ⟨o, fun k => absurd hz k, fun _ => f⟩

/-! ### The 3-part: a K4 -/

/-- A vertex of the active component in a 3-part has exactly three neighbours in the part. -/
theorem three_nbrs (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (l : V → Fin 3) (v : V) (ho : OptimalFor adj l v) (hf : FitsFor adj l v) (hv2 : l v ≠ 2) :
    ∃ a b e, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ l a = l v ∧ l b = l v ∧ l e = l v ∧
      adj v a ∧ adj v b ∧ adj v e ∧ ∀ w, l w = l v → adj v w → w = a ∨ w = b ∨ w = e := by
  obtain ⟨z1, z2, z3, hcov⟩ := hf.1 hv2
  obtain ⟨a, b, e, hab, hae, hbe, qa, qb, qe⟩ :=
    three_of (fun z => l z = l v ∧ adj v z) v
      (fun ⟨a1, a2, h⟩ => low3 hno symm irrefl l v ho (l v) hv2
        ⟨a1, a2, fun z hz ha => h z ⟨hz, ha⟩⟩)
  refine ⟨a, b, e, hab, hae, hbe, qa.1, qb.1, qe.1, qa.2, qb.2, qe.2, fun w hw ha => ?_⟩
  exact cover3 (fun z => l z = l v ∧ adj v z) z1 z2 z3 a b e (fun w hw => hcov w hw.1 hw.2)
    qa qb qe hab hae hbe w ⟨hw, ha⟩

/-- In a 3-part the active component is a set as in `Brooks.lean`. -/
theorem crit_of (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hfin : DFin (V × V)) (l : V → Fin 3) (d : V) (ho : OptimalFor adj l d)
    (hf : FitsFor adj l d) (hd : l d ≠ 2) :
    Crit adj (fun z => l z = l d) (Reach adj l d) := by
  have three : ∀ v, Reach adj l d v → ∃ a b e, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧
      l a = l d ∧ l b = l d ∧ l e = l d ∧ adj v a ∧ adj v b ∧ adj v e ∧
      ∀ w, l w = l d → adj v w → w = a ∨ w = b ∨ w = e := by
    intro v hv
    obtain ⟨ov, fv⟩ := reg hno symm irrefl hfin l d ho hf v hv
    have lv : l v = l d := hv.loc
    obtain ⟨a, b, e, hab, hae, hbe, la, lb, le, va, vb, ve, hall⟩ :=
      three_nbrs hno symm irrefl l v ov fv (by rw [lv]; exact hd)
    exact ⟨a, b, e, hab, hae, hbe, la.trans lv, lb.trans lv, le.trans lv, va, vb, ve,
      fun w hw ha => hall w (hw.trans lv.symm) ha⟩
  refine ⟨symm, irrefl, fun v hv => hv.loc, fun v w hv hw ha => Reach.step hv (hw.trans hv.loc.symm) ha,
    three, ?_⟩
  intro v hv c hc a b ha hb va vb hab heq
  obtain ⟨a0, b0, e0, _, _, _, _, _, _, _, _, _, hall⟩ := three v hv
  have hsame : c a0 = c b0 ∨ c a0 = c e0 ∨ c b0 = c e0 := by
    rcases hall a ha va with k | k | k <;> rcases hall b hb vb with k' | k' | k'
    · exact absurd (k.trans k'.symm) hab
    · rw [k, k'] at heq; exact Or.inl heq
    · rw [k, k'] at heq; exact Or.inr (Or.inl heq)
    · rw [k, k'] at heq; exact Or.inl heq.symm
    · exact absurd (k.trans k'.symm) hab
    · rw [k, k'] at heq; exact Or.inr (Or.inr heq)
    · rw [k, k'] at heq; exact Or.inr (Or.inl heq.symm)
    · rw [k, k'] at heq; exact Or.inr (Or.inr heq.symm)
    · exact absurd (k.trans k'.symm) hab
  obtain ⟨κ, k1, k2, k3⟩ := avoid3 (c a0) (c b0) (c e0) hsame
  have hnk : ∀ w, l w = l d → adj v w → c w ≠ κ := by
    intro w hw ha'
    rcases hall w hw ha' with k | k | k
    · rw [k]; exact fun e => k1 e.symm
    · rw [k]; exact fun e => k2 e.symm
    · rw [k]; exact fun e => k3 e.symm
  have hprop : ProperOn adj (fun z => l z = l d) (upd c v κ) := by
    intro p q hp hq hpq
    by_cases hpv : p = v
    · by_cases hqv : q = v
      · rw [hpv, hqv] at hpq
        exact absurd hpq (irrefl v)
      · rw [hpv, upd_same, upd_other c v κ q hqv]
        rw [hpv] at hpq
        exact fun e => hnk q hq hpq e.symm
    · by_cases hqv : q = v
      · rw [hqv, upd_same, upd_other c v κ p hpv]
        rw [hqv] at hpq
        exact hnk p hp (symm p v hpq)
      · rw [upd_other c v κ p hpv, upd_other c v κ q hqv]
        exact hc p q ⟨hp, hpv⟩ ⟨hq, hqv⟩ hpq
  obtain ⟨⟨P, hu, h0, h1, hb', _⟩, _⟩ := reg hno symm irrefl hfin l d ho hf v hv
  have lv : l v = l d := hv.loc
  rcases fin3_cases (l d) with e | e | e
  · rw [e] at hprop
    refine hno (fun z => l z = 0) P.P1 P.Pb ?_ ⟨_, hprop⟩ P.col1 P.colb
    intro z
    by_cases hz : l z = 0
    · exact Or.inl hz
    · rcases P.cover z with k | k | k | k
      · rw [k, hu, lv] at hz
        exact absurd e hz
      · exact absurd ((h0 z).mp k).1 hz
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr k)
  · rw [e] at hprop
    refine hno P.P0 (fun z => l z = 1) P.Pb ?_ P.col0 ⟨_, hprop⟩ P.colb
    intro z
    by_cases hz : l z = 1
    · exact Or.inr (Or.inl hz)
    · rcases P.cover z with k | k | k | k
      · rw [k, hu, lv] at hz
        exact absurd e hz
      · exact Or.inl k
      · exact absurd ((h1 z).mp k).1 hz
      · exact Or.inr (Or.inr k)
  · exact hd e

/-- **In a 3-part the active component is a K4.** -/
theorem k4 (E : Enum V) (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x)
    (irrefl : ∀ x, ¬ adj x x) (l : V → Fin 3) (d : V) (ho : OptimalFor adj l d)
    (hf : FitsFor adj l d) (x : V) (hx : Reach adj l d x) (hx2 : l x ≠ 2) :
    ∃ a b e, x ≠ a ∧ x ≠ b ∧ x ≠ e ∧ a ≠ b ∧ a ≠ e ∧ b ≠ e ∧
      adj x a ∧ adj x b ∧ adj x e ∧ adj a b ∧ adj a e ∧ adj b e ∧
      ∀ z, Reach adj l d z ↔ (z = x ∨ z = a ∨ z = b ∨ z = e) := by
  have hfin : DFin (V × V) := (E.prod E).dfin
  have lx : l x = l d := hx.loc
  have hd : l d ≠ 2 := by rw [← lx]; exact hx2
  have K := crit_of hno symm irrefl hfin l d ho hf hd
  -- a colouring of the part without a given vertex of the component
  have hcol : ∀ v, Reach adj l d v → ∃ c : V → Fin 3, ProperOn adj (fun z => l z = l d ∧ z ≠ v) c := by
    intro v hv
    obtain ⟨⟨P, hu, h0, h1, _, _⟩, _⟩ := reg hno symm irrefl hfin l d ho hf v hv
    rcases fin3_cases (l d) with e | e | e
    · obtain ⟨c, hc⟩ := P.col0
      exact ⟨c, fun p q hp hq hpq => hc p q ((h0 p).mpr ⟨by rw [← e]; exact hp.1, hp.2⟩)
        ((h0 q).mpr ⟨by rw [← e]; exact hq.1, hq.2⟩) hpq⟩
    · obtain ⟨c, hc⟩ := P.col1
      exact ⟨c, fun p q hp hq hpq => hc p q ((h1 p).mpr ⟨by rw [← e]; exact hp.1, hp.2⟩)
        ((h1 q).mpr ⟨by rw [← e]; exact hq.1, hq.2⟩) hpq⟩
    · exact absurd e hd
  obtain ⟨a, b, e, hab, hae, hbe, la, lb, le, xa, xb, xe, hallx⟩ := K.three x hx
  have ne : ∀ w, adj x w → x ≠ w := fun w h k => irrefl x (by rw [← k] at h; exact h)
  have ab := brooks3 K E x hx (hcol x hx) a b la lb xa xb hab
  have ae := brooks3 K E x hx (hcol x hx) a e la le xa xe hae
  have be := brooks3 K E x hx (hcol x hx) b e lb le xb xe hbe
  have ra : Reach adj l d a := K.closed x a hx la xa
  have rb : Reach adj l d b := K.closed x b hx lb xb
  have re : Reach adj l d e := K.closed x e hx le xe
  -- the neighbours of a, b, e
  have nb : ∀ v p q r, Reach adj l d v → l p = l d → l q = l d → l r = l d →
      adj v p → adj v q → adj v r → p ≠ q → p ≠ r → q ≠ r →
      ∀ w, l w = l d → adj v w → w = p ∨ w = q ∨ w = r := by
    intro v p q r hv lp lq lr vp vq vr hpq hpr hqr w hw vw
    obtain ⟨a', b', e', _, _, _, _, _, _, _, _, _, hall⟩ := K.three v hv
    exact cover3 (fun z => l z = l d ∧ adj v z) a' b' e' p q r (fun w hw => hall w hw.1 hw.2)
      ⟨lp, vp⟩ ⟨lq, vq⟩ ⟨lr, vr⟩ hpq hpr hqr w ⟨hw, vw⟩
  have hxa := ne a xa
  have hxb := ne b xb
  have hxe := ne e xe
  have na := nb a x b e ra lx lb le (symm x a xa) ab ae hxb hxe hbe
  have nb' := nb b x a e rb lx la le (symm x b xb) (symm a b ab) be hxa hxe hae
  have ne' := nb e x a b re lx la lb (symm x e xe) (symm a e ae) (symm b e be) hxa hxb hab
  have cl : ∀ w z, (w = x ∨ w = a ∨ w = b ∨ w = e) → l z = l w → adj w z →
      (z = x ∨ z = a ∨ z = b ∨ z = e) := by
    intro w z hw hl hadj
    rcases hw with k | k | k | k
    · rw [k] at hl hadj
      exact Or.inr (hallx z (hl.trans lx) hadj)
    · rw [k] at hl hadj
      rcases na z (hl.trans la) hadj with k' | k' | k'
      · exact Or.inl k'
      · exact Or.inr (Or.inr (Or.inl k'))
      · exact Or.inr (Or.inr (Or.inr k'))
    · rw [k] at hl hadj
      rcases nb' z (hl.trans lb) hadj with k' | k' | k'
      · exact Or.inl k'
      · exact Or.inr (Or.inl k')
      · exact Or.inr (Or.inr (Or.inr k'))
    · rw [k] at hl hadj
      rcases ne' z (hl.trans le) hadj with k' | k' | k'
      · exact Or.inl k'
      · exact Or.inr (Or.inl k')
      · exact Or.inr (Or.inr (Or.inl k'))
  have hdK : d = x ∨ d = a ∨ d = b ∨ d = e :=
    reach_closed l x _ (Or.inl rfl) cl d (Reach.symm' symm hx)
  refine ⟨a, b, e, hxa, hxb, hxe, hab, hae, hbe, xa, xb, xe, ab, ae, be, fun z => ⟨?_, ?_⟩⟩
  · exact reach_closed l d _ hdK cl z
  · intro hz
    rcases hz with k | k | k | k
    · rw [k]; exact hx
    · rw [k]; exact ra
    · rw [k]; exact rb
    · rw [k]; exact re

/-- **Lemma 4.**  The active component of an optimal partition whose left-out vertex just fails
to fit has the shape used by the main line. -/
theorem shape_of (E : Enum V) (hno : NoGlue adj) (symm : ∀ x y, adj x y → adj y x)
    (irrefl : ∀ x, ¬ adj x x) (l : V → Fin 3) (d : V) (ho : OptimalFor adj l d)
    (hf : FitsFor adj l d) : Shape adj l d := by
  have hfin : DFin (V × V) := (E.prod E).dfin
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hx2
    obtain ⟨a, b, e, h1, h2, h3, h4, h5, h6, _, _, _, _, _, _, hall⟩ :=
      k4 E hno symm irrefl l d ho hf x hx hx2
    exact ⟨a, b, e, h1, h2, h3, h4, h5, h6, hall⟩
  · intro x y hx hy hx2 hxy
    obtain ⟨a, b, e, _, _, _, _, _, _, xa, xb, xe, _, _, _, hall⟩ :=
      k4 E hno symm irrefl l d ho hf x hx hx2
    rcases (hall y).mp hy with k | k | k | k
    · exact absurd k.symm hxy
    · rw [k]; exact xa
    · rw [k]; exact xb
    · rw [k]; exact xe
  · intro x hx hx2
    obtain ⟨ox, fx⟩ := reg hno symm irrefl hfin l d ho hf x hx
    obtain ⟨y1, y2, hcov⟩ := fx.2 hx2
    obtain ⟨a, b, hab, qa, qb⟩ := two_of (fun z => l z = 2 ∧ adj x z) x
      (fun ⟨a1, h⟩ => low2 hno symm irrefl l x ox ⟨a1, fun z hz ha => h z ⟨hz, ha⟩⟩)
    refine ⟨a, b, hab, Reach.step hx (qa.1.trans hx2.symm) qa.2,
      Reach.step hx (qb.1.trans hx2.symm) qb.2, qa.2, qb.2, fun w hw ha => ?_⟩
    exact cover2 (fun z => l z = 2 ∧ adj x z) y1 y2 a b (fun w hw => hcov w hw.1 hw.2) qa qb hab
      w ⟨hw, ha⟩

end BK
