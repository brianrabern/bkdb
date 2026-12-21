import BK9.GallaiForest
import BK9.CutIdentity

/-! Basic colouring and degree-sum facts used in the degree-six branching argument.
All degrees here are taken inside the indicated finite vertex set. -/

open Finset BK9 BK9.GallaiForest

namespace BranchSix

variable {V : Type*} {G : SimpleGraph V} {A B S : Finset V} {k : ℕ}

def Proper (G : SimpleGraph V) (A : Finset V) (k : ℕ) (c : V → ℕ) : Prop :=
  (∀ v ∈ A, c v < k) ∧ ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → c x ≠ c y

variable [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem combine {c d : V → ℕ} (hc : Proper G A k c) (hd : Proper G B k d)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → c x ≠ d y) :
    Proper G (A ∪ B) k (fun x => if x ∈ A then c x else d x) := by
  constructor
  · intro x hx
    dsimp only
    split
    · exact hc.1 x ‹_›
    · exact hd.1 x ((mem_union.mp hx).resolve_left ‹_›)
  · intro x hx y hy hxy
    have h1 := mem_union.mp hx
    have h2 := mem_union.mp hy
    dsimp only
    split_ifs with ha hb hb
    · exact hc.2 x ha y hb hxy
    · exact hAB x ha y (h2.resolve_left hb) hxy
    · exact (hAB y hb x (h1.resolve_left ha) hxy.symm).symm
    · exact hd.2 x (h1.resolve_left ha) y (h2.resolve_left hb) hxy

omit [DecidableRel G.Adj] in
theorem separate {j : ℕ} (hA : ColOn G A k) (hB : ColOn G B j) :
    ColOn G (A ∪ B) (k + j) := by
  obtain ⟨c, hc⟩ := hA
  obtain ⟨d, hd⟩ := hB
  have hc' : Proper G A (k+j) c := ⟨fun v hv => Nat.lt_add_right j (hc.1 v hv), hc.2⟩
  have hd' : Proper G B (k+j) (fun x => k + d x) := by
    refine ⟨fun v hv => Nat.add_lt_add_left (hd.1 v hv) _, ?_⟩
    exact fun x hx y hy h => fun eq => hd.2 x hx y hy h (Nat.add_left_cancel eq)
  exact ⟨_, combine hc' hd' (fun x hx y _ _ => by have := hc.1 x hx; dsimp; omega)⟩

omit [DecidableRel G.Adj] in
theorem addVertex {c : V → ℕ} (hc : Proper G A k c) {x : V} {i : ℕ} (hi : i < k)
    (hf : ∀ y ∈ A, G.Adj x y → c y ≠ i) :
    Proper G (insert x A) k (fun y => if y = x then i else c y) := by
  have hp : Proper G {x} k (fun _ => i) := by
    refine ⟨fun _ _ => hi, ?_⟩
    intro a ha b hb hab
    simp only [mem_singleton] at ha hb
    exact (hab.ne (ha.trans hb.symm)).elim
  have h := combine hp hc (by
    intro a ha b hb hab
    rw [mem_singleton.mp ha] at hab
    exact (hf b hb hab).symm)
  simpa only [singleton_union, mem_singleton] using h

theorem greedy {c : V → ℕ} (hc : Proper G A k c) (hAB : A ⊆ B)
    (hd : ∀ x ∈ B, x ∉ A → degIn G B x < k) :
    ∃ d, Proper G B k d ∧ ∀ x ∈ A, d x = c x := by
  induction B using Finset.strongInduction with
  | H B ih =>
    by_cases h : B ⊆ A
    · rw [Subset.antisymm h hAB]
      exact ⟨c, hc, fun _ _ => rfl⟩
    obtain ⟨x, hx, hn⟩ := not_subset.mp h
    obtain ⟨d, hproper, hagree⟩ := ih (B.erase x) (erase_ssubset hx)
      (fun y hy => mem_erase.mpr ⟨by rintro rfl; contradiction, hAB hy⟩)
      (fun y hy hn' => lt_of_le_of_lt (degIn_mono (erase_subset _ _) y)
        (hd y (mem_erase.mp hy).2 hn'))
    have hcard : ((anchors G (B.erase x) x).image d).card < (range k).card := by
      rw [card_range]
      exact lt_of_le_of_lt card_image_le (lt_of_le_of_lt
        (degIn_mono (erase_subset x B) x) (hd x hx hn))
    obtain ⟨i, hi, hf⟩ := exists_mem_notMem_of_card_lt_card hcard
    have hcol := addVertex hproper (x := x) (mem_range.mp hi)
      (fun y hy hxy heq => hf (mem_image.mpr ⟨y, mem_anchors.mpr ⟨hy, hxy⟩, heq⟩))
    rw [insert_erase hx] at hcol
    refine ⟨_, hcol, fun y hy => ?_⟩
    rw [ite_eq_right (show y ≠ x by rintro rfl; contradiction)]
    exact hagree y hy

theorem bounded (hd : ∀ x ∈ A, degIn G A x < k) : ColOn G A k := by
  have h : Proper G ∅ k (fun _ => 0) := by simp [Proper]
  obtain ⟨c, hc, _⟩ := greedy h (empty_subset A) fun x hx _ => hd x hx
  exact ⟨c, hc⟩

/- A critical set stays connected after deleting any one vertex. Align the two
colourings at the possible cut vertex by transposing its colours. -/
omit [DecidableRel G.Adj] in
theorem criticalTwo (hc : Crit G k S) : TwoConnOn G S := by
  classical
  refine ⟨hc.connOn, ?_⟩
  intro r hr u hu v hv
  by_contra hno
  obtain ⟨c, hc1, hc2⟩ := hc.2 v (mem_erase.mp hv).2
  obtain ⟨d, hd1, hd2⟩ := hc.2 u (mem_erase.mp hu).2
  let σ := Equiv.swap (d r) (c r)
  have eq : σ (d r) = c r := Equiv.swap_apply_left _ _
  have hσ : ∀ x ∈ S.erase u, σ (d x) < k := by
    intro x hx
    have hd := hd1 r (mem_erase.mpr ⟨(mem_erase.mp hu).1.symm, hr⟩)
    have hb := hc1 r (mem_erase.mpr ⟨(mem_erase.mp hv).1.symm, hr⟩)
    have hx' := hd1 x hx
    simp only [σ, Equiv.swap_apply_def]
    split_ifs <;> assumption
  let P (x : V) := Reach G (S.erase r) u x
  have e1 : ∀ x ∈ S, P x → x ∈ S.erase v :=
    fun x hx h => mem_erase.mpr ⟨by rintro rfl; exact hno h, hx⟩
  have e2 : ∀ x ∈ S, ¬ P x → x ∈ S.erase u :=
    fun x hx h => mem_erase.mpr ⟨by rintro rfl; exact h .refl, hx⟩
  have cross : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → P x → ¬ P y → c x ≠ σ (d y) := by
    intro x hx y hy had h1 h2
    have : y = r := by
      by_contra h
      exact h2 (Relation.ReflTransGen.tail h1 ⟨had, mem_erase.mpr ⟨h, hy⟩⟩)
    subst y
    rw [eq]
    exact hc2 x (e1 x hx h1) r (mem_erase.mpr ⟨(mem_erase.mp hv).1.symm, hr⟩) had
  refine hc.1 ⟨fun x => if P x then c x else σ (d x), ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · exact hc1 x (e1 x hx ‹_›)
    · exact hσ x (e2 x hx ‹_›)
  · intro x hx y hy hxy
    dsimp only
    split_ifs with ha hb hb
    · exact hc2 x (e1 x hx ha) y (e1 y hy hb) hxy
    · exact cross x hx y hy hxy ha hb
    · exact (cross y hy x hx hxy.symm hb ha).symm
    · exact σ.injective.ne (hd2 x (e2 x hx ha) y (e2 y hy hb) hxy)

def vol (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  ∑ x ∈ A, degIn G A x

theorem vol_split (h : Disjoint A B) :
    vol G (A ∪ B) = vol G A + vol G B + 2 * ∑ x ∈ A, degIn G B x := by
  unfold vol
  rw [sum_union h]
  simp_rw [degIn_union h, sum_add_distrib]
  rw [CutIdentity.sum_comm B A]
  omega

theorem vol_erase {x : V} (hx : x ∈ S) :
    vol G S = vol G (S.erase x) + 2 * degIn G S x := by
  have hd : Disjoint ({x} : Finset V) (S.erase x) := by simp
  have h := vol_split (G := G) hd
  have eq : anchors G (S.erase x) x = anchors G S x := by
    ext y
    simp only [mem_anchors, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
  have heq : degIn G (S.erase x) x = degIn G S x := congrArg card eq
  have hz : vol G {x} = 0 := by
    simp only [vol, sum_singleton, degIn, anchors, filter_singleton]
    simp
  simpa only [singleton_union, insert_erase hx, hz, zero_add, sum_singleton, heq] using h

theorem vol_le (h : A ⊆ B) : vol G A ≤ vol G B := by
  have hd : Disjoint A (B \ A) := by exact Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have := vol_split (G := G) hd
  rw [union_sdiff_of_subset h] at this
  omega

theorem bipartite (h : vol G S < 6) : ColOn G S 2 := by
  by_contra hn
  obtain ⟨A, hA, hc⟩ := exists_crit S hn
  obtain ⟨x, hx⟩ := hc.nonempty
  have h1 := CutIdentity.degIn_lt (G := G) hx
  have h2 := hc.le_degIn hx
  have h3 := vol_le (G := G) hA
  have h4 : 2 * A.card ≤ vol G A := by
    have := sum_le_sum (s := A) (f := fun _ => 2) (g := degIn G A) fun _ hv => hc.le_degIn hv
    simpa [Nat.mul_comm, vol] using this
  omega

end BranchSix
