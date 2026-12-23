import DirectDouble

/-! # XIV §4. Payment for two stars, including a leaf used twice. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R D A B X Y T : Finset V} {d e w z : V}

def rays (d : V) (X : Finset V) (a b : V) := (a = d ∧ b ∈ X) ∨ (b = d ∧ a ∈ X)

def addStars (G : SimpleGraph V) (d e : V) (X Y : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ (rays d X a b ∨ rays e Y a b))
  symm := ⟨fun _ _ h => h.imp (fun a => a.symm) (fun k =>
    ⟨k.1.symm,k.2.imp Or.symm Or.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun a => a.ne rfl) (fun k => k.1 rfl)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem star_shape (cl : d = e ∨ G.Adj d e) (ne : d = e → X = ∅ ∨ Y = ∅)
    (xs : X.card ≤ 2) (ys : Y.card ≤ 2) : Stars G (addStars G d e X Y) {d,e} := by
  refine ⟨card_le_two,?_,?_,?_⟩
  · intro a i b j k
    simp only [mem_insert,mem_singleton] at i j
    rcases i with rfl|rfl <;> rcases j with rfl|rfl
    · contradiction
    · exact cl.resolve_left k
    · exact (cl.resolve_left k.symm).symm
    contradiction
  · intro a b i j h
    simp only [mem_insert,mem_singleton,not_or] at i j
    exact h.resolve_right (fun k => k.2.elim
      (fun u => u.elim (fun v => i.1 v.1) (fun v => j.1 v.1))
      (fun u => u.elim (fun v => i.2 v.1) (fun v => j.2 v.1)))
  intro a i
  refine ⟨(if a = d then X else ∅) ∪ (if a = e then Y else ∅),?_,?_⟩
  · by_cases h : a = d
    · by_cases k : a = e
      · rcases ne (h.symm.trans k) with t|t
        · simpa [h,k,t,h.symm.trans k] using ys
        · simpa [h,k,t,h.symm.trans k] using xs
      rw [ite_eq_left h,ite_eq_right k,union_empty]; exact xs
    rw [ite_eq_right h,empty_union]
    split
    · exact ys
    simp
  intro b j h l
  simp only [mem_insert,mem_singleton,not_or] at j
  rcases h with o|⟨_,(⟨k,r⟩|⟨k,_⟩)|(⟨k,r⟩|⟨k,_⟩)⟩
  · exact o
  · exact (l (mem_union_left _ (by rw [ite_eq_left k]; exact r))).elim
  · exact (j.1 k).elim
  · exact (l (mem_union_right _ (by rw [ite_eq_left k]; exact r))).elim
  exact (j.2 k).elim

def fee (a d : V) (X : Finset V) :=
  (if a = d then X else ∅) ∪ (if a ∈ X then {d} else ∅)

omit [Fintype V] [DecidableRel G.Adj] in
theorem ray_fee {a b : V} (h : rays d X a b) : b ∈ fee a d X := by
  rcases h with ⟨k,r⟩|⟨k,r⟩
  · exact mem_union_left _ (by rw [ite_eq_left k]; exact r)
  exact mem_union_right _ (by rw [ite_eq_left r]; exact mem_singleton.mpr k)

omit [Fintype V] in
theorem fee_bound (X : Finset V) (d w a : V) (h : ∀ x ∈ X, G.Adj w x) :
    (fee a d X).card ≤ (if a = d then X.card else 0) + degIn G {w} a := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · split <;> simp
  · split
    next i =>
      rw [card_singleton,← card_singleton w]
      exact le_degIn_of_subset (Subset.refl _) (by simpa using (h _ i).symm)
    simp

theorem payment [DecidableRel (addStars G d e X Y).Adj] (m : Minimum G)
    (wx : ∀ x ∈ X, G.Adj w x) (zy : ∀ y ∈ Y, G.Adj z y)
    (ne : d = e → X = ∅ ∨ Y = ∅) (dx : X.card ≤ degIn G T d) (ey : Y.card ≤ degIn G T e)
    (wz : w ≠ z) (wo : w ∉ T) (zo : z ∉ T) (dis : Disjoint R A)
    (out : Disjoint (R ∪ A) (T ∪ ({w} ∪ {z}))) (a : V) :
    degIn (addStars G d e X Y) R a + degIn G A a ≤ 9 := by
  let H := addStars G d e X Y
  have sub : anchors H R a ⊆ anchors G R a ∪ (fee a d X ∪ fee a e Y) := by
    intro b i
    obtain ⟨j,k|⟨_,k⟩⟩ := mem_anchors.mp i
    · exact mem_union_left _ (mem_anchors.mpr ⟨j,k⟩)
    exact mem_union_right _ (mem_union.mpr (k.imp ray_fee ray_fee))
  have h := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    ((card_union_le ..).trans (Nat.add_le_add (fee_bound X d w a wx) (fee_bound Y e z a zy))) _))
  have le := degIn_le_degree (G := G) ((R ∪ A) ∪ (T ∪ ({w} ∪ {z}))) a
  rw [degIn_union out,degIn_union dis,
      degIn_union (show Disjoint T ({w} ∪ {z}) by simp [wo,zo]),
      degIn_union (show Disjoint ({w} : Finset V) {z} by simp [wz])] at le
  have cost : (if a = d then X.card else 0) + (if a = e then Y.card else 0) ≤ degIn G T a := by
    split
    next ad =>
      split
      next ae =>
        rcases ne (ad.symm.trans ae) with k|k
        · rw [k,card_empty,zero_add,ae]; exact ey
        rw [k,card_empty,add_zero,ad]; exact dx
      rw [add_zero,ad]; exact dx
    rw [zero_add]; split
    next ae => rw [ae]; exact ey
    exact Nat.zero_le _
  have := m.degree_le a
  change degIn H R a ≤ degIn G R a + _ at h
  change degIn H R a + _ ≤ 9
  omega

end BK9.V3.Direct
