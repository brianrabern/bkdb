import DirectBundle
import OneMissing

/-! # XIV §§2,4. At most two retained star centres cannot create a nine. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    {D K Q : Finset V} {x y : V}

/-- Every added edge has its centre in D. At each centre there are at
most two new adjacencies to vertices outside D. -/
structure Stars (G H : SimpleGraph V) (D : Finset V) : Prop where
  number : D.card ≤ 2
  clique : CliqueOn G D
  old : ∀ x y, x ∉ D → y ∉ D → H.Adj x y → G.Adj x y
  add : ∀ x ∈ D, ∃ A : Finset V, A.card ≤ 2 ∧
    ∀ y, y ∉ D → H.Adj x y → y ∉ A → G.Adj x y

theorem six_in_seven (m : Minimum G) (cl : G.IsNClique 7 Q)
    (out : x ∉ Q) (low : 5 ≤ degIn G Q x) :
    ∃ a ∈ Q, ∀ z ∈ Q, z ≠ a → G.Adj x z := by
  by_cases h : ∃ a ∈ Q, ¬ G.Adj x a
  · obtain ⟨a,i,k⟩ := h
    exact ⟨a,i,fun z j ne => by
      by_contra miss
      have := BK9.F.three m cl out i j ne.symm k miss
      omega⟩
  push Not at h
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < Q.card by rw [cl.card_eq]; decide)
  exact ⟨a,i,fun z j _ => h z j⟩

theorem two_centres (m : Minimum G) (cl : G.IsNClique 7 Q) (xo : x ∉ Q)
    (yo : y ∉ Q) (xy : G.Adj x y) (lx : 5 ≤ degIn G Q x) (ly : 5 ≤ degIn G Q y) : False := by
  obtain ⟨a,i,h⟩ := six_in_seven m cl xo lx
  obtain ⟨b,j,k⟩ := six_in_seven m cl yo ly
  have far (u v) (uo : u ∉ Q) (vo : v ∉ Q) (le : 5 ≤ degIn G Q v)
      (z) (iz : z ∈ Q) (full : ∀ r ∈ Q, r ≠ z → G.Adj u r) (uv : u ≠ v) :
      ¬ G.Adj u z := by
    intro hit
    have eight := cl.insert (a := u) (fun r l => by
      by_cases e : r = z
      · exact e.symm ▸ hit
      exact full _ l e)
    have := m.childMinimal.degIn_eight_le_one _ eight v (by simp [uv.symm,vo])
    have := degIn_mono (G := G) (subset_insert u Q) v
    omega
  have e := one_missing m cl (.inl (by decide)) xo yo i j (far x y xo yo ly a i h xy.ne)
    (far y x yo xo lx b j k xy.ne.symm) h k
  subst b
  have six : G.IsNClique 6 (Q.erase a) :=
    ⟨fun _ s _ t => cl.isClique (mem_erase.mp s).2 (mem_erase.mp t).2,
      by rw [card_erase_of_mem i,cl.card_eq]⟩
  have eight := (six.insert (a := x) (fun _ s => h _ (mem_erase.mp s).2 (mem_erase.mp s).1)).insert
    (a := y) (by
      intro v l
      rcases mem_insert.mp l with rfl|l
      · exact xy.symm
      exact k _ (mem_erase.mp l).2 (mem_erase.mp l).1)
  have cap := m.childMinimal.degIn_eight_le_one _ eight a
    (by simp [show a ≠ y from fun e => yo (e ▸ i),show a ≠ x from fun e => xo (e ▸ i)])
  have low := le_degIn_of_subset (G := G) (v := a) (D := insert y (insert x (Q.erase a)))
    ((subset_insert ..).trans (subset_insert ..))
    (fun _ s => cl.isClique i (mem_erase.mp s).2 (mem_erase.mp s).1.symm)
  rw [six.card_eq] at low
  omega

variable (p : Stars G H D)
include p

omit [Fintype V] [DecidableRel G.Adj] in
theorem Stars.residual (cl : CliqueOn H K) : CliqueOn G (K \ D) :=
  fun _ i _ j ne => p.old _ _ (mem_sdiff.mp i).2 (mem_sdiff.mp j).2
    (cl _ (mem_sdiff.mp i).1 _ (mem_sdiff.mp j).1 ne)

omit [Fintype V] in
theorem Stars.lower (cl : CliqueOn H K) (i : x ∈ K ∩ D) :
    (K \ D).card ≤ degIn G (K \ D) x + 2 := by
  obtain ⟨u,v⟩ := mem_inter.mp i
  obtain ⟨A,small,h⟩ := p.add x v
  have le := le_degIn_of_subset (G := G) (v := x) (D := K \ D)
    (sdiff_subset (t := A)) (by
      intro r j
      obtain ⟨s,t⟩ := mem_sdiff.mp j
      obtain ⟨k,l⟩ := mem_sdiff.mp s
      exact h r l (cl x u r k (fun e => l (e ▸ v))) t)
  have := le_card_sdiff A (K \ D)
  omega

theorem Stars.no_nine (m : Minimum G) (n : K.card = 9) (cl : CliqueOn H K) : False := by
  have c := p.residual cl
  have cnt := card_sdiff_add_card_inter K D
  have lim := (card_le_card (inter_subset_right (s₁ := K) (s₂ := D))).trans p.number
  rcases (K ∩ D).eq_empty_or_nonempty with h|⟨x,i⟩
  · rw [h,card_empty] at cnt
    exact no_K9 m.childMinimal (by omega) c
  have lo := p.lower cl i
  have out (z) (j : z ∈ K ∩ D) : z ∉ K \ D :=
    fun k => (mem_sdiff.mp k).2 (mem_inter.mp j).2
  by_cases h : 1 < (K ∩ D).card
  · obtain ⟨u,j,v,k,e⟩ := one_lt_card.mp h
    have q : G.IsNClique 7 (K \ D) := ⟨fun _ a _ b => c _ a _ b,by omega⟩
    have := p.lower cl j
    have := p.lower cl k
    exact two_centres m q (out _ j) (out _ k)
      (p.clique _ (mem_inter.mp j).2 _ (mem_inter.mp k).2 e) (by omega) (by omega)
  have := card_pos.mpr (show (K ∩ D).Nonempty from ⟨x,i⟩)
  have q : G.IsNClique 8 (K \ D) := ⟨fun _ a _ b => c _ a _ b,by omega⟩
  have := m.childMinimal.degIn_eight_le_one _ q x (out _ i)
  omega

end BK9.V3.Direct
