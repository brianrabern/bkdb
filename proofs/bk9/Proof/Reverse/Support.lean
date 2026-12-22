import Reverse.Arrival

/-! Generalise the argument in lean-a021/K6Free/Permitted.next_mark.
Any additional common neighbour sees the preceding departure, so the
support can only shrink on a transition. This works with six-cliques. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q J L E U A R S T : Finset V} {p w z y : V}

theorem Face.next_mark (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    {A' R' : Finset V} {z p vv : V} (ho : Face G U y A R) (ho' : Face G U vv A' R')
    (hperm : Permitted G U (markSet G R y) p)
    (hQ' : markSet G R' vv = insert z ((markSet G R y).erase p)) (hzp : z ≠ p) :
    G.Adj z p ∧ CommonNbr G U (markSet G R' vv) p ∧
      ∀ t', CommonNbr G U (markSet G R' vv) t' → t' ≠ p → G.Adj t' p := by
  obtain ⟨hQ, -⟩ := ho.mark_clique
  obtain ⟨hQc', -⟩ := ho'.mark_clique
  have hp : p ∈ markSet G R y := hperm.1
  have hzQn : z ∈ markSet G R' vv := by rw [hQ']; exact mem_insert_self ..
  have hzU : z ∈ U := ho'.markSet_subset_univ hzQn
  have hpU : p ∈ U := ho.markSet_subset_univ hp
  have hzQ : z ∉ markSet G R y := by
    intro hz
    have h1 : z ∈ (markSet G R y).erase p := mem_erase.mpr ⟨hzp, hz⟩
    have h2 := hQc'.2
    rw [hQ', insert_eq_of_mem h1, card_erase_of_mem hp, hQ.2] at h2
    omega
  have hsub : ∀ x ∈ markSet G R y, x ≠ p → x ∈ markSet G R' vv := fun x hx hxp =>
    hQ' ▸ mem_insert_of_mem (mem_erase.mpr ⟨hxp, hx⟩)
  have hzadj : ∀ x ∈ markSet G R y, x ≠ p → G.Adj z x := fun x hx hxp =>
    hQc'.1 hzQn (hsub x hx hxp) (fun h => hzQ (h ▸ hx))
  have hpQ' : p ∉ markSet G R' vv := by
    rw [hQ', mem_insert]
    rintro (h | h)
    · exact hzp h.symm
    · exact (mem_erase.mp h).1 rfl
  have hmemQ' : ∀ x ∈ markSet G R' vv, x = z ∨ (x ∈ markSet G R y ∧ x ≠ p) := by
    intro x hx
    rw [hQ', mem_insert] at hx
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(mem_erase.mp h).2, (mem_erase.mp h).1⟩
  -- `z` sees `p`
  have hadj : G.Adj z p := by
    by_contra hnz
    have hzw : Witness G U (markSet G R y) p z := ⟨hzU, hzQ, hnz, hzadj⟩
    rcases hperm.2 with hno | ⟨t, q, u, v, ht, -, hq, hqp, hu, hv, hut⟩
    · exact hno z hzw
    · have hzu : z = u := by
        by_contra hne
        exact ho.witness_le_two hU hΔ hp hq hp hu hv hzw
          (hu.ne_of_ne hv hp hqp.symm) (Ne.symm hne) (hv.ne_of_ne hzw hq hqp)
      subst hzu
      have htz : t ≠ z := by
        rintro rfl
        exact hnz (ht.2.2 p hp)
      have hw1 : Witness G U (markSet G R' vv) z p := by
        refine ⟨hpU, hpQ', fun h => hnz h.symm, fun x hx hxz => ?_⟩
        rcases hmemQ' x hx with h | ⟨h1, h2⟩
        · exact absurd h hxz
        · exact hQ.1 hp h1 (Ne.symm h2)
      have hw2 : Witness G U (markSet G R' vv) z t := by
        refine ⟨ht.1, ?_, fun h => hut h.symm, fun x hx hxz => ?_⟩
        · intro h
          rcases hmemQ' t h with h' | ⟨h1, -⟩
          · exact htz h'
          · exact ht.2.1 h1
        · rcases hmemQ' x hx with h | ⟨h1, -⟩
          · exact absurd h hxz
          · exact ht.2.2 x h1
      have hpt : p ≠ t := fun h => ht.2.1 (h ▸ hp)
      have hqQ' : q ∈ markSet G R' vv := hsub q hq hqp
      have hqz : q ≠ z := fun h => hzQ (h ▸ hq)
      obtain ⟨c, hc1, hc2⟩ := ho'.1.2.2.2.1
      obtain ⟨-, hnadj, -⟩ := ho'.witnesses_same hU hΔ hzQn hzQn
        hqQ' hqz hqz hw1 hw2 hpt hc1 hc2
      exact hnadj (ht.2.2 p hp).symm
  have hcomm : CommonNbr G U (markSet G R' vv) p := by
    refine ⟨hpU, hpQ', fun x hx => ?_⟩
    rcases hmemQ' x hx with rfl | ⟨h1, h2⟩
    · exact hadj.symm
    · exact hQ.1 hp h1 (Ne.symm h2)
  refine ⟨hadj, hcomm, fun t' ht' => ?_⟩
  intro hne
  by_contra hnadj
  have ht'Q : t' ∉ markSet G R y := by
    intro h
    exact ht'.2.1 (hsub t' h hne)
  have ht'w : Witness G U (markSet G R y) p t' :=
    ⟨ht'.1, ht'Q, hnadj, fun x hx hxp => ht'.2.2 x (hsub x hx hxp)⟩
  rcases hperm.2 with hno | ⟨t, q, u, v, ht, htuniq, hq, hqp, hu, hv, hut⟩
  · exact hno t' ht'w
  · have ht'u : t' = u := by
      by_contra hne'
      exact ho.witness_le_two hU hΔ hp hq hp hu hv ht'w
        (hu.ne_of_ne hv hp hqp.symm) (Ne.symm hne') (hv.ne_of_ne ht'w hq hqp)
    subst ht'u
    have hzt : z = t := htuniq z ⟨hzU, hzQ, fun x hx => by
      by_cases hxp : x = p
      · exact hxp ▸ hadj
      · exact hzadj x hx hxp⟩
    exact hut (hzt ▸ ht'.2.2 z hzQn)

/-- A support contains the four-clique and all its common neighbours. -/
noncomputable def roof (G : SimpleGraph V) (Q : Finset V) : Finset V := by
  classical
  exact univ.filter fun x => ∀ v ∈ Q, x ≠ v → G.Adj x v

omit [DecidableRel G.Adj] in
theorem mem_roof : p ∈ roof G Q ↔ ∀ v ∈ Q, p ≠ v → G.Adj p v := by
  classical
  simp [roof]

theorem Active.four (a : Active G Q) : G.IsNClique 4 Q := by
  obtain ⟨_,_,_,b,rfl⟩ := a
  exact b.mark_clique.1

theorem Active.inside (a : Active G Q) : Q ⊆ roof G Q :=
  fun _ hx => mem_roof.mpr fun _ hv h => a.four.isClique hx hv h

theorem Active.shrinks (g : Minimum G) (a : Active G Q) (b : Active G R)
    (h : Permitted G univ Q p) (s : Q.erase p ⊆ R) : roof G R ⊆ roof G Q := by
  by_cases eq : Q = R
  · exact eq ▸ Subset.rfl
  have n : ¬ R ⊆ Q := fun t => eq (eq_of_subset_of_card_le t
    (by rw [a.four.card_eq,b.four.card_eq])).symm
  obtain ⟨v,vr,vq⟩ := not_subset.mp n
  have ne : v ≠ p := by rintro rfl; exact vq h.1
  have e := eq_of_subset_of_card_le (insert_subset vr s) (by
    rw [card_insert_of_notMem (by simp [vq]),card_erase_of_mem h.1,a.four.card_eq,b.four.card_eq])
  have hc : CommonNbr G univ R p ∧ ∀ x, CommonNbr G univ R x → x ≠ p → G.Adj x p := by
    obtain ⟨_,_,_,ho,rfl⟩ := a
    obtain ⟨_,_,_,ho',rfl⟩ := b
    exact (ho.next_mark g.crit g.degree_le ho' h e.symm ne).2
  intro x hx
  refine mem_roof.mpr fun u hu xu => ?_
  by_cases up : u = p
  · subst u
    by_cases xr : x ∈ R
    · exact (hc.1.2.2 x xr).symm
    exact hc.2 x ⟨mem_univ _,xr,fun w hw => mem_roof.mp hx w hw (by grind)⟩ xu
  exact mem_roof.mp hx u (s (mem_erase.mpr ⟨up,hu⟩)) xu

theorem Active.release3 (g : Minimum G) (a : Active G Q) (u : T ⊆ Q)
    (h : 3 ≤ T.card) : ∃ p ∈ T, Permitted G univ Q p := by
  obtain ⟨_,_,_,ho,rfl⟩ := a
  exact ho.exists_permitted_three g.crit g.degree_le u h

theorem Active.release2 (g : Minimum G) (a : Active G Q) (u : T ⊆ Q)
    (h : 2 ≤ T.card) (v : (roof G Q).card = 5) : ∃ p ∈ T, Permitted G univ Q p := by
  have l := card_sdiff_add_card_eq_card a.inside
  rw [a.four.card_eq,v] at l
  obtain ⟨x,e⟩ := card_eq_one.mp (show (roof G Q \ Q).card = 1 by omega)
  have k : UniqueCommon G univ Q := by
    obtain ⟨xr,n⟩ := mem_sdiff.mp (show x ∈ roof G Q \ Q by simp [e])
    refine ⟨x,⟨mem_univ _,n,fun v hv => mem_roof.mp xr v hv (by grind)⟩,fun y hy => ?_⟩
    have t : y ∈ roof G Q \ Q := mem_sdiff.mpr
      ⟨mem_roof.mpr fun w hw _ => hy.2.2 w hw,hy.2.1⟩
    rwa [e,mem_singleton] at t
  obtain ⟨_,_,_,ho,rfl⟩ := a
  exact ho.exists_permitted_two g.crit g.degree_le k u h

end BK9.Reverse
