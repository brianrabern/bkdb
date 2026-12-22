import Reverse.Active

/-! An arrival from the least obstruction prevents witnesses against
every other member of its four-clique. In the large support case it
therefore permits releasing any original member other than the arrival. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q J L E : Finset V} {p w z y : V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem free_row (a : G.IsNClique 4 Q) (hz : z ∈ Q) (hp : p ∈ Q) (ne : z ≠ p)
    (m : ¬ G.Adj w p) : ColOn G (insert w (Q.erase z)) 3 := by
  have t : ColOn G ((Q.erase z).erase p) 2 := by
    apply colOn_of_card_le
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hp⟩),card_erase_of_mem hz,a.card_eq]
  have b : ColOn G {w,p} 1 := by
    refine ⟨fun _ => 0,by simp,?_⟩
    simp [m]
    exact fun h => m h.symm
  refine (colOn_union_add t b).mono ?_
  intro x
  simp only [mem_insert,mem_singleton,mem_union,mem_erase]
  tauto

theorem Block.exterior (b : Block G (J.erase z)ᶜ Q) (hz : z ∈ Q)
    (c : G.IsNClique 6 L) (s : L ⊆ J) (k : G.IsNClique 6 E) (u : Q ⊆ E)
    (zl : z ∈ L) (ov : Overlap G) : False := by
  have h := ov E L k c (fun e => disjoint_left.mp e (u hz) zl)
  have d : Disjoint (Q.erase z) (E ∩ L) :=
    disjoint_left.mpr fun x hx hm => mem_compl.mp (b.sub (mem_erase.mp hx).2)
      (mem_erase.mpr ⟨(mem_erase.mp hx).1,s (mem_inter.mp hm).2⟩)
  have e := card_le_card (union_subset ((erase_subset z Q).trans u)
    (inter_subset_left (s₂ := L)))
  rw [card_union_of_disjoint d,card_erase_of_mem hz,b.four.card_eq,k.card_eq] at e
  omega

theorem Block.witness_low (b : Block G (J.erase z)ᶜ Q) (hz : z ∈ Q)
    (hp : p ∈ Q) (ne : z ≠ p) (h : Witness G univ Q p w)
    (m : MaxSplit G (J.erase z)) (g : Minimum G) (zj : z ∈ J)
    (r : z ∈ removable G (J.erase z)ᶜ 3) :
    w ∈ J ∧ degIn G J w ≤ 4 := by
  let H := (J.erase z)ᶜ
  let T := H \ Q
  obtain ⟨_,wq,wp,u⟩ := h
  have wz := u z hz ne
  have wd : w ∈ J.erase z := by
    by_contra n
    exact wq (b.closed hz (mem_compl.mpr n) wz.symm)
  have wj := (mem_erase.mp wd).2
  refine ⟨wj,?_⟩
  have sub : T ⊆ H.erase z :=
    fun x hx => mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hx).2 hz,(mem_sdiff.mp hx).1⟩
  have col := (mem_removable.mp r).2.mono sub
  have a := free_row b.four hz hp ne wp
  have nt : w ∉ Q.erase z := fun e => wq (mem_erase.mp e).2
  have fe : links G (insert w (Q.erase z)) T = degIn G T w := by
    unfold links
    rw [sum_insert nt,sum_eq_zero,add_zero]
    intro v hv
    exact miss_deg fun x hx e => (mem_sdiff.mp hx).2 (b.closed (mem_erase.mp hv).2
      (mem_sdiff.mp hx).1 e)
  have d : 3 ≤ degIn G T w := by
    by_contra! l
    refine m.cannot_add r wd ((color_join a col (by rwa [fe])).mono ?_)
    intro v hv
    rcases mem_insert.mp hv with e|e
    · exact mem_union_left _ (mem_insert.mpr (.inl e))
    by_cases vq : v ∈ Q
    · exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp e).1,vq⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_erase.mp e).2,vq⟩)
  have dj : Disjoint J T := by
    apply disjoint_left.mpr
    intro v vj vt
    exact mem_compl.mp (mem_sdiff.mp vt).1 (mem_erase.mpr
      ⟨by rintro rfl; exact (mem_sdiff.mp vt).2 hz,vj⟩)
  have dj' : Disjoint (J ∪ T) (Q.erase z) := by
    apply disjoint_left.mpr
    intro v hv vq
    obtain ⟨n,vq⟩ := mem_erase.mp vq
    exact (mem_union.mp hv).elim (fun h => mem_compl.mp (b.sub vq) (mem_erase.mpr ⟨n,h⟩))
      (fun h => (mem_sdiff.mp h).2 vq)
  have e := (degIn_le_degree (J ∪ T ∪ Q.erase z) w).trans (g.degree_le w)
  rw [degIn_union dj',degIn_union dj] at e
  have t : ((Q.erase z).erase p).card ≤ degIn G (Q.erase z) w :=
    card_le_card fun x hx => mem_anchors.mpr ⟨(mem_erase.mp hx).2,
      u x (mem_erase.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1⟩
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hp⟩),card_erase_of_mem hz,b.four.card_eq] at t
  omega

theorem Block.allow (b : Block G (J.erase z)ᶜ Q) (hz : z ∈ Q) (hp : p ∈ Q)
    (ne : z ≠ p) (m : MaxSplit G (J.erase z)) (g : Minimum G) (f : G.CliqueFree 7)
    (r : z ∈ removable G (J.erase z)ᶜ 3)
    (menu : Menu G J y E) (e : z ∈ E) (large : ∃ K, G.IsNClique 6 K ∧ Q ⊆ K) :
    Permitted G univ Q p := by
  refine ⟨hp,.inl (fun w h => ?_)⟩
  obtain ⟨wj,d⟩ := b.witness_low hz hp ne h m g (menu.sub e) r
  rcases menu with ⟨L,k,rfl⟩|⟨L,s,c,t,_,_⟩
  · have wl := (k.full e).2.2 w wj (h.2.2.2 z hz ne).symm
    exact (Nat.not_succ_le_self 4) ((k.low wl).trans ((degIn_mono k.sub w).trans d))
  obtain ⟨K,a,u⟩ := large
  exact b.exterior hz c s a u (t e) (g.overlap f)

end BK9.Reverse
