import DisjointSix.Entrance

/-! ## Reverse.Arrival -/

section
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

end

/-! ## Reverse.Support -/

section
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

end

/-! ## Reverse.Labels -/

section
/-! Reference triples can be compared solely by their support.
This avoids choices of pairings on six-cliques. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q J R S T W E : Finset V} {p w z y : V}

def Label (G : SimpleGraph V) [DecidableRel G.Adj] (T S : Finset V) : Prop :=
  ∃ Q p, Active G Q ∧ Permitted G univ Q p ∧ T = Q.erase p ∧ S = roof G Q

theorem Label.three (a : Label G T S) : G.IsNClique 3 T := by
  obtain ⟨Q,p,h,e,rfl,_⟩ := a
  refine ⟨fun _ v _ w => h.four.isClique (mem_erase.mp v).2 (mem_erase.mp w).2,?_⟩
  rw [card_erase_of_mem e.1,h.four.card_eq]

theorem Label.sub (a : Label G T S) : T ⊆ S := by
  obtain ⟨Q,p,h,_,rfl,rfl⟩ := a
  exact (erase_subset ..).trans h.inside

theorem Label.universal (a : Label G T S) (hp : p ∈ T) (hw : w ∈ S)
    (ne : w ≠ p) : G.Adj w p := by
  obtain ⟨Q,x,h,_,rfl,rfl⟩ := a
  exact mem_roof.mp hw _ (mem_erase.mp hp).2 ne

theorem Label.limits (a : Label G T S) (g : Minimum G) (b : Active G Q) (u : T ⊆ Q) :
    roof G Q ⊆ S := by
  obtain ⟨_,_,c,e,rfl,rfl⟩ := a
  exact c.shrinks g b e u

theorem Label.unique (a : Label G T S) (b : Label G T R) (g : Minimum G) : S = R := by
  have le (X Y : Finset V) (i : Label G T X) (j : Label G T Y) : X ⊆ Y := by
    obtain ⟨Q,p,c,e,rfl,rfl⟩ := i
    exact j.limits g c (erase_subset ..)
  exact Subset.antisymm (le _ _ a b) (le _ _ b a)

theorem Label.common (a : Label G T S) (l : 6 ≤ S.card) (h : ∀ v ∈ T, G.Adj w v) :
    w ∈ S := by
  obtain ⟨Q,p,b,u,rfl,rfl⟩ := a
  have all : ∀ v ∈ Q, v ≠ p → G.Adj w v := fun v hv n => h v (mem_erase.mpr ⟨n,hv⟩)
  by_cases wq : w ∈ Q
  · exact b.inside wq
  apply mem_roof.mpr
  intro v hv ne
  by_cases e : v = p
  · subst v
    by_contra n
    have hw : Witness G univ Q p w := ⟨mem_univ _,wq,n,all⟩
    rcases u.2 with t|⟨t,_,_,_,_,uniq,_⟩
    · exact t _ hw
    have s : roof G Q ⊆ insert t Q := by
      intro x hx
      by_cases xq : x ∈ Q
      · exact mem_insert_of_mem xq
      exact mem_insert.mpr (.inl (uniq x
        ⟨mem_univ _,xq,fun r hr => mem_roof.mp hx r hr (by grind)⟩))
    have d := l.trans ((card_le_card s).trans (card_insert_le ..))
    rw [b.four.card_eq] at d
    contradiction
  exact all v hv e

theorem Label.six_bound (a : Label G T S) (b : Label G W S) (f : G.CliqueFree 7)
    (d : Disjoint T W) : S = T ∪ W := by
  have u := union_subset a.sub b.sub
  have n : (T ∪ W).card = 6 := by
    rw [card_union_of_disjoint d,a.three.card_eq,b.three.card_eq]
  have h : ∀ x ∈ S, ∀ y ∈ T ∪ W, x ≠ y → G.Adj x y :=
    fun _ hx _ hy ne => (mem_union.mp hy).elim (fun z => a.universal z hx ne)
      (fun z => b.universal z hx ne)
  have c : G.IsNClique 6 (T ∪ W) := ⟨fun x hx => h x (u hx),n⟩
  refine Subset.antisymm ?_ u
  intro v hv
  by_contra no
  exact f (insert v (T ∪ W)) (c.insert (fun y hy => h v hv y hy (by grind)))

theorem Label.no_common (a : Label G T S) (b : Label G W S) (f : G.CliqueFree 7)
    (t : T ⊆ J) (d : Disjoint J W) (hw : w ∈ J) (e : ∀ v ∈ T, G.Adj w v) : False := by
  have dj := d.mono_left t
  have eq := a.six_bound b f dj
  have n : 6 ≤ S.card := by
    rw [eq,card_union_of_disjoint dj,a.three.card_eq,b.three.card_eq]
  have h := a.common n e
  rw [eq] at h
  have wt := (mem_union.mp h).resolve_right (disjoint_left.mp d hw)
  exact (e w wt).ne rfl

theorem Label.meet (a : Label G T (roof G Q)) (b : Active G Q) (f : G.CliqueFree 7) :
    (T ∩ Q).Nonempty := by
  by_contra! h
  have d := disjoint_iff_inter_eq_empty.mpr h
  have n : 7 ≤ (T ∪ Q).card := by
    rw [card_union_of_disjoint d,a.three.card_eq,b.four.card_eq]
  apply no_large f _ n
  intro x hx y hy ne
  have u := union_subset a.sub b.inside
  rcases mem_union.mp hy with t|q
  · exact a.universal t (u hx) ne
  exact mem_roof.mp (u hx) _ q ne

theorem Label.large (a : Label G T (roof G Q)) (b : Active G Q) (n : 6 ≤ (roof G Q).card) :
    (∃ K, G.IsNClique 6 K ∧ Q ⊆ K) ∨ T ⊆ Q := by
  by_cases u : T ⊆ Q
  · exact .inr u
  obtain ⟨x,xt,xq⟩ := not_subset.mp u
  have e := b.four.insert (fun v hv => mem_roof.mp (a.sub xt) v hv (by grind))
  obtain ⟨y,yr,yn⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x Q).card < (roof G Q).card from by rw [e.card_eq]; omega)
  refine .inl ⟨insert y (insert x Q),e.insert ?_,(subset_insert ..).trans (subset_insert ..)⟩
  intro v hv
  have ne : y ≠ v := by rintro rfl; contradiction
  rcases mem_insert.mp hv with rfl|h
  · exact a.universal xt yr ne
  exact mem_roof.mp yr _ h ne

theorem Label.return_original (a : Label G T (roof G Q)) (b : Active G Q)
    (block : Block G (J.erase z)ᶜ Q) (hz : z ∈ Q) (outside : z ∉ T)
    (m : MaxSplit G (J.erase z)) (g : Minimum G) (f : G.CliqueFree 7)
    (r : z ∈ removable G (J.erase z)ᶜ 3)
    (menu : Menu G J y E) (e : z ∈ E) :
    ∃ p ∈ T, Permitted G univ Q p := by
  have i := card_le_card (union_subset a.sub b.inside)
  have l := card_union_add_card_inter T Q
  rw [a.three.card_eq,b.four.card_eq] at l
  by_cases h : 3 ≤ (T ∩ Q).card
  · obtain ⟨v,hv,w⟩ := b.release3 g inter_subset_right h
    exact ⟨v,(mem_inter.mp hv).1,w⟩
  by_cases n : (roof G Q).card = 5
  · obtain ⟨v,hv,w⟩ := b.release2 g inter_subset_right (by omega : 2 ≤ (T ∩ Q).card) n
    exact ⟨v,(mem_inter.mp hv).1,w⟩
  rcases a.large b (by omega) with big|s
  · obtain ⟨v,hv⟩ := a.meet b f
    obtain ⟨t,q⟩ := mem_inter.mp hv
    exact ⟨v,t,block.allow hz q (by rintro rfl; contradiction) m g f r menu e big⟩
  exact b.release3 g s (by rw [a.three.card_eq])

end BK9.Reverse

end

/-! ## Reverse.Groups -/

section
/-! Which cliques persist as fixed groups through the moves. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J P Q R E : Finset V} {x y z : V} {X Y Z : Finset (Finset V)}

def SameGroups (G : SimpleGraph V) (X Y : Finset (Finset V)) : Prop :=
  ∀ Q, Fixed G Q X ↔ Fixed G Q Y

omit [DecidableRel G.Adj] in
theorem SameGroups.refl (G : SimpleGraph V) (X : Finset (Finset V)) : SameGroups G X X :=
  fun _ => Iff.rfl

omit [DecidableRel G.Adj] in
theorem SameGroups.trans (h : SameGroups G X Y) (k : SameGroups G Y Z) :
    SameGroups G X Z := fun _ => (h _).trans (k _)

omit [DecidableRel G.Adj] in
theorem SameGroups.member (h : SameGroups G X Y) : Member G X x ↔ Member G Y x := by
  simp only [Member,h _]

omit [DecidableRel G.Adj] in
theorem SameGroups.touch (h : SameGroups G X Y) : Touch G X x ↔ Touch G Y x := by
  simp only [Touch,h.member]

omit [DecidableRel G.Adj] in
theorem fix_insert (ov : Overlap G) (c : G.IsNClique 6 Q) (h : y ∈ core G Q)
    (Z : Finset (Finset V)) :
    Fixed G R (insert (Q.erase y) Z) ↔ R = Q ∨ Fixed G R Z := by
  constructor
  · rintro ⟨r,x,t,p⟩
    rcases mem_insert.mp p with eq|m
    · left
      by_contra ne
      exact (ov.unique r (core_sub _ _ t)).mpr t
        ⟨R,Q,r,c,ne,erase_subset ..,eq ▸ erase_subset ..⟩
    exact .inr ⟨r,x,t,m⟩
  rintro (rfl|⟨r,x,t,p⟩)
  · exact ⟨c,y,h,mem_insert_self ..⟩
  exact ⟨r,x,t,mem_insert_of_mem p⟩

omit [DecidableRel G.Adj] in
theorem Member.cover (m : Member G X x) (n : Nodes G D X) (hx : x ∈ D) : x ∈ cut X := by
  obtain ⟨Q,⟨c,y,t,p⟩,xq⟩ := m
  obtain ⟨_,_,K,k,u,f⟩ := n _ p
  have h : Hit Q K := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Q.erase y).card by
      rw [(unique_minus c (core_sub _ _ t)).card_eq]; decide)
    exact fun d => disjoint_left.mp d (mem_erase.mp hz).2 (u hz)
  exact mem_biUnion.mpr ⟨Q.erase y,p,f Q c h (mem_inter.mpr ⟨xq,hx⟩)⟩

variable [Fintype V]

theorem Marked.same (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (ov : Overlap G) (f : G.CliqueFree 7) (hz : z ∈ core G Q) :
    SameGroups G X (insert (Q.erase z) Z) := by
  intro R
  rw [a.marks,fix_insert ov a.whole.six (a.is_core s ov f),fix_insert ov a.whole.six hz]

theorem Member.detect (m : Member G X y) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (r : y ∈ removable G Dᶜ 3) :
    ∃ Q E Z, Marked G (insert y D) y X Q E Z := by
  obtain ⟨Q,q,yq⟩ := m
  exact ⟨Q,q.detect s g f q.1 (fun d => disjoint_left.mp d yq yq) yq r⟩

omit [DecidableRel G.Adj] in
theorem new_rem (h : y ∈ removable G (J.erase y)ᶜ 3)
    (hy : y ∈ J) (hz : z ∈ J) : z ∈ removable G (J.erase z)ᶜ 3 := by
  refine mem_removable.mpr ⟨mem_compl.mpr (notMem_erase _ _),?_⟩
  have eq (u : V) (hu : u ∈ J) : (J.erase u)ᶜ.erase u = Jᶜ := by
    ext v
    simp only [mem_erase,mem_compl]
    grind
  rw [eq z hz,← eq y hy]
  exact (mem_removable.mp h).2

theorem Ordinary.away (o : Ordinary G J y X E)
    (s : Stable G (J.erase y) X) (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3)
    (hz : z ∈ E) :
    Stable G (J.erase z) X ∧ z ∈ removable G (J.erase z)ᶜ 3 ∧ ¬ Member G X z := by
  obtain ⟨b,_,zero⟩ := o.options _ hz
  have r := new_rem h hy (o.menu.sub hz)
  refine ⟨s.stays b,r,?_⟩
  rintro ⟨Q,⟨c,u,t,p⟩,zq⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q.erase u).card by
    rw [(unique_minus c (core_sub _ _ t)).card_eq]; decide)
  have xz := (mem_erase.mp ((b.marks.nodes _ p).1 hx)).1
  exact miss_of_deg zero _ (mem_biUnion.mpr ⟨_,p,hx⟩)
    (c.isClique zq (mem_erase.mp hx).2 xz.symm)

end BK9.Reverse

end

/-! ## Reverse.Tags -/

section
/-! Isolated triangles with no contact to a fixed group. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D H Q R T : Finset V} {x y z : V} {X Y : Finset (Finset V)}

structure Tag (G : SimpleGraph V) (X : Finset (Finset V)) (H T : Finset V) : Prop where
  sub : T ⊆ H
  three : G.IsNClique 3 T
  free : ∀ v ∈ T, ¬ Member G X v
  clear : ∀ v ∈ T, ¬ Touch G X v
  closed : ∀ v ∈ T, ∀ w ∈ H, G.Adj v w → w ∈ T

structure Clean (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset (Finset V))
    (H Q : Finset V) : Prop extends Block G H Q where
  free : ∀ v ∈ Q, ¬ Member G X v

omit [DecidableRel G.Adj] in
theorem Tag.groups (a : Tag G X H T) (h : SameGroups G X Y) : Tag G Y H T :=
  ⟨a.sub,a.three,fun x hx m => a.free x hx (h.member.mpr m),
    fun x hx m => a.clear x hx (h.touch.mpr m),a.closed⟩

omit [DecidableRel G.Adj] in
theorem Tag.unique (a : Tag G X H T) (b : Tag G X H Q) (h : Hit T Q) : T = Q := by
  obtain ⟨v,hv,hq⟩ := not_disjoint_iff.mp h
  apply eq_of_subset_of_card_le _ (by rw [b.three.card_eq,a.three.card_eq])
  intro x hx
  by_cases e : v = x
  · exact e ▸ hq
  exact b.closed v hq x (a.sub hx) (a.three.isClique hv hx e)

omit [DecidableRel G.Adj] in
theorem Tag.erase (a : Tag G X H T) (n : y ∉ T) : Tag G X (H.erase y) T :=
  ⟨fun _ hx => mem_erase.mpr ⟨by grind,a.sub hx⟩,a.three,a.free,a.clear,
    fun v hv w hw => a.closed v hv w (mem_erase.mp hw).2⟩

theorem Tag.bound (a : Tag G X H T) (hx : x ∈ T) : degIn G H x ≤ 2 := by
  have h : anchors G H x ⊆ anchors G T x := fun v hv => mem_anchors.mpr
    ⟨a.closed _ hx _ (mem_anchors.mp hv).1 (mem_anchors.mp hv).2,(mem_anchors.mp hv).2⟩
  have k : degIn G H x ≤ degIn G T x := card_le_card h
  have := clique_deg a.three hx
  omega

variable [Fintype V]

theorem Tag.avoid (a : Tag G X Dᶜ T) (h : y ∈ removable G Dᶜ 3)
    (g : Minimum G) (s : Split G D) : y ∉ T := by
  intro t
  have := a.bound t
  have := s.degree g h
  omega

theorem Tag.complete (a : Tag G X (Dᶜ.erase y) T) (h : y ∈ removable G Dᶜ 3)
    (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7) (n : ¬ Tag G X Dᶜ T) :
    Clean G X Dᶜ (insert y T) := by
  have sub := a.sub.trans (erase_subset ..)
  have ex : ∃ v ∈ T, G.Adj y v := by
    by_contra! e
    refine n ⟨sub,a.three,a.free,a.clear,fun v hv w hw j => a.closed v hv w
      (mem_erase.mpr ⟨?_,hw⟩) j⟩
    rintro rfl
    exact e v hv j.symm
  obtain ⟨v,hv,e⟩ := ex
  have no : ¬ Member G X y := fun m => a.clear v hv ⟨y,m,e.symm⟩
  have d := (s.low g f h no).1
  have bad := s.split.1.not_three g
  have rv := low_propagates bad h d.le (sub hv) e
  have all : ∀ x ∈ T, x ∈ removable G Dᶜ 3 := by
    intro x hx
    by_cases ne : v = x
    · exact ne ▸ rv
    exact low_propagates bad rv (s.low g f rv (a.free _ hv)).1.le (sub hx)
      (a.three.isClique hv hx ne)
  have c : G.IsNClique 4 (insert y T) := by
    apply a.three.insert
    intro x hx
    by_contra m
    have u : anchors G Dᶜ x ⊆ anchors G (Dᶜ.erase y) x := by
      intro t ht
      obtain ⟨tH,tx⟩ := mem_anchors.mp ht
      exact mem_anchors.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact m tx.symm,tH⟩,tx⟩
    have l : degIn G Dᶜ x ≤ 2 := (card_le_card u).trans (a.bound hx)
    have := s.split.1.degree g (all x hx)
    omega
  refine ⟨⟨insert_subset (mem_removable.mp h).1 sub,c,?_⟩,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|t
    · exact d
    exact (s.low g f (all _ t) (a.free _ t)).1
  intro x hx
  rcases mem_insert.mp hx with rfl|t
  · exact no
  exact a.free _ t

theorem Clean.clear (a : Clean G X Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (hx : x ∈ Q) : ¬ Touch G X x := by
  rintro ⟨v,m,e⟩
  by_cases d : v ∈ D
  · have h := s.low g f (a.toBlock.rem s.split.1 g hx) (a.free _ hx)
    exact miss_of_deg h.2.1 _ (m.cover s.marks.nodes d) e
  exact a.free _ (a.closed hx (mem_compl.mpr d) e) m

theorem Clean.tag (a : Clean G X Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (hx : x ∈ Q) : Tag G X (Dᶜ.erase x) (Q.erase x) := by
  have t : G.IsNClique 3 (Q.erase x) := by
    refine ⟨fun _ h _ k => a.four.isClique (mem_erase.mp h).2 (mem_erase.mp k).2,?_⟩
    rw [card_erase_of_mem hx,a.four.card_eq]
  exact ⟨erase_subset_erase _ a.sub,t,fun _ h => a.free _ (mem_erase.mp h).2,
    fun _ h => a.clear s g f (mem_erase.mp h).2,
    fun _ h _ k e => mem_erase.mpr ⟨(mem_erase.mp k).1,a.closed (mem_erase.mp h).2
      (mem_erase.mp k).2 e⟩⟩

omit [Fintype V] in
theorem Block.contains (a : Block G H Q) (h : y ∈ removable G H 3) : y ∈ Q := by
  by_contra n
  have u : Q ⊆ H.erase y := fun _ hx => mem_erase.mpr ⟨by grind,a.sub hx⟩
  obtain ⟨c,hc,ha⟩ := (mem_removable.mp h).2
  have r : Set.MapsTo c Q (range 3) := fun _ h => mem_range.mpr (hc _ (u h))
  have i : Set.InjOn c Q := by
    intro w h v k eq
    by_contra ne
    exact ha _ (u h) _ (u k) (a.four.isClique h k ne) eq
  have := card_le_card_of_injOn c r i
  rw [a.four.card_eq,card_range] at this
  omega

end BK9.Reverse

end

/-! ## Reverse.Frame -/

section
/-! The designation is a removable vertex. Whenever there is an isolated
ordinary four-clique the designation must be permitted there. -/
open Finset
namespace BK9.Reverse
open K6Free

structure Board (V : Type) where
  D : Finset V
  X : Finset (Finset V)
  y : V
  deriving Fintype

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T : Finset V} {x y z : V} {X : Finset (Finset V)} {b : Board V}

def Board.H (b : Board V) := b.Dᶜ
def Board.U (b : Board V) := b.H.erase b.y

structure Focus (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) (y : V) : Prop where
  stable : Stable G D X
  rem : y ∈ removable G Dᶜ 3
  use : ∀ Q, Clean G X Dᶜ Q → Permitted G univ Q y

def Valid (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) :=
  Focus G b.D b.X b.y

theorem Clean.eq (a : Clean G X Dᶜ Q) (b : Clean G X Dᶜ R)
    (r : y ∈ removable G Dᶜ 3) : Q = R := by
  rw [← a.toBlock.mark_eq (a.toBlock.contains r),← b.toBlock.mark_eq (b.toBlock.contains r)]

theorem Clean.exists_focus (a : Clean G X Dᶜ Q) (s : Stable G D X)
    (g : Minimum G) (p : Permitted G univ Q y) : Focus G D X y := by
  have r := a.toBlock.rem s.split.1 g p.1
  exact ⟨s,r,fun _ b => a.eq b r ▸ p⟩

theorem Stable.focus (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7) :
    ∃ y, Focus G D X y := by
  by_cases n : ∃ Q, Clean G X Dᶜ Q
  · obtain ⟨Q,a⟩ := n
    have u := a.toBlock.active s g f a.free
    obtain ⟨y,_,p⟩ := u.release3 g Subset.rfl (by rw [a.four.card_eq]; decide)
    exact ⟨y,a.exists_focus s g p⟩
  obtain ⟨y,h⟩ := s.split.1.2
  exact ⟨y,s,h,fun _ a => False.elim (n ⟨_,a⟩)⟩

theorem Member.focus (a : Member G X y) (s : Stable G D X) (r : y ∈ removable G Dᶜ 3) :
    Focus G D X y :=
  ⟨s,r,fun _ b => False.elim (b.free y (b.toBlock.contains r) a)⟩

theorem Focus.choices (a : Focus G D X y) (g : Minimum G) (f : G.CliqueFree 7)
    (r : z ∈ removable G Dᶜ 3) (m : Member G X z ∨ Touch G X z) :
    (∀ T, Tag G X (Dᶜ.erase y) T ↔ Tag G X (Dᶜ.erase z) T) ∧ Focus G D X z := by
  have n : ∀ Q, ¬ Clean G X Dᶜ Q := by
    intro Q q
    have t := q.toBlock.contains r
    exact m.elim (q.free _ t) (q.clear a.stable g f t)
  refine ⟨fun T => ?_,a.stable,r,fun Q q => False.elim (n Q q)⟩
  have eq (v : V) (h : v ∈ removable G Dᶜ 3) :
      Tag G X (Dᶜ.erase v) T ↔ Tag G X Dᶜ T := by
    constructor
    · intro t
      by_contra k
      exact n _ (t.complete h a.stable g f k)
    exact fun t => t.erase (t.avoid h g a.stable.split.1)
  exact (eq y a.rem).trans (eq z r).symm

noncomputable def tags (G : SimpleGraph V) (X : Finset (Finset V)) (H : Finset V) := by
  classical
  exact (univ : Finset (Finset V)).filter (Tag G X H)

omit [DecidableRel G.Adj] in
theorem mem_tags : T ∈ tags G X D ↔ Tag G X D T := by
  classical
  simp [tags]

theorem Clean.tag_set (a : Clean G X Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (h : y ∈ Q) :
    tags G X (Dᶜ.erase y) = insert (Q.erase y) (tags G X Dᶜ) := by
  ext T
  rw [mem_insert,mem_tags,mem_tags]
  constructor
  · intro t
    by_cases n : Tag G X Dᶜ T
    · exact .inr n
    have r := a.toBlock.rem s.split.1 g h
    have e := (t.complete r s g f n).eq a r
    have u : y ∉ T := fun m => (mem_erase.mp (t.sub m)).1 rfl
    exact .inl (by rw [← e,erase_insert u])
  rintro (rfl|k)
  · exact a.tag s g f h
  exact k.erase (k.avoid (a.toBlock.rem s.split.1 g h) g s.split.1)

theorem Clean.fresh (a : Clean G X Dᶜ Q) (_h : y ∈ Q) : Q.erase y ∉ tags G X Dᶜ := by
  intro t
  have m := mem_tags.mp t
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q.erase y).card by rw [m.three.card_eq]; decide)
  have := m.bound hx
  have := a.tight _ (mem_erase.mp hx).2
  omega

end BK9.Reverse

end

/-! ## Reverse.Ledger -/

section
/-! Unused triangles have weight |V| + 1. Once used, a triangle has a
well-defined support. Its weight can only decrease upon a new use. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q S T W D R : Finset V} {x y z : V} {X : Finset (Finset V)} {b c d : Board V}

noncomputable def weight (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ := by
  classical
  exact if h : ∃ S, Label G T S then h.choose.card else Fintype.card V + 1

theorem Label.weight_eq (g : Minimum G) (l : Label G T S) : weight G T = S.card := by
  classical
  have h : ∃ S, Label G T S := ⟨_,l⟩
  rw [weight,dite_eq_left h,h.choose_spec.unique l g]

theorem Active.weight_le (a : Active G Q) (g : Minimum G) (h : T ⊆ Q) :
    (roof G Q).card ≤ weight G T ∧ (weight G T ≤ (roof G Q).card → Label G T (roof G Q)) := by
  classical
  by_cases n : ∃ S, Label G T S
  · obtain ⟨S,l⟩ := n
    have s := l.limits g a h
    rw [l.weight_eq g]
    exact ⟨card_le_card s,fun d => eq_of_subset_of_card_le s d ▸ l⟩
  rw [weight,dite_eq_right n]
  have := card_le_univ (roof G Q)
  omega

def Present (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) (S : Finset V) :=
  ∃ T ∈ tags G b.X b.U, Label G T S

noncomputable def total (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) :=
  ∑ T ∈ tags G b.X b.U, weight G T

structure Ready (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) : Prop where
  focus : Focus G b.D b.X b.y
  least : ∀ c, Valid G c → total G b ≤ total G c

structure Align (G : SimpleGraph V) [DecidableRel G.Adj] (b c : Board V) : Prop where
  groups : SameGroups G b.X c.X
  labels : ∀ S, Present G b S ↔ Present G c S

theorem Align.refl (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) : Align G b b :=
  ⟨SameGroups.refl _ _,fun _ => Iff.rfl⟩

theorem Align.trans (a : Align G b c) (e : Align G c d) : Align G b d :=
  ⟨a.groups.trans e.groups,fun S => (a.labels S).trans (e.labels S)⟩

theorem Minimum.ready (g : Minimum G) (f : G.CliqueFree 7) : ∃ b, Ready G b := by
  classical
  obtain ⟨D,X,s⟩ := g.stable
  obtain ⟨y,r⟩ := s.focus g f
  let A := univ.filter (Valid G)
  have t : Board.mk D X y ∈ A := mem_filter.mpr ⟨mem_univ _,r⟩
  obtain ⟨b,h,m⟩ := exists_min_image A (total G) ⟨_,t⟩
  exact ⟨b,(mem_filter.mp h).2,fun c v => m c (mem_filter.mpr ⟨mem_univ _,v⟩)⟩

theorem Ready.equal (a : Ready G b) (v : Valid G c) (e : total G b = total G c) :
    Ready G c :=
  ⟨v,fun x h => e ▸ a.least x h⟩

theorem Ready.transfer (a : Ready G b) (v : Valid G c)
    (s : SameGroups G b.X c.X) (e : tags G b.X b.U = tags G c.X c.U) :
    Ready G c ∧ Align G b c := by
  refine ⟨a.equal v (by unfold total; rw [e]),s,fun T => ?_⟩
  unfold Present
  rw [e]

theorem Ready.change (a : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (r : z ∈ removable G b.H 3) (t : Member G b.X z ∨ Touch G b.X z) :
    Ready G ⟨b.D,b.X,z⟩ ∧ Align G b ⟨b.D,b.X,z⟩ := by
  obtain ⟨e,w⟩ := a.focus.choices g f r t
  refine a.transfer w (SameGroups.refl _ _) ?_
  ext T
  rw [mem_tags,mem_tags]
  exact e T

theorem Ready.off (a : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (s : Stable G D b.X) (r : z ∈ removable G Dᶜ 3) (m : b.U = Dᶜ.erase z)
    (q : Clean G b.X Dᶜ Q) (h : Permitted G univ Q x) :
    Label G (Q.erase z) (roof G Q) ∧ Ready G ⟨D,b.X,x⟩ ∧ Align G b ⟨D,b.X,x⟩ := by
  have c := q.toBlock.active s g f q.free
  have zq := q.toBlock.contains r
  have yq := h.1
  have v : Valid G ⟨D,b.X,x⟩ := q.exists_focus s g h
  have w : Label G (Q.erase x) (roof G Q) := ⟨Q,x,c,h,rfl,rfl⟩
  let n := ∑ T ∈ tags G b.X Dᶜ, weight G T
  have old : total G b = weight G (Q.erase z) + n := by
    rw [total,m,q.tag_set s g f zq,sum_insert (q.fresh zq)]
  have new : total G ⟨D,b.X,x⟩ = (roof G Q).card + n := by
    change (∑ T ∈ tags G b.X (Dᶜ.erase x), weight G T) = _
    rw [q.tag_set s g f yq,sum_insert (q.fresh yq),w.weight_eq g]
  have l := a.least _ v
  obtain ⟨le,rw'⟩ := c.weight_le g (erase_subset z Q)
  have u := rw' (by omega)
  refine ⟨u,a.equal v (by omega),SameGroups.refl _ _,fun S => ?_⟩
  change (∃ T ∈ tags G b.X b.U, Label G T S) ↔
    (∃ T ∈ tags G b.X (Dᶜ.erase x), Label G T S)
  rw [m,q.tag_set s g f zq,q.tag_set s g f yq]
  simp only [exists_mem_insert]
  exact or_congr ⟨fun t => u.unique t g ▸ w,fun t => w.unique t g ▸ u⟩ Iff.rfl

end BK9.Reverse

end

/-! ## Reverse.Walk -/

section
/-! Reachability from one reference state. The order used below is the
least number of steps to an entrance. No covering walk is necessary. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J Q R T E : Finset V} {x y z : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

structure Step (G : SimpleGraph V) [DecidableRel G.Adj] (b c : Board V) (y z : V) : Prop where
  target : Ready G c
  agree : Align G b c
  fromH : y ∈ removable G b.H 3
  toH : z ∈ removable G c.H 3
  same : b.H.erase y = c.H.erase z
  kind : Member G b.X y ↔ Member G c.X z

inductive Walk (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) :
    ℕ → Board V → Prop
  | start (r : Ready G a) : Walk G a 0 a
  | next {n b c y z} (w : Walk G a n b) (s : Step G b c y z) : Walk G a (n+1) c

def Reaches (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) :=
  ∃ i, Walk G a i b

theorem Walk.ready (w : Walk G a i b) : Ready G b := by
  cases w with
  | start r => exact r
  | next _ s => exact s.target

theorem Walk.agree (w : Walk G a i b) : Align G a b := by
  induction w with
  | start => exact Align.refl ..
  | next _ s ih => exact ih.trans s.agree

theorem Reaches.agree (w : Reaches G a b) : Align G a b := w.choose_spec.agree
theorem Reaches.ready (w : Reaches G a b) : Ready G b := w.choose_spec.ready
theorem Reaches.step (w : Reaches G a b) (s : Step G b c y z) : Reaches G a c :=
  ⟨_,Walk.next w.choose_spec s⟩

theorem Step.old (s : Step G b c y z) (h : x ∈ b.H) (n : x ≠ y) : x ∈ c.H := by
  have u := mem_erase.mpr ⟨n,h⟩
  rw [s.same] at u
  exact (mem_erase.mp u).2

theorem Step.new (s : Step G b c y z) (h : x ∈ c.H) (n : x ≠ z) : x ∈ b.H := by
  have u := mem_erase.mpr ⟨n,h⟩
  rw [← s.same] at u
  exact (mem_erase.mp u).2

omit [DecidableRel G.Adj] in
theorem dual (h : y ∈ J) : (J.erase y)ᶜ.erase y = Jᶜ := by
  ext v
  simp only [mem_erase,mem_compl]
  grind

omit [DecidableRel G.Adj] in
theorem Board.outside (m : y ∈ removable G b.H 3) :
    (insert y b.D).erase y = b.D :=
  erase_insert (mem_compl.mp (mem_removable.mp m).1)

omit [DecidableRel G.Adj] in
theorem Board.opened (m : y ∈ removable G b.H 3) :
    b.H.erase y = (insert y b.D)ᶜ := by
  rw [← dual (mem_insert_self y b.D),Board.outside m]
  rfl

theorem Ready.repoint (r : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (m : y ∈ removable G b.H 3) (h : Member G b.X y ∨ Touch G b.X y) :
    Step G b ⟨b.D,b.X,y⟩ y y := by
  obtain ⟨n,k⟩ := r.change g f m h
  exact ⟨n,k,m,m,rfl,Iff.rfl⟩

theorem Ready.marked (r : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (m : y ∈ removable G b.H 3) (h : Member G b.X y) :
    ∃ Q E, Fixed G Q b.X ∧ E ⊆ Q ∧ y ∈ E ∧ 2 ≤ E.card ∧
      ∀ z ∈ E, ∃ c, Step G b c y z := by
  obtain ⟨r',k⟩ := r.change g f m (.inl h)
  let J := insert y b.D
  have sy : J.erase y = b.D := Board.outside m
  have hy : y ∈ J := mem_insert_self ..
  have v : y ∈ removable G (J.erase y)ᶜ 3 := by rw [sy]; exact m
  have s := r.focus.stable
  have t : Stable G (J.erase y) b.X := by rw [sy]; exact s
  obtain ⟨Q,E,Z,u⟩ := h.detect s g f m
  have ov := g.overlap f
  obtain ⟨iy,l,_,o⟩ := u.release t g f v
  refine ⟨Q,E ∩ core G Q,u.fixed t ov f,inter_subset_left.trans u.sub,iy,l,fun z hz => ?_⟩
  let Y := insert (Q.erase z) Z
  let c : Board V := ⟨J.erase z,Y,z⟩
  have zq := u.sub (mem_inter.mp hz).1
  have zj := u.whole.sub zq
  have no := new_rem v hy zj
  have e : SameGroups G b.X Y := u.same t ov f (mem_inter.mp hz).2
  have mem : Member G Y z := ⟨Q,(e _).mp (u.fixed t ov f),zq⟩
  have ok : Valid G c := mem.focus (o z hz) no
  have ueq : b.H.erase y = c.H.erase z :=
    (Board.opened m).trans (dual zj).symm
  have e' : tags G b.X (b.H.erase y) = tags G c.X c.U := by
    change _ = tags G Y (c.H.erase z)
    rw [ueq]
    ext T
    rw [mem_tags,mem_tags]
    exact ⟨fun t => t.groups e,fun t => t.groups (fun Q => (e Q).symm)⟩
  obtain ⟨w,al⟩ := r'.transfer ok e e'
  exact ⟨c,w,k.trans al,m,no,ueq,iff_of_true h mem⟩

end BK9.Reverse

end

/-! ## Reverse.Steps -/

section
/-! The ordinary moves are all available, including a change of designation
at a newly formed clean four-clique. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T E : Finset V} {x y z : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

def Board.J (b : Board V) := insert b.y b.D

structure Play (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) (E : Finset V)
    : Prop where
  ready : Ready G b
  free : ¬ Member G b.X b.y
  opt : Ordinary G b.J b.y b.X E

theorem Ready.play (r : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (o : ¬ Member G b.X b.y) : ∃ E, Play G b E := by
  obtain ⟨E,m⟩ := r.focus.stable.ordinary g f r.focus.rem o
  exact ⟨E,r,o,m⟩

theorem Play.arrival (p : Play G b E) (h : z ∈ E) :
    Stable G (b.J.erase z) b.X ∧ z ∈ removable G (b.J.erase z)ᶜ 3 ∧
    ¬ Member G b.X z ∧ b.U = (b.J.erase z)ᶜ.erase z := by
  have m := p.ready.focus.rem
  have t : b.J.erase b.y = b.D := Board.outside (b := b) m
  obtain ⟨s,r,o⟩ := p.opt.away (by rw [t]; exact p.ready.focus.stable)
    (mem_insert_self ..) (by rw [t]; exact m) h
  exact ⟨s,r,o,(Board.opened (b := b) m).trans (dual (p.opt.menu.sub h)).symm⟩

theorem Play.release (p : Play G b E) (g : Minimum G) (f : G.CliqueFree 7)
    (h : z ∈ E) (q : Clean G b.X (b.J.erase z)ᶜ Q)
    (u : Permitted G univ Q x) :
    Label G (Q.erase z) (roof G Q) ∧ Step G b ⟨b.J.erase z,b.X,x⟩ b.y z := by
  obtain ⟨s,r,o,m⟩ := p.arrival h
  obtain ⟨l,k,e⟩ := p.ready.off g f s r m q u
  exact ⟨l,k,e,p.ready.focus.rem,r,m,iff_of_false p.free o⟩

theorem Play.enter (p : Play G b E) (g : Minimum G) (f : G.CliqueFree 7)
    (h : z ∈ E) : ∃ x, Step G b ⟨b.J.erase z,b.X,x⟩ b.y z := by
  obtain ⟨s,r,o,m⟩ := p.arrival h
  by_cases n : ∃ Q, Clean G b.X (b.J.erase z)ᶜ Q
  · obtain ⟨Q,q⟩ := n
    have a := q.toBlock.active s g f q.free
    obtain ⟨x,_,u⟩ := a.release3 g Subset.rfl (by rw [q.four.card_eq]; decide)
    exact ⟨x,(p.release g f h q u).2⟩
  have v : Valid G ⟨b.J.erase z,b.X,z⟩ :=
    ⟨s,r,fun _ q => False.elim (n ⟨_,q⟩)⟩
  obtain ⟨k,e⟩ := p.ready.transfer v (SameGroups.refl _ _) (congrArg (tags G b.X) m)
  exact ⟨z,k,e,p.ready.focus.rem,r,m,iff_of_false p.free o⟩

theorem Play.contact (p : Play G b E) (g : Minimum G) (f : G.CliqueFree 7)
    (h : z ∈ E) (m : Member G b.X x) (e : G.Adj z x) :
    x ∈ removable G (b.J.erase z)ᶜ 3 := by
  obtain ⟨s,r,o,_⟩ := p.arrival h
  have t := s.low g f r o
  have u : x ∈ (b.J.erase z)ᶜ :=
    mem_compl.mpr fun k => miss_of_deg t.2.1 _ (m.cover s.marks.nodes k) e
  exact low_propagates (s.split.1.not_three g) r t.1.le u e

theorem Stable.contacts (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (r : z ∈ removable G Dᶜ 3) (o : ¬ Member G X z)
    (m : Member G X x) (e : G.Adj z x) : x ∈ removable G Dᶜ 3 := by
  have t := s.low g f r o
  have u : x ∈ Dᶜ := mem_compl.mpr fun k => miss_of_deg t.2.1 _ (m.cover s.marks.nodes k) e
  exact low_propagates (s.split.1.not_three g) r t.1.le u e

end BK9.Reverse

end

/-! ## Reverse.Entry -/

section
/-! Earliest entrances. We charge a reference neighbour if it belongs to
a critical three-colour obstruction at some earliest entrance. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T E L : Finset V} {x y z p : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

structure Entry (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V)
    (p : V) (i : ℕ) (b : Board V) (L : Finset V) : Prop where
  walk : Walk G a i b
  here : p ∈ b.H
  first : ∀ j c, Walk G a j c → p ∈ c.H → i ≤ j
  sub : L ⊆ b.H
  crit : Crit G 3 L

def Charged (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (x : V) : Prop :=
  x ∈ a.H ∧ ¬ Member G a.X x ∧ ∃ p, Member G a.X p ∧ G.Adj x p ∧
    ∃ i b L, Entry G a p i b L ∧ x ∈ L

def Fresh (G : SimpleGraph V) (a : Board V) (x : V) : Prop :=
  x ∈ a.D ∧ ¬ Member G a.X x ∧ Touch G a.X x

def Original (G : SimpleGraph V) (a : Board V) (x : V) : Prop :=
  x ∈ a.D ∧ Member G a.X x

theorem earliest (g : Minimum G) (w : Walk G a j c) (h : p ∈ c.H) :
    ∃ i b L, Entry G a p i b L ∧ i ≤ j := by
  classical
  let P : ℕ → Prop := fun i => ∃ b, Walk G a i b ∧ p ∈ b.H
  have ex : ∃ i, P i := ⟨j,c,w,h⟩
  obtain ⟨b,u,t⟩ := Nat.find_spec ex
  obtain ⟨L,l,m⟩ := exists_crit b.H (u.ready.focus.stable.split.1.not_three g)
  exact ⟨_,b,L,⟨u,t,fun i d r h => Nat.find_min' ex ⟨d,r,h⟩,l,m⟩,Nat.find_min' ex ⟨c,w,h⟩⟩

theorem Entry.last (e : Entry G a p i b L) (h : p ∈ a.D) :
    ∃ j c y, i = j+1 ∧ Walk G a j c ∧ Step G c b y p := by
  cases w : i with
  | zero =>
    have u := w ▸ e.walk
    cases u
    exact False.elim (mem_compl.mp e.here h)
  | succ n =>
    have u : Walk G a (n+1) b := w ▸ e.walk
    cases u with
    | @next n c _ y z v s =>
      have eq : p = z := by
        by_contra no
        have := e.first _ _ v (s.new e.here no)
        omega
      subst z
      exact ⟨_,_,_,rfl,v,s⟩

theorem Entry.rem (e : Entry G a p i b L) (h : p ∈ a.D) : p ∈ removable G b.H 3 := by
  obtain ⟨_,_,_,_,_,s⟩ := e.last h
  exact s.toH

theorem Entry.min_deg (e : Entry G a p i b L) (h : p ∈ a.D) : 3 ≤ degIn G L p := by
  have m := (mem_removable.mp (e.rem h)).2
  apply e.crit.le_degIn
  by_contra n
  exact e.crit.1 (m.mono fun v hv => mem_erase.mpr ⟨by grind,e.sub hv⟩)

theorem Entry.earlier (e : Entry G a p i b L) (h : p ∈ a.D) (hx : x ∈ b.H)
    (ne : x ≠ p) : ∃ j c, j < i ∧ Walk G a j c ∧ x ∈ c.H := by
  obtain ⟨j,c,_,eq,w,s⟩ := e.last h
  exact ⟨j,c,by omega,w,s.new hx ne⟩

theorem Walk.precedes (g : Minimum G) (f : G.CliqueFree 7)
    (w : Walk G a i b) (xo : x ∈ a.D) (hx : x ∈ b.H) (no : ¬ Member G a.X x)
    (pm : Member G a.X p) (adj : G.Adj x p) :
    ∃ j c, j ≤ i ∧ Walk G a j c ∧ p ∈ c.H := by
  induction w with
  | start => exact False.elim (mem_compl.mp hx xo)
  | @next n b c y z u s ih =>
    by_cases ne : x = z
    · subst z
      have v := u.next s
      have m := v.agree.groups
      have r := v.ready.focus.stable.contacts g f s.toH
        (fun t => no (m.member.mpr t)) (m.member.mp pm) adj
      exact ⟨_,c,le_rfl,v,(mem_removable.mp r).1⟩
    obtain ⟨j,d,l,k,t⟩ := ih (s.new hx ne)
    exact ⟨j,d,by omega,k,t⟩

theorem Entry.no_original (e : Entry G a p i b L) (g : Minimum G) (f : G.CliqueFree 7)
    (h : Original G a p) (hx : x ∈ a.D) (n : ¬ Member G a.X x) (adj : G.Adj x p) :
    x ∉ b.H := by
  intro t
  obtain ⟨j,c,l,w,u⟩ := e.earlier h.1 t adj.ne
  obtain ⟨k,d,r,m,v⟩ := w.precedes g f hx u n h.2 adj
  exact (e.first _ _ m v).not_gt (r.trans_lt l)

end BK9.Reverse

end

/-! ## Reverse.Priorities -/

section
/-! Displacement priorities. Only three vertex counts precede the final
triangle comparison. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T E L : Finset V} {x y z p : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

noncomputable def count (P : V → Prop) (H : Finset V) : ℕ := by
  classical
  exact (H.filter P).card

omit [Fintype V] in
theorem count_swap (P : V → Prop) (h : y ∈ D) :
    count P D = count P (D.erase y) + (@decide (P y) (Classical.propDecidable _)).toNat := by
  classical
  have a (S : Finset V) (n : y ∉ S) :
      count P (insert y S) = count P S + (decide (P y)).toNat := by
    by_cases p : P y <;> simp [count,filter_insert,p,n]
  have k := a (D.erase y) (notMem_erase _ _)
  rwa [insert_erase h] at k

theorem Step.delta (s : Step G b c y z) (P : V → Prop) :
    count P b.H + (@decide (P z) (Classical.propDecidable _)).toNat =
    count P c.H + (@decide (P y) (Classical.propDecidable _)).toNat := by
  rw [count_swap P (mem_removable.mp s.fromH).1,count_swap P (mem_removable.mp s.toH).1,s.same]
  omega

theorem Step.tie (s : Step G b c y z) {P : V → Prop} (h : P y ↔ P z) :
    count P b.H = count P c.H := by
  have := s.delta P
  by_cases t : P y
  · simp [t,h.mp t] at this; exact this
  simp [t,mt h.mpr t] at this
  omega

theorem Step.up (s : Step G b c y z) {P : V → Prop} (h : ¬ P y) (t : P z) :
    count P b.H < count P c.H := by
  have := s.delta P
  simp [h,t] at this
  omega

theorem Step.down (s : Step G b c y z) {P : V → Prop} (h : P y) (t : ¬ P z) :
    count P c.H < count P b.H := by
  have := s.delta P
  simp [h,t] at this
  omega

structure Displaced (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) : Prop where
  reach : Reaches G a b
  orig : ∀ c, Reaches G a c → count (Original G a) c.H ≤ count (Original G a) b.H

structure Top (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) : Prop
    extends Displaced G a b where
  fresh : ∀ c, Displaced G a c → count (Fresh G a) c.H ≤ count (Fresh G a) b.H
  charge : ∀ c, Displaced G a c → count (Fresh G a) b.H ≤ count (Fresh G a) c.H →
    count (Charged G a) b.H ≤ count (Charged G a) c.H

theorem Ready.top (r : Ready G a) : ∃ b, Top G a b := by
  classical
  let B := univ.filter (Reaches G a)
  have d : a ∈ B := mem_filter.mpr ⟨mem_univ _,0,Walk.start r⟩
  obtain ⟨v,vb,o⟩ := exists_max_image B (fun b => count (Original G a) b.H) ⟨a,d⟩
  have u : Displaced G a v := ⟨(mem_filter.mp vb).2,
    fun c h => o _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  let C := univ.filter (Displaced G a)
  have vc : v ∈ C := mem_filter.mpr ⟨mem_univ _,u⟩
  obtain ⟨w,wc,f⟩ := exists_max_image C (fun b => count (Fresh G a) b.H) ⟨v,vc⟩
  let D := C.filter (fun b => count (Fresh G a) w.H ≤ count (Fresh G a) b.H)
  have wd : w ∈ D := mem_filter.mpr ⟨wc,le_rfl⟩
  obtain ⟨b,bd,i⟩ := exists_min_image D (fun b => count (Charged G a) b.H) ⟨w,wd⟩
  obtain ⟨bc,l⟩ := mem_filter.mp bd
  have high : ∀ c, Displaced G a c → count (Fresh G a) c.H ≤ count (Fresh G a) b.H :=
    fun c h => (f _ (mem_filter.mpr ⟨mem_univ _,h⟩)).trans l
  exact ⟨b,(mem_filter.mp bc).2,high,fun c h e => i _ (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,h⟩,l.trans e⟩)⟩

theorem Displaced.keep (t : Displaced G a b) (s : Step G b c y z)
    (h : ¬ Member G b.X y) : Displaced G a c := by
  have l : ¬ Original G a y := fun e => h (t.reach.agree.groups.member.mp e.2)
  have u : ¬ Original G a z := fun e =>
    h (s.kind.mpr ((t.reach.step s).agree.groups.member.mp e.2))
  exact ⟨t.reach.step s,fun d r => (t.orig d r).trans (s.tie (iff_of_false l u)).le⟩

theorem Top.keep (t : Top G a b) (s : Step G b c y z)
    (h : ¬ Member G b.X y) (fy : ¬ Fresh G a y) (cz : ¬ Charged G a z) :
    Top G a c := by
  have d := t.toDisplaced.keep s h
  have no : ¬ Fresh G a z := fun u => (s.up fy u).not_ge (t.fresh _ d)
  have e := s.tie (iff_of_false fy no)
  have n : ¬ Charged G a y := fun u => (s.down u cz).not_ge (t.charge _ d e.le)
  have k := s.tie (iff_of_false n cz)
  exact ⟨d,fun v w => (t.fresh _ w).trans e.le,fun v w l => k.ge.trans (t.charge v w (e.le.trans l))⟩

end BK9.Reverse

end
