import Seven.Witnesses

/-! Local hypotheses for permitting departures. Ordinary means that a
vertex belongs to none of the fixed groups. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J Q R A E : Finset V} {y x p z : V} {X : Finset (Finset V)}

def Member (G : SimpleGraph V) (X : Finset (Finset V)) (x : V) : Prop :=
  ∃ Q, Fixed G Q X ∧ x ∈ Q

def Touch (G : SimpleGraph V) (X : Finset (Finset V)) (x : V) : Prop :=
  ∃ v, Member G X v ∧ G.Adj x v

structure Block (G : SimpleGraph V) [DecidableRel G.Adj] (H Q : Finset V) : Prop where
  sub : Q ⊆ H
  four : G.IsNClique 4 Q
  tight : ∀ x ∈ Q, degIn G H x = 3

theorem Block.closed (a : Block G D Q) (hx : x ∈ Q) (hy : y ∈ D)
    (h : G.Adj x y) : y ∈ Q := by
  have u : anchors G Q x ⊆ anchors G D x := filter_subset_filter _ a.sub
  have l : degIn G D x ≤ degIn G Q x := by
    have := clique_deg a.four hx
    rw [a.tight _ hx]
    omega
  have e := eq_of_subset_of_card_le u l
  have m : y ∈ anchors G Q x := by rw [e]; exact mem_anchors.mpr ⟨hy,h⟩
  exact (mem_anchors.mp m).1

theorem Block.mark_eq (b : Block G D Q) (hy : y ∈ Q) : markSet G (D.erase y) y = Q := by
  apply Subset.antisymm
  · intro v hv
    rcases mem_insert.mp hv with rfl|ha
    · exact hy
    obtain ⟨h,e⟩ := mem_anchors.mp ha
    exact b.closed hy (mem_erase.mp h).2 e
  · intro v hv
    by_cases h : v = y
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_anchors.mpr ⟨mem_erase.mpr ⟨h,b.sub hv⟩,
        b.four.isClique hy hv (Ne.symm h)⟩)

variable [Fintype V]

def Active (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Prop :=
  ∃ y D R, Face G univ y D R ∧ Q = markSet G R y

theorem Stable.ordinary (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (hy : y ∈ removable G Dᶜ 3) (no : ¬ Member G X y) :
    ∃ E, Ordinary G (insert y D) y X E := by
  have n := mem_compl.mp (mem_removable.mp hy).1
  have s' : Stable G ((insert y D).erase y) X := by rwa [erase_insert n]
  have h' : y ∈ removable G ((insert y D).erase y)ᶜ 3 := by rwa [erase_insert n]
  rcases s'.toBest.moves g f (mem_insert_self ..) h' with h|⟨Q,E,Z,a⟩
  · exact h
  exact False.elim (no ⟨Q,a.fixed s' (g.overlap f) f,a.present⟩)

theorem Stable.low (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7)
    (hy : y ∈ removable G Dᶜ 3) (no : ¬ Member G X y) :
    degIn G Dᶜ y = 3 ∧ degIn G (cut X) y = 0 ∧ degIn G D y = 6 := by
  obtain ⟨_,o⟩ := s.ordinary g f hy no
  have hi := o.full
  rw [degIn_insert_self] at hi
  have h := (s.split.1.feasible hy).degIn_add_le.trans (g.degree_le y)
  rw [degIn_erase_self] at h
  have := s.split.1.degree g hy
  exact ⟨by omega,o.miss,hi⟩

theorem Block.rem (b : Block G Dᶜ Q) (s : Split G D) (g : Minimum G)
    (hx : x ∈ Q) : x ∈ removable G Dᶜ 3 := by
  obtain ⟨v,hv⟩ := s.2
  have vq : v ∈ Q := by
    by_contra no
    have sub : Q ⊆ Dᶜ.erase v :=
      fun u hu => mem_erase.mpr ⟨by grind,b.sub hu⟩
    obtain ⟨c,hc,ha⟩ := (mem_removable.mp hv).2
    have r : Set.MapsTo c Q (range 3) := fun _ h => mem_range.mpr (hc _ (sub h))
    have i : Set.InjOn c Q := by
      intro a h u k eq
      by_contra ne
      exact ha _ (sub h) _ (sub k) (b.four.isClique h k ne) eq
    have := card_le_card_of_injOn c r i
    rw [b.four.card_eq,card_range] at this
    omega
  by_cases e : v = x
  · exact e ▸ hv
  exact low_propagates (s.not_three g) hv (b.tight _ vq).le (b.sub hx)
    (b.four.isClique vq hx e)

theorem Block.active (b : Block G Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (no : ∀ v ∈ Q, ¬ Member G X v) : Active G Q := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by rw [b.four.card_eq]; decide)
  have eq := b.mark_eq hv
  refine ⟨v,D,Dᶜ.erase v,⟨s.split.1.feasible (b.rem s.split.1 g hv),?_,?_,?_,?_⟩,eq.symm⟩
  · rw [eq,insert_erase (b.sub hv)]
    exact ⟨b.four,b.tight⟩
  · rw [eq]
    exact fun h => (s.low g f (b.rem s.split.1 g h) (no _ h)).2.2
  · rw [eq]
    exact fun h => s.split.1.not_five g (b.rem s.split.1 g h)
  · rw [eq]
    exact fun x hx => mem_compl.mp (b.sub hx)

end BK9.Reverse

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

/-! Generalise the argument in BK9/Witnesses.lean (next_mark).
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
