import TrialTree

/-! # Reverse trials exclude missed witness neighbours -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}


omit [Fintype V] in
/-- Charge one distinct extra neighbour for each tree lost on reinsertion. -/
theorem paid (out : v ∉ X) (sub : T ⊆ anchors G X v)
    (pay : ∀ C ∈ lost G X v, ∃ u ∈ C, G.Adj v u ∧ u ∉ T) :
    cost G X + T.card ≤ cost G (insert v X) := by
  classical
  let _ : Nonempty V := ⟨v⟩
  choose! f mem adj off using pay
  have before (C) (hc : C ∈ lost G X v) := (mem_sdiff.mp hc).1
  have le : (lost G X v).card ≤ (anchors G X v \ T).card := by
    apply card_le_card_of_injOn f
    · exact fun C hc => mem_sdiff.mpr ⟨mem_anchors.mpr
        ⟨(mem_counted.mp (before _ hc)).1 (mem C hc),adj C hc⟩,off C hc⟩
    intro C hc D hd eq
    exact counted_unique (before C hc) (before D hd) (mem C hc) (eq.symm ▸ mem D hd)
  have bound := (Nat.add_le_add_right le _).trans (card_sdiff_add_card_eq_card sub).le
  have eq := Partition.balance G X v
  unfold cost
  rw [edges_insert out]
  unfold degIn
  omega

structure Trial (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (x w : V) : Prop where
  cur : (P.chosen G r).current K s
  rel : Release G (s b) x
  clear : P.clear G s b x
  hit : w ∈ anchors G (s (!b)) x
  next : (P.chosen G r).current K (exchange s b x w)

namespace Trial
variable (t : P.Trial G r K s b x w) (m : Reverse.Minimum G) (sel : P.Selected G r K)

include t in
theorem out : w ∉ s b :=
  Finset.disjoint_right.mp (t.cur.1.1.1 b).1.disj (mem_anchors.mp t.hit).1

include t m in
theorem reverse : P.Trial G r K (exchange s b x w) b w x := by
  have cs := t.cur.1.1
  have ct := t.next.1.1
  obtain ⟨rw,h⟩ := return_release m cs.1 t.rel t.hit
    ((cs.1.swap_iff m.degree_le t.rel t.hit).mp ct.1)
  refine ⟨t.next,rw,return_clear cs ct t.clear t.out,?_,?_⟩
  · rw [h]
    exact mem_erase.mpr ⟨(mem_anchors.mp t.hit).2.ne,mem_insert_self ..⟩
  have eq : exchange (exchange s b x w) b w x = s := by
    have xs := t.rel.1
    have ws := (mem_anchors.mp t.hit).1
    have no := t.out
    have far := Finset.disjoint_left.mp (cs.1 b).1.disj xs
    funext i
    cases b <;> cases i <;> simp_all [exchange]
  rw [eq]
  exact t.cur

include t m sel

private theorem charge (j : Witness G (s b) J W) (vw : v ∈ W)
    (low : degIn J W v = 4) (ne : x ≠ v) (miss : ¬ G.Adj x v) (wv : G.Adj w v)
    (hc : C ∈ lost G ((exchange s b x w b).erase v) v) :
    ∃ u ∈ C, G.Adj v u ∧ u ∉ insert w (anchors J W v) := by
  let X := (s b).erase x
  let T := X.erase v
  let a := exchange s b x w
  have cs := t.cur.1.1
  have p := (cs.1 b).1
  have q := (t.next.1.1.1 b).1
  have out : w ∉ X := fun h => t.out (mem_of_mem_erase h)
  have fresh : w ∉ T := fun h => out (mem_of_mem_erase h)
  have vx : v ∈ X := mem_erase.mpr ⟨ne.symm,j.sub vw⟩
  have eq : a b = insert w X := by simp [a,exchange,X]
  have c : C ∈ counted G (insert w T) := by
    have e : (a b).erase v = insert w T := by rw [eq,erase_insert_of_ne wv.ne]
    rw [← e]
    exact (mem_sdiff.mp hc).1
  obtain ⟨sub,tree,cl⟩ := mem_counted.mp c
  have common {D : Finset V} (hd : D ∈ counted G T)
      {u} (hu : u ∈ D) (uw : u ∈ W) (xu : G.Adj x u) (vu : G.Adj v u) :
      G.Adj w u ∧ Completes G (anchors G (a (!b)) w) u := by
    by_cases xw : x ∈ W
    · have ru := shared_release m p j xw vw ne hd hu uw xu.symm vu.symm
      have same := sel.separated.common s t.cur b x u t.rel ru xu
      refine ⟨(mem_anchors.mp (same.le t.hit)).2.symm,?_⟩
      obtain ⟨_,h⟩ := return_release m cs.1 t.rel t.hit
        ((cs.1.swap_iff m.degree_le t.rel t.hit).mp t.next.1.1.1)
      unfold a
      rw [h]
      intro z hz
      rcases mem_insert.mp (mem_of_mem_erase hz) with rfl | k
      · exact xu.symm
      exact (mem_anchors.mp (same.le k)).2
    have far := trial_tree m p j vw low ne miss hd (fun h => (xw h).elim)
    exact (Finset.disjoint_left.mp far hu uw).elim
  have pay (D) (hd : D ∈ counted G T) (inc : D ⊆ C) (u) (hu : u ∈ D) (e : G.Adj v u)
      (away : ∀ z ∈ D, z ∈ W → G.Adj x z → ¬ G.Adj v z) :
      ∃ y ∈ C, G.Adj v y ∧ y ∉ insert w (anchors J W v) := by
    have far := trial_tree m p j vw low ne miss hd (fun _ => away)
    refine ⟨u,inc hu,e,fun h => ?_⟩
    have diff : u ≠ w := fun d => fresh (d ▸ (mem_counted.mp hd).1 hu)
    exact Finset.disjoint_left.mp far hu
      (mem_anchors.mp ((mem_insert.mp h).resolve_left diff)).1
  by_cases wc : w ∈ C
  · have rw := (t.reverse m).rel
    have five := (q.opposite (m.degree_le _) rw.1 rw.2).1
    change degIn G (a b) w = 5 at five
    rw [eq,add_degree out] at five
    have deg : degIn G T w = 4 := by
      have k := add_degree (J := G) (x := w) (notMem_erase v X)
      rw [insert_erase vx,ite_eq_left wv] at k
      simp at five
      unfold T
      omega
    obtain ⟨R,rs,f,wr,branch⟩ := tree.root wc
    obtain ⟨A,fa,wa⟩ := tree_face tree wc
    have same := tree.fours f fa.four rs fa.sub wr wa
    subst A
    obtain ⟨y,hy,no⟩ := exists_mem_notMem_of_card_lt_card
      (show (R.erase w).card < (anchors G T w).card by
        rw [card_erase_of_mem wr,f.card_eq]; unfold degIn at deg; omega)
    obtain ⟨yt,wy⟩ := mem_anchors.mp hy
    have yr : y ∉ R := fun h => no (mem_erase.mpr ⟨wy.ne.symm,h⟩)
    obtain ⟨D,del,yd,only⟩ := (branch y (cl w wc y (mem_insert_of_mem yt) wy) yr wy).lost
      fresh cl sub wy
    have hd := (mem_sdiff.mp del).1
    obtain ⟨ds,dt,_⟩ := mem_counted.mp hd
    have inc := dt.in_closed (ds.trans (subset_insert w T)) cl
      ⟨_,yd,cl _ wc _ (mem_insert_of_mem yt) wy⟩
    have hd' : D ∈ counted G (((a b).erase v).erase w) := by
      rw [eq,erase_insert_of_ne wv.ne,erase_insert fresh]
      exact hd
    obtain ⟨u,hu,e⟩ := also_touches m q rw hd' yd wy
    apply pay D hd inc u hu e
    intro z hz zw xz vz
    obtain ⟨wz,cz⟩ := common hd hz zw xz vz
    have on : insert w T ⊆ a b := by rw [eq]; exact insert_subset_insert _ (erase_subset ..)
    have zr := through_clear m t.next.1.1.1 (sel.backed.transfer sel.best t.next.1.1)
      rw (t.reverse m).clear (on (mem_insert_of_mem (ds hz))) cz
      (R := R) ⟨rs.trans (sub.trans on),f,fa.extendsTo⟩ wr
    exact yr (only z hz wz ▸ zr)
  have hd : C ∈ counted G T := mem_counted.mpr
    ⟨fun _ h => (mem_insert.mp (sub h)).resolve_left (fun e => wc (e ▸ h)),tree,
      fun _ h _ k => cl _ h _ (mem_insert_of_mem k)⟩
  obtain ⟨u,hu,e⟩ := lost_touches hc
  apply pay C hd Subset.rfl u hu e
  intro z hz zw xz vz
  exact wc (cl z hz w (mem_insert_self ..) (common hd hz zw xz vz).1.symm)

/-- The trial need not start in the witness or be an allowed departure. -/
theorem sees (j : Witness G (s b) J W) (vw : v ∈ W)
    (ne : v ≠ x) (wv : G.Adj w v) : G.Adj x v := by
  by_contra miss
  have cs := t.cur.1.1
  have p := (cs.1 b).1
  have vs := j.sub vw
  have no : ¬ Release G (s b) v := by
    intro rv
    have q := t.rel.face m cs.1
    have eq := p.opp_coincide m.degree_le vs rv.2 q.sub q.four t.hit wv.symm
    apply miss
    apply (recorded m cs (mobile_of_clear m sel.best sel.backed cs t.rel t.clear) t.rel).2 v _ ne
    rw [eq]
    exact mem_carrier.mpr (.inr fun _ h => (mem_anchors.mp h).2)
  have low : degIn J W v = 4 := le_antisymm (by
    by_contra! hi
    exact no ⟨vs,(j.saturated p (m.degree_le _) vw hi).1⟩) (j.critical.min_degree vw)
  let a := exchange s b x w
  have inA : v ∈ a b := by simp [a,exchange,vs,ne]
  have sub : insert w (anchors J W v) ⊆ anchors G ((a b).erase v) v := by
    intro u hu
    rcases mem_insert.mp hu with rfl | h
    · exact mem_anchors.mpr ⟨mem_erase.mpr ⟨wv.ne,by simp [a,exchange]⟩,wv.symm⟩
    obtain ⟨uw,e⟩ := mem_anchors.mp h
    have diff : u ≠ x := fun eq => miss (eq ▸ (j.edges e).symm)
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨e.ne.symm,by simp [a,exchange,diff,j.sub uw]⟩,j.edges e⟩
  have gain := paid (notMem_erase v (a b)) sub (fun _ => t.charge m sel j vw low ne.symm miss wv)
  have fresh : w ∉ anchors J W v := fun h => t.out (j.sub (mem_anchors.mp h).1)
  unfold degIn at low
  rw [insert_erase inA,card_insert_of_notMem fresh,low] at gain
  have rv : Release G (a b) v := ⟨inA,le_antisymm ((t.next.1.1.1 b).1.saving inA) gain⟩
  have same := sel.separated.common a t.next b w v (t.reverse m).rel rv wv
  exact miss (mem_anchors.mp (same.le (t.reverse m).hit)).2.symm

#print axioms sees
end Trial
end ThreeEdges.Support.Policy
