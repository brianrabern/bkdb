import OreRegions

/-! # A third low cannot be forced to agree with a deleted Ore edge -/
namespace ThreeEdges.Switch
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G F K : SimpleGraph V}
    {S A B : Finset V} {x y v p q : V} {c : V → ℕ}

theorem project (j : OreJoin G S F A K B x y) (eq : c x = c y)
    {a b} (f : Fault K (insert x B) c a b) :
    ∃ i k, Fault G S c i k ∧ (i ∈ B ∨ k ∈ B) ∧ foldTo B x i = a ∧ foldTo B x k = b := by
  have bs : B ⊆ S := j.support.symm ▸ subset_union_right
  have tip (r) (rb : r ∈ B) (e : K.Adj x r) (same : c x = c r) :
      ∃ i, Fault G S c i r ∧ foldTo B x i = x := by
    rcases (j.split _ rb).mp e with k | k
    · exact ⟨x,⟨j.edge_sub j.hx,bs rb,k,same⟩,foldTo.outside j.x_out⟩
    exact ⟨y,⟨j.edge_sub j.hy,bs rb,k,eq.symm.trans same⟩,foldTo.outside j.y_out⟩
  obtain ⟨ha,hb,e,same⟩ := f
  rcases mem_insert.mp ha with rfl | ab
  · have bb := (mem_insert.mp hb).resolve_left e.ne.symm
    obtain ⟨i,hi,fi⟩ := tip _ bb e same
    exact ⟨i,b,hi,.inr bb,fi,foldTo.inside bb⟩
  rcases mem_insert.mp hb with rfl | bb
  · obtain ⟨i,hi,fi⟩ := tip _ ab e.symm same.symm
    exact ⟨a,i,hi.flip,.inl ab,foldTo.inside ab,fi⟩
  exact ⟨a,b,⟨bs ab,bs bb,(j.interior _ ab _ bb).mp e,same⟩,.inl ab,
    foldTo.inside ab,foldTo.inside bb⟩

variable [dec : DecidableRel G.Adj]

theorem escape (o : FiveOreOn G S) (cap : ∀ a ∈ S, degIn G S a ≤ 5)
    (bd : ∀ a ∈ S, c a < 4) (un : Unique G S c) (low : v ∈ lowPart G 4 S)
    (free : Free G S c v) : Can G S c v := by
  classical
  revert dec
  induction o with
  | @five G S size cl =>
    intro inst _ low
    have vs := (mem_filter.mp low).1
    obtain ⟨a,b,f⟩ := exists_fault (.five size cl) bd
    obtain ⟨i,hi,no⟩ := exists_mem_notMem_of_card_lt_card
      (show ({c a,c v} : Finset ℕ).card < (range 4).card by
        rw [card_range]; exact lt_of_le_of_lt (card_insert_le ..) (by simp))
    simp only [mem_insert,mem_singleton,not_or] at no
    have ne := fun h : c v = c a => free a f.1 (cl v vs a f.1
      (by rintro rfl; exact free _ f.2.1 f.2.2.1 f.2.2.2)) h
    refine ⟨i,mem_range.mp hi,no.2,fun _ => True,trivial,?_⟩
    intro r hr t ht e lr _
    refine ⟨Iff.rfl,fun d _ => ?_⟩
    have k : c r = c a := (un a b f r t ⟨hr,ht,e,d⟩).elim
      (congrArg c) (fun h => (congrArg c h).trans f.2.2.2.symm)
    exact lr.elim (fun h => ne (h.symm.trans k)) (fun h => no.1 (h.symm.trans k))
  | @join G S F A K B x y j e s left right =>
    intro inst cap low
    have zero := zero_budget_iff.mpr cap
    have le := j.budget_monotone e s
    have eq : budget G S = budget F A + budget K (insert x B) := by omega
    obtain ⟨_,_,_,dx,dy,hx,hy⟩ := j.zero_growth e s eq
    have bs : B ⊆ S := j.support.symm ▸ subset_union_right
    have sb := insert_subset (j.edge_sub j.hx) bs
    have ca := zero_budget_iff.mp (show budget F A = 0 by omega)
    have cb := zero_budget_iff.mp (show budget K (insert x B) = 0 by omega)
    have ba : ∀ a ∈ A, c a < 4 := fun _ h => bd _ (j.edge_sub h)
    have bb : ∀ a ∈ insert x B, c a < 4 := fun _ h => bd _ (sb h)
    obtain ⟨vs,dv⟩ := mem_filter.mp low
    have vx : v ≠ x := by rintro rfl; omega
    have vy : v ≠ y := by rintro rfl; omega
    have lift (va : v ∈ A) (u : Unique F A c)
        (clean : c x ≠ c y → ∀ b ∈ B, ∀ a ∈ S, G.Adj b a → c b ≠ c a) : Can G S c v := by
      apply Join.lift_left j va _ clean
      exact left ba u (fun _ h k => free _ (j.edge_sub h) ((j.edge_adj va h vx vy).mpr k))
        ca (mem_filter.mpr ⟨va,(j.deg_edge_interior va vx vy).symm.trans dv⟩)
    by_cases same : c x = c y
    · obtain ⟨a,b,h⟩ := exists_fault s bb
      obtain ⟨r,t,f,off,_,_⟩ := project j same h
      have clean (i) (ia : i ∈ A) (k) (ka : k ∈ A) (ik : G.Adj i k) (d : c i = c k) : False := by
        have bad : Fault G S c i k := ⟨j.edge_sub ia,j.edge_sub ka,ik,d⟩
        have no {p q} (pq : Fault G S c p q) (pb : p ∈ B) :=
          Finset.disjoint_left.mp j.disjoint ((un i k bad p q pq).elim
            (fun eq => eq.symm ▸ ia) (fun eq => eq.symm ▸ ka)) pb
        exact off.elim (no f) (no f.flip)
      rcases mem_union.mp (j.support.le vs) with va | vb
      · have tips {i k} (bad : Fault F A c i k) : (i = x ∧ k = y) ∨ (i = y ∧ k = x) :=
          ((j.edge_child _ bad.1 _ bad.2.1).mp bad.2.2.1).resolve_left
            (fun g => clean _ bad.1 _ bad.2.1 g bad.2.2.2)
        apply lift va _ (fun ne => (ne same).elim)
        intro i k ik m n mn
        have := tips ik
        have := tips mn
        grind
      apply Join.lift_right j vb _ same clean
      have uf : Unique K (insert x B) c := by
        intro i k ik m n mn
        obtain ⟨a,b,ab,_,fa,fb⟩ := project j same ik
        obtain ⟨p,q,pq,_,fp,_⟩ := project j same mn
        rw [← fp,← fa,← fb]
        exact (un _ _ ab _ _ pq).imp (congrArg _) (congrArg _)
      have vf : Free K (insert x B) c v := by
        intro i hi vi d
        obtain ⟨a,b,ab,_,fa,_⟩ := project j same
          (show Fault K (insert x B) c v i from ⟨mem_insert_of_mem vb,hi,vi,d⟩)
        have av := foldGraph.preimage j.x_out vb fa
        subst a
        exact free _ ab.2.1 ab.2.2.1 ab.2.2.2
      exact right bb uf vf cb (mem_filter.mpr ⟨mem_insert_of_mem vb,(j.deg_split_interior vb).symm.trans dv⟩)
    have old {a b} (f : Fault F A c a b) : Fault G S c a b := by
      refine ⟨j.edge_sub f.1,j.edge_sub f.2.1,?_,f.2.2.2⟩
      have k := f.2.2.2
      rcases (j.edge_child _ f.1 _ f.2.1).mp f.2.2.1 with g | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact g
      · exact (same k).elim
      exact (same k.symm).elim
    obtain ⟨a,b,h⟩ := exists_fault e ba
    have clean (i) (ib : i ∈ B) (k) (ks : k ∈ S) (ik : G.Adj i k) (d : c i = c k) : False := by
      have eq := un _ _ (old h) i k ⟨bs ib,ks,ik,d⟩
      exact Finset.disjoint_left.mp j.disjoint (eq.elim
        (fun f => f.symm ▸ h.1) (fun f => f.symm ▸ h.2.1)) ib
    rcases mem_union.mp (j.support.le vs) with va | vb
    · exact lift va (fun _ _ h _ _ k => un _ _ (old h) _ _ (old k)) (fun _ => clean)
    exact Join.inside j vb same clean s bd dx dy

/-- No degree-four vertex other than the ends is forced to
share their colour after deleting an edge. -/
theorem separate_low (o : FiveOreOn G S) (cap : ∀ a ∈ S, degIn G S a ≤ 5)
    (low : v ∈ lowPart G 4 S) (vp : v ≠ p) (vq : v ≠ q)
    (ps : p ∈ S) (qs : q ∈ S) (e : G.Adj p q)
    (col : ColOn (G.deleteEdges {s(p,q)}) S 4) :
    ∃ d, FourOn (G.deleteEdges {s(p,q)}) S d ∧ d p ≠ d v := by
  obtain ⟨c,bd,ok⟩ := col
  by_cases eq : c p = c v
  · have pair {a b} (h : Fault G S c a b) : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
      apply Sym2.eq_iff.mp
      by_contra no
      exact ok a h.1 b h.2.1 (deleteEdges_adj.mpr ⟨h.2.2.1,no⟩) h.2.2.2
    have un : Unique G S c := by
      intro a b ab i j ij
      rcases pair ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases pair ij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    have vs := (mem_filter.mp low).1
    have free : Free G S c v := fun a ha va d =>
      (pair (show Fault G S c v a from ⟨vs,ha,va,d⟩)).elim (fun k => vp k.1) (fun k => vq k.1)
    obtain ⟨a,b,h⟩ := exists_fault o bd
    have pq : c p = c q := by
      rcases pair h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h.2.2.2
      exact h.2.2.2.symm
    obtain ⟨d,bound,ne,good⟩ := (escape o cap bd un low free).separate bd vs
      (show Fault G S c p q from ⟨ps,qs,e,pq⟩) eq
    exact ⟨d,⟨bound,fun a ha b hb ab => good a ha b hb (deleteEdges_adj.mp ab).1
      (ok a ha b hb ab)⟩,ne⟩
  exact ⟨c,⟨bd,ok⟩,eq⟩

#print axioms separate_low
end ThreeEdges.Switch
