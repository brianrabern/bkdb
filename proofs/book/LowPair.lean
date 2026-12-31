import LowNeck
import LowChild

/-! # Neither child of the Ore separation can contain the low exterior -/
namespace ThreeEdges.LowShore
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {J F : SimpleGraph V} [DecidableRel J.Adj]
  {T D E A B : Finset V} {i u : V}

omit [DecidableEq V] [DecidableRel J.Adj] in
theorem carry (c : ConnOn J D) (le : ∀ v ∈ D, ∀ w ∈ D, J.Adj v w → F.Adj v w) :
    ConnOn F D := by
  intro x k y l
  have path := c x k y l
  clear l
  induction path with
  | refl => exact .refl
  | tail p e ih => exact ih.tail ⟨le _ (Reach.mem p k) _ e.2 e.1,e.2⟩

/-- On the A shore u only sees E. Within A the only way out of E is
through D. The terminals miss D. If D and E are low, this is impossible. -/
theorem no_pair (crit : CriticalOn J T) (cap : ∀ v ∈ T, degIn J T v ≤ 5)
    (pair : PairShores J T A B i u) (da : D ⊆ A) (ea : E ⊆ A)
    (ne : D.Nonempty) (dc : ConnOn J D) (ld : D ⊆ lowPart J 4 T) (le : E ⊆ lowPart J 4 T)
    (cl : ∀ v ∈ E, ∀ w ∈ A, w ∉ D → J.Adj v w → w ∈ E)
    (side : ∀ v ∈ A, J.Adj u v → v ∈ E)
    (mi : ∀ v ∈ D, ¬ J.Adj i v) (mu : ∀ v ∈ D, ¬ J.Adj u v) : False := by
  classical
  have ia := pair.swap.x_not
  have ua := pair.swap.y_not
  have dx (v) (k : v ∈ A) : v ≠ i := fun e => ia (e ▸ k)
  have dy (v) (k : v ∈ A) : v ≠ u := fun e => ua (e ▸ k)
  rcases pair.order crit with p|p
  · -- The edge child restores iu. Its low vertex u must see D.
    have q := p.ore_join crit
    have f := p.edge_critical crit
    obtain ⟨_,_,_,_,_,_,ci,cu,_⟩ := q.critical_degrees f (p.split_critical crit)
      (cap _ pair.hx) (cap _ pair.hy)
    let X := insert i (insert u A)
    have sub : A ⊆ X := (subset_insert ..).trans (subset_insert ..)
    have lift (v) (k : v ∈ A) (l : v ∈ lowPart J 4 T) :
        v ∈ lowPart (J ⊔ edge i u) 4 X :=
      mem_filter.mpr ⟨sub k,(q.deg_edge_interior (sub k) (dx _ k) (dy _ k)).symm.trans
        (mem_filter.mp l).2⟩
    have up := carry (F := J ⊔ edge i u) dc
      (fun _ _ _ _ e => (show J ≤ J ⊔ edge i u from le_sup_left) e)
    have ds : D ⊆ X.erase i := fun v k => mem_erase.mpr ⟨dx _ (da k),sub (da k)⟩
    have low : insert u E ⊆ lowPart (J ⊔ edge i u) 4 X :=
      insert_subset (mem_filter.mpr ⟨q.hy,cu⟩) (fun v k => lift v (ea k) (le k))
    have closed : ∀ v ∈ insert u E, ∀ w ∈ X.erase i \ D, (J ⊔ edge i u).Adj v w →
        w ∈ insert u E := by
      intro v k w r e
      obtain ⟨t,n⟩ := mem_sdiff.mp r
      obtain ⟨wi,wx⟩ := mem_erase.mp t
      by_cases wu : w = u
      · exact mem_insert.mpr (.inl wu)
      have wa := (mem_insert.mp ((mem_insert.mp wx).resolve_left wi)).resolve_left wu
      have vx : v ∈ X := insert_subset q.hy (ea.trans sub) k
      have g := ((q.edge_child v vx w wx).mp e).resolve_right fun h =>
        h.elim (fun a => wu a.2) (fun a => wi a.2)
      apply mem_insert_of_mem
      rcases mem_insert.mp k with rfl|a
      · exact side w wa g
      exact cl v a w wa n g
    obtain ⟨v,k,e⟩ := touches f q.hx (by omega) ds ne up
      (fun v k => lift v (da k) (ld k)) low closed (mem_insert_self ..) pair.ne.symm
      (fun l => ua (da l))
    exact mu v k (((q.edge_child u q.hy v (sub (da k))).mp e.symm).resolve_right
      fun h => h.elim (fun t => dy _ (da k) t.2) (fun t => dx _ (da k) t.2))
  -- The split child merges the terminals into a low vertex.
  have q := p.ore_join crit
  have f := p.split_critical crit
  obtain ⟨_,_,_,_,_,two,_,_,ci⟩ := q.critical_degrees (p.edge_critical crit) f
    (cap _ pair.hx) (cap _ pair.hy)
  let H := foldGraph J T A i
  have lift (v) (k : v ∈ A) (l : v ∈ lowPart J 4 T) :
      v ∈ lowPart H 4 (insert i A) :=
    mem_filter.mpr ⟨mem_insert_of_mem k,(q.deg_split_interior k).symm.trans (mem_filter.mp l).2⟩
  have ds : D ⊆ (insert i A).erase i := fun v k =>
    mem_erase.mpr ⟨dx _ (da k),mem_insert_of_mem (da k)⟩
  have up := carry (F := H) dc (fun _ a _ b => (q.interior _ (da a) _ (da b)).mpr)
  have closed : ∀ v ∈ E, ∀ w ∈ (insert i A).erase i \ D, H.Adj v w → w ∈ E := by
    intro v k w t e
    obtain ⟨l,n⟩ := mem_sdiff.mp t
    obtain ⟨r,m⟩ := mem_erase.mp l
    have wa := (mem_insert.mp m).resolve_left r
    exact cl v k w wa n ((q.interior v (ea k) w wa).mp e)
  have lim := thin f (mem_insert_self ..) ci ds ne up
    (fun v k => lift v (da k) (ld k)) (fun v k => lift v (ea k) (le k)) closed
    (fun v k e => ((q.split v (da k)).mp e).elim (mi v k) (mu v k))
  have inc : anchors J A u ⊆ anchors H E i := by
    intro v k
    obtain ⟨t,e⟩ := mem_anchors.mp k
    exact mem_anchors.mpr ⟨side v t e,(q.split v t).mpr (.inr e)⟩
  exact (by decide : ¬ 2 ≤ 1) (two.ge.trans ((card_le_card inc).trans lim))

#print axioms no_pair
end ThreeEdges.LowShore
