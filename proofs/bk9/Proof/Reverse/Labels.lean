import Reverse.Support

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
