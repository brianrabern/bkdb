import ContactMix

/-! # Use the two colours of a failed extension to reserve the tails

The rows may share entries. Unless we can use a single agreement set,
each row has a disjoint partner. A failed extension then supplies two
groups, each meeting every selected row.
-/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Bits ThreeEdges.Rotate ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {n : ℕ} {S L D B I X : Finset V}
  {G : SimpleGraph V} [DecidableRel G.Adj]

def Pairs (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) :=
  ∃ B ⊆ D, TwoConnOn G B ∧ ∃ I ⊆ inside G D B, n+2 ≤ I.card ∧
    (∀ i ∈ I, degIn G H i = 2) ∧ 3 ≤ (I.biUnion (anchors G H)).card

omit [DecidableEq V] in
theorem paid (iD : I ⊆ D) (size : n+2 ≤ I.card)
    (hit : ∀ i ∈ I, ∃ x ∈ X, G.Adj i x) : n+2 ≤ ∑ x ∈ X, degIn G D x := by
  have b (i) (m : i ∈ I) : 1 ≤ degIn G X i := degIn_pos_iff.mpr (hit _ m)
  have h := sum_le_sum b
  rw [sum_const,smul_eq_mul,mul_one,← crossing,crossing_comm] at h
  exact (size.trans h).trans (sum_le_sum fun x _ => degIn_mono iD x)

private theorem mate {x : V} (m : x ∈ X) (two : X.card = 2) :
    ∃ y ∈ X, y ≠ x ∧ X = {x,y} := by
  obtain ⟨y,h⟩ := card_eq_one.mp (show (X.erase x).card = 1 by
    rw [card_erase_of_mem m,two])
  obtain ⟨ne,b⟩ := mem_erase.mp (h.ge (mem_singleton_self y))
  exact ⟨y,b,ne,by rw [← h,insert_erase m]⟩

/-- If every row meets xy, take all partners of x. Each row
either contains x or contains its partner y. -/
theorem partners (ls : L ⊆ lo G S) (d : Component G L D) (sub : B ⊆ D)
    (conn : TwoConnOn G B) (insideB : I ⊆ inside G D B) (size : n+2 ≤ I.card)
    (two : ∀ i ∈ I, degIn G (S \ L) i = 2)
    (no : ¬ Agree n G S L D) {x y i : V} (a : i ∈ I)
    (xi : x ∈ anchors G (S \ L) i) (yi : y ∈ anchors G (S \ L) i)
    (ne : x ≠ y) (meet : ∀ j ∈ I, x ∈ anchors G (S \ L) j ∨ y ∈ anchors G (S \ L) j)
    (j : V) (b : j ∈ I) (xj : x ∈ anchors G (S \ L) j) :
    anchors G (S \ L) j ⊆ ({x,y} : Finset V) := by
  let R := anchors G (S \ L)
  let U := (I.biUnion R).filter fun z => z ≠ x ∧ ∃ k ∈ I, x ∈ R k ∧ z ∈ R k
  have mem (v) (k) (h : k ∈ I) (u : x ∈ R k) (m : v ∈ R k) (r : v ≠ x) : v ∈ U :=
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨k,h,m⟩,r,k,h,u,m⟩
  have uy := mem y i a xi yi ne.symm
  intro z mz
  by_contra out
  simp only [mem_insert,mem_singleton,not_or] at out
  have uz := mem z j b xj mz out.1
  have big : 2 ≤ U.card := one_lt_card.mpr ⟨_,uz,_,uy,out.2⟩
  have cost : n+2 ≤ ∑ v ∈ U, degIn G D v := by
    refine paid ((insideB.trans (filter_subset ..)).trans sub) size (fun k h => ?_)
    rcases meet k h with u|v
    · obtain ⟨w,m,r,_⟩ := mate u (two k h)
      exact ⟨w,mem w k h u m r,(mem_anchors.mp m).2⟩
    exact ⟨y,uy,(mem_anchors.mp v).2⟩
  have inc (v) (m : v ∈ U) : v ∈ S \ L := by
    obtain ⟨k,_,r⟩ := mem_biUnion.mp (mem_filter.mp m).1
    exact (mem_anchors.mp r).1
  apply no
  refine ⟨U,fun _ => inc _,big,cost,?_⟩
  intro c bound bad v h w l
  obtain ⟨Y,t⟩ := common_nat ls d sub conn ⟨_,(mem_filter.mp (insideB a)).1⟩ bound bad
  obtain ⟨nv,k,o,r,s⟩ := (mem_filter.mp h).2
  obtain ⟨nw,q,p,u,g⟩ := (mem_filter.mp l).2
  have m := mem_image_of_mem c s
  change c v ∈ (anchors G (S \ L) k).image c at m
  rw [(t k (insideB o)).1,← (t q (insideB p)).1] at m
  obtain ⟨e,ee,eq⟩ := mem_image.mp m
  have ex : e ≠ x := fun l => nv ((t k (insideB o)).2 s r (by rw [← eq,l]))
  have cover := eq_of_subset_of_card_le
    (show ({x,w} : Finset V) ⊆ R q from insert_subset u (singleton_subset_iff.mpr g))
    ((two q p).le.trans (card_pair nw.symm).ge)
  have ew := mem_singleton.mp ((mem_insert.mp (cover.ge ee)).resolve_left ex)
  exact eq.symm.trans (congrArg c ew)


theorem row_can (ls : L ⊆ lo G S) (d : Component G L D)
    (sub : B ⊆ D) (conn : TwoConnOn G B) (pos : B.Nonempty)
    (h : I ⊆ inside G D B) (pair : ∀ i ∈ I, (anchors G (S \ L) i).card = 2)
    (x y : V) (mx : x ∈ I.biUnion (anchors G (S \ L)))
    (my : y ∈ I.biUnion (anchors G (S \ L))) (ne : x ≠ y)
    (other : ∀ j ∈ I, x ∈ anchors G (S \ L) j → y ∈ anchors G (S \ L) j →
      ∃ l ∈ I, x ∉ anchors G (S \ L) l ∧ y ∉ anchors G (S \ L) l) :
    Can (S \ L) x y (fun c => ListCol G D (residual G S L c)) := by
  let R := anchors G (S \ L)
  change x ∈ I.biUnion R at mx
  change y ∈ I.biUnion R at my
  by_cases together : ∃ j ∈ I, x ∈ R j ∧ y ∈ R j
  · obtain ⟨j,b,xi,yi⟩ := together
    have eq := eq_of_subset_of_card_le
      (show ({x,y} : Finset V) ⊆ R j from insert_subset xi (singleton_subset_iff.mpr yi))
      ((pair j b).le.trans (card_pair ne).ge)
    have ex := other j b xi yi
    obtain ⟨l,e,nx,ny⟩ := ex
    obtain ⟨u,v,n,r⟩ := card_eq_two.mp (pair l e)
    have um := r.ge (mem_insert_self ..)
    have vm := r.ge (mem_insert_of_mem (mem_singleton_self _))
    refine ⟨true,u,(mem_anchors.mp um).1,v,(mem_anchors.mp vm).1,fun _ => n,
      fun m => nx (m ▸ um),fun m => ny (m ▸ um),fun m => nx (m ▸ vm),fun m => ny (m ▸ vm),?_⟩
    intro c k win
    by_contra bad
    obtain ⟨Y,q⟩ := common_nat ls d sub conn pos k bad
    have xy := (q j (h b)).2 xi yi
    have uv := (q l (h e)).2 um vm
    have incl (z) (m : z ∈ R l) : c z = c x ∨ c z = c y := by
      have t := mem_image_of_mem c m
      have w : (R l).image c = (R j).image c := (q _ (h e)).1.trans (q _ (h b)).1.symm
      rw [w,← eq] at t
      simpa using t
    simp only [Layout.Won,ite_true] at win
    rcases win with o|o|⟨p,s⟩|⟨p,s⟩
    · exact ne (xy o)
    · exact n (uv o)
    · exact (incl _ um).elim p s
    exact (incl _ vm).elim p s
  obtain ⟨j,b,xi⟩ := mem_biUnion.mp mx
  obtain ⟨l,e,yi⟩ := mem_biUnion.mp my
  obtain ⟨u,um,uy,r⟩ := mate yi (pair l e)
  obtain ⟨v,vm,vx,s⟩ := mate xi (pair j b)
  have ux : u ≠ x := fun m => together ⟨l,e,m ▸ um,yi⟩
  have vy : v ≠ y := fun m => together ⟨j,b,xi,m ▸ vm⟩
  refine ⟨false,u,(mem_anchors.mp um).1,v,(mem_anchors.mp vm).1,by simp,ux,uy,vx,vy,?_⟩
  intro c k win
  by_contra bad
  obtain ⟨Y,q⟩ := common_nat ls d sub conn pos k bad
  have t : (R l).image c = (R j).image c := (q _ (h e)).1.trans (q _ (h b)).1.symm
  simp only [Layout.Won,Bool.false_eq_true,ite_false] at win
  rcases win with o|o|⟨p,l'⟩|⟨p,l'⟩
  · exact uy ((q _ (h e)).2 um yi o.symm)
  · exact vx ((q _ (h b)).2 vm xi o.symm)
  · have z := mem_image_of_mem c xi
    rw [← t,r] at z
    simp [p,l'] at z
  have z := mem_image_of_mem c yi
  rw [t,s] at z
  simp [p,l'] at z

theorem two_tails (ls : L ⊆ lo G S) (d : Component G L D)
    (p : Pairs n G (S \ L) D) (no : ¬ Agree n G S L D) : Bundles n G S L D := by
  classical
  obtain ⟨B,sub,conn,I,h,size,two,three⟩ := p
  let H := S \ L
  let R := anchors G H
  let U := I.biUnion R
  have iD : I ⊆ D := (h.trans (filter_subset ..)).trans sub
  have inc (v) (a : v ∈ U) : v ∈ H := by
    obtain ⟨k,_,r⟩ := mem_biUnion.mp a
    exact (mem_anchors.mp r).1
  obtain ⟨i,a⟩ := card_pos.mp (show 0 < I.card by omega)
  have pair (j) (b : j ∈ I) : (R j).card = 2 := two _ b
  have pos : B.Nonempty := ⟨_,(mem_filter.mp (h a)).1⟩
  have meet (x y) (mx : x ∈ U) (my : y ∈ U) (ne : x ≠ y) :
      Can H x y (fun c => ListCol G D (residual G S L c)) := by
    apply row_can ls d sub conn pos h pair x y mx my ne
    intro j b xi yi
    by_contra! fail
    have every (k) (e : k ∈ I) : x ∈ R k ∨ y ∈ R k := or_iff_not_imp_left.mpr (fail k e)
    have cover : U ⊆ ({x,y} : Finset V) := by
      intro z m
      obtain ⟨k,e,l⟩ := mem_biUnion.mp m
      rcases every k e with u|u
      · exact partners ls d sub conn h size two no b xi yi ne every k e u l
      rw [pair_comm]
      exact partners ls d sub conn h size two no b yi xi ne.symm
        (fun w t => (every w t).symm) k e u l
    exact (by decide : ¬3 ≤ 2) (three.trans ((card_le_card cover).trans (card_pair ne).le))
  have blocked : ∃ c : V → ℕ, (∀ x ∈ H, c x < 4) ∧ ¬ListCol G D (residual G S L c) := by
    by_contra absent
    have cost : n+2 ≤ ∑ x ∈ U, degIn G D x := by
      refine paid iD size (fun j b => ?_)
      obtain ⟨x,u⟩ := card_pos.mp (show 0 < (R j).card by rw [pair j b]; decide)
      exact ⟨_,mem_biUnion.mpr ⟨j,b,u⟩,(mem_anchors.mp u).2⟩
    exact no ⟨U,fun _ => inc _,le_trans (by decide : 2 ≤ 3) three,cost,
      fun c k z => (absent ⟨c,k,z⟩).elim⟩
  obtain ⟨c,k,bad⟩ := blocked
  obtain ⟨Y,q⟩ := common_nat ls d sub conn pos k bad
  obtain ⟨x,y,n,r⟩ := card_eq_two.mp (pair i a)
  have u := r.ge (mem_insert_self ..)
  have v := r.ge (mem_insert_of_mem (mem_singleton_self _))
  have neq : c x ≠ c y := fun eq => n ((q i (h a)).2 u v eq)
  let col := fun b : Bool => if b then c y else c x
  let F := fun b => U.filter fun z => c z = col b
  have sep : Disjoint (F false) (F true) := Finset.disjoint_left.mpr fun _ l m =>
    neq ((mem_filter.mp l).2.symm.trans (mem_filter.mp m).2)
  refine ⟨F,fun _ _ m => inc _ (mem_filter.mp m).1,sep,fun b => ?_,fun z l w m =>
    meet _ _ (mem_filter.mp l).1 (mem_filter.mp m).1
      (fun e => Finset.disjoint_left.mp sep l (e.symm ▸ m))⟩
  apply paid iD size
  intro j m
  have a1 : col b ∈ (R i).image c := by
    cases b
    · exact mem_image_of_mem c u
    exact mem_image_of_mem c v
  have t : (R i).image c = (R j).image c := (q _ (h a)).1.trans (q _ (h m)).1.symm
  rw [t] at a1
  obtain ⟨z,l,o⟩ := mem_image.mp a1
  exact ⟨z,mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,m,l⟩,o⟩,(mem_anchors.mp l).2⟩



theorem Rows.pairs (p : Rows n G S D) : Pairs n G S D := by
  obtain ⟨B,sub,k,v,h,size,dis⟩ := p
  let I := univ.image v
  have vi : Function.Injective v := by
    intro i j e
    by_contra ne
    have big : 0 < (anchors G S (v i)).card := (show 0 < 2 by decide).trans_eq (size i).symm
    obtain ⟨x,m⟩ := card_pos.mp big
    exact Finset.disjoint_left.mp (dis i j ne) m (e ▸ m)
  have u : I.card = n+2 := by simp [I,card_image_of_injective _ vi]
  refine ⟨B,sub,k,I,image_subset_iff.mpr (fun i _ => h i),u.ge,?_,?_⟩
  · intro x a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact size i
  have ab : (anchors G S (v 0)) ∪ (anchors G S (v 1)) ⊆ I.biUnion (anchors G S) :=
    union_subset (subset_biUnion_of_mem _ (mem_image_of_mem _ (mem_univ _)))
      (subset_biUnion_of_mem _ (mem_image_of_mem _ (mem_univ _)))
  refine le_trans ?_ (card_le_card ab)
  rw [card_union_of_disjoint (dis 0 1 (by simp)),show (anchors G S (v 0)).card = 2 from size _,
    show (anchors G S (v 1)).card = 2 from size _]
  decide

variable [Fintype V]

theorem mix_pairs (ls : L ⊆ lo G S)
    (budget : ∀ x ∈ S \ L, (n+2)*degIn G (S \ L) x + 2*degIn G L x ≤ 4*(n+2))
    (room : ∀ W ⊆ S \ L, W.card = 5 → ∃ x ∈ W, (n+2)*degIn G W x + 2*degIn G L x < 4*(n+2))
    (pieces : ∀ D, Component G L D → Agree n G S L D ∨ Pairs n G (S \ L) D) :
    ColOn G S 4 := by
  refine mix_bundles ls budget room (fun D d => or_iff_not_imp_left.mpr fun no => ?_)
  exact two_tails ls d ((pieces _ d).resolve_left no) no

theorem mix (ls : L ⊆ lo G S)
    (budget : ∀ x ∈ S \ L, (n+2)*degIn G (S \ L) x + 2*degIn G L x ≤ 4*(n+2))
    (room : ∀ W ⊆ S \ L, W.card = 5 → ∃ x ∈ W, (n+2)*degIn G W x + 2*degIn G L x < 4*(n+2))
    (pieces : ∀ D, Component G L D → Agree n G S L D ∨ Rows n G (S \ L) D) :
    ColOn G S 4 :=
  mix_pairs ls budget room fun D d => (pieces D d).imp_right Rows.pairs

end ThreeEdges.Slots
