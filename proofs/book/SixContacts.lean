import MarkedEdges
import AgreeRows

/-! # Three rows without a common name suffice even with high four-cliques

A failure at three rows of length two would partition their
six entries into two monochromatic triples. The two-bit comparison
argument prevents this simultaneously at all the chosen blocks.
-/
namespace ThreeEdges.Forest
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Bits ThreeEdges.Rotate ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {S L D H : Finset V}
    {G : SimpleGraph V} [DecidableRel G.Adj]

def bag (R : Fin 3 → Finset V) (miss : ∀ x, ∃ i, x ∉ R i) : Bag V where
  s := univ.biUnion R
  w x := (univ.filter (fun i => x ∈ R i)).card
  pos x := by simp [card_pos,Finset.Nonempty]
  small x := by
    obtain ⟨i,n⟩ := miss x
    have le := card_lt_card (show univ.filter (fun j => x ∈ R j) ⊂ univ from
      ⟨filter_subset ..,fun h => n (mem_filter.mp (h (mem_univ i))).2⟩)
    simp only [card_univ,Fintype.card_fin] at le
    omega

theorem mass_rows (R : Fin 3 → Finset V) (miss : ∀ x, ∃ i, x ∉ R i) (C : Finset V) :
    (bag R miss).mass C = ∑ i, (R i ∩ C).card := by
  simp only [Bag.mass,bag,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter,filter_mem_eq_inter,inter_comm]

theorem six_size (R : Fin 3 → Finset V) (two : ∀ i, (R i).card = 2)
    (miss : ∀ x, ∃ i, x ∉ R i) :
    (bag R miss).mass (bag R miss).s = 6 := by
  have eq (i) : R i ∩ (bag R miss).s = R i :=
    inter_eq_left.mpr (fun _ a => mem_biUnion.mpr ⟨i,mem_univ _,a⟩)
  simp [mass_rows,eq,two]

theorem avoid (R : Fin 3 → Finset V) (miss : ∀ x, ∃ i, x ∉ R i)
    (c : V → Colour) (win : Safe (bag R miss) c) (W : Finset ℕ)
    (same : ∀ i, (R i).image (number ∘ c) = W ∧ Set.InjOn (number ∘ c) ↑(R i)) : False := by
  obtain ⟨a,no⟩ := win
  let F := fun i => (R i).filter fun x => c x = a
  have part (i) (_ : i ∈ univ) :
      R i ∩ ((bag R miss).s.filter fun x => c x = a) = F i := by
    ext x
    simp only [mem_inter,mem_filter,F]
    exact ⟨fun k => ⟨k.1,k.2.2⟩,fun k => ⟨k.1,mem_biUnion.mpr ⟨i,mem_univ _,k.1⟩,k.2⟩⟩
  have count (i) (_ : i ∈ univ) : (F i).card = if number a ∈ W then 1 else 0 := by
    split
    next m =>
      rw [← (same i).1] at m
      obtain ⟨x,h,e⟩ := mem_image.mp m
      have u : c x = a := inj e
      apply card_eq_one.mpr
      refine ⟨x,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨h,u⟩,fun y l => ?_⟩⟩
      exact (same i).2 (mem_filter.mp l).1 h (congrArg number ((mem_filter.mp l).2.trans u.symm))
    next m =>
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x l
      apply m
      rw [← (same i).1]
      exact mem_image.mpr ⟨x,(mem_filter.mp l).1,congrArg number (mem_filter.mp l).2⟩
  apply no
  rw [mass_rows,sum_congr rfl (fun i h => congrArg card (part i h)),sum_congr rfl count,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  exact dvd_mul_right _ _

def Three (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) :=
  ∃ B ⊆ D, TwoConnOn G B ∧ ∃ v : Fin 3 → V,
    (∀ i, v i ∈ inside G D B) ∧ (∀ i, degIn G H (v i) = 2) ∧
      Function.Injective v ∧ ∀ x, ∃ i, x ∉ anchors G H (v i)

variable [Fintype V]

theorem double_contacts (ls : L ⊆ lo G S)
    (lim : ∀ x ∈ S, degIn G S x ≤ 5)
    (cap : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 3)
    (cl : Cluster G (S \ L))
    (rows : ∀ D, Component G L D → Three G (S \ L) D)
    : ColOn G S 4 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl|⟨v,_⟩
  · exact ⟨fun _ => 0,by simp,by simp⟩
  let _ : Nonempty V := ⟨v⟩
  let H := S \ L
  let J := Row G L
  choose B sub conn r m size injr miss using fun t : J => rows t.val t.property
  let R (t : J) (i : Fin 3) := anchors G H (r t i)
  let U (t : J) := bag (R t) (miss t)
  let P := H.image (Rotate.box G H)
  have member (Q) (q : Q ∈ P) (x) (a : x ∈ Q) : x ∈ H ∧ Q = Rotate.box G H x := by
    obtain ⟨y,k,rfl⟩ := mem_image.mp q
    rcases mem_insert.mp a with rfl|l
    · exact ⟨k,rfl⟩
    obtain ⟨i,e⟩ := mem_anchors.mp l
    exact ⟨i,box_of_adj cl k i e⟩
  have val (Q) (q : Q ∈ P) (x) (a : x ∈ Q) : Q.card = degIn G H x + 1 := by
    rw [(member Q q x a).2,Rotate.box,card_insert_of_notMem (by simp [mem_anchors])]
    rfl
  have cost (x) : load U univ x ≤ degIn G L x := by
    apply le_trans _ (contact_sum x)
    apply sum_le_sum
    intro t _
    change (univ.filter (fun i => x ∈ R t i)).card ≤ (anchors G t.val x).card
    apply card_le_card_of_injOn (r t)
    · intro i h
      obtain ⟨_,e⟩ := mem_anchors.mp (mem_filter.mp h).2
      exact mem_anchors.mpr ⟨sub t (mem_filter.mp (m t i)).1,e.symm⟩
    exact (injr t).injOn
  have total (x) (a : x ∈ H) : load U univ x + degIn G H x ≤ 5 :=
    (Nat.add_le_add_right (cost x) _).trans ((degrees ls x).le.trans (lim _ (mem_sdiff.mp a).1))
  have g : Data U univ P := by
    refine ⟨fun t _ => six_size (R t) (size t) (miss t),?_,?_,?_,?_,?_,?_⟩
    · intro Q q W w n
      exact Finset.disjoint_left.mpr fun x a d => n
        ((member _ q x a).2.trans (member _ w x d).2.symm)
    · intro x
      by_cases a : x ∈ H
      · exact (Nat.le_add_right ..).trans (total x a)
      have z : load U univ x = 0 := by
        apply sum_eq_zero
        intro t _
        change (univ.filter (fun i => x ∈ R t i)).card = 0
        exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
          fun i l => a (mem_anchors.mp (mem_filter.mp l).2).1)
      omega
    · intro Q q
      obtain ⟨x,a,rfl⟩ := mem_image.mp q
      rw [Rotate.box,card_insert_of_notMem (by simp [mem_anchors])]
      exact Nat.succ_le_succ (cap x a)
    · intro Q q two x i
      have := total _ (member Q q x i).1
      have := val Q q x i
      omega
    · intro Q q three x i
      have := total _ (member Q q x i).1
      have := val Q q x i
      omega
    intro Q q four x i
    have := total _ (member Q q x i).1
    have := val Q q x i
    omega
  obtain ⟨f,p,w⟩ := g.colour
  let c := number ∘ f
  have k (x) (_ : x ∈ H) : c x < 4 := bound _
  have proper (x) (a : x ∈ H) (y) (h : y ∈ H) (e : G.Adj x y) : c x ≠ c y :=
    fun eq => e.ne (p _ (mem_image_of_mem (Rotate.box G H) a) (mem_insert_self ..)
      (mem_insert_of_mem (mem_anchors.mpr ⟨h,e⟩)) (inj eq))
  have finish : ListCol G L (residual G S L c) := by
    apply list_components
    intro D d
    let t : J := ⟨D,d⟩
    by_contra no
    obtain ⟨W,h⟩ := Slots.common_nat ls d (sub t) (conn t)
      ⟨_,(mem_filter.mp (m t 0)).1⟩ k no
    exact avoid (R t) (miss t) f (w t (mem_univ _)) W
      (fun i => h _ (m t i))
  obtain ⟨d,a,u⟩ := glue (fun x i => mem_range.mpr (k x i)) proper finish
  exact ⟨d,fun _ i => mem_range.mp (a _ i),u⟩

/-- Retain the pairwise-disjoint version as an immediate special case. -/
theorem six_contacts (ls : L ⊆ lo G S)
    (lim : ∀ x ∈ S, degIn G S x ≤ 5)
    (cap : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 3)
    (cl : Cluster G (S \ L))
    (rows : ∀ D, Component G L D → Slots.Rows 1 G (S \ L) D)
    : ColOn G S 4 := by
  apply double_contacts ls lim cap cl
  intro D d
  obtain ⟨B,u,c,v,a,k,h⟩ := rows D d
  refine ⟨B,u,c,v,a,k,?_,?_⟩
  · intro i j eq
    by_contra n
    obtain ⟨x,b⟩ := card_pos.mp (show 0 < (anchors G (S \ L) (v i)).card from
      (by change 0 < degIn G (S \ L) (v i);rw [k];decide))
    exact Finset.disjoint_left.mp (h i j n) b (eq ▸ b)
  intro x
  by_contra! all
  exact Finset.disjoint_left.mp (h 0 1 (by decide)) (all 0) (all 1)

theorem obstruction (m : Core G S) :
    ∃ D, Component G (lo G S) D ∧ ¬Slots.Rows 1 G (hi G S) D := by
  by_contra! all
  exact m.crit.bad (six_contacts (L := lo G S) Subset.rfl m.degree
    (fun _ => high_ceiling m)
    (fun _ a _ b _ c => m.cluster _ _ _ (high m a) (high m b) (high m c)) all)

omit [Fintype V] in
/-- Three rows witness empty intersection in a family of pairs. -/
theorem rows_or_centre (ls : L ⊆ lo G S) (d : Component G L D)
    (reg : ∀ i ∈ D, degIn G D i = 2) :
    Three G (S \ L) D ∨ ∃ x ∈ S \ L, ∀ i ∈ D, G.Adj i x := by
  let R := anchors G (S \ L)
  have two (i) (a : i ∈ D) : (R i).card = 2 := by
    have t := degrees ls i
    rw [← d.degree a,reg _ a,(mem_filter.mp (ls (d.sub a))).2] at t
    change degIn G (S \ L) i = 2
    omega
  apply or_iff_not_imp_right.mpr
  intro h
  push Not at h
  obtain ⟨i,a⟩ := d.nonempty
  obtain ⟨x,y,ne,p⟩ := card_eq_two.mp (two i a)
  have u : x ∈ R i := by simp [p]
  have v : y ∈ R i := by simp [p]
  obtain ⟨j,b,r⟩ := h x (mem_anchors.mp u).1
  obtain ⟨k,c,s⟩ := h y (mem_anchors.mp v).1
  have big := degIn_card (G := G) a
  rw [reg _ a] at big
  have small : ({i,j,k} : Finset V).card ≤ 3 := by
    have := card_insert_le i ({j,k} : Finset V)
    have := card_insert_le j ({k} : Finset V)
    rw [card_singleton] at this
    omega
  obtain ⟨T,m,n,size⟩ := exists_subsuperset_card_eq
    (insert_subset a (insert_subset b (singleton_subset_iff.mpr c))) small big
  let f := (Fintype.equivFinOfCardEq (show Fintype.card ↥T = 3 by
    rw [Fintype.card_coe,size])).symm
  refine ⟨D,Subset.rfl,two_regular d.conn reg,fun l => f l,fun l =>
    mem_filter.mpr ⟨n (f l).property,by simp [anchors]⟩,
    fun l => two _ (n (f l).property),fun _ _ e => f.injective (Subtype.ext e),?_⟩
  intro z
  by_contra! every
  have all (w) (t : w ∈ ({i,j,k} : Finset V)) : z ∈ R w := by
    obtain ⟨l,e⟩ := f.surjective ⟨w,m t⟩
    have eq : (f l).val = w := congrArg Subtype.val e
    rw [← eq]
    exact every l
  have hit := all i (by simp)
  rw [p] at hit
  rcases mem_insert.mp hit with rfl|l
  · exact r (mem_anchors.mp (all j (by simp))).2
  exact s ((mem_singleton.mp l) ▸ (mem_anchors.mp (all k (by simp))).2)


omit [Fintype V] in
/-- A common high cannot use all five contacts on the cycle. -/
theorem centre_triangle (m : CriticalOn G S) (ls : L ⊆ lo G S) (d : Component G L D)
    (reg : ∀ i ∈ D, degIn G D i = 2) {x} (hx : x ∈ S \ L)
    (cap : degIn G S x ≤ 5) (all : ∀ i ∈ D, G.Adj i x) : D.card = 3 := by
  have sub := d.sub.trans ls
  obtain ⟨v,a⟩ := d.nonempty
  have conn := two_regular d.conn reg
  rcases m.low_gallai D sub conn with cl|odd
  · have := cl.degIn_add_one a
    rw [reg v a] at this
    exact this.symm
  by_contra ne
  have size : 5 ≤ D.card := by obtain ⟨k,e⟩ := odd.1;have := odd.2.1;omega
  have xs := (mem_sdiff.mp hx).1
  have out : x ∉ D := fun i => (mem_sdiff.mp hx).2 (d.sub i)
  have only : degIn G (S \ D) x = 0 := by
    have le : D.card ≤ degIn G D x := card_le_card (show D ⊆ anchors G D x from
      fun i h => mem_anchors.mpr ⟨h,(all i h).symm⟩)
    have := degrees sub x
    omega
  have no (w) (i : w ∈ S \ D) (e : G.Adj x w) : False :=
    only.not_gt (degIn_pos_iff.mpr ⟨w,i,e⟩)
  have ax : x ∈ anchors G (S \ D) v := mem_anchors.mpr ⟨mem_sdiff.mpr ⟨xs,out⟩,all v a⟩
  have two : 1 < (anchors G (S \ D) v).card := by
    have h := degrees sub v
    rw [reg v a,(mem_filter.mp (sub a)).2] at h
    change 1 < degIn G (S \ D) v
    omega
  obtain ⟨y,ay,n⟩ := exists_mem_ne two x
  obtain ⟨c,k,p⟩ := m.vertex x xs
  let f := Function.update c x (c y)
  have ext : FourOn G (S \ D) f := by
    constructor
    · intro z i
      by_cases eq : z = x
      · subst z; simpa [f] using k y (mem_erase.mpr ⟨n,(mem_sdiff.mp (mem_anchors.mp ay).1).1⟩)
      simpa [f,eq] using k z (mem_erase.mpr ⟨eq,(mem_sdiff.mp i).1⟩)
    intro z i w j e
    have r : z ≠ x := by rintro rfl; exact no w j e
    have s : w ≠ x := by rintro rfl; exact no z i e.symm
    simpa [f,r,s] using p z (mem_erase.mpr ⟨r,(mem_sdiff.mp i).1⟩)
      w (mem_erase.mpr ⟨s,(mem_sdiff.mp j).1⟩) e
  exact n (m.no_repetition sub d.conn ext a ay ax (by simp [f,n]))

theorem full_triangle (m : Core G S)
    (cycles : ∀ D, Component G (lo G S) D → ∀ i ∈ D, degIn G D i = 2) :
    ∃ D, Component G (lo G S) D ∧ D.card = 3 ∧ ∃ x ∈ hi G S, ∀ i ∈ D, G.Adj i x := by
  by_contra no
  apply m.crit.bad
  apply double_contacts (L := lo G S) Subset.rfl m.degree (fun _ => high_ceiling m)
    (fun _ a _ b _ c => m.cluster _ _ _ (high m a) (high m b) (high m c))
  intro D d
  refine (rows_or_centre Subset.rfl d (cycles D d)).resolve_right ?_
  rintro ⟨x,a,k⟩
  exact no ⟨D,d,centre_triangle m.crit Subset.rfl d (cycles D d) a (m.degree _ (mem_sdiff.mp a).1) k,x,a,k⟩

theorem repeated_triangle (m : Core G S) (large : 3 ≤ (hi G S).card)
    (tri : ∀ D, Component G (lo G S) D → D.card = 3 ∧ ∀ i ∈ D, degIn G D i = 2) :
    (∃ x ∈ hi G S, degIn G (hi G S) x = 3) ∧
    ∃ D, Component G (lo G S) D ∧ ∃ x ∈ hi G S, 2 ≤ degIn G D x := by
  constructor
  · by_contra! none
    apply Slots.cycles m large _ (fun D d => .inr (tri D d).2)
    intro x h
    have := none x h
    have := high_ceiling m h
    omega
  obtain ⟨D,d,sz,x,hx,all⟩ := full_triangle m fun D d => (tri D d).2
  refine ⟨D,d,x,hx,?_⟩
  have le : D.card ≤ degIn G D x := card_le_card (show D ⊆ anchors G D x from
    fun i h => mem_anchors.mpr ⟨h,(all i h).symm⟩)
  omega

end ThreeEdges.Forest
