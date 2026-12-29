import SixContacts

/-! # One partially met block costs one colour

A vertex seeing some but not all interior vertices of a block of lows
can be blocked by that entire component at just one colour. Charge
all savings at the vertex simultaneously.
-/
namespace ThreeEdges.Forest
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Bits ThreeEdges.Rotate ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {S L D : Finset V} {x : V}
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → ℕ}

def PartialContact (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (D : Finset V) :=
  ∃ B ⊆ D, TwoConnOn G B ∧ ∃ i ∈ inside G D B, ∃ j ∈ inside G D B, G.Adj i x ∧ ¬G.Adj j x

noncomputable def veto (G : SimpleGraph V) [DecidableRel G.Adj] (S L D : Finset V)
    (c : V → ℕ) (x : V) :=
  (range 4).filter fun a => ¬ ListCol G D (residual G S L (Function.update c x a))

theorem one_veto (ls : L ⊆ lo G S) (hx : x ∈ S \ L)
    (d : Component G L D) (hit : PartialContact G x D)
    (good : FourOn G ((S \ L).erase x) c) :
    (veto G S L D c x).card ≤ 1 := by
  obtain ⟨B,sub,conn,i,hi,j,hj,e,n⟩ := hit
  let N := anchors G (S \ L)
  let f := fun a => Function.update c x a
  have xi : x ∈ N i := mem_anchors.mpr ⟨hx,e⟩
  have row (a) (h : a ∈ veto G S L D c x) :
      (N i).image (f a) = (N j).image c ∧ Set.InjOn (f a) ↑(N i) := by
    obtain ⟨b,m⟩ := mem_filter.mp h
    have k (v) (u : v ∈ S \ L) : f a v < 4 := by
      by_cases eq : v = x
      · subst v; simpa [f] using mem_range.mp b
      rw [show f a v = c v from Function.update_of_ne eq ..]
      exact good.bound _ (mem_erase.mpr ⟨eq,u⟩)
    obtain ⟨A,w⟩ := Slots.common_nat ls d sub conn ⟨_,(mem_filter.mp hi).1⟩ k m
    refine ⟨((w i hi).1.trans (w j hj).1.symm).trans ?_,(w i hi).2⟩
    exact image_congr fun y r => Function.update_of_ne
      (show y ≠ x by rintro rfl; exact n (mem_anchors.mp r).2) _ _
  apply card_le_one.mpr
  intro a ha b hb
  have u := ((row a ha).1.trans (row b hb).1.symm)
  have t : f a x ∈ (N i).image (f b) := u ▸ mem_image_of_mem (f a) xi
  obtain ⟨y,v,k⟩ := mem_image.mp t
  by_cases eq : y = x
  · subst y; simpa [f] using k.symm
  have same : f a y = f b y := by simp [f,eq]
  exact (eq ((row a ha).2 v xi (same.trans k))).elim

variable [Fintype V]

/-- The neighbours left outside the selected components and the vetoes
of all the components together cover all four colours. -/
theorem cover_veto (m : CriticalOn G S)
    (good : FourOn G ((S \ L).erase x) c) :
    4 ≤ ((anchors G (S \ L) x).image c).card +
      ∑ t : Row G L, (veto G S L t.val c x).card := by
  let A := (anchors G (S \ L) x).image c
  let B := fun t : Row G L => veto G S L t.val c x
  have cover : range 4 ⊆ A ∪ univ.biUnion B := by
    intro a ha
    by_contra missing
    have out (y) (h : y ∈ S \ L) (e : G.Adj x y) : c y ≠ a :=
      fun r => missing (mem_union_left _ (mem_image.mpr ⟨y,mem_anchors.mpr ⟨h,e⟩,r⟩))
    let f := Function.update c x a
    have k (u) (i : u ∈ S \ L) : f u ∈ range 4 := by
      by_cases eq : u = x
      · subst u; simpa [f] using ha
      simp only [f,Function.update_of_ne eq]
      exact mem_range.mpr (good.bound u (mem_erase.mpr ⟨eq,i⟩))
    have p (u) (i : u ∈ S \ L) (v) (j : v ∈ S \ L) (e : G.Adj u v) : f u ≠ f v := by
      by_cases r : u = x
      · subst u; simpa [f,e.ne.symm] using (out v j e).symm
      by_cases s : v = x
      · subst v; simpa [f,r] using out u i e.symm
      simpa [f,r,s] using good.valid _ (mem_erase.mpr ⟨r,i⟩) _ (mem_erase.mpr ⟨s,j⟩) e
    have ok : ListCol G L (residual G S L f) := by
      apply list_components
      intro D d
      by_contra no
      exact missing (mem_union_right _ (mem_biUnion.mpr
        ⟨⟨D,d⟩,mem_univ _,mem_filter.mpr ⟨ha,no⟩⟩))
    obtain ⟨g,h,w⟩ := glue k p ok
    exact m.bad ⟨g,fun _ i => mem_range.mp (h _ i),w⟩
  exact (card_range 4).ge.trans ((card_le_card cover).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le ..) _)))

noncomputable def saving (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (D : Finset V) :=
  if PartialContact G x D then degIn G D x - 1 else 0

omit [Fintype V] in
theorem saved (ls : L ⊆ lo G S) (hx : x ∈ S \ L)
    (d : Component G L D) (good : FourOn G (S.erase x) c) :
    (veto G S L D c x).card + saving G x D ≤ degIn G D x := by
  have ext (v) (h : v ∈ (S \ L).erase x) : v ∈ S.erase x :=
    mem_erase.mpr ⟨(mem_erase.mp h).1,(mem_sdiff.mp (mem_erase.mp h).2).1⟩
  have ins (v) (h : v ∈ D) : v ∈ S.erase x :=
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2 (e ▸ d.sub h),low_sub (ls (d.sub h))⟩
  unfold saving
  split
  next hit =>
    have h := one_veto ls hx d hit (c := c) ⟨fun _ i => good.bound _ (ext _ i),
      fun _ i _ j => good.valid _ (ext _ i) _ (ext _ j)⟩
    obtain ⟨B,sub,_,i,hi,_,_,e,_⟩ := hit
    have pos : 0 < degIn G D x := degIn_pos_iff.mpr ⟨i,sub (mem_filter.mp hi).1,e.symm⟩
    omega
  rw [Nat.add_zero]
  suffices veto G S L D c x ⊆ (anchors G D x).image c from
    (card_le_card this).trans card_image_le
  intro a h
  by_contra out
  apply (mem_filter.mp h).2
  refine ⟨c,fun v i => mem_sdiff.mpr ⟨mem_range.mpr (good.bound _ (ins v i)),?_⟩,
    fun u i v j => good.valid u (ins u i) v (ins v j)⟩
  intro clash
  obtain ⟨y,m,k⟩ := mem_image.mp clash
  obtain ⟨u,e⟩ := mem_anchors.mp m
  by_cases eq : y = x
  · subst y
    exact out (mem_image.mpr ⟨v,mem_anchors.mpr ⟨i,e.symm⟩,by simpa using k.symm⟩)
  exact good.valid v (ins v i) y (ext _ (mem_erase.mpr ⟨eq,u⟩)) e
    (by simpa [eq] using k.symm)

/-- All components compete for the same spare degree. -/
theorem savings (m : CriticalOn G S) (ls : L ⊆ lo G S) (hx : x ∈ S \ L) :
    4 + ∑ t : Row G L, saving G x t.val ≤ degIn G S x := by
  obtain ⟨c,k,p⟩ := m.vertex x (mem_sdiff.mp hx).1
  have ext (v) (h : v ∈ (S \ L).erase x) : v ∈ S.erase x :=
    mem_erase.mpr ⟨(mem_erase.mp h).1,(mem_sdiff.mp (mem_erase.mp h).2).1⟩
  have h := cover_veto m (x := x) (L := L) (c := c) ⟨fun _ i => k _ (ext _ i),
    fun _ i _ j => p _ (ext _ i) _ (ext _ j)⟩
  have a := sum_le_sum (s := univ) (fun t (_ : t ∈ (univ : Finset (Row G L))) =>
    saved ls hx t.property (c := c) ⟨k,p⟩)
  rw [sum_add_distrib] at a
  have b := a.trans (contact_sum x)
  have l : ((anchors G (S \ L) x).image c).card ≤ degIn G (S \ L) x := card_image_le
  have r := degrees ls x
  omega


theorem unique_saving (m : CriticalOn G S) (cap : degIn G S x ≤ 5)
    (ls : L ⊆ lo G S) (hx : x ∈ S \ L)
    (d : Component G L D) (h : PartialContact G x D) (two : 2 ≤ degIn G D x)
    {E : Finset V} (e : Component G L E) (k : PartialContact G x E)
    (other : 2 ≤ degIn G E x) : D = E := by
  by_contra ne
  let i : Row G L := ⟨D,d⟩
  let j : Row G L := ⟨E,e⟩
  have n : i ≠ j := fun r => ne (congrArg Subtype.val r)
  have u : 2 ≤ ∑ t ∈ ({i,j} : Finset (Row G L)), saving G x t.val := by
    rw [sum_pair n]
    change 2 ≤ saving G x D + saving G x E
    simp only [saving,ite_eq_left h,ite_eq_left k]
    omega
  have a := u.trans (sum_le_sum_of_subset (subset_univ _))
  have b := savings m ls hx
  omega

/-- The three remaining neighbours see distinct colours even when both
the vertex and the entire component have been deleted. -/
theorem rigid (m : CriticalOn G S) (cap : degIn G S x ≤ 5)
    (ls : D ⊆ lo G S) (hx : x ∈ S \ D)
    (conn : ConnOn G D) (h : PartialContact G x D) (two : 2 ≤ degIn G D x)
    (good : FourOn G ((S \ D).erase x) c) :
    degIn G D x = 2 ∧ degIn G S x = 5 ∧
    Set.InjOn c ↑(anchors G (S \ D) x) ∧ (veto G S D D c x).card = 1 := by
  have pos : D.Nonempty := by
    obtain ⟨B,u,_,i,a,_⟩ := h
    exact ⟨i,u (mem_filter.mp a).1⟩
  have d : Component G D D := ⟨Subset.rfl,pos,conn,fun _ _ _ a _ => a⟩
  have all : (univ : Finset (Row G D)) = {⟨D,d⟩} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_univ _,fun t _ => ?_⟩
    obtain ⟨v,a⟩ := t.property.nonempty
    exact Subtype.ext (t.property.unique d a (t.property.sub a))
  have a := cover_veto m good
  rw [all,sum_singleton] at a
  change 4 ≤ ((anchors G (S \ D) x).image c).card + (veto G S D D c x).card at a
  have k := one_veto ls hx d h good
  have l : ((anchors G (S \ D) x).image c).card ≤ degIn G (S \ D) x := card_image_le
  have t := degrees ls x
  refine ⟨by omega,by omega,card_image_iff.mp ?_,by omega⟩
  change _ = degIn G (S \ D) x
  omega

end ThreeEdges.Forest
