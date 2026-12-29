import BundleRows

/-! # A forced agreement can replace the whole row calculation -/
namespace ThreeEdges.Slots
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest
open ThreeEdges.Fours ThreeEdges.Bits ThreeEdges.Rotate ThreeEdges.Cut
open scoped Classical
variable {V : Type} [DecidableEq V] {n : ℕ} {S L D B U : Finset V}
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A common part of several rows may be cancelled. The one remaining
entry in each row would have to have the same colour. -/
theorem cancel (ls : L ⊆ lo G S) (d : Component G L D) (sub : B ⊆ D)
    (conn : TwoConnOn G B) (big : 2 ≤ U.card) (pay : n+2 ≤ ∑ x ∈ U, degIn G D x)
    (A : Finset V) (rows : ∀ x ∈ U, x ∉ A ∧
      ∃ v ∈ inside G D B, anchors G (S \ L) v = insert x A) :
    Agree n G S L D := by
  have inc (x) (a : x ∈ U) : x ∈ S \ L := by
    obtain ⟨v,_,e⟩ := (rows x a).2
    exact (mem_anchors.mp (show x ∈ anchors G (S \ L) v by rw [e];simp)).1
  refine ⟨U,fun _ => inc _,big,pay,fun c k no x a y b => ?_⟩
  obtain ⟨p,i,r⟩ := (rows x a).2
  obtain ⟨q,j,s⟩ := (rows y b).2
  obtain ⟨Y,h⟩ := common_nat ls d sub conn ⟨_,(mem_filter.mp i).1⟩ k no
  obtain ⟨l,uniq⟩ := h p i
  have m := (h q j).1
  rw [r] at l uniq
  rw [s] at m
  have t := mem_image_of_mem c (mem_insert_self x A)
  rw [l,← m,image_insert] at t
  rcases mem_insert.mp t with done|u
  · exact done
  obtain ⟨w,z,e⟩ := mem_image.mp u
  exact ((rows x a).1 ((uniq (mem_insert_of_mem z) (mem_insert_self ..) e) ▸ z)).elim

theorem tree_block (ls : L ⊆ lo G S) (d : Component G L D) (tree : FourTree G D)
    (c : V → ℕ) (b : ∀ x ∈ S \ L, c x < 4) (no : ¬ListCol G D (residual G S L c)) :
    ∀ x ∈ ports G (S \ L) D, ∀ y ∈ ports G (S \ L) D, c x = c y := by
  have enough (i) (a : i ∈ D) : degIn G D i ≤ (residual G S L c i).card := by
    rw [d.degree a]
    exact residual_degree ls c _ (d.sub a)
  obtain ⟨k,_,same⟩ := tree.constant _ ⟨fun _ _ => sdiff_subset,enough,no⟩
  have forced (w) (a : w ∈ ports G (S \ L) D) : c w = k := by
    obtain ⟨i,p⟩ := mem_filter.mp a
    obtain ⟨v,hv,e⟩ := degIn_pos_iff.mp p
    apply same v hv _ (mem_range.mpr (b _ i))
    intro avail
    exact (mem_sdiff.mp avail).2 (mem_image_of_mem c (mem_anchors.mpr ⟨i,e.symm⟩))
  exact fun x a y b => (forced x a).trans (forced y b).symm

/-- A tree of fours uses all its contacts in one request. -/
theorem forest (ls : L ⊆ lo G S) (d : Component G L D) (tree : FourTree G D)
    (small : n ≤ 2) (two : 2 ≤ (ports G (S \ L) D).card) : Agree n G S L D := by
  refine ⟨_,filter_subset _ _,two,?_,?_⟩
  · have h := Fours.exits ls d tree
    rw [sum_filter]
    simp only [show ∀ x, (if 0 < degIn G D x then degIn G D x else 0) = degIn G D x from
      fun x => by split <;> omega]
    exact le_trans (by omega : n+2 ≤ 4) h
  exact tree_block ls d tree

theorem ports_three (m : Core G S) (ls : L ⊆ lo G S) (d : Component G L D)
    (large : 3 ≤ (S \ L).card) : 3 ≤ (ports G (S \ L) D).card := by
  have sub : ports G (S \ L) D ⊆ S \ L := filter_subset ..
  by_contra! small
  obtain ⟨Q,u,v,size⟩ := exists_subsuperset_card_eq sub (by omega : _ ≤ 2)
    (le_trans (by decide : 2 ≤ 3) large)
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp size
  obtain ⟨z,l,k,a,b⟩ := Fours.third m d ls (v (mem_insert_self ..))
    (v (mem_insert_of_mem (mem_singleton_self y))) n large
  have h := u (mem_filter.mpr ⟨l,k⟩)
  simp [a,b] at h

variable [Fintype V]

/-- Repeated contacts are allowed in every block. A high degree cap
of two needs three rows, a cap of three needs four. -/
theorem colour_mixed (ls : L ⊆ lo G S) (cost : n = 1 ∨ n = 2)
    (lim : ∀ x ∈ S, degIn G S x ≤ 5)
    (cap : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ n+1)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ z ∈ S \ L,
      x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (pieces : ∀ D, Component G L D → Agree n G S L D ∨ Pairs n G (S \ L) D) :
    ColOn G S 4 := by
  refine mix_pairs ls ?_ ?_ pieces
  · intro x a
    have k := degrees ls x
    have t := lim x (mem_sdiff.mp a).1
    have := cap x a
    rcases cost with rfl|rfl <;> omega
  intro W sub size
  by_contra! full
  apply Arrows.not_five size (r := n+1) (by omega) (by omega) _ (fun x a y b z c =>
    join _ (sub a) _ (sub b) _ (sub c))
  intro x a
  have k := degrees ls x
  have t := lim x (mem_sdiff.mp (sub a)).1
  have l := full x a
  have u := degIn_mono (G := G) sub x
  have := cap x (sub a)
  rcases cost with rfl|rfl <;> omega

theorem mixed_core (m : Core G S) (cost : n = 1 ∨ n = 2)
    (cap : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ n+1) :
    ∃ D, Component G (lo G S) D ∧ ¬Agree n G S (lo G S) D ∧ ¬Pairs n G (hi G S) D := by
  by_contra! no
  apply m.crit.bad
  apply colour_mixed (L := lo G S) Subset.rfl cost m.degree cap
    (fun x a y b z c => m.cluster _ _ _ (high m a) (high m b) (high m c))
  intro D d
  exact or_iff_not_imp_left.mpr (no D d)

theorem three_or_agree (m : Core G S) (cap : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2) :
    ∃ D, Component G (lo G S) D ∧ ¬Agree 1 G S (lo G S) D ∧ ¬Pairs 1 G (hi G S) D :=
  mixed_core m (.inl rfl) cap

theorem four_or_agree (m : Core G S) :
    ∃ D, Component G (lo G S) D ∧ ¬Agree 2 G S (lo G S) D ∧ ¬Pairs 2 G (hi G S) D :=
  mixed_core m (.inr rfl) (fun _ => high_ceiling m)

omit [Fintype V] in
/-- No separating pair means that a whole low component has
at least three contacts as soon as there are three highs. -/
theorem many_ports (m : Core G S) (large : 3 ≤ (hi G S).card) (d : Component G (lo G S) D) :
    3 ≤ (ports G (hi G S) D).card := by
  exact ports_three m Subset.rfl d large

theorem obstruction (m : Core G S) (large : 3 ≤ (hi G S).card) (cost : n = 1 ∨ n = 2)
    (cap : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ n+1) :
    ∃ D, Component G (lo G S) D ∧ ¬FourTree G D ∧
      ((∀ i ∈ D, degIn G D i = 2) → n = 2 ∧ D.card = 3) := by
  obtain ⟨D,d,no,miss⟩ := mixed_core m cost cap
  have cnt := many_ports m large d
  refine ⟨D,d,fun t => no (forest Subset.rfl d t (by omega) ((by decide : 2 ≤ 3).trans cnt)),fun cycle => ?_⟩
  obtain ⟨i,a⟩ := d.nonempty
  have big := degIn_card (G := G) a
  rw [cycle _ a] at big
  by_contra bad
  apply miss
  refine ⟨D,Subset.rfl,two_regular d.conn cycle,D,?_,by omega,?_,?_⟩
  · intro j b
    exact mem_filter.mpr ⟨b,by simp [anchors]⟩
  · intro j b
    have h := part (G := G) (S := S) j
    rw [← d.degree b,cycle j b,(mem_filter.mp (d.sub b)).2] at h
    omega
  refine cnt.trans (card_le_card ?_)
  intro x h
  obtain ⟨v,u⟩ := mem_filter.mp h
  obtain ⟨j,b,e⟩ := degIn_pos_iff.mp u
  exact mem_biUnion.mpr ⟨j,b,mem_anchors.mpr ⟨v,e.symm⟩⟩

theorem cycles (m : Core G S) (large : 3 ≤ (hi G S).card)
    (cap : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2)
    (pieces : ∀ D, Component G (lo G S) D → FourTree G D ∨ ∀ i ∈ D, degIn G D i = 2) :
    False := by
  obtain ⟨D,d,no,small⟩ := obstruction (n := 1) m large (.inl rfl) cap
  exact (by decide : (1 : ℕ) ≠ 2) (small ((pieces D d).resolve_left no)).1

theorem with_fours (m : Core G S) (large : 3 ≤ (hi G S).card)
    (pieces : ∀ D, Component G (lo G S) D → FourTree G D ∨ ∀ i ∈ D, degIn G D i = 2) :
    ∃ D, Component G (lo G S) D ∧ D.card = 3 ∧ ∀ i ∈ D, degIn G D i = 2 := by
  obtain ⟨D,d,no,small⟩ := obstruction (n := 2) m large (.inr rfl) (fun _ => high_ceiling m)
  have h := (pieces D d).resolve_left no
  exact ⟨D,d,(small h).2,h⟩

end ThreeEdges.Slots
