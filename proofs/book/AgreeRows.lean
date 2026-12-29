import ContactMix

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

/-- A tree of fours uses all its contacts in one request. -/
theorem forest (ls : L ⊆ lo G S) (d : Component G L D) (tree : FourTree G D)
    (small : n ≤ 2) (two : 2 ≤ (ports G (S \ L) D).card) : Agree n G S L D := by
  refine ⟨_,filter_subset _ _,two,?_,?_⟩
  · have h := Fours.exits ls d tree
    rw [sum_filter]
    simp only [show ∀ x, (if 0 < degIn G D x then degIn G D x else 0) = degIn G D x from
      fun x => by split <;> omega]
    exact le_trans (by omega : n+2 ≤ 4) h
  intro c b no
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

variable [Fintype V]

theorem mixed_core (m : Core G S) (cost : n = 1 ∨ n = 2)
    (cap : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ n+1) :
    ∃ D, Component G (lo G S) D ∧ ¬Agree n G S (lo G S) D ∧ ¬Rows n G (hi G S) D := by
  by_contra! no
  apply m.crit.bad
  apply mix (n := n) (L := lo G S) Subset.rfl
  · intro x a
    have k := part (G := G) (S := S) x
    rw [(high m a).2] at k
    have := cap x a
    change (n+2)*degIn G (hi G S) x + 2*degIn G (lo G S) x ≤ 4*(n+2)
    rcases cost with rfl|rfl <;> omega
  · intro W sub size
    by_contra! full
    apply Arrows.not_five size (r := n+1) (by omega) (by omega) _ (fun x a y b z c =>
      m.cluster _ _ _ (high m (sub a)) (high m (sub b)) (high m (sub c)))
    intro x a
    have k := part (G := G) (S := S) x
    rw [(high m (sub a)).2] at k
    have l := full x a
    have u := degIn_mono (G := G) (show W ⊆ hi G S from sub) x
    have := cap x (sub a)
    rcases cost with rfl|rfl <;> omega
  intro D d
  exact or_iff_not_imp_left.mpr (no D d)

theorem three_or_agree (m : Core G S) (cap : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2) :
    ∃ D, Component G (lo G S) D ∧ ¬Agree 1 G S (lo G S) D ∧ ¬Rows 1 G (hi G S) D :=
  mixed_core m (.inl rfl) cap

theorem four_or_agree (m : Core G S) :
    ∃ D, Component G (lo G S) D ∧ ¬Agree 2 G S (lo G S) D ∧ ¬Rows 2 G (hi G S) D :=
  mixed_core m (.inr rfl) (fun _ => high_ceiling m)

end ThreeEdges.Slots
