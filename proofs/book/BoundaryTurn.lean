import BoundaryCells

/-! A vertex with three live visits must be the singleton of a triangle.
Exchanging it with either neighbour transfers all three visits. -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] [Fintype T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H F : Finset V}
    {D : T → Finset V} {x y z : V} {c d : V → Colour}

def Full (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (D : T → Finset V) (c : V → Colour) (x : V) : Prop :=
  (visits G H D x).card = 3 ∧ visits G H D x ⊆ active G H D c

def Best (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
    (D : T → Finset V) (c : V → Colour) : Prop :=
  Good G H c ∧ ∀ d, Good G H d → (active G H D c).card ≤ (active G H D d).card

def Paired (G : SimpleGraph V) (H : Finset V) (c : V → Colour) (x : V) :=
  ∃ w ∈ H, G.Adj x w ∧ (c x).1 = (c w).1

variable (fr : Frame G H) (piece : ∀ t, Piece G H (D t))
    (one : ∀ x ∈ H, (visits G H D x).card + (waste G H D x).card ≤ 3)
    (cap : ∀ x ∈ H, (visits G H D x).card ≤ 3)
    (best : Best G H D c)

include piece one in
theorem flip (mx : x ∈ H) (i : Full G H D c x) (diff : (d x).1 ≠ (c x).1)
    (same : ∀ u, u ≠ x → d u = c u) :
    active G H D d ⊆ active G H D c \ visits G H D x := by
  intro t m
  have p := (mem_filter.mp m).2
  have sz := one x mx
  rw [i.1] at sz
  have once (a : t ∈ visits G H D x) : Once G H (D t) x := by
    by_contra no
    have := card_pos.mpr (show (waste G H D x).Nonempty from ⟨t,mem_filter.mpr ⟨a,no⟩⟩)
    omega
  have n : t ∉ visits G H D x := fun a =>
    change (piece t) (once a) diff same
      (mem_filter.mp (i.2 a)).2 p
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,missed same (mt visits_iff.mpr n) p⟩,n⟩

include piece one best in
theorem otherColour (m : x ∈ H) (i : Full G H D c x) (a : Colour) (diff : a.1 ≠ (c x).1) :
    ∃ z ∈ H, G.Adj x z ∧ c z = a := by
  by_contra! no
  let d := update c x a
  have proper : Good G H d := by
    intro v hv u hu e
    unfold d
    by_cases h : v = x
    · subst v; rw [update_self,update_of_ne e.ne.symm]; exact (no _ hu e).symm
    rw [update_of_ne h]
    by_cases k : u = x
    · subst u; rw [update_self]; exact no _ hv e.symm
    rw [update_of_ne k]; exact best.1 _ hv _ hu e
  have sub := flip piece one m i (d := d) (by simpa [d]) (fun _ h => update_of_ne h _ _)
  have := (best.2 _ proper).trans (card_le_card sub)
  have := card_sdiff_add_card_eq_card i.2
  have := i.1
  omega

include piece one best fr in
theorem unpaired (m : x ∈ H) (i : Full G H D c x) : ¬Paired G H c x := by
  rintro ⟨w,k,e,p⟩
  have big := one_lt_card.mpr (show ∃ a ∈ cell G H c x, ∃ b ∈ cell G H c x, a ≠ b from
    ⟨x,self_cell m,w,mem_filter.mpr ⟨k,.inr e.symm,p.symm⟩,e.ne⟩)
  have l := few fr piece one best.1 best.2 m big
  rw [inter_eq_right.mpr i.2,i.1] at l
  contradiction

include piece one best fr cap in
theorem passTriple (m : x ∈ H) (i : Full G H D c x) :
    ∃ z ∈ H, G.Adj x z ∧ ∃ d, Best G H D d ∧ Full G H D d z ∧
      (∀ u, u ≠ x → u ≠ z → d u = c u) ∧
      ∀ v ∈ H, (v = x ∨ G.Adj x v) → v ≠ z → Paired G H d v := by
  obtain ⟨z,j,e,hz⟩ := otherColour piece one best m i (!(c x).1,false) (by simp)
  obtain ⟨w,k,g,hw⟩ := otherColour piece one best m i (!(c x).1,true) (by simp)
  have n : z ≠ w := by rintro rfl; simp [hz] at hw
  have edge := fr.join _ j _ k _ m n e.symm g.symm
  have big : 1 < (cell G H c z).card := one_lt_card.mpr
    ⟨z,self_cell j,w,mem_filter.mpr ⟨k,.inr edge.symm,by rw [hz,hw]⟩,n⟩
  obtain ⟨b,p,dz,s⟩ := turn fr best.1 j big
  have eq : (b z).1 = (b x).1 := by
    rw [s x e.ne]; rw [hz] at dz; simp at dz; exact dz
  have big' : 1 < (cell G H b x).card := one_lt_card.mpr
    ⟨x,self_cell m,z,mem_filter.mpr ⟨j,.inr e.symm,eq⟩,e.ne⟩
  obtain ⟨d,q,dx,r⟩ := turn fr p m big'
  have same (u) (a : u ≠ x) (l : u ≠ z) : d u = c u := (r _ a).trans (s _ l)
  have xw : (d x).1 = (d w).1 := by
    rw [same w g.ne.symm n.symm,hw]; rw [s x e.ne] at dx; simp; grind
  let a := update c x (d x)
  have sub := flip piece one m i (d := a) (by rw [s x e.ne] at dx; simpa [a])
    (fun _ h => update_of_ne h _ _)
  have keep (v) (l : v ≠ z) : d v = a v := by
    by_cases h : v = x
    · simp [h,a]
    rw [same v h l]; exact (update_of_ne h _ _).symm
  have inc : active G H D d ⊆ (active G H D c \ visits G H D x) ∪ visits G H D z := by
    intro t u
    by_cases l : t ∈ visits G H D z
    · exact mem_union_right _ l
    exact mem_union_left _ (sub (mem_filter.mpr ⟨mem_univ _,
      missed keep (mt visits_iff.mpr l) (mem_filter.mp u).2⟩))
  have low := best.2 d q
  have high := (card_le_card inc).trans (card_union_le ..)
  have := card_sdiff_add_card_eq_card i.2
  have := i.1
  have := cap z j
  have all := eq_of_subset_of_card_le inc ((card_union_le ..).trans (by omega))
  refine ⟨z,j,e,d,⟨q,fun f h => le_trans (by omega) (best.2 f h)⟩,⟨by omega,?_⟩,
    same,fun v l u out => ?_⟩
  · rw [all]; exact subset_union_right
  rcases u with rfl|u
  · exact ⟨w,k,g,xw⟩
  have vw : v = w := by
    by_contra no
    have sub : ({v,z,w} : Finset V) ⊆ anchors G H x :=
      insert_subset (mem_anchors.mpr ⟨l,u⟩) (insert_subset (mem_anchors.mpr ⟨j,e⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr ⟨k,g⟩)))
    have h := (card_le_card sub).trans (fr.two x m)
    simp [out,no,n] at h
  subst v
  exact ⟨x,m,g.symm,xw.symm⟩

end ThreeEdges.Boundary
