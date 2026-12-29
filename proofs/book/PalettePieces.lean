import PaletteMatch
import LowComponents

/-! # Independent permutations in the components outside a coloured shore -/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B C D : Finset V} {x : V} {c d : V → ℕ} {n a : ℕ}

/-- A component which vetoes a colour must carry a whole row of
ordered pairs unless its cut contains a large rectangle.
We read the exterior colour first. -/
theorem veto (bad : ¬ ColOn G (insert x (A ∪ B)) n)
    (out : x ∉ A ∪ B) (dis : Disjoint A B) (pc : Paint G A n c)
    (ha : a ∈ available G A n x c) :
    ∃ C, Component G B C ∧
      (Paint G (A ∪ B) n c → 0 < degIn G C x) ∧ ∀ d, Paint G C n d →
      Room n (types G C A d c) →
      ∀ b ∈ available G C n x d, (b,a) ∈ types G C A d c := by
  classical
  have ha' := mem_range.mp (mem_sdiff.mp ha).1
  have miss (v) (hv : v ∈ A) (e : G.Adj x v) : c v ≠ a := fun eq =>
    (mem_sdiff.mp ha).2 (mem_image.mpr ⟨v,mem_anchors.mpr ⟨hv,e⟩,eq⟩)
  let L (v : V) := (range n).filter fun i =>
    (G.Adj x v → i ≠ a) ∧ ∀ u ∈ A, G.Adj v u → i ≠ c u
  have fail : ¬ ListCol G B L := by
    rintro ⟨f,ok,adj⟩
    have spec (v) (hv : v ∈ B) := mem_filter.mp (ok v hv)
    have p : Paint G B n f :=
      ⟨fun v hv => mem_range.mp (spec v hv).1,adj⟩
    obtain ⟨⟨u,v⟩,h,e⟩ := clash ha' bad rfl out dis pc p miss
      (fun v hv => (spec v hv).2.1)
    obtain ⟨uA,vB,uv⟩ := mem_cutEdges.mp h
    exact (spec v vB).2.2 u uA uv.symm e.symm
  obtain ⟨C,k,block⟩ : ∃ C, Component G B C ∧ ¬ ListCol G C L := by
    by_contra! no
    exact fail (list_components no)
  refine ⟨C,k,?_,?_⟩
  · intro joint
    apply card_pos.mpr
    by_contra no
    apply block
    have sub := k.sub.trans (subset_union_right (s₁ := A))
    refine ⟨c,?_,fun u h v i e => joint.2 u (sub h) v (sub i) e⟩
    intro v h
    refine mem_filter.mpr ⟨mem_range.mpr (joint.1 _ (sub h)),?_,?_⟩
    · exact fun e => (no ⟨v,mem_anchors.mpr ⟨h,e⟩⟩).elim
    exact fun u hu e => joint.2 v (sub h) u (mem_union_left _ hu) e
  intro d pd few b hb
  by_contra free
  obtain ⟨f,pin,inj,ok⟩ := few.matching (mem_range.mp (mem_sdiff.mp hb).1) ha' free
  apply block
  refine ⟨f ∘ d,?_,fun i hi j hj e h => pd.2 i hi j hj e
    (inj (mem_range.mpr (pd.1 i hi)) (mem_range.mpr (pd.1 j hj)) h)⟩
  intro v hv
  obtain ⟨bd,no⟩ := ok _ (pd.1 v hv)
  refine mem_filter.mpr ⟨mem_range.mpr bd,?_,?_⟩
  · intro e eq
    exact (mem_sdiff.mp hb).2 (mem_image.mpr ⟨v,mem_anchors.mpr ⟨hv,e⟩,
      inj (mem_range.mpr (pd.1 v hv)) (mem_sdiff.mp hb).1 (eq.trans pin.symm)⟩)
  intro u hu e eq
  apply no
  exact mem_image.mpr ⟨(v,u),mem_cutEdges.mpr ⟨hv,hu,e⟩,Prod.ext rfl eq.symm⟩

/-- Without a large forbidden rectangle, one component accounts for
*all* exterior contacts. There is no bound on the edge count. -/
theorem concentrate (bad : ¬ ColOn G (insert x (A ∪ B)) 4)
    (out : x ∉ A ∪ B) (dis : Disjoint A B) (pc : Paint G A 4 c)
    (pd : Paint G B 4 d) (old : degIn G A x ≤ 3) (new : degIn G B x ≤ 3)
    (cap : degIn G A x + degIn G B x ≤ 5)
    (few : ∀ C, Component G B C → (Paint G (A ∪ B) 4 c → 0 < degIn G C x) →
      Room 4 (types G C A d c)) :
    ∃ C, Component G B C ∧ anchors G B x = anchors G C x ∧
      (available G C 4 x d ×ˢ available G A 4 x c ⊆ types G C A d c) ∧
      (available G C 4 x d).card + (available G A 4 x c).card = 3 ∧ degIn G A x + degIn G C x = 5 := by
  classical
  let P := available G A 4 x c
  let Q (C) := available G C 4 x d
  have left : 4 ≤ P.card + degIn G A x := slots
  have row (a) (ha : a ∈ P) : ∃ C, Component G B C ∧ 2 ≤ degIn G C x ∧
      ∀ b ∈ Q C, (b,a) ∈ types G C A d c := by
    obtain ⟨C,k,meet,h⟩ := veto bad out dis pc ha
    have paint : Paint G C 4 d :=
      ⟨fun i hi => pd.1 _ (k.sub hi),fun i hi j hj => pd.2 _ (k.sub hi) _ (k.sub hj)⟩
    have sub := h d paint (few C k meet)
    have right : 4 ≤ (Q C).card + degIn G C x := slots
    have := degIn_mono (G := G) k.sub x
    have lt := few C k meet (Q C) {a} (card_pos.mp (by omega)) (singleton_nonempty _) (by
      rintro ⟨b,i⟩ h
      obtain ⟨hb,hi⟩ := mem_product.mp h
      rw [show i = a from mem_singleton.mp hi]
      exact sub b hb)
    rw [card_singleton] at lt
    exact ⟨C,k,by omega,sub⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨C,k,two,_⟩ := row a ha
  have sub : Q C ×ˢ P ⊆ types G C A d c := by
    rintro ⟨b,i⟩ h
    obtain ⟨hb,hi⟩ := mem_product.mp h
    obtain ⟨D,l,two',all⟩ := row i hi
    have eq : C = D := by
      by_contra ne
      have apart : Disjoint C D := disjoint_left.mpr fun v vc vd =>
        ne (k.unique l vc vd)
      have le := degIn_mono (G := G) (union_subset k.sub l.sub) x
      rw [degIn_union apart] at le
      omega
    subst D
    exact all b hb
  have right : 4 ≤ (Q C).card + degIn G C x := slots
  have bound := degIn_mono (G := G) k.sub x
  have small := few C k (fun _ => by omega) (Q C) P (card_pos.mp (by omega)) ⟨a,ha⟩ sub
  refine ⟨C,k,?_,sub,?_,by omega⟩
  · exact (eq_of_subset_of_card_le (filter_subset_filter _ k.sub)
      (show degIn G B x ≤ degIn G C x by omega)).symm
  change (Q C).card + P.card = 3
  omega

#print axioms concentrate
end ThreeEdges.Palette
