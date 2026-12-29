import Walk

/-! # A single bridgeless piece must attach twice in each completion. -/
namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G J K : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel K.Adj]
  {A D S T W L : Finset V} {x w : V}

namespace CommonPiece

def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (w : V)
    (D : Finset V) := crossing G D (S \ D) + degIn G D w

def Solid (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) :=
  ∀ U Z : Finset V, D = U ∪ Z → Disjoint U Z → U.Nonempty → Z.Nonempty →
    2 ≤ crossing G U Z

private theorem add {U Z : Finset V} (sub : D ⊆ S) (eq : D = U ∪ Z)
    (dis : Disjoint U Z) :
    boundary G S w U + boundary G S w Z = boundary G S w D + 2 * crossing G U Z := by
  have su : S \ U = Z ∪ (S \ D) := by
    ext v
    have m : v ∈ U ∪ Z → v ∈ S := fun h => sub (eq.ge h)
    have n : v ∈ U → v ∉ Z := fun h => disjoint_left.mp dis h
    simp only [eq,mem_sdiff,mem_union] at m ⊢
    tauto
  have sz : S \ Z = U ∪ (S \ D) := by
    ext v
    have m : v ∈ U ∪ Z → v ∈ S := fun h => sub (eq.ge h)
    have n : v ∈ U → v ∉ Z := fun h => disjoint_left.mp dis h
    simp only [eq,mem_sdiff,mem_union] at m ⊢
    tauto
  have zu : Disjoint Z (S \ D) := disjoint_sdiff.mono_left (by rw [eq]; exact subset_union_right)
  have uz : Disjoint U (S \ D) := disjoint_sdiff.mono_left (by rw [eq]; exact subset_union_left)
  have dec : crossing G D (S \ D) = crossing G U (S \ D) + crossing G Z (S \ D) := by
    rw [eq]; simp only [crossing,degIn_union dis,sum_add_distrib]
  unfold boundary
  rw [su,sz,dec,show degIn G D w = _ from eq.symm ▸ degIn_union (G := G) dis w]
  rw [crossing,crossing,sum_union zu,sum_union uz]
  have sym := crossing_comm G U Z
  unfold crossing at *
  omega

/-- Take a smallest nonempty part with at most two boundary edges if
one exists. Otherwise use the whole set. -/
theorem choose (pos : S.Nonempty) (few : degIn G S w ≤ 3) :
    ∃ D ⊆ S, D.Nonempty ∧ Solid G D ∧ (D = S ∨ boundary G S w D ≤ 2) ∧
      ∀ U ⊂ D, U.Nonempty → 3 ≤ boundary G S w U := by
  classical
  let ok := fun U => U.Nonempty ∧ (U = S ∨ boundary G S w U ≤ 2)
  obtain ⟨D,h,best⟩ := exists_min_image (S.powerset.filter ok) card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,pos,.inl rfl⟩⟩
  obtain ⟨sd,ne,bd⟩ := mem_filter.mp h
  have sub := mem_powerset.mp sd
  have small : boundary G S w D ≤ 3 := by
    rcases bd with rfl|k
    · simpa [boundary,crossing] using few
    · omega
  have more : ∀ U ⊂ D, U.Nonempty → 3 ≤ boundary G S w U := by
    intro U lt p
    by_contra! f
    exact (card_lt_card lt).not_ge (best U (mem_filter.mpr
      ⟨mem_powerset.mpr (lt.1.trans sub),p,.inr (by omega)⟩))
  refine ⟨D,sub,ne,?_,bd,more⟩
  intro U Z eq dis u z
  have l := more U (by rw [eq]; exact ⟨subset_union_left,fun a =>
    disjoint_right.mp dis z.choose_spec (a (mem_union_right _ z.choose_spec))⟩) u
  have r := more Z (by rw [eq]; exact ⟨subset_union_right,fun a =>
    disjoint_left.mp dis u.choose_spec (a (mem_union_left _ u.choose_spec))⟩) z
  have := add (G := G) (w := w) sub eq dis
  omega


/-- A completion on T pays for the part of the cut not covered by
the shared graph. The distinguished vertex can be absent. -/
theorem pays {a : V} (crit : CriticalOn K T) (host : K ≤ G) (inT : S ⊆ T)
    (out : a ∉ S) (far : ((T \ S).erase a).Nonempty)
    (link : ∀ v ∈ S, K.Adj a v → G.Adj w v)
    (sub : D ⊆ S) (pos : D.Nonempty) :
    4 ≤ boundary G S w D + crossing K D ((T \ S).erase a) := by
  have lt : D ⊂ T := by
    obtain ⟨u,h⟩ := far
    obtain ⟨ut,off⟩ := mem_sdiff.mp (mem_of_mem_erase h)
    exact ⟨sub.trans inT,fun e => off (sub (e ut))⟩
  have lo := crit.cut_sdiff lt pos
  have inc : T \ D ⊆ insert a (S \ D) ∪ (T \ S).erase a := by
    intro v hv
    simp only [mem_sdiff,mem_union,mem_insert,mem_erase] at hv ⊢
    by_cases h : v ∈ S <;> by_cases e : v = a <;> tauto
  have dis : Disjoint (insert a (S \ D)) ((T \ S).erase a) :=
    disjoint_insert_left.mpr ⟨notMem_erase _ _,disjoint_sdiff.mono
      sdiff_subset (erase_subset ..)⟩
  have le : crossing K D (T \ D) ≤ crossing K D (insert a (S \ D) ∪ (T \ S).erase a) :=
    sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
  have av : degIn K D a ≤ degIn G D w := by
    apply card_le_card
    intro v h
    obtain ⟨vd,e⟩ := mem_anchors.mp h
    exact mem_anchors.mpr ⟨vd,link _ (sub vd) e⟩
  have inside : crossing K D (S \ D) ≤ crossing G D (S \ D) := by
    apply sum_le_sum
    intro v _
    apply card_le_card
    exact fun u h => mem_anchors.mpr ⟨(mem_anchors.mp h).1,host (mem_anchors.mp h).2⟩
  unfold boundary
  unfold crossing at *
  rw [sum_union dis,sum_insert (fun h => out (mem_sdiff.mp h).1)] at le
  omega

theorem twice {a : V} (crit : CriticalOn K T) (host : K ≤ G) (inT : S ⊆ T)
    (out : a ∉ S) (far : ((T \ S).erase a).Nonempty)
    (cap : a ∈ T → degIn K T a ≤ 5)
    (link : ∀ v ∈ S, K.Adj a v → G.Adj w v)
    (sub : D ⊆ S) (pos : D.Nonempty) (bd : D = S ∨ boundary G S w D ≤ 2) :
    2 ≤ crossing K D ((T \ S).erase a) := by
  rcases bd with rfl|small
  · by_cases ha : a ∈ T
    · have split : T.erase a = D ∪ (T \ D).erase a := by
        rw [← erase_eq_of_notMem out, ← erase_union_distrib, erase_eq_of_notMem out,
          union_sdiff_of_subset inT]
      exact crit.erase_cut ha (cap ha) split
        (disjoint_sdiff.mono_right (erase_subset ..)) pos far
    rw [erase_eq_of_notMem (fun h => ha (mem_sdiff.mp h).1)]
    have lt : D ⊂ T := ⟨inT,fun h => (mem_sdiff.mp (mem_of_mem_erase far.choose_spec)).2
      (h (mem_sdiff.mp (mem_of_mem_erase far.choose_spec)).1)⟩
    exact le_trans (by decide : 2 ≤ 4) (crit.cut_sdiff lt pos)
  have := pays crit host inT out far link sub pos
  omega
end CommonPiece


open CommonPiece

/-- The same part works for both critical graphs, even when the second
one has no replacement vertex. The distinguished vertex w has at most
three contacts in the old remainder. -/
theorem Return.common_piece (r : Return G K A T W L x)
    (old : CriticalOn J (insert x A)) (host : J ≤ G)
    (degree : degIn J (insert x A) x ≤ 5) (col : ColOn G A 4)
    (outside : w ∉ A) (few : degIn G A w ≤ 3) (cap : w ∈ T → degIn K T w ≤ 5)
    (reverse : ∀ v ∈ A ∩ T, G.Adj x v → G.Adj w v) :
    ∃ D ⊆ A ∩ T, D.Nonempty ∧ Solid G D ∧
      2 ≤ crossing J D (A \ T) ∧ 2 ≤ crossing K D ((T \ A).erase w) ∧
      ∀ U ⊂ D, U.Nonempty → 3 ≤ boundary G (A ∩ T) w U := by
  let S := A ∩ T
  have low : S ⊆ A := inter_subset_left
  have high : S ⊆ T := inter_subset_right
  have ow : w ∉ S := fun h => outside (low h)
  have ox : x ∉ S := fun h => r.left (low h)
  have bound := (degIn_mono (G := G) low w).trans few
  have small {F : SimpleGraph V} [DecidableRel F.Adj] {Y : Finset V} {a : V}
      (h : CriticalOn F Y) (ay : a ∈ Y)
      (link : ∀ v ∈ S, F.Adj a v → G.Adj w v) : ((Y \ S).erase a).Nonempty := by
    by_contra! empty
    have inc : anchors F Y a ⊆ anchors G S w := by
      intro v hv
      obtain ⟨vy,e⟩ := mem_anchors.mp hv
      have vs : v ∈ S := by
        by_contra no
        have z := mem_erase.mpr ⟨e.ne.symm,mem_sdiff.mpr ⟨vy,no⟩⟩
        rw [empty] at z
        exact notMem_empty _ z
      exact mem_anchors.mpr ⟨vs,link v vs e⟩
    exact (Nat.not_succ_le_self 3) (((h.min_degree ay).trans (card_le_card inc)).trans bound)
  have left : ∀ v ∈ S, J.Adj x v → G.Adj w v := fun v h e => reverse v h (host e)
  have right : ∀ v ∈ S, K.Adj w v → G.Adj w v := fun _ _ e => r.host e
  have far : ((T \ S).erase w).Nonempty := by
    by_cases wt : w ∈ T
    · exact small r.critical wt right
    by_contra! empty
    apply r.critical.bad
    apply colOn_of_subgraph col _ (fun _ _ _ _ e => r.host e)
    intro v hv
    by_contra no
    have z : v ∈ (T \ S).erase w := mem_erase.mpr ⟨fun e => wt (e ▸ hv),
      mem_sdiff.mpr ⟨hv,fun h => no (low h)⟩⟩
    rw [empty] at z
    exact notMem_empty _ z
  obtain ⟨D,sub,pos,solid,bd,more⟩ := CommonPiece.choose r.meets bound
  have p := twice old host (low.trans (subset_insert x A)) ox
    (small old (mem_insert_self ..) left) (fun _ => degree) left sub pos bd
  have q := twice r.critical r.host high ow far cap right sub pos bd
  have e : (insert x A \ S).erase x = A \ T := by
    ext v
    have n : v ∈ A → v ≠ x := fun hv e => r.left (e ▸ hv)
    simp only [S,mem_erase,mem_sdiff,mem_insert,mem_inter]
    tauto
  have f : T \ S = T \ A := by
    ext v; simp only [S,mem_sdiff,mem_inter]; tauto
  rw [e] at p
  rw [f] at q
  exact ⟨D,sub,pos,solid,p,q,more⟩

#print axioms Return.common_piece
end ThreeEdges
