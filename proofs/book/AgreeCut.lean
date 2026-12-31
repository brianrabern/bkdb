import AlignCut

/-! # One agreement per component suffices -/
namespace ThreeEdges.Alignment
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Palette
open scoped Classical
variable {k : ℕ} {P Q U W : Finset ℕ} {f : Equiv.Perm ℕ}
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B S X D : Finset V} {x y : V} {c d : V → ℕ}

/-- A repeated colour at the root pays for every vertex of a connected patch. -/
theorem restore (cov : S = A ∪ X) (dis : Disjoint A X)
    (cap : ∀ v ∈ X, degIn G S v ≤ k) (pc : Paint G A k c)
    (save : ∀ D, Component G X D → ∃ v ∈ D, ¬ Set.InjOn c ↑(anchors G A v)) :
    ColOn G S k := by
  have eq : S \ X = A := by rw [cov,union_sdiff_cancel_right dis]
  let L := fun _ : V => range k
  have good (D) (h : Component G X D) (v) (i : v ∈ D) :
      degIn G D v ≤ (left G S X L c v).card := by
    rw [h.degree i]
    exact card_left (by rw [cov]; exact subset_union_right) c (by simpa [L] using cap v (h.sub i))
  have ok : ListCol G X (left G S X L c) := by
    apply list_components
    intro D h
    obtain ⟨v,i,n⟩ := save D h
    apply listCol_of_surplus h.conn (good D h) i
    have lt := lt_of_le_of_ne (card_image_le (s := anchors G A v) (f := c))
      (fun e => n (card_image_iff.mp e))
    have l := le_card_sdiff ((anchors G A v).image c) (range k)
    have b := cap _ (h.sub i)
    rw [cov,degIn_union dis] at b
    rw [card_range] at l
    rw [h.degree i]
    unfold left L
    rw [eq]
    change ((anchors G A v).image c).card < degIn G A v at lt
    omega
  obtain ⟨g,l,r⟩ := glue (by rw [eq]; exact fun v i => mem_range.mpr (pc.1 v i))
    (by rw [eq]; exact pc.2) ok
  exact ⟨_,fun _ i => mem_range.mp (l _ i),r⟩

/-- The roots may be chosen independently in the different components.
Only the internal degree at each root matters. -/
theorem rooted_cut (bad : ¬ ColOn G S k) (two : 2 ≤ k)
    (cov : S = (A ∪ B) ∪ X) (dis : Disjoint A B) (out : Disjoint (A ∪ B) X)
    (cap : ∀ v ∈ X, degIn G S v = k) (pc : Paint G A k c) (pd : Paint G B k d)
    (ne : X.Nonempty)
    (roots : ∀ D, Component G X D → ∃ v ∈ D, 2 ≤ degIn G A v ∧ 2 ≤ degIn G B v) :
    k < crossing G A B + X.card := by
  classical
  by_contra! small
  let C := X.powerset.filter (Component G X)
  have comp (D) (i : D ∈ C) := (mem_filter.mp i).2
  obtain ⟨v₀,_⟩ : S.Nonempty := by
    by_contra! e
    exact bad ⟨fun _ => 0,by simp [e],by simp [e]⟩
  let _ : Nonempty V := ⟨v₀⟩
  choose! z mem side other using fun D i => roots D (comp D i)
  let P D := (anchors G A (z D)).image c
  let Q D := (anchors G B (z D)).image d
  let cost D := degIn G D (z D) + 1
  let T := C.filter fun D => Set.InjOn c ↑(anchors G A (z D)) ∧ Set.InjOn d ↑(anchors G B (z D))
  have req : Requests k T P Q cost := by
    refine ⟨fun D _ => image_subset_iff.mpr (fun _ a => mem_range.mpr (pc.1 _ (mem_anchors.mp a).1)),
      fun D _ => image_subset_iff.mpr (fun _ a => mem_range.mpr (pd.1 _ (mem_anchors.mp a).1)),?_⟩
    intro D i
    obtain ⟨j,l,r⟩ := mem_filter.mp i
    have h := comp D j
    have a := h.sub (mem _ j)
    have full := (cap _ a).ge
    rw [cov,degIn_union out,degIn_union dis] at full
    unfold P Q cost
    rw [h.degree (mem _ j),card_image_iff.mpr l,card_image_iff.mpr r]
    unfold degIn at *
    omega
  have pos (D) (i : D ∈ T) : (P D).Nonempty ∧ (Q D).Nonempty := by
    have j := (mem_filter.mp i).1
    exact ⟨(card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (side D j))).image _,(card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (other D j))).image _⟩
  have ds : (↑T : Set (Finset V)).PairwiseDisjoint id := by
    intro D i E j n
    exact Finset.disjoint_left.mpr fun _ a b =>
      n ((comp _ (mem_filter.mp i).1).unique (comp _ (mem_filter.mp j).1) a b)
  have sum : ∑ D ∈ T, cost D ≤ X.card := by
    have sub : T.biUnion id ⊆ X := biUnion_subset.mpr fun D i => (comp D (mem_filter.mp i).1).sub
    apply le_trans _ (card_le_card sub)
    rw [card_biUnion ds]
    apply sum_le_sum
    intro D i
    have a := mem D (mem_filter.mp i).1
    have incl : anchors G D (z D) ⊂ D := ⟨filter_subset ..,fun s =>
      (mem_anchors.mp (s a)).2.ne rfl⟩
    exact card_lt_card incl
  have fit : Fits k (crossing G A B) T P Q cost := by
    rcases T.eq_empty_or_nonempty with e|⟨D,i⟩
    · left
      rw [e,sum_empty]
      have := card_pos.mpr ne
      omega
    obtain ⟨j,l,r⟩ := mem_filter.mp i
    right
    refine ⟨by omega,D,i,Nat.succ_pos _,?_,?_⟩
    · unfold P; rw [card_image_iff.mpr l]; exact side _ j
    unfold Q; rw [card_image_iff.mpr r]; exact other _ j
  obtain ⟨f,_,ok,hit⟩ := join dis pc pd req pos two fit
  apply bad
  apply restore cov out (fun v i => (cap v i).le) ok
  intro D h
  have i : D ∈ C := mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩
  refine ⟨_,mem D i,fun inj => ?_⟩
  have l (x) (j : x ∈ anchors G A (z D)) : x ∈ anchors G (A ∪ B) (z D) :=
    mem_anchors.mpr ⟨mem_union_left _ (mem_anchors.mp j).1,(mem_anchors.mp j).2⟩
  have r (x) (j : x ∈ anchors G B (z D)) : x ∈ anchors G (A ∪ B) (z D) :=
    mem_anchors.mpr ⟨mem_union_right _ (mem_anchors.mp j).1,(mem_anchors.mp j).2⟩
  have lc (x) (j : x ∈ anchors G A (z D)) : paste A c d f x = f (c x) :=
    ite_eq_left (mem_anchors.mp j).1
  have rc (x) (j : x ∈ anchors G B (z D)) : paste A c d f x = d x :=
    ite_eq_right (Finset.disjoint_right.mp dis (mem_anchors.mp j).1)
  have t : D ∈ T := by
    refine mem_filter.mpr ⟨i,fun x a y b e => inj (l _ a) (l _ b) ?_,
      fun x a y b e => inj (r _ a) (r _ b) ?_⟩
    · rw [lc _ a,lc _ b,e]
    rw [rc _ a,rc _ b,e]
  obtain ⟨a,u,w⟩ := hit D t
  obtain ⟨x,j,rfl⟩ := mem_image.mp u
  obtain ⟨y,g,e⟩ := mem_image.mp w
  have eq := inj (l _ j) (r _ g) (by rw [lc _ j,rc _ g,e])
  exact Finset.disjoint_left.mp dis (mem_anchors.mp j).1 (eq.symm ▸ (mem_anchors.mp g).1)

end ThreeEdges.Alignment
