import DirectUnequal

/-! # XIV §2. Simultaneous prescriptions, with independent control of old edges. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips

variable {V I : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] {R : Finset V}

omit [DecidableEq V] in
theorem smaller (m : Minimum G) {W : Type} [DecidableEq W] (J : SimpleGraph W)
    [DecidableRel J.Adj] (D : Finset W) (size : D.card < Fintype.card V)
    (cap : ∀ x ∈ D, degIn J D x ≤ 9)
    (no : ∀ K ⊆ D, K.card = 9 → CliqueOn J K → False) :
    ∃ c, Good J c D := by
  classical
  change ColOn J D 8
  rw [colOn_iff]
  by_contra h
  have ce : Counterexample (J.induce (↑D : Set W)) := by
    refine ⟨fun v => ?_, ?_, h⟩
    · rw [degree_induce_eq_degIn]; exact cap v.1 v.2
    · intro K cl
      apply no (K.map (Function.Embedding.subtype _))
      · intro x hx
        obtain ⟨y,_,rfl⟩ := mem_map.mp hx
        exact y.2
      · rw [card_map,cl.card_eq]
      · intro x hx y hy ne
        obtain ⟨a,i,rfl⟩ := mem_map.mp hx
        obtain ⟨b,j,rfl⟩ := mem_map.mp hy
        exact cl.isClique i j (fun eq => ne (congrArg _ eq))
  have le := m.fewest _ _ ce
  exact size.not_ge (by simpa using le)

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem disjoint_count [DecidableEq I] {Z : Finset I} {F : I → Finset V}
    (apart : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → Disjoint (F i) (F j))
    (hit : ∀ i ∈ Z, ∃ v ∈ F i, v ∈ R) : Z.card ≤ R.card := by
  classical
  by_cases em : Z.Nonempty
  · obtain ⟨i,hi⟩ := em
    obtain ⟨a,_,_⟩ := hit _ hi
    have h (j : I) : ∃ v, j ∈ Z → v ∈ F j ∧ v ∈ R := by
      by_cases k : j ∈ Z
      · obtain ⟨v,u,t⟩ := hit _ k
        exact ⟨v,fun _ => ⟨u,t⟩⟩
      exact ⟨a,fun x => (k x).elim⟩
    choose f hf using h
    refine card_le_card_of_injOn f (fun _ u => (hf _ u).2) ?_
    intro x k y l e
    by_contra ne
    exact disjoint_left.mp (apart x k y l ne) (hf _ k).1 (e.symm ▸ (hf _ l).1)
  rw [not_nonempty_iff_eq_empty.mp em,card_empty]
  exact Nat.zero_le _

def joined (H : SimpleGraph V) (D : SimpleGraph I) (N : I → Finset V) : SimpleGraph (V ⊕ I) where
  Adj
    | .inl u,.inl v => H.Adj u v
    | .inl u,.inr i => u ∈ N i
    | .inr i,.inl u => u ∈ N i
    | .inr i,.inr j => D.Adj i j
  symm := ⟨by
    rintro (a|a) (b|b) h
    · exact H.symm.symm _ _ h
    · exact h
    · exact h
    · exact D.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (a|a)
    · exact H.loopless.irrefl _
    · exact D.loopless.irrefl _⟩

variable [DecidableEq I] {Z : Finset I} {D : SimpleGraph I} {F : I → Finset V}

def Requests (G H : SimpleGraph V) (D : SimpleGraph I) (F : I → Finset V)
    (R : Finset V) (Z : Finset I) : Prop :=
  ∃ c d, Good H c R ∧ Good D d Z ∧
    ∀ i ∈ Z, ∀ u ∈ F i, ∀ x ∈ R, G.Adj u x → d i ≠ c x

theorem prescribe [DecidableRel H.Adj] [DecidableRel D.Adj] (m : Minimum G)
    (apart : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → Disjoint (F i) (F j))
    (size : R.card + Z.card < Fintype.card V)
    (old : ∀ x ∈ R, degIn H R x + degIn G (Z.biUnion F) x ≤ 9)
    (new : ∀ i ∈ Z, (nb G R (F i)).card + degIn D Z i ≤ 9)
    (no : ∀ K ⊆ R, ∀ L ⊆ Z, K.card + L.card = 9 →
      CliqueOn H K → CliqueOn D L → (∀ i ∈ L, K ⊆ nb G R (F i)) → False) :
    Requests G H D F R Z := by
  classical
  let N (i) := nb G R (F i)
  let J := joined H D N
  let U := R.disjSum Z
  have cap (v) (h : v ∈ U) : degIn J U v ≤ 9 := by
    cases v with
    | inl x =>
      have xr := inl_mem_disjSum.mp h
      let A := Z.filter fun i => x ∈ N i
      have n : A.card ≤ degIn G (Z.biUnion F) x := by
        refine disjoint_count (F := F) (fun _ u _ v ne =>
          apart _ (mem_filter.mp u).1 _ (mem_filter.mp v).1 ne) ?_
        intro i hi
        obtain ⟨k,j⟩ := mem_filter.mp hi
        obtain ⟨_,a,l,e⟩ := mem_nb.mp j
        exact ⟨a,l,mem_anchors.mpr ⟨mem_biUnion.mpr ⟨i,k,l⟩,e.symm⟩⟩
      have sub : anchors J U (.inl x) ⊆ (anchors H R x).disjSum A := by
        rintro (u|u) i
        · exact inl_mem_disjSum.mpr (mem_anchors.mpr
            ⟨inl_mem_disjSum.mp (mem_anchors.mp i).1,(mem_anchors.mp i).2⟩)
        · exact inr_mem_disjSum.mpr (mem_filter.mpr
            ⟨inr_mem_disjSum.mp (mem_anchors.mp i).1,(mem_anchors.mp i).2⟩)
      apply (card_le_card sub).trans
      rw [card_disjSum]
      exact (Nat.add_le_add_left n _).trans (old _ xr)
    | inr i =>
      have sub : anchors J U (.inr i) ⊆ (N i).disjSum (anchors D Z i) := by
        rintro (u|u) j
        · exact inl_mem_disjSum.mpr (mem_anchors.mp j).2
        · exact inr_mem_disjSum.mpr (mem_anchors.mpr
            ⟨inr_mem_disjSum.mp (mem_anchors.mp j).1,(mem_anchors.mp j).2⟩)
      apply (card_le_card sub).trans
      rw [card_disjSum]
      exact new _ (inr_mem_disjSum.mp h)
  have ban (K) (k : K ⊆ U) (n : K.card = 9) (cl : CliqueOn J K) : False := by
    refine no K.toLeft (fun _ i => inl_mem_disjSum.mp (k (mem_toLeft.mp i)))
      K.toRight (fun _ i => inr_mem_disjSum.mp (k (mem_toRight.mp i)))
      (card_toLeft_add_card_toRight.trans n) ?_ ?_ ?_
    · exact fun _ a _ b ne => cl _ (mem_toLeft.mp a) _ (mem_toLeft.mp b)
        (fun e => ne (Sum.inl.inj e))
    · exact fun _ a _ b ne => cl _ (mem_toRight.mp a) _ (mem_toRight.mp b)
        (fun e => ne (Sum.inr.inj e))
    · exact fun _ a _ b => cl _ (mem_toRight.mp a) _ (mem_toLeft.mp b) (by simp)
  obtain ⟨c,good⟩ := smaller m J U (by rw [show U = R.disjSum Z from rfl,card_disjSum]; exact size)
    cap ban
  refine ⟨fun x => c (.inl x),fun i => c (.inr i),⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact fun _ i => good.1 _ (inl_mem_disjSum.mpr i)
  · exact fun _ i _ j => good.2 _ (inl_mem_disjSum.mpr i) _ (inl_mem_disjSum.mpr j)
  · exact fun _ i => good.1 _ (inr_mem_disjSum.mpr i)
  · exact fun _ i _ j => good.2 _ (inr_mem_disjSum.mpr i) _ (inr_mem_disjSum.mpr j)
  · exact fun _ i u j _ k e => good.2 _ (inr_mem_disjSum.mpr i) _ (inl_mem_disjSum.mpr k)
      (mem_nb.mpr ⟨k,u,j,e⟩)

end BK9.V3.Direct
