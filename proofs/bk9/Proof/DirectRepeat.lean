import DirectChild

/-! # XIV §2. Paired prescriptions and transfer when two colours coincide. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V I : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : Finset V} {s v a u : V} {F : I → Finset V} {Z : Finset I}
    {D : SimpleGraph I}

theorem plain [Fintype V] [DecidableEq I] [DecidableRel D.Adj] (m : Minimum G)
    (apart : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → Disjoint (F i) (F j))
    (out : ∀ i ∈ Z, Disjoint R (F i)) (two : ∀ i ∈ Z, (F i).card = 2)
    (pos : Z.Nonempty)
    (new : ∀ i ∈ Z, (nb G R (F i)).card + degIn D Z i ≤ 9)
    (no : ∀ K ⊆ R, ∀ L ⊆ Z, K.card + L.card = 9 →
      CliqueOn G K → CliqueOn D L → (∀ i ∈ L, K ⊆ nb G R (F i)) → False) :
    Requests G G D F R Z := by
  have dj := (disjoint_biUnion_right ..).mpr out
  refine prescribe m apart ?_ ?_ new no
  · have b := card_le_univ (R ∪ Z.biUnion F)
    have pair : (Z : Set I).PairwiseDisjoint F := fun _ i _ j ne => apart _ i _ j ne
    rw [card_union_of_disjoint dj,card_biUnion pair,sum_const_nat two] at b
    have := card_pos.mpr pos
    omega
  · intro x _
    rw [← degIn_union dj]
    exact (degIn_le_degree _ _).trans (m.degree_le x)

structure Saved (G : SimpleGraph V) (R : Finset V) (c : V → ℕ) (s v a u : V) : Prop where
  good : Good G c (R ∪ {s,v,a})
  first : c s = c v
  second : c a = c s ∨ (c a = c u ∧ Good G c (insert u (R ∪ {s,v,a})))

theorem transfer {c : V → ℕ} {i j : ℕ} (hc : Good G c R)
    (so : s ∉ R) (vo : v ∉ R) (ao : a ∉ R) (uo : u ∉ R)
    (sv : s ≠ v) (au : a ≠ u) (dis : Disjoint ({s,v} : Finset V) {a,u})
    (ms : ¬ G.Adj s v) (ma : ¬ G.Adj a u)
    (sa : ¬ G.Adj s a) (va : ¬ G.Adj v a)
    (hi : i < 8) (hj : j < 8) (si : i ∉ seen G c R s) (vi : i ∉ seen G c R v)
    (aj : j ∉ seen G c R a) (uj : j ∉ seen G c R u) :
    ∃ d, (∀ x ∈ R, d x = c x) ∧ Saved G R d s v a u ∧ d s = i ∧ d a = j := by
  obtain ⟨b,old,good,bs,bv⟩ := colour_pair hc so vo sv ms hi si vi
  have ax : a ∉ R ∪ {s,v} := fun h => disjoint_right.mp dis (mem_insert_self ..)
    ((mem_union.mp h).resolve_left ao)
  have ux : u ∉ R ∪ {s,v} := fun h => disjoint_right.mp dis (by simp)
    ((mem_union.mp h).resolve_left uo)
  have free (x) (k : j ∉ seen G c R x)
      (p : i = j → ¬ G.Adj s x ∧ ¬ G.Adj v x) : j ∉ seen G b (R ∪ {s,v}) x := by
    intro h
    obtain ⟨t,l,e,hb⟩ := mem_seen.mp h
    rcases mem_union.mp l with r | r
    · exact k (mem_seen.mpr ⟨t,r,e,(old _ r).symm.trans hb⟩)
    simp only [mem_insert,mem_singleton] at r
    rcases r with rfl | rfl
    · exact (p (bs.symm.trans hb)).1 e.symm
    · exact (p (bv.symm.trans hb)).2 e.symm
  have fresh := free a aj (fun _ => ⟨sa,va⟩)
  have eq : insert a (R ∪ {s,v}) = R ∪ {s,v,a} := by ext; simp; tauto
  by_cases e : i = j
  · have g := extend_one good ax hj fresh
    rw [eq] at g
    have keep (x) (h : x ∈ R ∪ {s,v}) : Function.update b a j x = b x :=
      Function.update_of_ne (fun f : x = a => ax (f ▸ h)) ..
    have ds := (keep s (by simp)).trans bs
    have dv := (keep v (by simp)).trans bv
    exact ⟨_,fun x h => (keep _ (mem_union_left _ h)).trans (old x h),
      ⟨g,ds.trans dv.symm,.inl ((Function.update_self ..).trans (e.symm.trans ds.symm))⟩,
      ds,Function.update_self ..⟩
  obtain ⟨d,stay,g,da,du⟩ := colour_pair good ax ux au ma hj fresh
    (free _ uj (fun h => (e h).elim))
  rw [show R ∪ {s,v} ∪ {a,u} = insert u (R ∪ {s,v,a}) by ext; simp; tauto] at g
  have ds := (stay s (by simp)).trans bs
  have dv := (stay v (by simp)).trans bv
  exact ⟨d,fun _ h => (stay _ (mem_union_left _ h)).trans (old _ h),
    ⟨g.mono (subset_insert ..),ds.trans dv.symm,.inr ⟨da.trans du.symm,g⟩⟩,ds,da⟩

theorem unjoined_sum [Fintype V] (m : Minimum G)
    (so : s ∉ R) (vo : v ∉ R) (ao : a ∉ R) (uo : u ∉ R)
    (sv : s ≠ v) (au : a ≠ u) (dis : Disjoint ({s,v} : Finset V) {a,u})
    (ms : ¬ G.Adj s v) (ma : ¬ G.Adj a u)
    (sa : ¬ G.Adj s a) (va : ¬ G.Adj v a)
    (cs : degIn G R s ≤ 4) (cv : degIn G R v ≤ 5)
    (ca : degIn G R a ≤ 5) (cu : degIn G R u ≤ 5) (sum : degIn G R a + degIn G R u ≤ 9) :
    ∃ c, Saved G R c s v a u := by
  classical
  let F : Bool → Finset V := fun i => if i then {a,u} else {s,v}
  let D : SimpleGraph Bool := ⊥
  have req : Requests G G D F R univ := by
    apply plain m
    · rintro (_|_) _ (_|_) _ ne
      · exact (ne rfl).elim
      · exact dis
      · exact dis.symm
      · exact (ne rfl).elim
    · rintro (_|_) _ <;> simp [F,so,vo,ao,uo]
    · rintro (_|_) _ <;> simp [F,card_pair sv,card_pair au]
    · exact univ_nonempty
    · intro i _
      have zero : degIn D univ i = 0 := by simp [degIn,anchors,D]
      rw [zero,add_zero]
      cases i
      · exact (nb_pair_le (x := s) (y := v)).trans (by omega)
      · exact (nb_pair_le (x := a) (y := u)).trans (by omega)
    · intro K _ L _ n cl _ cover
      have l := card_le_univ L
      rw [Fintype.card_bool] at l
      rcases L.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
      · rw [card_empty,add_zero] at n; exact no_K9 m.childMinimal n cl
      cases i
      · exact no_seven_cover m (cs.trans (by decide)) cv (cover _ hi) (by omega) cl
      · exact no_seven_cover m ca cu (cover _ hi) (by omega) cl
  obtain ⟨c,d,g,h,ok⟩ := req
  have free (i) (x) (j : x ∈ F i) : d i ∉ seen G c R x := by
    intro bad
    obtain ⟨w,k,e,eq⟩ := mem_seen.mp bad
    exact ok _ (mem_univ i) _ j _ k e eq.symm
  obtain ⟨w,_,saved,_⟩ := transfer g so vo ao uo sv au dis ms ma sa va
    (h.1 _ (mem_univ false)) (h.1 _ (mem_univ true))
    (free _ _ (by simp [F])) (free _ _ (by simp [F]))
    (free _ _ (by simp [F])) (free _ _ (by simp [F]))
  exact ⟨w,saved⟩

theorem unjoined [Fintype V] (m : Minimum G)
    (so : s ∉ R) (vo : v ∉ R) (ao : a ∉ R) (uo : u ∉ R)
    (sv : s ≠ v) (au : a ≠ u) (dis : Disjoint ({s,v} : Finset V) {a,u})
    (ms : ¬ G.Adj s v) (ma : ¬ G.Adj a u)
    (sa : ¬ G.Adj s a) (va : ¬ G.Adj v a)
    (cs : degIn G R s ≤ 4) (cv : degIn G R v ≤ 5)
    (ca : degIn G R a ≤ 4) (cu : degIn G R u ≤ 5) :
    ∃ c, Saved G R c s v a u := by
  exact unjoined_sum m so vo ao uo sv au dis ms ma sa va cs cv (ca.trans (by decide)) cu (by omega)

end BK9.V3.Direct
