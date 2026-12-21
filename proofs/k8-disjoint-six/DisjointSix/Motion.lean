import DisjointSix.RowReduction

/-! ## MoonCommon.Triple -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof
variable {V : Type} [DecidableEq V] {Q T U D : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {p q x y z a b d w : V} {c : V → ℕ} {f : Fin 4 ↪ V}

theorem Cup.impossible (h : Cup E Q N a b d p q) : False := by
  have m := h.fork.base
  rcases m.2.2 _ h.card_verts' h.child with ⟨K,n,k⟩|⟨t,u,v,r,s,i,j,l,o,g,_⟩
  · apply m.2.1
    by_cases z : p ∈ K
    · exact h.hasO5_of_k5 n k z
    exact .inl ⟨K,n,oclique_of_ident k z⟩
  have miss := g.notMem_of_hub h.hdeg_p' (by
    intro w e wp
    obtain ⟨_,le,_,wq,_⟩ := h.nbr_p e wp
    exact (hdeg_ident_le wp wq).trans le)
  apply o5_not_hcol g.nodup
  apply HCol.mono (erasePins h.remP)
  exact fun e k => mem_del.mpr ⟨g.sub k,fun l => miss (o5Edges_subset_verts k l)⟩

theorem noTriple [Fintype V] (h : Minimal4 E Q N) : NoTriple E Q N := by
  intro a b d p q ab ad bd pq n k
  have z : Fork E Q N {a,b,d} p q := ⟨h,by
    rw [card_insert_of_notMem (by simp [ab,ad]),card_pair bd],pq,n,k⟩
  obtain ⟨c,u,⟨f,m,l⟩,t⟩ := z.ex
  have r : Fixed E Q N {a,b,d} p q c f := ⟨z,u,m,l,t⟩
  have low (x) (e : x ∈ ({a,b,d} : Finset V)) : Low E x :=
    ⟨erasePins (k _ e).1.1,z.count e⟩
  have fp : p ∉ Q.biUnion N := fun e => by have := h.1.low p z.canP e; have := r.high; omega
  have fq : q ∉ Q.biUnion N := fun e => by have := h.1.low q z.rev.canP e; have := r.swap.high; omega
  have aa : a ∈ ({a,b,d} : Finset V) := by simp
  have bb : b ∈ ({a,b,d} : Finset V) := by simp
  have dd : d ∈ ({a,b,d} : Finset V) := by simp
  exact (Cup.of_K5Minus z ⟨low _ aa,low _ bb,low _ dd,erasePins z.canP,
    (unpinned fp).symm.trans r.high,erasePins z.rev.canP,(unpinned fq).symm.trans r.swap.high,pq,
    r.triangle _ aa _ bb ab,r.triangle _ aa _ dd ad,r.triangle _ bb _ dd bd,
    (z.atP aa).symm.2,(z.atP bb).symm.2,(z.atP dd).symm.2,
    (z.rev.atP aa).symm.2,(z.rev.atP bb).symm.2,(z.rev.atP dd).symm.2⟩).impossible

end Moon.InnerProof

end

/-! ## MoonInner.Sides -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

def onPins (N : V → Finset V) (P : Fin 2 ↪ V) : Finset V := univ.biUnion (fun i => N (P i))

theorem onPins_iff : x ∈ onPins N P ↔ ∃ i, x ∈ N (P i) := by simp [onPins]

def Side (E : Finset (Finset V)) (N : V → Finset V) (P : Fin 2 ↪ V) (A : Finset V) :=
  ∃ c : V → ℕ, (∀ v, c v < 2) ∧ (∀ e ∈ inside E A, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) ∧
    ∀ i, ∀ v ∈ A, v ∈ N (P i) → c v ≠ i.val

theorem Side.mono (s : Side E N P A) (sub : B ⊆ A) : Side E N P B := by
  obtain ⟨c,hc,he,hp⟩ := s
  exact ⟨c,hc,fun e hh => he _ (mem_inside.mpr ⟨(mem_inside.mp hh).1,
    (mem_inside.mp hh).2.trans sub⟩),fun i v hv => hp i v (sub hv)⟩

structure Compatible (Q : Finset V) (P T : Fin 2 ↪ V) : Prop where
  fst : ∀ i, P i ∈ Q
  snd : ∀ i, T i ∈ Q
  diff : ∀ i j, P i ≠ T j

omit [DecidableEq V] in
theorem Compatible.swap (r : Compatible Q P T) : Compatible Q T P :=
  ⟨r.snd,r.fst,fun i j => (r.diff j i).symm⟩

def total (r : Compatible Q P T) : Fin 4 ↪ V where
  toFun := fun i => if h : i.val < 2 then P ⟨i.val,h⟩ else T ⟨i.val-2,by omega⟩
  inj' := by
    intro i j h
    dsimp only at h
    split_ifs at h with hi hj hj
    · exact Fin.ext (congrArg (@Fin.val 2) (P.injective h))
    · exact (r.diff _ _ h).elim
    · exact (r.diff _ _ h.symm).elim
    have := congrArg (@Fin.val 2) (T.injective h)
    simp only at this
    omega

omit [DecidableEq V] in
theorem total_apply (r : Compatible Q P T) (i : Fin 4) :
    total r i = if h : i.val < 2 then P ⟨i.val,h⟩ else T ⟨i.val-2,by omega⟩ := rfl

theorem combine {X Y : Finset V} {D : Finset (Finset V)} {M : V → Finset V}
    (r : Compatible Q P T) (s : Side E N P X) (t : Side E N T Y)
    (ds : D ⊆ E) (hcov : ∀ e ∈ D, e ⊆ X ∪ Y)
    (ms : ∀ i ∈ Q, M i ⊆ N i) (mcov : ∀ i ∈ Q, M i ⊆ X ∪ Y)
    (hdis : Disjoint X Y) : Sol D Q M 4 := by
  obtain ⟨cX,hX1,hX2,hp⟩ := s
  obtain ⟨cY,hY1,hY2,ht⟩ := t
  refine ⟨fun v => if v ∈ X then cX v else 2 + cY v, ?_, ?_,total r,?_,?_⟩
  · intro v
    by_cases h : v ∈ X
    · simp only [h, ite_true]
      have := hX1 v
      omega
    · simp only [h, ite_false]
      have := hY1 v
      omega
  · intro e he
    by_cases h1 : e ⊆ X
    · obtain ⟨x, hx, y, hy, hxy⟩ := hX2 e (mem_inside.mpr ⟨ds he, h1⟩)
      refine ⟨x, hx, y, hy, ?_⟩
      simp only [h1 hx, h1 hy, ite_true]
      exact hxy
    · by_cases h2 : e ⊆ Y
      · obtain ⟨x, hx, y, hy, hxy⟩ := hY2 e (mem_inside.mpr ⟨ds he, h2⟩)
        refine ⟨x, hx, y, hy, ?_⟩
        have hxX : x ∉ X := fun h => disjoint_left.mp hdis h (h2 hx)
        have hyX : y ∉ X := fun h => disjoint_left.mp hdis h (h2 hy)
        simp only [hxX, hyX, ite_false]
        omega
      · obtain ⟨x, hx, hxX⟩ := not_subset.mp h1
        obtain ⟨y, hy, hyY⟩ := not_subset.mp h2
        have hyX : y ∈ X := (mem_union.mp (hcov e he hy)).resolve_right hyY
        refine ⟨x, hx, y, hy, ?_⟩
        simp only [hxX, hyX, ite_false, ite_true]
        have := hX1 y
        omega
  · intro i
    rw [total_apply]
    split
    · apply r.fst
    apply r.snd
  · intro i v hv
    rw [total_apply] at hv
    dsimp only
    split at hv
    · rename_i h
      split
      · exact hp ⟨_,h⟩ _ (by assumption) (ms _ (r.fst _) hv)
      omega
    · rename_i h
      split
      · have := hX1 v
        omega
      rename_i hx
      have hy := (mem_union.mp (mcov _ (r.snd _) hv)).resolve_left hx
      have hh := ht ⟨i.val-2,by omega⟩ v hy (ms _ (r.snd _) hv)
      simp only at hh
      omega

variable [Fintype V]

structure State (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (h : V) (A B : Finset V) : Prop where
  pair : Compatible Q P T
  cover : A ∪ B = univ.erase h
  sep : Disjoint A B
  fst : Side E N P A
  snd : Side E N T B

theorem State.swap (s : State E Q N P T h A B) : State E Q N T P h B A :=
  ⟨s.pair.swap,by rw [union_comm,s.cover],s.sep.symm,s.snd,s.fst⟩

theorem State.miss (s : State E Q N P T h A B) : h ∉ A :=
  fun hm => (mem_erase.mp (s.cover ▸ mem_union_left B hm)).1 rfl

theorem State.can (s : State E Q N P T h A B) : Can E Q N 4 h := by
  refine combine s.pair s.fst s.snd (filter_subset _ _) ?_ (fun _ _ => erase_subset _ _) ?_ s.sep
  · intro e he x hx
    rw [s.cover]
    exact mem_erase.mpr ⟨fun hh => (mem_del.mp he).2 (hh ▸ hx),mem_univ _⟩
  · intro i _ x hx
    rw [s.cover]
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩

theorem State.fail (s : State E Q N P T h A B) (b : Four E Q N) :
    ¬ Side E N P (insert h A) := by
  intro t
  have eq : insert h A ∪ B = univ := by rw [Finset.insert_union, s.cover, insert_erase (mem_univ _)]
  exact b.fail (combine s.pair t s.snd (Subset.refl _) (fun _ _ => by rw [eq]; exact subset_univ _)
    (fun _ _ => Subset.rfl) (fun _ _ => by rw [eq]; exact subset_univ _)
    (disjoint_insert_left.mpr ⟨s.swap.miss,s.sep⟩))

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Balance -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

def pin (N : V → Finset V) (P : Fin 2 ↪ V) (x : V) := if x ∈ onPins N P then 1 else 0
def rank (E : Finset (Finset V)) (N : V → Finset V) (P : Fin 2 ↪ V) (A : Finset V) (x : V) :=
  hdeg (inside E A) x + pin N P x
def cost (E : Finset (Finset V)) (N : V → Finset V) (P : Fin 2 ↪ V) (A : Finset V) :=
  (inside E A).card + (A ∩ onPins N P).card
def Near (E : Finset (Finset V)) (N : V → Finset V) (P : Fin 2 ↪ V) (A : Finset V) (x : V) :=
  x ∈ A ∧ Side E N P (A.erase x)

open Classical in
noncomputable def mark (E : Finset (Finset V)) (N : V → Finset V) (P : Fin 2 ↪ V) (A : Finset V) :=
  A.filter (Near E N P A)

theorem mem_mark : x ∈ mark E N P A ↔ Near E N P A x := by
  classical
  exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨hx.1,hx⟩⟩

theorem pin_erase (hx : x ∈ A) :
    (A.erase x ∩ onPins N P).card + pin N P x = (A ∩ onPins N P).card := by
  rw [show A.erase x ∩ onPins N P = (A ∩ onPins N P).erase x by ext; simp]
  unfold pin
  split
  · rename_i hm
    exact card_erase_add_one (mem_inter.mpr ⟨hx,hm⟩)
  · rw [erase_eq_of_notMem (by simp [*]), Nat.add_zero]

theorem cost_erase (hx : x ∈ A) :
    cost E N P (A.erase x) + rank E N P A x = cost E N P A := by
  have h1 := card_del_add_hdeg (inside E A) x
  rw [del_inside] at h1
  have h2 := pin_erase (N := N) (P := P) hx
  unfold cost rank
  omega

variable [Fintype V]
structure Best (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (h : V) (A B : Finset V) : Prop extends State E Q N P T h A B where
  min : ∀ v C D, State E Q N P T v C D →
    cost E N P A + cost E N T B ≤ cost E N P C + cost E N T D

structure Fine (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (h : V) (A B : Finset V) : Prop extends Best E Q N P T h A B where
  pins : ∀ v C D, Best E Q N P T v C D →
    (A ∩ onPins N P).card + (B ∩ onPins N T).card ≤ (C ∩ onPins N P).card + (D ∩ onPins N T).card

theorem State.first (s : State E Q N P T h A B) : Near E N P (insert h A) h :=
  ⟨mem_insert_self _ _,by rw [erase_insert s.miss]; exact s.fst⟩

theorem State.move (s : State E Q N P T h A B) (hx : Near E N P (insert h A) x) :
    State E Q N P T x ((insert h A).erase x) B := by
  have hd := disjoint_insert_left.mpr ⟨s.swap.miss,s.sep⟩
  refine ⟨s.pair,?_,hd.mono_left (erase_subset _ _),hx.2,s.snd⟩
  have hcov : insert h A ∪ B = univ := by rw [Finset.insert_union,s.cover,insert_erase (mem_univ _)]
  rw [← hcov, erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp hd hx.1)]

theorem Best.swap (s : Best E Q N P T h A B) : Best E Q N T P h B A := by
  refine ⟨s.toState.swap,fun v C D t => ?_⟩
  have := s.min _ _ _ t.swap
  omega

theorem Fine.swap (s : Fine E Q N P T h A B) : Fine E Q N T P h B A := by
  refine ⟨s.toBest.swap,fun v C D t => ?_⟩
  have := s.pins _ _ _ t.swap
  omega

theorem Best.compare (s : Best E Q N P T h A B) (hx : Near E N P (insert h A) x) :
    rank E N P (insert h A) x ≤ rank E N P (insert h A) h := by
  have := s.min _ _ _ (s.toState.move hx)
  have := cost_erase (E := E) (N := N) (P := P) hx.1
  have hc := cost_erase (E := E) (N := N) (P := P) s.first.1
  rw [erase_insert s.miss] at hc
  omega

theorem Best.shift (s : Best E Q N P T h A B) (hx : Near E N P (insert h A) x)
    (he : rank E N P (insert h A) x = rank E N P (insert h A) h) :
    Best E Q N P T x ((insert h A).erase x) B := by
  refine ⟨s.toState.move hx,fun v C D t => ?_⟩
  have := s.min _ _ _ t
  have := cost_erase (E := E) (N := N) (P := P) hx.1
  have hc := cost_erase (E := E) (N := N) (P := P) s.first.1
  rw [erase_insert s.miss] at hc
  omega

theorem Fine.compare (s : Fine E Q N P T h A B) (hx : Near E N P (insert h A) x)
    (he : rank E N P (insert h A) x = rank E N P (insert h A) h) :
    pin N P x ≤ pin N P h := by
  have := s.pins _ _ _ (s.toBest.shift hx he)
  have := pin_erase (N := N) (P := P) hx.1
  have hc := pin_erase (N := N) (P := P) s.first.1
  rw [erase_insert s.miss] at hc
  omega

theorem Fine.shift (s : Fine E Q N P T h A B) (hx : Near E N P (insert h A) x)
    (he : rank E N P (insert h A) x = rank E N P (insert h A) h)
    (he' : pin N P x = pin N P h) : Fine E Q N P T x ((insert h A).erase x) B := by
  refine ⟨s.toBest.shift hx he,fun v C D t => ?_⟩
  have := s.pins _ _ _ t
  have := pin_erase (N := N) (P := P) hx.1
  have hc := pin_erase (N := N) (P := P) s.first.1
  rw [erase_insert s.miss] at hc
  omega

theorem fine_exists (s : State E Q N P T h A B) : ∃ v C D, Fine E Q N P T v C D := by
  classical
  let S := (univ : Finset (V × Finset V × Finset V)).filter fun t => State E Q N P T t.1 t.2.1 t.2.2
  obtain ⟨⟨v,C,D⟩,hv,hmin⟩ := exists_min_image S (fun t => cost E N P t.2.1 + cost E N T t.2.2)
    ⟨(h,A,B), mem_filter.mpr ⟨mem_univ _,s⟩⟩
  have hv' : Best E Q N P T v C D := ⟨(mem_filter.mp hv).2,fun x A B t =>
    hmin (x,A,B) (mem_filter.mpr ⟨mem_univ _,t⟩)⟩
  let S' := (univ : Finset (V × Finset V × Finset V)).filter fun t => Best E Q N P T t.1 t.2.1 t.2.2
  obtain ⟨⟨w,A',B'⟩,hw,hmin'⟩ := exists_min_image S'
    (fun t => (t.2.1 ∩ onPins N P).card + (t.2.2 ∩ onPins N T).card)
    ⟨(v,C,D),mem_filter.mpr ⟨mem_univ _,hv'⟩⟩
  exact ⟨w,A',B',(mem_filter.mp hw).2,fun x A B t =>
    hmin' (x,A,B) (mem_filter.mpr ⟨mem_univ _,t⟩)⟩

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Tight -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

theorem side_restore (wf : WF E) (rows : Rows Q N) (hp : ∀ i, P i ∈ Q)
    (hc : Side E N P (A.erase x)) (hd : rank E N P A x < 2) : Side E N P A := by
  obtain ⟨c,hc,he,hf⟩ := hc
  have hb : (ban N P x).card ≤ pin N P x := by
    by_cases hx : x ∈ onPins N P
    · rw [pin,ite_eq_left hx]
      exact (ban_bound rows hp x).trans (by split <;> omega)
    rw [pin,ite_eq_right hx]
    refine card_image_le.trans ?_
    rw [Nat.le_zero,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun i hi => hx (onPins_iff.mpr ⟨i,(mem_filter.mp hi).2⟩)
  let D := inside E A
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (((D.filter fun e => x ∈ e).image fun e => c (pick x e)) ∪ ban N P x).card <
      (range 2).card by
      rw [card_range]
      exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add card_image_le hb)) hd)
  refine ⟨Function.update c x a,fun y => ?_,fun e hg => ?_,fun i y hy h => ?_⟩
  · by_cases h : y = x
    · simpa [h] using mem_range.mp ha
    rw [Function.update_of_ne h]
    exact hc y
  · by_cases hx : x ∈ e
    · obtain ⟨hp,hne⟩ := pick_spec (wf _ (mem_inside.mp hg).1) hx
      refine ⟨_,hp,x,hx,?_⟩
      rw [Function.update_of_ne hne, Function.update_self]
      exact fun he' => hn (mem_union_left _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨hg,hx⟩,he'⟩))
    rw [← del_inside] at he
    obtain ⟨u,hu,v,hv,hne⟩ := he e (mem_del.mpr ⟨hg,hx⟩)
    refine ⟨u,hu,v,hv,?_⟩
    rw [Function.update_of_ne (fun e : u = x => hx (e ▸ hu)),
        Function.update_of_ne (fun e : v = x => hx (e ▸ hv))]
    exact hne
  · by_cases h' : y = x
    · subst y
      rw [Function.update_self]
      exact fun e => hn (mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,e.symm⟩))
    rw [Function.update_of_ne h']
    exact hf _ _ (mem_erase.mpr ⟨h',hy⟩) h

structure Tight (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P : Fin 2 ↪ V) (A : Finset V) : Prop where
  wf : WF E
  rows : Rows Q N
  valid : ∀ i, P i ∈ Q
  fail : ¬ Side E N P A
  eq : ∀ x, Near E N P A x → rank E N P A x = 2

theorem Tight.closed (t : Tight E Q N P A) {e : Finset V} (he : e ∈ inside E A)
    (hx : x ∈ e) (hr : Near E N P A x) : e ⊆ mark E N P A := by
  intro y hy
  rw [mem_mark]
  have hdeg' := hdeg_succ_le
    (show del (inside E A) y ⊆ inside E A from filter_subset _ _) he
    (fun h => (mem_del.mp h).2 hy) hx
  rw [del_inside] at hdeg'
  refine ⟨(mem_inside.mp he).2 hy,side_restore (x := x) t.wf t.rows t.valid (hr.2.mono ?_) ?_⟩
  · exact fun _ h => mem_erase.mpr ⟨(mem_erase.mp h).1,(mem_erase.mp (mem_erase.mp h).2).2⟩
  have := t.eq x hr
  unfold rank at this ⊢
  omega

theorem Tight.positive (t : Tight E Q N P A) (hr : Near E N P A x) :
    0 < hdeg (inside E A) x := by
  have := t.eq _ hr
  unfold rank pin at this
  split at this <;> omega

variable [Fintype V]

theorem State.min (s : State E Q N P T h A B) (b : Four E Q N)
    (hx : Near E N P (insert h A) x) : 2 ≤ rank E N P (insert h A) x :=
  le_of_not_gt (fun hn => s.fail b (side_restore b.wf b.rows s.pair.fst hx.2 hn))

theorem Best.tight (s : Best E Q N P T h A B) (b : Four E Q N)
    (hd : rank E N P (insert h A) h ≤ 2) : Tight E Q N P (insert h A) :=
  ⟨b.wf,b.rows,s.pair.fst,s.fail b,fun _ hx =>
    le_antisymm ((s.compare hx).trans hd) (s.toState.min b hx)⟩

theorem State.add_le (hwf : WF E) (hs : State E Q N P T h A B) :
    hdeg (inside E (insert h A)) h + hdeg (inside E (insert h B)) h ≤ hdeg E h := by
  unfold hdeg
  rw [← card_union_of_disjoint]
  · refine card_le_card ?_
    intro e he
    rcases mem_union.mp he with h1 | h1
    · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h1).1).1, (mem_filter.mp h1).2⟩
    · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp h1).1).1, (mem_filter.mp h1).2⟩
  · rw [disjoint_left]
    intro e h1 h2
    have hA := (mem_inside.mp (mem_filter.mp h1).1).2
    have hB := (mem_inside.mp (mem_filter.mp h2).1).2
    have heE := (mem_inside.mp (mem_filter.mp h1).1).1
    have hsub : e ⊆ {h} := by
      intro x hx
      rw [mem_singleton]
      by_contra hne
      exact disjoint_left.mp hs.sep ((mem_insert.mp (hA hx)).resolve_left hne)
        ((mem_insert.mp (hB hx)).resolve_left hne)
    have csub := card_le_card hsub
    have := hwf e heE
    rw [card_singleton] at csub
    omega

omit [Fintype V] in
theorem pins_disjoint (r : Compatible Q P T) (rows : Rows Q N) :
    Disjoint (onPins N P) (onPins N T) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i,hi⟩ := onPins_iff.mp hx
  obtain ⟨j,hj⟩ := onPins_iff.mp hy
  exact r.diff i j (rows.sep _ (r.fst i) _ (r.snd j) x hi hj)

theorem State.rank_le (s : State E Q N P T h A B) (b : Four E Q N) :
    rank E N P (insert h A) h + rank E N T (insert h B) h ≤ deg E Q N h := by
  have hedge := s.add_le b.wf
  have hd : h ∈ onPins N P → h ∉ onPins N T := fun hx => disjoint_left.mp (pins_disjoint s.pair b.rows) hx
  have p1 : h ∈ onPins N P → h ∈ Q.biUnion N := by
    intro hh
    obtain ⟨i,hi⟩ := onPins_iff.mp hh
    exact mem_biUnion.mpr ⟨_,s.pair.fst i,hi⟩
  have p2 : h ∈ onPins N T → h ∈ Q.biUnion N := by
    intro hh
    obtain ⟨i,hi⟩ := onPins_iff.mp hh
    exact mem_biUnion.mpr ⟨_,s.pair.snd i,hi⟩
  unfold rank pin deg
  split_ifs <;> first | omega | grind

theorem State.hole_pin (s : State E Q N P T h A B) (b : Four E Q N)
    (hc : h ∈ Q.biUnion N) : h ∈ onPins N P ∨ h ∈ onPins N T := by
  by_contra! hn
  obtain ⟨hp,ht⟩ := hn
  have d := b.low h s.can hc
  rw [deg,ite_eq_left hc] at d
  have e := s.add_le b.wf
  have h1 := s.min b s.first
  have h2 := s.swap.min b s.swap.first
  rw [rank,pin,ite_eq_right hp] at h1
  rw [rank,pin,ite_eq_right ht] at h2
  omega

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Projection -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

def traceEdges (F : Finset (Finset V)) (I : Finset V) :=
  (F.filter fun e => ¬Disjoint e I).image (fun e => e ∩ I)

theorem trace_mem {F : Finset (Finset V)} {e : Finset V}
    (he : e ∈ F) (hd : ¬Disjoint e I) : e ∩ I ∈ traceEdges F I :=
  mem_image.mpr ⟨_,mem_filter.mpr ⟨he,hd⟩,rfl⟩

theorem trace_verts {F : Finset (Finset V)} : verts (traceEdges F I) ⊆ I := by
  intro v hv
  obtain ⟨e,he,hv⟩ := mem_verts.mp hv
  obtain ⟨g,_,rfl⟩ := mem_image.mp he
  exact (mem_inter.mp hv).2

theorem traced_at {F D : Finset (Finset V)} (hd : D ⊆ traceEdges F I) (v : V) :
    D.filter (fun e => v ∈ e) ⊆ (F.filter fun e => v ∈ e).image (fun e => e ∩ I) := by
  intro g hg
  obtain ⟨hg,hv⟩ := mem_filter.mp hg
  obtain ⟨e,he,rfl⟩ := mem_image.mp (hd hg)
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_inter.mp hv).1⟩,rfl⟩

theorem unique_trace {F D : Finset (Finset V)} {v : V} (hd : D ⊆ traceEdges F I)
    (hv : 2 ≤ hdeg D v) (hf : hdeg F v ≤ 2) {e g : Finset V}
    (he : e ∈ F) (hg : g ∈ F) (ve : v ∈ e) (vg : v ∈ g) (eq : e ∩ I = g ∩ I) :
    e = g := by
  have h := card_le_card (traced_at hd v)
  have hi := card_image_iff.mp (le_antisymm card_image_le (hf.trans (hv.trans h)))
  exact hi (mem_filter.mpr ⟨he,ve⟩) (mem_filter.mpr ⟨hg,vg⟩) eq

structure ClosedPart (E : Finset (Finset V)) (N : V → Finset V)
    (P : Fin 2 ↪ V) (A I : Finset V) : Prop where
  nonempty : I.Nonempty
  sub : I ⊆ mark E N P A
  free : Disjoint I (onPins N P)
  meet : ∀ e ∈ inside E A, ¬Disjoint e I → 2 ≤ (e ∩ I).card

theorem splice {J : Finset V} {c d : V → ℕ}
    (hx : x ∈ J) (hn : Disjoint J (onPins N P))
    (hc : ∀ v, c v < 2) (hd : ∀ v, d v < 2)
    (he : ∀ e ∈ inside E (A.erase x), ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    (hp : ∀ i, ∀ v ∈ A.erase x, v ∈ N (P i) → c v ≠ i.val)
    (localOK : ∀ e ∈ inside E A, ¬Disjoint e J →
      (∃ a ∈ e ∩ J, ∃ b ∈ e ∩ J, d a ≠ d b) ∨
      (∃ a ∈ e ∩ J, ∃ b ∈ e, b ∉ J ∧ d a ≠ c b)) : Side E N P A := by
  refine ⟨fun x => if x ∈ J then d x else c x,fun v => ?_,fun e hg => ?_,fun i y hy h => ?_⟩
  · dsimp only
    split
    · exact hd _
    exact hc _
  · by_cases h : Disjoint e J
    · rw [← del_inside] at he
      obtain ⟨a,ha,b,hb,ne⟩ := he _ (mem_del.mpr ⟨hg,fun h' => disjoint_left.mp h h' hx⟩)
      exact ⟨a,ha,b,hb,by simp [disjoint_left.mp h ha, disjoint_left.mp h hb,ne]⟩
    rcases localOK e hg h with ⟨a,ha,b,hb,ne⟩|⟨a,ha,b,hb,hn,ne⟩
    · obtain ⟨ha,ha'⟩ := mem_inter.mp ha
      obtain ⟨hb,hb'⟩ := mem_inter.mp hb
      exact ⟨a,ha,b,hb,by simp [ha',hb',ne]⟩
    obtain ⟨ha,ha'⟩ := mem_inter.mp ha
    exact ⟨a,ha,b,hb,by simp [ha',hn,ne]⟩
  · have hy' := disjoint_right.mp hn (onPins_iff.mpr ⟨i,h⟩)
    dsimp only
    rw [ite_eq_right hy']
    exact hp i y (mem_erase.mpr ⟨fun e => hy' (e.symm ▸ hx),hy⟩) h

theorem ClosedPart.block (s : ClosedPart E N P A I) (t : Tight E Q N P A) :
    ¬ HCol (traceEdges (inside E A) I) 2 := by
  rintro ⟨d,hd,hg⟩
  obtain ⟨v,hv⟩ := s.nonempty
  obtain ⟨c,hc,he,hp⟩ := (mem_mark.mp (s.sub hv)).2
  exact t.fail (splice hv s.free hc hd he hp fun e hh hn => Or.inl (hg _ (trace_mem hh hn)))

theorem ClosedPart.degree (s : ClosedPart E N P A I) (t : Tight E Q N P A)
    (v : V) (hv : v ∈ I) : hdeg (inside E A) v ≤ 2 := by
  have := t.eq v (mem_mark.mp (s.sub hv))
  unfold rank at this
  omega

omit [DecidableEq V] in
theorem flip_col {D : Finset (Finset V)} (h : HCol D 2) (v : V) {a : ℕ} :
    ∃ d : V → ℕ, (∀ v, d v < 2) ∧ (∀ e ∈ D, ∃ u ∈ e, ∃ w ∈ e, d u ≠ d w) ∧ d v ≠ a := by
  obtain ⟨c,hc,he⟩ := h
  by_cases e : c v = a
  · refine ⟨fun x => 1-c x,fun x => by dsimp only; omega,fun g hg => ?_,by dsimp only; have := hc v; omega⟩
    obtain ⟨u,hu,w,hw,ne⟩ := he g hg
    exact ⟨u,hu,w,hw,by dsimp only; have := hc u; have := hc w; omega⟩
  exact ⟨c,hc,he,e⟩

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Circuit -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

/-- Project edges onto an unpinned part. A critical odd cycle in the
    projection lifts without any extra vertices. Otherwise a flip at a
    projected edge would extend a colouring of the exterior. -/
theorem ClosedPart.circuit (s : ClosedPart E N P A I) (t : Tight E Q N P A) :
    mark E N P A ⊆ I ∧ ¬ HCol (inside E A) 2 ∧ mark E N P A = markOf (inside E A) := by
  let F := inside E A
  have wf : WF (traceEdges F I) := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := mem_image.mp hg
    exact s.meet e (mem_filter.mp he).1 (mem_filter.mp he).2
  have bd : ∀ v, hdeg (traceEdges F I) v ≤ 2 := by
    intro v
    by_cases hv : v ∈ I
    · exact (card_le_card (traced_at (Subset.refl (traceEdges F I)) v)).trans
        (card_image_le.trans (s.degree t _ hv))
    have nh : v ∉ verts (traceEdges F I) := fun h => hv (trace_verts h)
    exact (not_lt.mp (hdeg_pos_iff.not.mpr nh)).trans (by decide)
  obtain ⟨D,hd,_,_,closed,bad,crit⟩ := exists_odd_core wf bd (s.block t)
  let J := verts D
  have ji : J ⊆ I := by
    intro v hv
    obtain ⟨e,he,hv⟩ := mem_verts.mp hv
    exact trace_verts (mem_verts.mpr ⟨_,hd he,hv⟩)
  have jt : ∀ e ∈ F, ¬Disjoint e J → e ∩ I ∈ D ∧ e ∩ J = e ∩ I := by
    intro e he hn
    obtain ⟨v,hv,hvj⟩ := not_disjoint_iff.mp hn
    have vi := ji hvj
    obtain ⟨g,hg,hvg⟩ := mem_verts.mp hvj
    have him := trace_mem he (not_disjoint_iff.mpr ⟨v,hv,vi⟩)
    have hm := closed _ him ⟨g,hg,not_disjoint_iff.mpr ⟨v,mem_inter.mpr ⟨hv,vi⟩,hvg⟩⟩
    exact ⟨hm,Subset.antisymm (inter_subset_inter_left ji)
      (subset_inter inter_subset_left (subset_verts hm))⟩
  have sub : D ⊆ F := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := mem_image.mp (hd hg)
    obtain ⟨he,hn⟩ := mem_filter.mp he
    by_cases hh : e ⊆ I
    · rwa [inter_eq_left.mpr hh]
    obtain ⟨w,hw,hw'⟩ := not_subset.mp hh
    obtain ⟨v,hv,vi⟩ := not_disjoint_iff.mp hn
    have hvi := mem_inter.mpr ⟨hv,vi⟩
    have vj : v ∈ J := subset_verts hg hvi
    obtain ⟨c,hc,hec,hpc⟩ := (mem_mark.mp (s.sub vi)).2
    obtain ⟨d,hc',hd',hne⟩ := flip_col (a := c w) (crit _ hg) v
    refine (t.fail (splice vj (s.free.mono_left ji) hc hc' hec hpc ?_)).elim
    intro f hf hn'
    obtain ⟨hm,eq⟩ := jt f hf hn'
    rw [eq]
    by_cases h : f ∩ I = e ∩ I
    · have vf : v ∈ f := (mem_inter.mp (show v ∈ f ∩ I by rw [h]; exact hvi)).1
      have hdv := two_le_hdeg_of_critical (wf.mono hd) bad crit hg hvi
      have fe := unique_trace hd hdv (s.degree t v vi) hf he vf hv h
      subst f
      exact Or.inr ⟨v,hvi,w,hw,fun h => hw' (ji h),hne⟩
    exact Or.inl (hd' _ (mem_erase.mpr ⟨h,hm⟩))
  have nc : ¬ HCol F 2 := fun h => bad (h.mono sub)
  have fm : markOf F ⊆ I := by
    intro v hv
    have hr := (mem_markOf (t.wf.mono (inside_subset _ _)) nc).mp hv
    by_contra hn
    exact bad (HCol.mono hr fun e he => mem_del.mpr ⟨sub he,fun h => hn (ji (subset_verts he h))⟩)
  have mf : mark E N P A ⊆ markOf F := by
    intro v hv
    obtain ⟨c,hc,hg,_⟩ := (mem_mark.mp hv).2
    rw [mem_markOf (t.wf.mono (inside_subset _ _)) nc,Rem,del_inside]
    exact ⟨c,hc,hg⟩
  exact ⟨mf.trans fm,nc,Subset.antisymm mf (fm.trans s.sub)⟩

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Forest -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

def touches (F : Finset (Finset V)) (I : Finset V) : Finset (Finset V) :=
  F.filter fun e => ¬ Disjoint e I

theorem touches_mono {F : Finset (Finset V)} (hi : I ⊆ B) :
    touches F I ⊆ touches F B :=
  fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,fun h => (mem_filter.mp he).2 (h.mono_right hi)⟩

theorem touches_at {F : Finset (Finset V)} (hx : x ∈ I) :
    (F.filter fun e => x ∈ e) ⊆ touches F I := by
  intro e he
  exact mem_filter.mpr ⟨(mem_filter.mp he).1,not_disjoint_iff.mpr ⟨_,(mem_filter.mp he).2,hx⟩⟩

theorem sum_hits (F : Finset (Finset V)) (I : Finset V) :
    ∑ v ∈ I, hdeg F v = ∑ e ∈ touches F I, (I ∩ e).card := by
  have h : ∀ e : Finset V, (I ∩ e).card = ∑ x ∈ I, if x ∈ e then 1 else 0 := by
    intro e
    rw [← card_filter]
    congr 1
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  rw [← card_filter]
  unfold hdeg
  congr 1
  ext e
  simp only [touches,mem_filter]
  exact ⟨fun ⟨he,hv'⟩ => ⟨⟨he,not_disjoint_iff.mpr ⟨_,hv',hv⟩⟩,hv'⟩,
    fun hh => ⟨hh.1.1,hh.2⟩⟩

noncomputable def markedPins (E : Finset (Finset V)) (N : V → Finset V) (P : Fin 2 ↪ V) (A : Finset V) :=
  mark E N P A ∩ onPins N P

theorem Tight.balance (t : Tight E Q N P A) {J : Finset V} (hj : J ⊆ mark E N P A) :
    (∑ e ∈ touches (inside E A) J, (J ∩ e).card) + (J ∩ onPins N P).card = J.card * 2 := by
  rw [← sum_hits,show J ∩ onPins N P = J.filter (fun x => x ∈ onPins N P) by ext; simp,
    card_filter,← sum_add_distrib]
  exact (sum_congr rfl fun v hv => t.eq _ (mem_mark.mp (hj hv))).trans (by simp)

theorem Tight.cut (t : Tight E Q N P A) (hp : (markedPins E N P A).Nonempty)
    (hi : I ⊆ mark E N P A) (hf : Disjoint I (onPins N P)) (hne : I.Nonempty) :
    ∃ e ∈ inside E A, (e ∩ I).card = 1 := by
  by_contra hn
  have part : ClosedPart E N P A I := by
    refine ⟨hne,hi,hf,?_⟩
    intro e he hd
    have : 0 < (e ∩ I).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
    have h : (e ∩ I).card ≠ 1 := fun h => hn ⟨_,he,h⟩
    omega
  obtain ⟨v,hv⟩ := hp
  obtain ⟨hm,hv⟩ := mem_inter.mp hv
  exact disjoint_left.mp hf ((part.circuit t).1 hm) hv

theorem Tight.forest (t : Tight E Q N P A) (hp : (markedPins E N P A).Nonempty)
    (hi : I ⊆ mark E N P A) (hf : Disjoint I (onPins N P)) (hne : I.Nonempty) :
    I.card < (touches (inside E A) I).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    obtain ⟨e,he,h1⟩ := t.cut hp hi hf hne
    obtain ⟨x,hx⟩ := card_eq_one.mp h1
    have hx' : x ∈ e ∩ I := hx.symm ▸ mem_singleton_self x
    obtain ⟨hxe,hxi⟩ := mem_inter.mp hx'
    have hc := card_erase_add_one hxi
    rcases (I.erase x).eq_empty_or_nonempty with h0|h0
    · rw [h0,card_empty] at hc
      have hr := t.eq _ (mem_mark.mp (hi hxi))
      rw [rank,pin,ite_eq_right (disjoint_left.mp hf hxi)] at hr
      have hm : hdeg (inside E A) x ≤ (touches (inside E A) I).card := card_le_card (touches_at hxi)
      omega
    have hlt := ih _ (erase_ssubset hxi) ((erase_subset _ _).trans hi)
      (hf.mono_left (erase_subset _ _)) h0
    have hss : touches (inside E A) (I.erase x) ⊂ touches (inside E A) I := by
      refine (ssubset_iff_of_subset (touches_mono (erase_subset _ _))).mpr ⟨e,
        mem_filter.mpr ⟨he,not_disjoint_iff.mpr ⟨x,hxe,hxi⟩⟩,?_⟩
      intro hh
      obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp (mem_filter.mp hh).2
      have hm : y ∈ e ∩ I := mem_inter.mpr ⟨hy,(mem_erase.mp hy').2⟩
      rw [hx,mem_singleton] at hm
      exact (mem_erase.mp hy').1 hm
    have := card_lt_card hss
    omega

theorem Tight.pinBound (t : Tight E Q N P A) (hp : (markedPins E N P A).Nonempty) :
    2 ≤ (markedPins E N P A).card ∧
    ((markedPins E N P A).card ≤ 2 →
      ∀ e ∈ touches (inside E A) (mark E N P A), e.card = 2) := by
  let M := mark E N P A
  let F := touches (inside E A) M
  let I := M \ onPins N P
  have small : I.card < F.card := by
    rcases I.eq_empty_or_nonempty with h0|h0
    · obtain ⟨v,hv⟩ := hp
      have hm := (mem_inter.mp hv).1
      rw [h0,card_empty]
      exact lt_of_lt_of_le (t.positive (mem_mark.mp hm)) (card_le_card (touches_at hm))
    exact lt_of_lt_of_le (t.forest hp sdiff_subset sdiff_disjoint h0)
      (card_le_card (touches_mono sdiff_subset))
  have hd : I.card + (markedPins E N P A).card = M.card := by
    rw [add_comm]
    exact card_inter_add_card_sdiff _ _
  have hs : (∑ e ∈ F, e.card) + (markedPins E N P A).card = M.card * 2 := by
    refine Eq.trans ?_ (t.balance (J := M) (Subset.refl _))
    congr 1
    apply sum_congr rfl
    intro e he
    obtain ⟨he,hm⟩ := mem_filter.mp he
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hm
    rw [inter_eq_right.mpr (t.closed he hv (mem_mark.mp hv'))]
  have two : ∀ e ∈ F, 2 ≤ e.card := fun e he => t.wf e (mem_inside.mp (mem_filter.mp he).1).1
  have eq : ∑ _e ∈ F, 2 = F.card * 2 := by simp
  have lo : F.card * 2 ≤ ∑ e ∈ F, e.card := eq ▸ sum_le_sum two
  refine ⟨by omega,fun h e he => ?_⟩
  by_contra hn
  have ht : (∑ _e ∈ F, 2) < ∑ e ∈ F, e.card := sum_lt_sum two ⟨e,he,lt_of_le_of_ne (two e he) (Ne.symm hn)⟩
  omega

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Ring -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

/-- Unpinned tight side. Its mark is exactly the ordinary V4 mark. -/
structure Ring (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P : Fin 2 ↪ V) (A : Finset V) : Prop extends Tight E Q N P A where
  empty : Disjoint (mark E N P A) (onPins N P)
  bad : ¬ HCol (inside E A) 2
  ordinary : mark E N P A = markOf (inside E A)

theorem ClosedPart.ring (s : ClosedPart E N P A I) (t : Tight E Q N P A) :
    Ring E Q N P A := by
  obtain ⟨hs,hb,hm⟩ := s.circuit t
  exact ⟨t,s.free.mono_left hs,hb,hm⟩

theorem Tight.ring (t : Tight E Q N P A) (hm : Near E N P A h)
    (hn : Disjoint (mark E N P A) (onPins N P)) : Ring E Q N P A := by
  refine ClosedPart.ring (I := mark E N P A) ⟨⟨_,mem_mark.mpr hm⟩,Subset.rfl,hn,?_⟩ t
  intro e he hd
  obtain ⟨v,hv,hm⟩ := not_disjoint_iff.mp hd
  rw [inter_eq_left.mpr (t.closed he hv (mem_mark.mp hm))]
  exact t.wf _ (mem_inside.mp he).1

theorem Ring.bound (r : Ring E Q N P A) (x : V) (hr : Rem (inside E A) 2 x) :
    hdeg (inside E A) x ≤ 2 := by
  have hm : x ∈ mark E N P A := by
    rw [r.ordinary]
    exact (mem_markOf (r.wf.mono (inside_subset _ _)) r.bad).mpr hr
  have := r.eq _ (mem_mark.mp hm)
  unfold rank at this
  omega

theorem Ring.pairs (r : Ring E Q N P A) (hx : Near E N P A x) :
    ∃ a b, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ Near E N P A a ∧ Near E N P A b ∧
      ({x,a} : Finset V) ∈ inside E A ∧ ({x,b} : Finset V) ∈ inside E A ∧
      ∀ e ∈ inside E A, x ∈ e → e = {x,a} ∨ e = {x,b} := by
  simp_rw [← mem_mark, r.ordinary] at hx ⊢
  exact markOf_pair (r.wf.mono (inside_subset _ _)) r.bad r.bound hx

theorem Ring.pair (r : Ring E Q N P A) (hx : Near E N P A x)
    {e : Finset V} (he : e ∈ inside E A) (hv : x ∈ e) :
    ∃ a, a ≠ x ∧ e = {x,a} := by
  obtain ⟨a,b,_,ha,hb,_,_,_,_,hall⟩ := r.pairs hx
  exact (hall e he hv).elim (fun h => ⟨a,ha,h⟩) (fun h => ⟨b,hb,h⟩)

theorem Ring.both (r : Ring E Q N P A) (hx : Near E N P A x)
    (hs : I ⊆ mark E N P A) (hn : x ∉ I) (hi : I.Nonempty)
    (hc : ∀ e ∈ inside E A, x ∉ e → (∃ u ∈ e, u ∈ I) → e ⊆ I)
    (he : ({x,y} : Finset V) ∈ inside E A) (hy : y ≠ x) : y ∈ I := by
  rw [r.ordinary] at hs
  rw [← mem_mark,r.ordinary] at hx
  exact mark_both_nbrs (r.wf.mono (inside_subset _ _)) r.bad r.bound hx hs hn hi hc he hy

theorem Ring.rankTwo (r : Ring E Q N P A) (hx : Near E N P A x) :
    hdeg (inside E A) x = 2 := by
  have := r.eq _ hx
  rwa [rank,pin,ite_eq_right (disjoint_left.mp r.empty (mem_mark.mpr hx)), Nat.add_zero] at this

theorem Ring.other (r : Ring E Q N P A) (hx : Near E N P A x)
    (he : ({x,y} : Finset V) ∈ inside E A) (hy : y ≠ x) :
    ∃ z, z ≠ y ∧ z ≠ x ∧ Near E N P A z ∧ ({x,z} : Finset V) ∈ inside E A := by
  obtain ⟨a,b,ab,ha,hb,na,nb,ea,eb,hall⟩ := r.pairs hx
  rcases hall _ he (mem_insert_self _ _) with h|h
  · exact ⟨b,fun hh => ab (hh.trans (pair_right_eq h hy)).symm,hb,nb,eb⟩
  exact ⟨a,fun hh => ab (hh.trans (pair_right_eq h hy)),ha,na,ea⟩

variable [Fintype V]
theorem Fine.ring (s : Fine E Q N P T h A B) (t : Tight E Q N P (insert h A))
    (hn : h ∉ onPins N P) : Ring E Q N P (insert h A) := by
  refine t.ring s.first (disjoint_left.mpr ?_)
  intro v hv hp
  have hx := mem_mark.mp hv
  have := s.compare hx ((t.eq _ hx).trans (t.eq _ s.first).symm)
  simp [pin,hn,hp] at this

theorem State.otherTight (s : Best E Q N P T h A B) (b : Four E Q N)
    (hl : Low4 E Q N h) : Tight E Q N T (insert h B) := by
  apply s.swap.tight b
  have := s.rank_le b
  have := s.toState.min b s.first
  have := hl.2
  omega

theorem Best.lowEdge (s : Best E Q N P T h A B) (b : Four E Q N)
    (r : Ring E Q N P (insert h A)) :
    ∃ u v, Near E N P (insert h A) u ∧ Near E N P (insert h A) v ∧
      Low4 E Q N u ∧ Low4 E Q N v ∧ OAdj E u v := by
  by_contra hn
  obtain ⟨c,hc,he,_⟩ := s.fst
  let M := mark E N P (insert h A)
  let d : V → ℕ := fun v => if v ∈ M then (if deg E Q N v = 5 then 1 else 0) else c v
  refine r.bad ⟨d,fun v => ?_,fun e hg => ?_⟩
  · unfold d
    split_ifs <;> first | decide | exact hc v
  by_cases hM : Disjoint e M
  · have hh := disjoint_left.mp hM
    have sub : e ⊆ A := fun _ hx => (mem_insert.mp ((mem_inside.mp hg).2 hx)).resolve_left
      (fun heq => hh hx (heq.symm ▸ mem_mark.mpr s.first))
    obtain ⟨x,hx,y,hy,hne⟩ := he _ (mem_inside.mpr ⟨(mem_inside.mp hg).1,sub⟩)
    exact ⟨x,hx,y,hy,by simp [d,hh hx,hh hy,hne]⟩
  obtain ⟨u,hu,hum⟩ := not_disjoint_iff.mp hM
  have nu := mem_mark.mp hum
  obtain ⟨v,ne,rfl⟩ := r.pair nu hg hu
  have hv : v ∈ ({u,v} : Finset V) := by simp
  have hvm : v ∈ M := r.closed hg hu nu hv
  have nv := mem_mark.mp hvm
  have uc := (s.toState.move nu).can
  have vc := (s.toState.move nv).can
  have h1 := lower b.wf b.rows b.fail uc
  have h2 := lower b.wf b.rows b.fail vc
  have h3 := b.degree u uc
  have h4 := b.degree v vc
  have edge : OAdj E u v := ⟨ne.symm,(mem_inside.mp hg).1⟩
  refine ⟨u,hu,v,hv,?_⟩
  simp only [d,hum,hvm,ite_true]
  split_ifs with a b' b'
  · exact (b.indep _ _ uc vc a b' edge).elim
  · decide
  · decide
  exact (hn ⟨u,v,nu,nv,⟨uc,by omega⟩,⟨vc,by omega⟩,edge⟩).elim

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Waiting -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

noncomputable def path (E : Finset (Finset V)) (N : V → Finset V)
    (P : Fin 2 ↪ V) (x : V) (A : Finset V) := (mark E N P (insert x A)).erase x

def Shut (E : Finset (Finset V)) (A I : Finset V) :=
  ∀ e ∈ inside E A, (∃ v ∈ e, v ∈ I) → e ⊆ I

structure Waiting (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P : Fin 2 ↪ V) (x : V) (A B : Finset V) : Prop where
  ring : Ring E Q N P (insert x A)
  root : Near E N P (insert x A) x
  sub : path E N P x A ⊆ B
  shut : Shut E B (path E N P x A)

theorem path_in : path E N P x A ⊆ A := by
  intro u hu
  obtain ⟨hne,hm⟩ := mem_erase.mp hu
  exact (mem_insert.mp (mem_mark.mp hm).1).resolve_left hne

theorem path_closed (t : Tight E Q N P (insert x A)) (hn : x ∉ A) :
    Shut E A (path E N P x A) := by
  rintro e he ⟨v,hv,hm⟩ u hu
  obtain ⟨he,hs⟩ := mem_inside.mp he
  have h := mem_inside.mpr ⟨he,hs.trans (subset_insert x A)⟩
  exact mem_erase.mpr ⟨fun eq => hn (eq ▸ hs hu),t.closed h hv (mem_mark.mp (mem_erase.mp hm).2) hu⟩

theorem path_old {e : Finset V} (r : Ring E Q N P (insert x A))
    (he : e ∈ inside E (insert x A)) (hne : x ∉ e)
    (hm : ∃ v ∈ e, v ∈ path E N P x A) : e ⊆ path E N P x A := by
  obtain ⟨v,hv,hm⟩ := hm
  exact fun u hu => mem_erase.mpr ⟨fun eq => hne (eq ▸ hu),
    r.closed he hv (mem_mark.mp (mem_erase.mp hm).2) hu⟩

theorem Waiting.include (s : Waiting E Q N P x A B) (t : Tight E Q N P (insert h B))
    (hit : ∃ v ∈ path E N P x A, Near E N P (insert h B) v) :
    path E N P x A ⊆ mark E N P (insert h B) := by
  let K := path E N P x A
  let M := mark E N P (insert h B)
  have aux : ∀ e ∈ inside E (insert x A), x ∉ e → (∃ v ∈ e, v ∈ K) →
      e ⊆ K ∧ ((∃ v ∈ e, v ∈ M) → e ⊆ M) := by
    intro e he hn hv
    have heK := path_old s.ring he hn hv
    refine ⟨heK,?_⟩
    rintro ⟨w,hw,hM⟩
    exact t.closed (mem_inside.mpr ⟨(mem_inside.mp he).1,heK.trans (s.sub.trans (subset_insert h B))⟩)
      hw (mem_mark.mp hM)
  obtain ⟨v,hv,hm⟩ := hit
  obtain ⟨a,_,_,ha,_,_,_,ea,_⟩ := s.ring.pairs s.root
  have old : K ⊆ mark E N P (insert x A) := erase_subset _ _
  have nx : x ∉ K := notMem_erase _ _
  have am : a ∈ K ∩ M := by
    refine s.ring.both s.root (inter_subset_left.trans old) (fun h => nx (mem_inter.mp h).1)
      ⟨v,mem_inter.mpr ⟨hv,mem_mark.mpr hm⟩⟩ ?_ ea ha
    rintro e he hn ⟨u,hu,hI⟩
    obtain ⟨hk,hM⟩ := mem_inter.mp hI
    obtain ⟨hs,h'⟩ := aux _ he hn ⟨_,hu,hk⟩
    exact subset_inter hs (h' ⟨_,hu,hM⟩)
  intro u hu
  by_contra hh
  have an : a ∈ K \ M := by
    refine s.ring.both s.root (sdiff_subset.trans old) (fun h => nx (mem_sdiff.mp h).1)
      ⟨u,mem_sdiff.mpr ⟨hu,hh⟩⟩ ?_ ea ha
    rintro e he hn ⟨w,hw,hI⟩
    obtain ⟨hk,hM⟩ := mem_sdiff.mp hI
    obtain ⟨hs,h'⟩ := aux _ he hn ⟨_,hw,hk⟩
    exact fun y hy => mem_sdiff.mpr ⟨hs hy,fun h => hM (h' ⟨_,hy,h⟩ hw)⟩
  exact (mem_sdiff.mp an).2 (mem_inter.mp am).2

theorem Waiting.end_edge (s : Waiting E Q N P x A B) (t : Tight E Q N P (insert h B))
    (hm : path E N P x A ⊆ mark E N P (insert h B))
    (hy : y ∈ path E N P x A) (ey : ({x,y} : Finset V) ∈ inside E (insert x A)) :
    ∃ e ∈ inside E (insert h B), h ∈ e ∧ y ∈ e := by
  have nr := mem_mark.mp (hm hy)
  have np := disjoint_left.mp s.ring.empty (mem_erase.mp hy).2
  have hd := t.eq _ nr
  rw [rank,pin,ite_eq_right np,Nat.add_zero] at hd
  by_contra hn
  let D := (inside E (insert h B)).filter (fun e => y ∈ e)
  have d : D ⊆ inside E (insert x A) := by
    intro e he
    obtain ⟨he,hye⟩ := mem_filter.mp he
    have hes : e ⊆ B := fun v hv => (mem_insert.mp ((mem_inside.mp he).2 hv)).resolve_left
      fun eq => hn ⟨_,he,eq ▸ hv,hye⟩
    have hs := s.shut _ (mem_inside.mpr ⟨(mem_inside.mp he).1,hes⟩) ⟨_,hye,hy⟩
    exact mem_inside.mpr ⟨(mem_inside.mp he).1,hs.trans (path_in.trans (subset_insert _ _))⟩
  have miss : ({x,y} : Finset V) ∉ D := by
    intro he
    obtain ⟨he,hye⟩ := mem_filter.mp he
    have hes : ({x,y} : Finset V) ⊆ B := fun v hv => (mem_insert.mp ((mem_inside.mp he).2 hv)).resolve_left
      fun eq => hn ⟨_,he,eq ▸ hv,hye⟩
    have hs := s.shut _ (mem_inside.mpr ⟨(mem_inside.mp he).1,hes⟩) ⟨_,hye,hy⟩
    exact (mem_erase.mp (hs (mem_insert_self _ _))).1 rfl
  have hle := hdeg_succ_le d ey miss (show y ∈ ({x,y} : Finset V) by simp)
  have hold := s.ring.rankTwo (mem_mark.mp (mem_erase.mp hy).2)
  have heq : hdeg D y = hdeg (inside E (insert h B)) y := by simp [D,hdeg,filter_filter]
  omega

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Close -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

theorem Waiting.close (s : Waiting E Q N P x A B) (t : Tight E Q N P (insert h B))
    (hn : h ∉ B) (hr : Near E N P (insert h B) h)
    (hit : ∃ v ∈ path E N P x A, Near E N P (insert h B) v) :
    Ring E Q N P (insert h B) ∧ mark E N P (insert h B) = insert h (path E N P x A) := by
  let K := path E N P x A
  let F := inside E (insert h B)
  have hh : h ∉ K := fun hv => hn (s.sub hv)
  have hk := s.include t hit
  have hf : Disjoint K (onPins N P) := s.ring.empty.mono_left (erase_subset _ _)
  have old : ∀ e ∈ F, ¬Disjoint e K → h ∉ e → 2 ≤ (e ∩ K).card := by
    intro e he hm hn'
    have he' : e ∈ inside E B := mem_inside.mpr ⟨(mem_inside.mp he).1, fun v hv =>
      (mem_insert.mp ((mem_inside.mp he).2 hv)).resolve_left (fun eq => hn' (eq ▸ hv))⟩
    rw [inter_eq_left.mpr (s.shut _ he' (not_disjoint_iff.mp hm))]
    exact t.wf e (mem_inside.mp he).1
  have first : ∃ g ∈ F, h ∈ g ∧ (g ∩ K).card = 1 := by
    by_contra hn'
    have c : ClosedPart E N P (insert h B) K := by
      refine ⟨⟨_,hit.choose_spec.1⟩,hk,hf,fun e he hm => ?_⟩
      by_cases h' : h ∈ e
      · have : 0 < (e ∩ K).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hm)
        have : (e ∩ K).card ≠ 1 := fun eq => hn' ⟨_,he,h',eq⟩
        omega
      exact old _ he hm h'
    exact hh ((c.circuit t).1 (mem_mark.mpr hr))
  obtain ⟨g,hg,hg',one⟩ := first
  obtain ⟨u,hu⟩ := card_eq_one.mp one
  have hu' : u ∈ g ∩ K := hu.symm ▸ mem_singleton_self u
  obtain ⟨a,b,hab,ha,hb,na,nb,ea,eb,_⟩ := s.ring.pairs s.root
  have ka : a ∈ K := mem_erase.mpr ⟨ha,mem_mark.mpr na⟩
  have kb : b ∈ K := mem_erase.mpr ⟨hb,mem_mark.mpr nb⟩
  have extra : ∃ f ∈ F, h ∈ f ∧ ¬Disjoint f K ∧ f ≠ g := by
    obtain ⟨v,hv,hne,ev⟩ : ∃ v ∈ K, v ≠ u ∧ ({x,v} : Finset V) ∈ inside E (insert x A) := by
      by_cases h : a = u
      · exact ⟨b,kb,fun h' => hab (h.trans h'.symm),eb⟩
      exact ⟨a,ka,h,ea⟩
    obtain ⟨f,he,hf',hv'⟩ := s.end_edge t hk hv ev
    refine ⟨f,he,hf',not_disjoint_iff.mpr ⟨_,hv',hv⟩,fun eq => hne ?_⟩
    have : v ∈ g ∩ K := mem_inter.mpr ⟨eq ▸ hv',hv⟩
    rwa [hu,mem_singleton] at this
  obtain ⟨f,hf1,hf2,hf3,hfg⟩ := extra
  have hh2 : 2 ≤ hdeg F h := by
    have sub : ({f,g} : Finset (Finset V)) ⊆ F.filter (fun e => h ∈ e) :=
      pair_subset_of_mem (mem_filter.mpr ⟨hf1,hf2⟩) (mem_filter.mpr ⟨hg,hg'⟩)
    exact (card_pair hfg).symm.le.trans (card_le_card sub)
  have d : hdeg F h + pin N P h = 2 := t.eq _ hr
  have np : h ∉ onPins N P := by
    intro h'
    rw [pin,ite_eq_left h'] at d
    omega
  have part : ClosedPart E N P (insert h B) (insert h K) := by
    refine ⟨⟨h,mem_insert_self _ _⟩,insert_subset (mem_mark.mpr hr) hk,
      disjoint_insert_left.mpr ⟨np,hf⟩,?_⟩
    intro e he hm
    by_cases heh : h ∈ e
    · have meet : ¬Disjoint e K := by
        have hle : hdeg F h ≤ 2 := by omega
        rcases three_edges hle he hf1 hg heh hf2 hg' with rfl|rfl|abs
        · exact hf3
        · exact not_disjoint_iff_nonempty_inter.mpr ⟨u,hu'⟩
        exact (hfg abs).elim
      obtain ⟨v,hv,hvk⟩ := not_disjoint_iff.mp meet
      exact one_lt_card.mpr ⟨h,mem_inter.mpr ⟨heh,mem_insert_self _ _⟩,v,
        mem_inter.mpr ⟨hv,mem_insert_of_mem hvk⟩,fun eq => hh (eq.symm ▸ hvk)⟩
    have meet : ¬ Disjoint e K := by
      obtain ⟨v,hv,hm⟩ := not_disjoint_iff.mp hm
      exact not_disjoint_iff.mpr ⟨v,hv,(mem_insert.mp hm).resolve_left (fun eq => heh (eq ▸ hv))⟩
    exact (old e he meet heh).trans (card_le_card (inter_subset_inter_left (subset_insert _ _)))
  exact ⟨part.ring t,Subset.antisymm (part.circuit t).1 part.sub⟩

theorem Waiting.reconnect (s : Waiting E Q N P x A B) (t : Tight E Q N P (insert h B))
    (hn : h ∉ B) (hr : Near E N P (insert h B) h)
    (hit : ∃ v ∈ path E N P x A, Near E N P (insert h B) v)
    (hy : y ∈ path E N P x A) (he : ({x,y} : Finset V) ∈ inside E (insert x A)) :
    OAdj E h y := by
  obtain ⟨r,_⟩ := s.close t hn hr hit
  obtain ⟨e,hem,hh,hey⟩ := s.end_edge t (s.include t hit) hy he
  obtain ⟨u,_,rfl⟩ := r.pair hr hem hh
  have ne : y ≠ h := fun eq => hn (eq ▸ s.sub hy)
  have eq := mem_singleton.mp ((mem_insert.mp hey).resolve_left ne)
  exact ⟨ne.symm,by rw [eq]; exact (mem_inside.mp hem).1⟩

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Lock -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

/-- Every closed portion of this side containing x has an internal pin. -/
def Locked (E : Finset (Finset V)) (N : V → Finset V) (P : Fin 2 ↪ V) (A : Finset V) (x : V) :=
  x ∈ A ∧ ∀ I ⊆ A, x ∈ I → Shut E A I → ¬Disjoint I (onPins N P)

theorem Tight.one_pin_edge (t : Tight E Q N P A) (hx : Near E N P A x)
    (hp : x ∈ onPins N P) : ∃ e ∈ inside E A, x ∈ e ∧
      ∀ g ∈ inside E A, x ∈ g → g = e := by
  have hd := t.eq _ hx
  rw [rank,pin,ite_eq_left hp] at hd
  obtain ⟨e,he⟩ := card_eq_one.mp (show hdeg (inside E A) x = 1 by omega)
  obtain ⟨he',hx'⟩ := mem_filter.mp (he.symm ▸ mem_singleton_self e :
    e ∈ (inside E A).filter fun g => x ∈ g)
  refine ⟨e,he',hx',fun g hg hxg => ?_⟩
  have hm : g ∈ (inside E A).filter fun g => x ∈ g := mem_filter.mpr ⟨hg,hxg⟩
  rwa [he,mem_singleton] at hm

theorem Tight.lock (t : Tight E Q N P A) (hx : Near E N P A x)
    (hp : x ∈ onPins N P) (hy : Near E N P A y) (hne : y ≠ x) :
    Locked E N P (A.erase x) y := by
  refine ⟨mem_erase.mpr ⟨hne,hy.1⟩,?_⟩
  intro I hi hyi shut hf
  let J := I ∩ mark E N P A
  let F := touches (inside E A) J
  have js : J ⊆ mark E N P A := inter_subset_right
  have jf : Disjoint J (onPins N P) := hf.mono_left inter_subset_left
  have jpos : J.Nonempty := ⟨y,mem_inter.mpr ⟨hyi,mem_mark.mpr hy⟩⟩
  have le := t.forest ⟨x,mem_inter.mpr ⟨mem_mark.mpr hx,hp⟩⟩ js jf jpos
  have hs : ∑ e ∈ F, (J ∩ e).card = J.card * 2 := by
    have hh := t.balance js
    rwa [disjoint_iff_inter_eq_empty.mp jf,card_empty,add_zero] at hh
  obtain ⟨e,he,hxe,uniq⟩ := t.one_pin_edge hx hp
  have h2 : ∀ g ∈ F.erase e, 2 ≤ (J ∩ g).card := by
    intro g hg
    obtain ⟨hne,hg⟩ := mem_erase.mp hg
    obtain ⟨hg,hm⟩ := mem_filter.mp hg
    have hxn : x ∉ g := fun h => hne (uniq g hg h)
    obtain ⟨v,hv,hj⟩ := not_disjoint_iff.mp hm
    have him : g ∈ inside E (A.erase x) := by rw [← del_inside]; exact mem_del.mpr ⟨hg,hxn⟩
    have gi := shut _ him ⟨_,hv,(mem_inter.mp hj).1⟩
    have gj : g ⊆ J := subset_inter gi (t.closed hg hv (mem_mark.mp (mem_inter.mp hj).2))
    rw [inter_eq_right.mpr gj]
    exact t.wf _ (mem_inside.mp hg).1
  have cmp : (F.erase e).card * 2 ≤ ∑ g ∈ F.erase e, (J ∩ g).card := by
    simpa using sum_le_sum h2
  change J.card < F.card at le
  by_cases hm : e ∈ F
  · have h1 := sum_erase_add _ (fun g => (J ∩ g).card) hm
    have h3 := card_erase_add_one hm
    have h4 : 0 < (J ∩ e).card :=
      card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (Disjoint.symm.mt (mem_filter.mp hm).2))
    omega
  rw [erase_eq_of_notMem hm] at cmp
  omega

theorem Locked.miss (s : Locked E N P A y) (r : Ring E Q N P (insert x A)) (hx : x ∉ A) :
    ¬ Near E N P (insert x A) y := by
  intro hy
  exact s.2 (path E N P x A) path_in (mem_erase.mpr ⟨fun h => hx (h ▸ s.1),mem_mark.mpr hy⟩)
    (path_closed r.toTight hx) (r.empty.mono_left (erase_subset _ _))

theorem Locked.keep (s : Locked E N P A y) (t : Tight E Q N P (insert x A)) (hx : x ∉ A)
    (arr : Near E N P (insert x A) x) (hr : Near E N P (insert x A) h)
    (alt : Ring E Q N P (insert x A) ∨ h ∈ onPins N P) (hn : y ∉ onPins N P) :
    Locked E N P ((insert x A).erase h) y := by
  have hne : y ≠ h := by
    rintro rfl
    exact alt.elim (fun r => s.miss r hx hr) hn
  refine ⟨mem_erase.mpr ⟨hne,mem_insert_of_mem s.1⟩,?_⟩
  intro I hi hyi shut hf
  let M := mark E N P (insert x A)
  have d : Disjoint I M := by
    by_cases hp : h ∈ onPins N P
    · refine disjoint_left.mpr fun v hv hm => ?_
      have lv := t.lock hr hp (mem_mark.mp hm) (mem_erase.mp (hi hv)).1
      exact lv.2 _ hi hv shut hf
    have ring := alt.resolve_right hp
    exfalso
    have closed : Shut E A (A \ M) := by
      rintro e he ⟨w,hw,hw'⟩ u hu
      refine mem_sdiff.mpr ⟨(mem_inside.mp he).2 hu,fun hmu => (mem_sdiff.mp hw').2 ?_⟩
      exact t.closed (mem_inside.mpr ⟨(mem_inside.mp he).1,(mem_inside.mp he).2.trans (subset_insert _ _)⟩)
        hu (mem_mark.mp hmu) hw
    have hyM := s.miss ring hx
    refine s.2 (I ∩ (A \ M)) (inter_subset_right.trans sdiff_subset)
      (mem_inter.mpr ⟨hyi,mem_sdiff.mpr ⟨s.1,fun h => hyM (mem_mark.mp h)⟩⟩) ?_
      (hf.mono_left inter_subset_left)
    rintro e he ⟨w,hw,hw'⟩
    have he' := closed _ he ⟨w,hw,(mem_inter.mp hw').2⟩
    have hx' : h ∉ e := fun h' => (mem_sdiff.mp (he' h')).2 (mem_mark.mpr hr)
    exact subset_inter (shut _ (mem_inside.mpr ⟨(mem_inside.mp he).1, fun z hz =>
      mem_erase.mpr ⟨fun eq => hx' (eq ▸ hz),mem_insert_of_mem ((mem_inside.mp he).2 hz)⟩⟩)
      ⟨w,hw,(mem_inter.mp hw').1⟩) he'
  have sub : I ⊆ A := fun v hv =>
    (mem_insert.mp (mem_erase.mp (hi hv)).2).resolve_left (fun eq => disjoint_left.mp d hv
      (eq.symm ▸ mem_mark.mpr arr))
  refine s.2 I sub hyi ?_ hf
  rintro e he ⟨v,hv,hI⟩
  have hn' : h ∉ e := by
    intro hh
    have he' := mem_inside.mpr ⟨(mem_inside.mp he).1,(mem_inside.mp he).2.trans (subset_insert x A)⟩
    exact disjoint_left.mp d hI (t.closed he' hh hr hv)
  exact shut _ (mem_inside.mpr ⟨(mem_inside.mp he).1,fun z hz =>
    mem_erase.mpr ⟨fun eq => hn' (eq ▸ hz),mem_insert_of_mem ((mem_inside.mp he).2 hz)⟩⟩) ⟨_,hv,hI⟩

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Move -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

theorem hit_pair (t : Tight E Q N P A) (hx : Near E N P A x)
    (hy : y ∈ A) (he : OAdj E x y) : Near E N P A y :=
  mem_mark.mp (t.closed (mem_inside.mpr ⟨he.2,pair_subset_of_mem hx.1 hy⟩)
    (mem_insert_self _ _) hx (mem_insert_of_mem (mem_singleton_self _)))

theorem Ring.wait (r : Ring E Q N P (insert x A)) (hr : Near E N P (insert x A) x)
    (hn : x ∉ A) : Waiting E Q N P x A A :=
  ⟨r,hr,path_in,path_closed r.toTight hn⟩

theorem Ring.waitAt (r : Ring E Q N P A) (hr : Near E N P A x) :
    Waiting E Q N P x (A.erase x) (A.erase x) := by
  have r' : Ring E Q N P (insert x (A.erase x)) := by rwa [insert_erase hr.1]
  exact r'.wait (by rwa [insert_erase hr.1]) (notMem_erase _ _)

theorem Ring.next (_r : Ring E Q N P A) (hr : Near E N P A x)
    (hy : Near E N P A y) (ne : y ≠ x) :
    y ∈ path E N P x (A.erase x) := by
  unfold path
  rw [insert_erase hr.1]
  exact mem_erase.mpr ⟨ne,mem_mark.mpr hy⟩

theorem Ring.reclose (r : Ring E Q N P A) (hr : Near E N P A x)
    (t : Tight E Q N P (insert y (A.erase x))) (hn : y ∉ A)
    (hy : Near E N P (insert y (A.erase x)) y) {v : V} (hv : Near E N P A v)
    (ne : v ≠ x) (hv' : Near E N P (insert y (A.erase x)) v) :
    Ring E Q N P (insert y (A.erase x)) ∧
      ∀ z, Near E N P A z → OAdj E x z → OAdj E y z := by
  have hy' : y ∉ A.erase x := fun h => hn (mem_erase.mp h).2
  have hit := (show ∃ w ∈ path E N P x (A.erase x), Near E N P (insert y (A.erase x)) w
    from ⟨v,r.next hr hv ne,hv'⟩)
  refine ⟨((r.waitAt hr).close t hy' hy hit).1,fun z hz e => ?_⟩
  refine (r.waitAt hr).reconnect t hy' hy hit (r.next hr hz e.1.symm) ?_
  rw [insert_erase hr.1]
  exact mem_inside.mpr ⟨e.2,pair_subset_of_mem hr.1 hz.1⟩

theorem Ring.two (r : Ring E Q N P A) (hr : Near E N P A x)
    {a b c : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (ea : OAdj E x a) (eb : OAdj E x b) (ec : OAdj E x c) (ab : a ≠ b) (ac : a ≠ c) :
    b = c := by
  have hd := r.rankTwo hr
  rcases three_edges hd.le
    (mem_inside.mpr ⟨ea.2,pair_subset_of_mem hr.1 ha⟩)
    (mem_inside.mpr ⟨eb.2,pair_subset_of_mem hr.1 hb⟩)
    (mem_inside.mpr ⟨ec.2,pair_subset_of_mem hr.1 hc⟩)
    (mem_insert_self _ _) (mem_insert_self _ _) (mem_insert_self _ _) with e|e|e
  · exact (ab (pair_right_eq e ea.1.symm)).elim
  · exact (ac (pair_right_eq e ea.1.symm)).elim
  exact pair_right_eq e eb.1.symm

variable [Fintype V]
structure Pos (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (x : V) (A B : Finset V) : Prop where
  b : Four E Q N
  best : Best E Q N P T x A B
  low : Low4 E Q N x

theorem Pos.swap (s : Pos E Q N P T x A B) : Pos E Q N T P x B A :=
  ⟨s.b,s.best.swap,s.low⟩

theorem Pos.tight (s : Pos E Q N P T x A B) : Tight E Q N P (insert x A) :=
  State.otherTight s.best.swap s.b s.low

theorem Pos.send (s : Pos E Q N P T x A B) (hy : Near E N P (insert x A) y)
    (hl : Low4 E Q N y) : Pos E Q N T P y B ((insert x A).erase y) :=
  ⟨s.b,(s.best.shift hy ((s.tight.eq _ hy).trans (s.tight.eq _ s.best.first).symm)).swap,hl⟩

theorem Pos.sendVia (s : Pos E Q N P T x A B) (hy : y ∈ A) (he : OAdj E x y)
    (hl : Low4 E Q N y) : Pos E Q N T P y B ((insert x A).erase y) :=
  s.send (hit_pair s.tight s.best.first (mem_insert_of_mem hy) he) hl

theorem Pos.dis (s : Pos E Q N P T x A B) (hy : y ∈ B) : y ∉ insert x A :=
  fun h => disjoint_left.mp (disjoint_insert_left.mpr ⟨s.best.toState.swap.miss,s.best.sep⟩) h hy

theorem Pos.alt (s : Pos E Q N P T x A B) (r : Ring E Q N P (insert x A))
    {v : V} (hv : Near E N P (insert x A) v) (ne : v ≠ x)
    (hy : y ∈ B) (my : Near E N T (insert x B) y) (hl : Low4 E Q N y) (e : OAdj E y v) :
    Ring E Q N P (insert y A) ∧
      ∀ z, Near E N P (insert x A) z → OAdj E x z → OAdj E y z := by
  have sy : Pos E Q N P T y A ((insert x B).erase y) :=
    s.swap.send my hl
  have vm := (mem_insert.mp hv.1).resolve_left ne
  have hv' := hit_pair sy.tight sy.best.first (mem_insert_of_mem vm) e
  have tt : Tight E Q N P (insert y ((insert x A).erase x)) := by rw [erase_insert s.best.miss]; exact sy.tight
  have hy' : Near E N P (insert y ((insert x A).erase x)) y := by rw [erase_insert s.best.miss]; exact sy.best.first
  have h' : Near E N P (insert y ((insert x A).erase x)) v := by rw [erase_insert s.best.miss]; exact hv'
  have := r.reclose s.best.first tt (s.dis hy) hy' hv ne h'
  rwa [erase_insert s.best.miss] at this

end Moon.InnerProof.Walk

end
