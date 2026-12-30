import CriticalLists

/-! # The two-colour projection of a blocked component

Ported from TriCut, TriPalette, TriTiles and PairClosure on
research/high-cliques-12-1 (b865802). We only need the list lemmas,
independent of the tour and triangle search. The last lemma supplies
a decomposition of any connected set. -/
namespace ThreeEdges.Boundary
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U A B : Finset V} {x y z v : V} {w : V → ℤ} {L : V → Finset ℕ}

structure SplitAt (G : SimpleGraph V) (U A B : Finset V) (v : V) : Prop where
  join : A ∪ B = U
  meet : A ∩ B = {v}
  left : ∀ x ∈ A, x ≠ v → ∀ y ∈ U, G.Adj x y → y ∈ A
  right : ∀ x ∈ B, x ≠ v → ∀ y ∈ U, G.Adj x y → y ∈ B

variable {A B : Finset V}

omit [DecidableRel G.Adj] [Fintype V] in
theorem SplitAt.rev (P : SplitAt G U A B v) : SplitAt G U B A v :=
  ⟨(union_comm ..).trans P.join,(inter_comm ..).trans P.meet,P.right,P.left⟩

omit [DecidableRel G.Adj] [Fintype V] in
theorem SplitAt.sub (P : SplitAt G U A B v) : A ⊆ U :=
  fun _ m => P.join ▸ mem_union_left _ m

omit [DecidableRel G.Adj] [Fintype V] in
theorem SplitAt.mem (P : SplitAt G U A B v) : v ∈ A :=
  (mem_inter.mp (show v ∈ A ∩ B by rw [P.meet]; simp)).1

omit [DecidableRel G.Adj] [Fintype V] in
theorem SplitAt.conn (P : SplitAt G U A B v) (conn : ConnOn G U) : ConnOn G A := by
  apply connOn_of_root P.mem
  intro x m
  have p := conn v (P.sub P.mem) x (P.sub m)
  induction p with
  | refl => exact .refl
  | @tail s t p e ih =>
    by_cases d : t = v
    · subst t; exact .refl
    exact (ih (P.left _ m d _ (Reach.mem p (P.sub P.mem)) e.1.symm)).tail ⟨e.1,m⟩

omit [Fintype V] in
theorem SplitAt.deg (P : SplitAt G U A B v) :
    degIn G A v + degIn G B v = degIn G U v := by
  have d : Disjoint (anchors G A v) (anchors G B v) := by
    apply Finset.disjoint_left.mpr
    intro t a b
    have m := mem_inter.mpr ⟨(mem_anchors.mp a).1,(mem_anchors.mp b).1⟩
    rw [P.meet] at m
    exact (mem_anchors.mp a).2.ne (mem_singleton.mp m).symm
  unfold degIn
  rw [← card_union_of_disjoint d,anchors,anchors,← filter_union,P.join]
  rfl

noncomputable def blocked (G : SimpleGraph V) (A : Finset V) (L : V → Finset ℕ) (v : V) :=
  (L v).filter fun c => ¬ListCol G A (update L v {c})

noncomputable def restrictAt (G : SimpleGraph V) (A : Finset V) (L : V → Finset ℕ) (v : V) :=
  update L v (blocked G A L v)

omit [Fintype V] [DecidableRel G.Adj] in
theorem fails (mv : v ∈ A) : ¬ListCol G A (restrictAt G A L v) := by
  rintro ⟨f,m,h⟩
  have b := m v mv
  rw [restrictAt,update_self] at b
  apply (mem_filter.mp b).2
  refine ⟨f,fun x a => ?_,h⟩
  by_cases d : x = v
  · subst x; simp
  simpa only [restrictAt,update_of_ne d] using m x a

omit [Fintype V] in
theorem away (P : SplitAt G U A B v) (m : x ∈ A) (d : x ≠ v) :
    degIn G A x = degIn G U x := by
  have eq : anchors G A x = anchors G U x := by
    ext y
    simp only [mem_anchors]
    exact ⟨fun h => ⟨P.sub h.1,h.2⟩,fun h => ⟨P.left x m d _ h.1 h.2,h.2⟩⟩
  rw [degIn,degIn,eq]

omit [Fintype V] in
theorem bound (P : SplitAt G U A B v) (conn : ConnOn G U)
    (sz : ∀ x ∈ U, degIn G U x ≤ #(L x)) : #(blocked G A L v) ≤ degIn G A v := by
  by_contra! large
  have lt : degIn G A v < #(restrictAt G A L v v) := by simpa [restrictAt] using large
  apply fails P.mem
  refine listCol_of_surplus (P.conn conn) (fun x m => ?_) P.mem lt
  by_cases d : x = v
  · subst x; exact lt.le
  rw [restrictAt,update_of_ne d,away P m d]
  exact sz _ (P.sub m)

omit [Fintype V] [DecidableRel G.Adj] in
theorem partition (P : SplitAt G U A B v) (bad : ¬ListCol G U L) :
    blocked G A L v ∪ blocked G B L v = L v := by
  refine Subset.antisymm (union_subset (filter_subset ..) (filter_subset ..)) ?_
  intro c m
  by_contra miss
  have sol (D : Finset V) (n : c ∉ blocked G D L v) : ListCol G D (update L v {c}) :=
    by_contra fun no => n (mem_filter.mpr ⟨m,no⟩)
  obtain ⟨f,l,p⟩ := sol A (fun t => miss (mem_union_left _ t))
  obtain ⟨g,r,q⟩ := sol B (fun t => miss (mem_union_right _ t))
  have eq : f v = g v := by
    have a := l _ P.mem
    have b := r _ P.rev.mem
    simp only [update_self,mem_singleton] at a b
    exact a.trans b.symm
  let t := fun x => if x ∈ A then f x else g x
  have left (x) (a : x ∈ A) : t x = f x := ite_eq_left a
  have right (x) (b : x ∈ B) : t x = g x := by
    by_cases a : x ∈ A
    · have d := mem_inter.mpr ⟨a,b⟩
      rw [P.meet,mem_singleton] at d
      rw [left x a,d,eq]
    exact ite_eq_right a
  apply bad
  refine ⟨t,?_,?_⟩
  · intro x h
    have s : t x ∈ update L v {c} x := by
      rw [← P.join] at h
      rcases mem_union.mp h with a|b
      · rw [left x a]; exact l _ a
      rw [right x b]; exact r _ b
    by_cases d : x = v
    · subst x; rw [update_self,mem_singleton] at s; exact s.symm ▸ m
    rwa [update_of_ne d] at s
  intro x hx y hy e
  by_cases a : x ∈ A ∧ y ∈ A
  · rw [left x a.1,left y a.2]; exact p _ a.1 _ a.2 e
  have b : x ∈ B ∧ y ∈ B := by
    have h {x y} (mx : x ∈ U) (my : y ∈ U) (ex : G.Adj x y)
        (n : ¬(x ∈ A ∧ y ∈ A)) : x ∈ B := by
      by_cases d : x = v
      · exact d.symm ▸ P.rev.mem
      exact (mem_union.mp (P.join.symm ▸ mx : x ∈ A ∪ B)).resolve_left
        (fun s => n ⟨s,P.left _ s d _ my ex⟩)
    exact ⟨h hx hy e a,h hy hx e.symm (fun u => a u.symm)⟩
  rw [right x b.1,right y b.2]
  exact q _ b.1 _ b.2 e


omit [Fintype V] in
theorem exactSplit (P : SplitAt G U A B v) (conn : ConnOn G U)
    (sz : ∀ x ∈ U, degIn G U x ≤ #(L x)) (bad : ¬ListCol G U L) :
    Disjoint (blocked G A L v) (blocked G B L v) ∧
    ∀ x ∈ A, degIn G A x ≤ #(restrictAt G A L v x) := by
  have a := bound P conn sz
  have b := bound P.rev conn sz
  have l := sz v (P.sub P.mem)
  have d := P.deg
  have p := partition P bad
  have s := card_union_add_card_inter (blocked G A L v) (blocked G B L v)
  rw [p] at s
  refine ⟨disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)),?_⟩
  intro x m
  by_cases n : x = v
  · subst x; rw [restrictAt,update_self]; omega
  rw [restrictAt,update_of_ne n,away P m n]
  exact sz _ (P.sub m)

/-- Split at cut vertices down to nontrivial blocks. Each block
has weight zero. There is no constraint at an isolated vertex. -/
inductive Balanced (G : SimpleGraph V) (w : V → ℤ) : Finset V → Prop where
  | point (x : V) : Balanced G w {x}
  | block {U : Finset V} : U.Nonempty → TwoConnOn G U → (∑ x ∈ U, w x) = 0 → Balanced G w U
  | cut {U A B : Finset V} {v : V} : SplitAt G U A B v → Balanced G w A → Balanced G w B → Balanced G w U

omit [Fintype V] [DecidableRel G.Adj] in
theorem Balanced.conn (p : Balanced G w U) : ConnOn G U := by
  induction p with
  | point x => intro a ma b mb; rw [mem_singleton.mp ma,mem_singleton.mp mb]
  | block _ t _ => exact t.1
  | @cut U A B v P _ _ a b =>
    apply connOn_of_root (P.sub P.mem)
    intro y m
    rw [← P.join] at m
    rcases mem_union.mp m with l|l
    · exact Reach.mono (a _ P.mem _ l) P.sub
    exact Reach.mono (b _ P.rev.mem _ l) P.rev.sub

omit [Fintype V] [DecidableRel G.Adj] in

theorem decompose (cn : ConnOn G U) (ne : U.Nonempty) :
    Balanced G (fun _ => 0) U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases t : TwoConnOn G U
    · exact .block ne t (by simp)
    have fail : ¬∀ v ∈ U, ConnOn G (U.erase v) := fun a => t ⟨cn,a⟩
    unfold ConnOn at fail
    push Not at fail
    obtain ⟨v,m,x,a,y,b,n⟩ := fail
    let R := (U.erase v).filter (Reach G (U.erase v) x)
    have sub : R ⊆ U := (filter_subset ..).trans (erase_subset ..)
    have nv : v ∉ R := fun i => (mem_erase.mp (mem_filter.mp i).1).1 rfl
    have xr : x ∈ R := mem_filter.mpr ⟨a,.refl⟩
    have ny : y ∉ R := fun i => n (mem_filter.mp i).2
    have close (i) (h : i ∈ R) (j) (k : j ∈ U) (e : G.Adj i j) (d : j ≠ v) : j ∈ R :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨d,k⟩,(mem_filter.mp h).2.tail ⟨e,mem_erase.mpr ⟨d,k⟩⟩⟩
    have P : SplitAt G U (insert v R) (U \ R) v := by
      constructor
      · rw [insert_union,union_sdiff_of_subset sub,insert_eq_of_mem m]
      · ext i
        simp only [mem_inter,mem_insert,mem_sdiff,mem_singleton]
        grind
      · intro i h d j k e
        exact mem_insert.mpr (or_iff_not_imp_left.mpr (close i ((mem_insert.mp h).resolve_left d) j k e))
      · exact fun i h d j k e => mem_sdiff.mpr ⟨k,fun r => (mem_sdiff.mp h).2 (close j r i (mem_sdiff.mp h).1 e.symm d)⟩
    have l : insert v R ⊂ U := ⟨P.sub,fun e => ny ((mem_insert.mp (e (mem_erase.mp b).2)).resolve_left (mem_erase.mp b).1)⟩
    have r : U \ R ⊂ U := ⟨P.rev.sub,fun e => (mem_sdiff.mp (e (sub xr))).2 xr⟩
    exact .cut P (ih _ l (P.conn cn) ⟨_,P.mem⟩) (ih _ r (P.rev.conn cn) ⟨_,P.rev.mem⟩)

end ThreeEdges.Boundary
