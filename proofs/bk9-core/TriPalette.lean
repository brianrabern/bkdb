import TriSecond

/-! The two demands on a cut vertex partition its list. Track a single
color through the partition with an integer weight on each vertex. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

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

def contribution (L : V → Finset ℕ) (w : V → ℤ) (c : ℕ) (x : V) : ℤ :=
  if c ∈ L x then w x else 0

omit [Fintype V] in
theorem share (P : SplitAt G U A B v) (conn : ConnOn G U)
    (sz : ∀ x ∈ U, degIn G U x ≤ #(L x)) (bad : ¬ListCol G U L) (c : ℕ) (w : V → ℤ) :
    (∑ x ∈ U, contribution L w c x) =
    (∑ x ∈ A, contribution (restrictAt G A L v) w c x) +
    (∑ x ∈ B, contribution (restrictAt G B L v) w c x) := by
  have e : contribution L w c v = contribution (restrictAt G A L v) w c v +
      contribution (restrictAt G B L v) w c v := by
    simp only [contribution,restrictAt,update_self,← partition P bad,mem_union]
    have h : c ∈ blocked G A L v → c ∉ blocked G B L v := fun m => Finset.disjoint_left.mp (exactSplit P conn sz bad).1 m
    split_ifs <;> grind
  have eq (D : Finset V) :
      (∑ x ∈ D.erase v, contribution (restrictAt G D L v) w c x) =
      ∑ x ∈ D.erase v, contribution L w c x := by
    apply sum_congr rfl
    intro x m
    simp [contribution,restrictAt,(mem_erase.mp m).1]
  have s := sum_union_inter (s₁ := A) (s₂ := B) (f := contribution L w c)
  rw [P.join,P.meet,sum_singleton,← add_sum_erase A _ P.mem,← add_sum_erase B _ P.rev.mem] at s
  rw [← add_sum_erase A _ P.mem,← add_sum_erase B _ P.rev.mem,eq,eq]
  omega

omit [Fintype V] in
theorem conservation (p : Balanced G w U)
    (sz : ∀ x ∈ U, degIn G U x ≤ #(L x)) (bad : ¬ListCol G U L) (c : ℕ) :
    (∑ x ∈ U, contribution L w c x) = 0 := by
  have aux {U} (h : Balanced G w U) : ConnOn G U := by
    induction h with
    | point x => intro a ma b mb; rw [mem_singleton.mp ma,mem_singleton.mp mb]
    | block _ t _ => exact t.1
    | @cut U A B v P _ _ a b =>
      apply connOn_of_root (P.sub P.mem)
      intro y m
      rw [← P.join] at m
      rcases mem_union.mp m with l|l
      · exact Reach.mono (a _ P.mem _ l) P.sub
      exact Reach.mono (b _ P.rev.mem _ l) P.rev.sub
  induction p generalizing L with
  | point x =>
    have n : c ∉ L x := by
      intro m
      apply bad
      refine ⟨fun _ => c,by simpa using m,?_⟩
      intro a ma b mb e
      exact (e.ne ((mem_singleton.mp ma).trans (mem_singleton.mp mb).symm)).elim
    simp [contribution,n]
  | block ne t z =>
    obtain ⟨S,d⟩ := lists_equal t ne sz bad
    rw [sum_congr rfl (show ∀ x ∈ _, contribution L w c x =
      if c ∈ S then w x else 0 from fun x m => by rw [contribution,(d x m).1])]
    by_cases l : c ∈ S <;> simp [l,z]
  | cut P l r a b =>
    have conn := aux (.cut P l r)
    rw [share P conn sz bad,a (exactSplit P conn sz bad).2 (fails P.mem),
      b (exactSplit P.rev conn sz bad).2 (fails P.rev.mem),add_zero]

end Reopen.Door.Clear.Tri.Signed
