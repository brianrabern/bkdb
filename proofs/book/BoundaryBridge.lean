import BoundaryLinks

/-! # A two-contact cancellation uses only bridges -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c d : V → ℕ} {P R : Finset V} {z r : V}


variable {A B : Finset V}

/-- Paths built only from one-edge pieces of a cut decomposition.
A lift is allowed across a cut and nowhere else. -/
inductive Chain (G : SimpleGraph V) : Finset V → V → V → ℤ → Prop
  | point {D : Finset V} {x : V} : x ∈ D → Chain G D x x 1
  | edge {x y : V} : G.Adj x y → Chain G {x,y} x y (-1)
  | lift {D A B : Finset V} {x y z : V} {s : ℤ} : SplitAt G D A B z → Chain G A x y s → Chain G D x y s
  | join {D A B : Finset V} {x y z : V} {s t : ℤ} : SplitAt G D A B z → Chain G A x z s →
      Chain G B z y t → Chain G D x y (s*t)

omit [DecidableRel G.Adj] in
theorem Chain.route {s : ℤ} (h : Chain G D x y s) : Route G D x y s := by
  induction h with
  | point i => exact .zero i
  | edge e => exact .edge (by simp) (by simp) e
  | lift p _ h => exact .lift p.sub h
  | join p _ _ h k => exact .join p h k

def Probe (G : SimpleGraph V) (D : Finset V) :=
  ∀ x ∈ D, ∀ y ∈ D, ∃ w : V → ℤ, Balanced G w D ∧ w x = 1 ∧
    (w y ≠ 0 → Chain G D x y (w y))

omit [DecidableRel G.Adj] in
theorem probe_join (p : SplitAt G D A B z) (l : Probe G A) (r : Probe G B)
    (i : x ∈ A) (j : y ∈ D) :
    ∃ w : V → ℤ, Balanced G w D ∧ w x = 1 ∧ (w y ≠ 0 → Chain G D x y (w y)) := by
  let t := if y ∈ A then y else z
  let u := if y ∈ B then y else z
  have ht : t ∈ A := by unfold t; split <;> first | assumption | exact p.mem
  have hu : u ∈ B := by unfold u; split <;> first | assumption | exact p.rev.mem
  obtain ⟨f,b,m,h⟩ := l x i t ht
  obtain ⟨g,d,n,k⟩ := r z p.rev.mem u hu
  let a v := if v ∈ A then f v else f z * g v
  have left (v) (o : v ∈ A) : a v = f v := ite_eq_left o
  have right (v) (o : v ∈ B) : a v = f z * g v := by
    by_cases q : v ∈ A
    · have e := mem_inter.mpr ⟨q,o⟩
      rw [p.meet,mem_singleton] at e
      rw [left v q,e,n,mul_one]
    exact ite_eq_right q
  refine ⟨a,.cut p (b.rescale a 1 (by simpa using left)) (d.rescale a (f z) right),
    (left x i).trans m,fun q => ?_⟩
  by_cases v : y ∈ A
  · rw [left y v] at q ⊢
    simp only [t,v,ite_true] at h
    exact .lift p (h q)
  rw [← p.join] at j
  have e := (mem_union.mp j).resolve_left v
  rw [right y e] at q ⊢
  simp only [t,v,ite_false] at h
  simp only [u,e,ite_true] at k
  exact .join p (h (left_ne_zero_of_mul q)) (k (right_ne_zero_of_mul q))

omit [DecidableRel G.Adj] in
theorem probe (cn : ConnOn G D) (ne : D.Nonempty) : Probe G D := by
  induction decompose cn ne with
  | point v =>
    intro x i y j
    rw [mem_singleton.mp i,mem_singleton.mp j]
    exact ⟨fun _ => 1,.point _,rfl,fun _ => .point (mem_singleton_self _)⟩
  | @block U a b _ =>
    intro x i y j
    by_cases q : x = y
    · subst y
      obtain ⟨w,h,m,_⟩ := rooted b.1 a x i
      exact ⟨w,h,m,fun _ => by rw [m]; exact .point i⟩
    by_cases e : ∃ z ∈ U, z ≠ x ∧ z ≠ y
    · obtain ⟨z,l,r,s⟩ := e
      exact ⟨contrast x z,test_block b i l,by simp [contrast,r.symm],
        fun h => by simp [contrast,Ne.symm q,s.symm] at h⟩
    have sub (v) (k : v ∈ U) : v = x ∨ v = y :=
      or_iff_not_imp_left.mpr fun p => by_contra fun t => e ⟨v,k,p,t⟩
    have edge : G.Adj x y := by
      by_contra miss
      have same (v) (path : Reach G U x v) : v = x := by
        induction path with
        | refl => rfl
        | tail _ g ih =>
          rcases sub _ g.2 with r|r
          · exact r
          exact (miss (ih ▸ r ▸ g.1)).elim
      exact q (same y (b.1 x i y j)).symm
    have eq : U = {x,y} := Subset.antisymm
      (fun v k => by simpa using sub v k) (insert_subset i (singleton_subset_iff.mpr j))
    refine ⟨contrast x y,test_block b i j,by simp [contrast,q],fun _ => ?_⟩
    rw [eq,show contrast x y y = -1 by simp [contrast,Ne.symm q]]
    exact .edge edge
  | @cut U A B z p l r a b =>
    intro x i y j
    rw [← p.join] at i
    have s := a l.conn ⟨z,p.mem⟩
    have t := b r.conn ⟨z,p.rev.mem⟩
    rcases mem_union.mp i with m|m
    · exact probe_join p s t m j
    exact probe_join p.rev t s m j

omit [DecidableEq V] in
theorem anchor_weight (x : V) : weight G D w x = ∑ v ∈ anchors G D x, w v := by
  unfold weight anchors
  rw [sum_filter]
  exact sum_congr rfl fun _ _ => by simp only [adj_comm]

omit [DecidableEq V] in
theorem one_weight (i : anchors G D x = {r}) : weight G D w x = w r := by
  rw [anchor_weight,i,sum_singleton]

theorem two_bridges (cn : ConnOn G D) (n : ¬Responsive G D x)
    (i : anchors G D x = {y,z}) (d : y ≠ z) : Chain G D y z (-1) := by
  have l : y ∈ D := (mem_anchors.mp (by rw [i]; simp : y ∈ anchors G D x)).1
  have r : z ∈ D := (mem_anchors.mp (by rw [i]; simp : z ∈ anchors G D x)).1
  obtain ⟨w,b,h,p⟩ := probe cn ⟨_,l⟩ _ l _ r
  have t : weight G D w x = 0 := by_contra fun e => n ⟨_,b,e⟩
  rw [anchor_weight,i,sum_insert (by simp [d]),sum_singleton,h] at t
  have q := p (by omega)
  rwa [show w z = -1 by omega] at q

theorem same_bridges (cn : ConnOn G D)
    (s : ∀ w, Balanced G w D → weight G D w x = weight G D w y)
    (i : anchors G D x = {r}) (j : anchors G D y = {z}) : Chain G D r z 1 := by
  have l : r ∈ D := (mem_anchors.mp (by rw [i]; simp : r ∈ anchors G D x)).1
  have t : z ∈ D := (mem_anchors.mp (by rw [j]; simp : z ∈ anchors G D y)).1
  obtain ⟨w,b,h,p⟩ := probe cn ⟨_,l⟩ _ l _ t
  have e := s w b
  rw [one_weight i,one_weight j,h] at e
  have q := p (by omega)
  rwa [← e] at q

end ThreeEdges.Boundary
