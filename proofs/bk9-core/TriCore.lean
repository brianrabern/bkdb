import TriLift

/-! A remaining triangle must have no common neighbor, or have
one that cannot be promoted. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}

open BK9

/-- The fourth neighbor of x must stay low, even after promotion. -/
def Clean (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) :=
  ∃ x, Common G Q x ∧ G.degree x = 4 ∧
    (∀ b ∉ insert x Q, Single G (insert x Q) b) ∧
    (∀ b ∉ Q, G.Adj x b → G.degree b ≤ 4 ∧ ∀ S, Triple G S → ¬Common G S b)

theorem cleanColor (c : Cap G) (no : G.CliqueFree 5)
    (cov : ∀ a, G.degree a = 5 → ∃ R, a ∈ R ∧ Triple G R)
    (clean : ∀ Q, Triple G Q → ¬Double G Q → Clean G Q) : G.Colorable 4 := by
  classical
  let P := univ.filter fun x => ∃ S, Triple G S ∧ ¬Double G S ∧ Common G S x
  have info (x) (m : x ∈ P) := (mem_filter.mp m).2
  have unique {R : Finset V} (nd : ¬Double G R) {x y : V}
      (X : Common G R x) (Y : Common G R y) : x = y :=
    by_contra fun n => nd ⟨x,y,n,X,Y⟩
  have meet (Q) (T : Triple G Q) (a) (i : a ∈ Q) (b) (k : b ∈ P) (e : G.Adj a b) :
      ¬Double G Q ∧ Common G Q b := by
    obtain ⟨R,H,D,Y⟩ := info b k
    obtain ⟨y,Z,_,_,f⟩ := clean R H D
    have r : a ∈ R := by
      by_contra p
      have ne := unique D Y Z
      subst b
      have := (f _ p e.symm).1
      have := T.high _ i
      omega
    have same : R = Q := by
      apply eq_of_subset_of_card_le _ (by rw [T.size,H.size])
      intro v mv
      by_cases d : a = v
      · exact d ▸ i
      exact T.closed a i v (H.high _ mv) (H.clique r mv d)
    subst R
    exact ⟨D,Y⟩
  have group (Q) (T : Triple G Q) (nd : ¬Double G Q) :
      ∃ x, Common G Q x ∧ G.degree x = 4 ∧ Group G P (insert x Q) := by
    obtain ⟨x,X,d,s,free⟩ := clean Q T nd
    have mx : x ∈ P := mem_filter.mpr ⟨mem_univ _,Q,T,nd,X⟩
    refine ⟨x,X,d,?_,?_,?_,.inl ⟨?_,s⟩⟩
    · intro a m
      rcases mem_insert.mp m with rfl|k
      · exact .inr mx
      exact .inl (T.high a k)
    · intro a ma b mb ne
      rcases mem_insert.mp ma with rfl|i <;> rcases mem_insert.mp mb with rfl|j
      · contradiction
      · exact (X.2 _ j).symm
      · exact X.2 _ i
      exact T.clique i j ne
    · intro a ma b hb e
      by_contra n
      have o : b ∉ Q := fun h => n (mem_insert_of_mem h)
      rcases mem_insert.mp ma with rfl|i
      · obtain ⟨l,h⟩ := free b o e
        rcases hb with k|k
        · omega
        obtain ⟨R,H,_,Y⟩ := info b k
        exact h R H Y
      rcases hb with k|k
      · exact o (T.closed a i b k e)
      exact n (mem_insert.mpr (.inl (unique nd (meet Q T a i b k e).2 X)))
    rw [card_insert_of_notMem X.1,T.size]
  have get (x) (m : x ∈ P) : G.degree x = 4 ∧ ∃ R, x ∈ R ∧ Group G P R := by
    obtain ⟨R,H,D,Y⟩ := info x m
    obtain ⟨y,Z,d,g⟩ := group R H D
    have eq := unique D Y Z
    subst y
    exact ⟨d,_,mem_insert_self ..,g⟩
  apply promote G c P (fun x m => (get x m).1) _ no
  rintro a (h|m)
  · obtain ⟨R,m,T⟩ := cov a h
    by_cases d : Double G R
    · refine ⟨R,m,fun v l => .inl (T.high v l),T.clique,?_,.inr ⟨T.size,d⟩⟩
      rintro i l b (k|k) e
      · exact T.closed _ l _ k e
      exact ((meet R T i l b k e).1 d).elim
    obtain ⟨x,_,_,g⟩ := group R T d
    exact ⟨_,mem_insert_of_mem m,g⟩
  exact (get a m).2


theorem critical (K : Crit G 4 univ) (c : Cap G)
    (cov : ∀ a, G.degree a = 5 → ∃ R, a ∈ R ∧ Triple G R)
    (clean : ∀ Q, Triple G Q → ¬Double G Q → Clean G Q) :
    Fintype.card V = 5 ∧ CliqueOn G univ := by
  have fail : ¬ G.CliqueFree 5 := fun no =>
    K.1 ((colOn_univ_iff G 4).mpr (cleanColor c no cov clean))
  unfold CliqueFree at fail
  push Not at fail
  obtain ⟨A,cl,n⟩ := fail
  have eq : A = univ := by
    apply eq_univ_of_forall
    intro x
    by_contra out
    obtain ⟨f,l,p⟩ := K.2 x (mem_univ _)
    have sub : A ⊆ univ.erase x := fun v m =>
      mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
    have inj : Set.InjOn f ↑A := by
      intro v m w k eq
      exact by_contra fun d => p _ (sub m) _ (sub k) (cl m k d) eq
    have le : A.image f ⊆ range 4 := by
      intro a m
      obtain ⟨v,k,rfl⟩ := mem_image.mp m
      exact mem_range.mpr (l v (sub k))
    have := card_le_card le
    rw [card_image_iff.mpr inj,n,card_range] at this
    omega
  subst A
  exact ⟨card_univ.symm.trans n,fun _ m _ k d => cl m k d⟩

/-- A hypothetical K5-free obstruction can be reduced to a graph
with no double triangle and at least one triangle that is not clean. -/
theorem coreReduction
    (core : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], Cap H → H.CliqueFree 5 →
      (∀ v, H.degree v = 5 → ∃ R, v ∈ R ∧ Triple H R ∧ ¬Double H R) →
      (∃ Q, Triple H Q ∧ ¬Clean H Q) → H.Colorable 4)
    (c : Cap G) (no : G.CliqueFree 5)
    (cov : ∀ a, G.degree a = 5 → ∃ R, a ∈ R ∧ Triple G R) : G.Colorable 4 := by
  apply triangleReduction _ G c cov no
  intro H _ bound free cover
  by_cases bad : ∃ Q, Triple H Q ∧ ¬Clean H Q
  · exact core H bound free cover bad
  apply cleanColor bound free
  · intro a h
    obtain ⟨R,m,t,_⟩ := cover a h
    exact ⟨R,m,t⟩
  exact fun Q t _ => by_contra fun k => bad ⟨Q,t,k⟩

end Reopen.Door.Clear.Tri
