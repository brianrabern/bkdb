import MixedAlignment

/-! # Brooks, Ore tips and the two exits -/
namespace ThreeEdges.Alignment
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Palette
open scoped Classical
variable {k : ℕ} {P Q U W : Finset ℕ} {f : Equiv.Perm ℕ}
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B S X D : Finset V} {x y : V} {c d : V → ℕ}

theorem pair (h : Crit G k S) (big : 3 ≤ k)
    (i : x ∈ S) (j : y ∈ S) (ne : x ≠ y) (lx : degIn G S x ≤ k) (ly : degIn G S y ≤ k) :
    ConnOn G ((S.erase x).erase y) := by
  by_contra n
  obtain ⟨A,B,p⟩ := pairShores_of_not_conn i j ne n
  have cov : S = (A ∪ B) ∪ {x,y} := by
    rw [union_comm,insert_union,singleton_union,p.support]
  have out : Disjoint (A ∪ B) ({x,y} : Finset V) := by
    exact disjoint_insert_right.mpr ⟨p.xout,disjoint_singleton_right.mpr p.yout⟩
  have low (v) (m : v ∈ ({x,y} : Finset V)) : degIn G S v = k := by
    rcases mem_insert.mp m with rfl|r
    · exact le_antisymm lx (h.le_degIn i)
    rw [mem_singleton] at r
    subst v
    exact le_antisymm ly (h.le_degIn j)
  have b := mixed_cut h (by omega) cov p.dis out p.left p.right low
  have zero : crossing G A B = 0 := by
    rw [← card_cutEdges]
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro e l
    obtain ⟨u,v,g⟩ := mem_cutEdges.mp l
    exact p.apart _ u _ v g
  rw [zero,card_pair ne] at b
  omega

/-- Use the same agreement lemma twice. It first connects the
remainder, then colours it. -/
theorem brooks (h : Crit G k S) (big : 3 ≤ k)
    (cap : ∀ v ∈ S, degIn G S v ≤ k) : CliqueOn G S := by
  by_contra no
  obtain ⟨v,i,x,j,y,l,vx,vy,n,miss⟩ := exists_induced_path h.connOn no
  have cn := pair h big j l n (cap x j) (cap y l)
  let D := (S.erase x).erase y
  have sub : D ⊆ S := (erase_subset ..).trans (erase_subset ..)
  have cov : S = {x,y} ∪ D := by
    ext z
    simp only [D,mem_union,mem_insert,mem_singleton,mem_erase]
    grind
  have dis : Disjoint ({x,y} : Finset V) D := by simp [D,disjoint_insert_left]
  have pc : Paint G {x,y} k (fun _ => 0) := by
    refine ⟨fun _ _ => (by omega : 0 < k),fun a m b q e => ?_⟩
    simp only [mem_insert,mem_singleton] at m q
    rcases m with rfl|rfl <;> rcases q with rfl|rfl <;>
      first | exact (e.ne rfl).elim | exact (miss e).elim | exact (miss e.symm).elim
  apply h.1
  apply restore cov dis (fun _ m => cap _ (sub m)) pc
  intro C z
  obtain ⟨u,w⟩ := z.nonempty
  have vd : v ∈ D := mem_erase.mpr ⟨vy.ne,mem_erase.mpr ⟨vx.ne,i⟩⟩
  exact ⟨v,z.contains w (cn u (z.sub w) v vd),fun inj =>
    n (inj (mem_anchors.mpr ⟨by simp,vx⟩) (mem_anchors.mpr ⟨by simp,vy⟩) rfl)⟩

/-- Counting the replacement on its cheaper shore gives the first
return bound, also after removing arbitrarily many lows. -/
theorem exits (h : Crit G k S) (two : 2 ≤ k) (i : x ∈ S)
    (cov : S.erase x = (A ∪ B) ∪ X) (ab : Disjoint A B) (out : Disjoint (A ∪ B) X)
    (a : A.Nonempty) (b : B.Nonempty) (low : ∀ v ∈ X, degIn G S v = k) :
    k ≤ crossing G A B + X.card + min (degIn G A x) (degIn G B x) := by
  have no : x ∉ (A ∪ B) ∪ X := by rw [← cov]; simp
  simp only [mem_union,not_or] at no
  have full : S = insert x (A ∪ B) ∪ X := by rw [insert_union,← cov,insert_erase i]
  have dis : Disjoint (insert x (A ∪ B)) X := disjoint_insert_left.mpr ⟨no.2,out⟩
  rw [min_def]
  split

  · rw [← union_insert] at full dis
    have l := mixed_cut h two full (disjoint_insert_right.mpr ⟨no.1.1,ab⟩)
      dis a (insert_nonempty ..) low
    unfold crossing at l ⊢
    rw [sum_insert no.1.2] at l
    omega
  · rw [← insert_union] at full dis
    have l := mixed_cut h two full (disjoint_insert_left.mpr ⟨no.1.2,ab⟩)
      dis (insert_nonempty ..) b low
    rw [crossing_comm] at l ⊢
    unfold crossing at l ⊢
    rw [sum_insert no.1.1] at l
    omega

#print axioms complete_cut
#print axioms brooks
#print axioms exits

end ThreeEdges.Alignment
