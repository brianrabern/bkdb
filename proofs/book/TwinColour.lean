import OreResidue

/-! # Two prescribed repeats with two vertices restored before the twins

Use the sharp pair merge of Reverse.Merge and the seven-clique bound
of DoubleRepeat. The two extra vertices let both pairs cost at most eight.
-/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

open Reverse MuleLists MuleLemmas Tips
variable {p q i j d t : V}

private theorem restore_one (m : Minimum G) {f : V → ℕ} (col : Good G f R)
    (out : y ∉ R) (xp : x ∉ R) (xq : z ∉ R) (ne : x ≠ z) (yx : G.Adj y x) (yz : G.Adj y z) :
    ∃ g, (∀ v ∈ R, g v = f v) ∧ Good G g (insert y R) := by
  have budget := deleted_neighbors (G := G) (A := {x,z}) (S := insert y R) (z := y) m
    (by intro v hv; rcases mem_insert.mp hv with rfl | k
        · simp [yx.ne,yz.ne]
        simp [show v ≠ x from fun h => xp (h ▸ k),show v ≠ z from fun h => xq (h ▸ k)])
    (by simp [yx,yz])
  rw [card_pair ne] at budget
  have ok : ∀ v ∈ ({y} : Finset V), degIn G (R ∪ {y}) v ≤ 7 := by
    simp only [mem_singleton,forall_eq,union_singleton]
    omega
  simpa using extend_greedy col (disjoint_singleton_left.mpr out) ok

/-- U consists of a pair of centres C and their common neighbours.
Remove two additional vertices y,d. First y sees d and an uncoloured
member of U. Then d sees two uncoloured members of U. -/
theorem two_repeats (m : Minimum G) (sub : C ⊆ U) (large : 2 ≤ C.card)
    (full : ∀ x ∈ C, ∀ v ∈ U \ C, G.Adj x v)
    (hp : p ∈ U \ C) (hq : q ∈ U \ C) (hi : i ∈ U \ C) (hj : j ∈ U \ C)
    (pq : p ≠ q) (ij : i ≠ j) (dis : Disjoint ({p,q} : Finset V) {i,j})
    (miss : ¬ G.Adj p q) (miss' : ¬ G.Adj i j)
    (yo : y ∉ U) (do' : d ∉ U) (yd : G.Adj y d)
    (extra : ∃ t ∈ U, t ∉ ({p,q} ∪ {i,j} : Finset V) ∧ G.Adj y t)
    (more : ∃ a ∈ U, ∃ c ∈ U, a ≠ c ∧ a ∉ ({p,q} ∪ {i,j} : Finset V) ∧
      c ∉ ({p,q} ∪ {i,j} : Finset V) ∧ G.Adj d a ∧ G.Adj d c)
    (cost : ∀ x ∈ ({p,q} ∪ {i,j} : Finset V), degIn G (univ \ insert y (insert d U)) x ≤ 4) :
    False := by
  classical
  let P : Finset V := {p,q} ∪ {i,j}
  let X := univ \ insert y (insert d U)
  let R := X ∪ P
  have inc : P ⊆ U \ C := union_subset (insert_subset hp (singleton_subset_iff.mpr hq))
    (insert_subset hi (singleton_subset_iff.mpr hj))
  have pu : P ⊆ U := inc.trans sdiff_subset
  have first : ({p,q} : Finset V) ⊆ R := subset_union_left.trans subset_union_right
  have second : ({i,j} : Finset V) ⊆ R := subset_union_right.trans subset_union_right
  have off : R \ P ⊆ X := fun _ h =>
    (mem_union.mp (mem_sdiff.mp h).1).resolve_right (mem_sdiff.mp h).2
  have cap {v} (hv : v ∈ P) : degIn G (R \ P) v ≤ 4 := (degIn_mono off _).trans (cost _ hv)
  have price {u v} (hu : u ∈ P) (hv : v ∈ P) :
      (nb G (R \ P) {u,v}).card + 1 ≤ 9 := by
    have := (nb_pair_le (G := G) (X := R \ P) (x := u) (y := v)).trans
      (Nat.add_le_add (cap hu) (cap hv))
    omega
  have block {u v} (hu : u ∈ P) (hv : v ∈ P) {K} (le : K ⊆ nb G (R \ P) {u,v})
      (n : 7 ≤ K.card) := no_seven_cover m ((cap hu).trans (by decide))
        ((cap hv).trans (by decide)) le n
  have pp : p ∈ P := by simp [P]
  have qq : q ∈ P := by simp [P]
  have ii : i ∈ P := by simp [P]
  have jj : j ∈ P := by simp [P]
  obtain ⟨f,col,pair,pair'⟩ := merge_sharp m.childMinimal G (fun _ _ e => e)
    first second dis (indep_pair miss) (indep_pair miss') (.inr (by rw [card_pair pq]))
    (fun v _ _ _ => (degIn_le_degree _ _).trans (m.degree_le v))
    (price pp qq) (price ii jj) (fun _ _ n cl => no_K9 m.childMinimal n cl)
    (fun _ le n => block pp qq le (by omega)) (fun _ le n => block ii jj le (by omega))
    (fun _ le _ n => block pp qq le (by omega))
  have outside {v} (hv : v ∈ U) (no : v ∉ P) : v ∉ R := by simp [R,X,hv,no]
  have yn : y ∉ R := by simp [R,X,show y ∉ P from fun k => yo (pu k)]
  have dn : d ∉ R := by simp [R,X,show d ∉ P from fun k => do' (pu k)]
  obtain ⟨t,ht,tn,yt⟩ := extra
  obtain ⟨g,old,hg⟩ := restore_one m col yn dn (outside ht tn)
    (fun eq => do' (eq.symm ▸ ht)) yd yt
  obtain ⟨a,ha,c,hc,ne,an,cn,da,dc⟩ := more
  have away {v} (hv : v ∈ U) (no : v ∉ P) : v ∉ insert y R :=
    fun k => outside hv no ((mem_insert.mp k).resolve_left fun e => yo (e ▸ hv))
  obtain ⟨h,keep,good⟩ := restore_one m hg (by simp [dn,yd.ne.symm])
    (away ha an) (away hc cn) ne da dc
  let S := insert d (insert y R)
  let D := (U \ C) \ P
  have eq : S ∪ D = univ \ C := by
    have yc : y ∉ C := fun k => yo (sub k)
    have dc : d ∉ C := fun k => do' (sub k)
    apply Subset.antisymm
    · intro v hv
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hv with vs | vd
      · rcases mem_insert.mp vs with rfl | vr
        · exact dc
        rcases mem_insert.mp vr with rfl | vr
        · exact yc
        rcases mem_union.mp vr with k | k
        · exact fun h => (mem_sdiff.mp k).2 (mem_insert_of_mem (mem_insert_of_mem (sub h)))
        exact (mem_sdiff.mp (inc k)).2
      exact (mem_sdiff.mp (mem_sdiff.mp vd).1).2
    intro v hv
    by_cases h : v ∈ U \ C
    · by_cases k : v ∈ P
      · exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ k)))
      exact mem_union_right _ (mem_sdiff.mpr ⟨h,k⟩)
    have out : v ∉ U := fun e => h (mem_sdiff.mpr ⟨e,(mem_sdiff.mp hv).2⟩)
    apply mem_union_left
    by_cases vd : v = d
    · simp [S,vd]
    by_cases vy : v = y
    · simp [S,vy]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr
      ⟨mem_univ _,by simp [vy,vd,out]⟩)))
  have dj : Disjoint D S := by
    apply Finset.disjoint_left.mpr
    intro v hv vs
    obtain ⟨k,no⟩ := mem_sdiff.mp hv
    have vu := (mem_sdiff.mp k).1
    exact away vu no ((mem_insert.mp vs).resolve_left fun e => do' (e ▸ vu))
  obtain ⟨l,stay,ok⟩ := extend_greedy good dj (by
    intro v hv
    have le := le_degIn_of_subset (G := G) (v := v) (Subset.refl C)
      (fun u hu => (full u hu v (mem_sdiff.mp hv).1).symm)
    have := deg_compl m.childMinimal C v
    rw [eq]
    omega)
  have add {v} (k : v ∈ P) : v ∈ S := mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ k))
  have same {v} (k : v ∈ P) : l v = f v :=
    (stay _ (add k)).trans ((keep _ (mem_insert_of_mem (mem_union_right _ k))).trans
      (old _ (mem_union_right _ k)))
  have far {v u} (k : v ∈ ({p,q} : Finset V)) (t : u ∈ ({i,j} : Finset V)) : v ≠ u :=
    fun e => Finset.disjoint_left.mp dis k (e.symm ▸ t)
  obtain ⟨_,_,done⟩ := extend_pairs (D := C) m ok (by rw [eq]; exact disjoint_sdiff)
    (mem_union_left _ (add pp)) (mem_union_left _ (add ii))
    (mem_union_left _ (add qq)) (mem_union_left _ (add jj))
    pq (far (by simp) (by simp)) (far (by simp) (by simp)).symm ij (far (by simp) (by simp))
    (by rw [same pp,same qq]; exact pair _ (by simp) _ (by simp))
    (by rw [same ii,same jj]; exact pair' _ (by simp) _ (by simp))
    (fun _ k => ⟨full _ k _ hq,full _ k _ hj,full _ k _ hp,full _ k _ hi⟩)
  rw [eq,sdiff_union_of_subset (subset_univ C)] at done
  exact no_good m.childMinimal done

#print axioms two_repeats
end ThreeEdges.Support.Policy
