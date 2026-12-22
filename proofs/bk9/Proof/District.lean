import Four
open Finset
namespace BK9.F.Parts
open Reverse MuleLists MuleLemmas K6Free Hyper
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B R X K D U F : Finset V} {p q r s : V}

/-- The part of a six-clique A consists of A and all vertices in
six-cliques intersecting A. -/
noncomputable def part (G : SimpleGraph V) (A : Finset V) : Finset V := by
  classical exact univ.filter fun x => ∃ B, G.IsNClique 6 B ∧ Hit B A ∧ x ∈ B

omit [DecidableRel G.Adj] in
@[simp] theorem mem_part : p ∈ part G A ↔ ∃ B, G.IsNClique 6 B ∧ Hit B A ∧ p ∈ B := by
  classical
  simp [part]

omit [DecidableRel G.Adj] in
theorem self (a : G.IsNClique 6 A) : A ⊆ part G A :=
  fun _ h => mem_part.mpr ⟨A,a,fun d => disjoint_left.mp d h h,h⟩

theorem part_eq (m : Minimum G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (h : Hit A B) : part G A = part G B := by
  ext i
  rw [mem_part,mem_part]
  exact ⟨fun ⟨C,c,t,k⟩ => ⟨C,c,connected m _ _ _ c a b t h,k⟩,
    fun ⟨C,c,t,k⟩ => ⟨C,c,connected m _ _ _ c b a t (fun d => h d.symm),k⟩⟩

theorem disjoint (m : Minimum G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (h : Disjoint A B) : Disjoint (part G A) (part G B) := by
  intro S i j p hp
  obtain ⟨C,c,x,y⟩ := mem_part.mp (i hp)
  obtain ⟨D,d,k,l⟩ := mem_part.mp (j hp)
  have r := connected m _ _ _ c d b (fun e => disjoint_left.mp e y l) k
  exact (connected m _ _ _ a c b (fun e => x e.symm) r h).elim

theorem fourIn (m : Minimum G) (a : G.IsNClique 6 A) (i : p ∈ part G A) :
    4 ≤ degIn G A p := by
  by_cases u : p ∈ A
  · have := clique_deg a u; omega
  obtain ⟨B,b,h,k⟩ := mem_part.mp i
  exact (four m b a h).trans (le_degIn_of_subset inter_subset_right
    (fun x hx => b.isClique k (mem_inter.mp hx).1 (fun e => u (e ▸ (mem_inter.mp hx).2))))

theorem atMostOne (m : Minimum G) (a : G.IsNClique 6 A) (i : p ∈ part G A) :
    (A \ anchors G A p).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨xq,n⟩ := mem_sdiff.mp hx
  obtain ⟨yq,k⟩ := mem_sdiff.mp hy
  have nx : ¬ G.Adj p x := fun e => n (mem_anchors.mpr ⟨xq,e⟩)
  have ny : ¬ G.Adj p y := fun e => k (mem_anchors.mpr ⟨yq,e⟩)
  by_cases pq : p ∈ A
  · exact (by_contra fun ex => nx (a.isClique pq xq ex) : p = x).symm.trans
      (by_contra fun ey => ny (a.isClique pq yq ey))
  exact by_contra fun ne => not_lt_of_ge (three m a pq xq yq ne nx ny) (fourIn m a i)

theorem inside (a : G.IsNClique 6 A) (h : 5 ≤ degIn G A p) : p ∈ part G A := by
  by_cases pa : p ∈ A
  · exact self a pa
  obtain ⟨S,s,n⟩ := exists_subset_card_eq (show 5 ≤ (anchors G A p).card from h)
  have sub : S ⊆ A := fun _ m => (mem_anchors.mp (s m)).1
  have b : G.IsNClique 5 S := ⟨fun _ i _ j => a.isClique (sub i) (sub j),n⟩
  obtain ⟨i,im⟩ := card_pos.mp (show 0 < S.card by omega)
  exact mem_part.mpr ⟨_,b.insert (fun _ h => (mem_anchors.mp (s h)).2),
    fun d => disjoint_left.mp d (mem_insert_of_mem im) (sub im),mem_insert_self ..⟩

theorem five (m : Minimum G) (a : G.IsNClique 6 A) (i : p ∈ part G A) :
    5 ≤ degIn G A p := by
  have t := card_sdiff_add_card_eq_card (show anchors G A p ⊆ A from filter_subset ..)
  have := atMostOne m a i
  rw [a.card_eq] at t
  unfold degIn
  omega

theorem size (m : Minimum G) (a : G.IsNClique 6 A) : (part G A).card ≤ 8 := by
  have s := self a
  have l := card_sdiff_add_card_eq_card s
  rw [a.card_eq] at l
  by_contra! big
  obtain ⟨p,q,r,ip,iq,ir,pq,pr,qr⟩ := two_lt_card_iff.mp
    (show 2 < (part G A \ A).card by omega)
  let T : Finset V := {p,q,r}
  have ds : Disjoint T A := disjoint_insert_left.mpr ⟨(mem_sdiff.mp ip).2,
    disjoint_insert_left.mpr ⟨(mem_sdiff.mp iq).2,disjoint_singleton_left.mpr (mem_sdiff.mp ir).2⟩⟩
  let M (x) := A \ anchors G A x
  let P := M p ∪ M q ∪ M r
  have cap : P.card ≤ 3 := by
    have h (x) (k : x ∈ part G A \ A) : (M x).card ≤ 1 := atMostOne m a (mem_sdiff.mp k).1
    exact (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add (h p ip) (h q iq))) (h r ir))
  have count := le_card_sdiff P A
  rw [a.card_eq] at count
  have h := small m (F := A \ P) (U := T ∪ A)
    ((sdiff_subset).trans subset_union_right) (by omega) (by
      intro v vm u um uv
      obtain ⟨va,vp⟩ := mem_sdiff.mp vm
      rcases mem_union.mp um with t|k
      · simp only [T,mem_insert,mem_singleton] at t
        have z (x) (h : M x ⊆ P) : G.Adj v x := by
          by_contra ne
          exact vp (h (mem_sdiff.mpr ⟨va,fun k => ne (mem_anchors.mp k).2.symm⟩))
        rcases t with rfl|rfl|rfl
        · exact z _ (subset_union_left.trans subset_union_left)
        · exact z _ (subset_union_right.trans subset_union_left)
        exact z _ subset_union_right
      exact a.isClique va k uv.symm)
  rw [card_union_of_disjoint ds,show T.card = 3 by simp [T,pq,pr,qr],a.card_eq] at h
  omega
end BK9.F.Parts
