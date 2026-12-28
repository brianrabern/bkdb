import TriForce

/-! Completing a triangle after its two common neighbors agree. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}

theorem assign :
    ∀ d a b c : C, (a = b → b = c → a = d) →
      ∃ i j k : C, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        i ≠ d ∧ j ≠ d ∧ k ≠ d ∧ i ≠ a ∧ j ≠ b ∧ k ≠ c := by
  decide

def Spare (G : SimpleGraph V) (Q : Finset V) (u v : V) (z : V) :=
  Touch G Q z ∧ z ≠ u ∧ z ≠ v

structure Third (G : SimpleGraph V) (Q : Finset V) (u v : V) (t : V → V) : Prop where
  valid : ∀ a ∈ Q, Spare G Q u v (t a)
  edge : ∀ a ∈ Q, G.Adj a (t a)
  cover : ∀ a ∈ Q, ∀ b ∉ Q, G.Adj a b → b = u ∨ b = v ∨ b = t a

theorem thirds (T : Triple G Q) (U : Common G Q u) (W : Common G Q v) (d : u ≠ v) :
    ∃ t, Third G Q u v t := by
  have pick (a : V) : ∃ z, a ∈ Q → Spare G Q u v z ∧ G.Adj a z ∧
      ∀ b ∉ Q, G.Adj a b → b = u ∨ b = v ∨ b = z := by
    by_cases m : a ∈ Q
    · let R := G.neighborFinset a \ Q
      have sub : ({u,v} : Finset V) ⊆ R := insert_subset
        (mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr (U.2 a m),U.1⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr (W.2 a m),W.1⟩))
      have e : #(R \ {u,v}) = 1 := by
        rw [card_sdiff_of_subset sub,card_pair d]; unfold R; rw [T.outside m]
      obtain ⟨z,h⟩ := card_eq_one.mp e
      obtain ⟨l,k⟩ := mem_sdiff.mp (h.symm ▸ (mem_singleton_self z) : z ∈ R \ {u,v})
      obtain ⟨j,o⟩ := mem_sdiff.mp l
      rw [mem_neighborFinset] at j
      simp only [mem_insert,mem_singleton,not_or] at k
      refine ⟨z,fun _ => ⟨⟨⟨o,a,m,j⟩,k⟩,j,?_⟩⟩
      intro b out a'
      by_cases e : b = u ∨ b = v
      · exact or_assoc.mp (.inl e)
      have m' : b ∈ R \ {u,v} := mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr a',out⟩,by simpa using e⟩
      exact .inr (.inr (mem_singleton.mp (h ▸ m')))
    exact ⟨u,fun h => (m h).elim⟩
  choose t ht using pick
  exact ⟨t,fun a m => (ht a m).1,fun a m => (ht a m).2.1,fun a m => (ht a m).2.2⟩


omit [Fintype V] [DecidableRel G.Adj] in
theorem blankFill {f : V → C} {d : C} {S : Finset V}
    (o : Outside G Q f) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b)
    (ok : ∀ a ∈ S, ∀ b ∉ Q, b ∉ S → G.Adj a b → f b ≠ d) :
    Outside G Q (fun x => if x ∈ S then d else f x) := by
  intro a ma b mb e
  dsimp only
  split <;> split
  · exact (ind a (by assumption) b (by assumption) e).elim
  · exact (ok a (by assumption) b mb (by assumption) e).symm
  · exact ok b (by assumption) a ma (by assumption) e.symm
  exact o _ ma _ mb e

omit [Fintype V] [DecidableRel G.Adj] in
theorem assemble {f p : V → C} (o : Outside G Q f)
    (diff : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → p a ≠ p b)
    (ok : ∀ a ∈ Q, ∀ b ∉ Q, G.Adj a b → p a ≠ f b) :
    G.Colorable 4 := by
  refine ⟨Coloring.mk (fun a => if a ∈ Q then p a else f a) ?_⟩
  intro a b e
  split <;> split
  · exact diff a (by assumption) b (by assumption) e.ne
  · exact ok _ (by assumption) _ (by assumption) e
  · exact (ok _ (by assumption) _ (by assumption) e.symm).symm
  exact o _ (by assumption) _ (by assumption) e

omit [DecidableEq V] in
theorem noPair (T : Triple G Q) (no : G.CliqueFree 5)
    (U : Common G Q u) (W : Common G Q v) : ¬G.Adj u v := by
  classical
  intro e
  apply no (insert u (insert v Q))
  refine ⟨?_,?_⟩
  · intro a ma b mb d
    simp only [mem_coe,mem_insert] at ma mb
    rcases ma with rfl|rfl|ma <;> rcases mb with rfl|rfl|mb
    · contradiction
    · exact e
    · exact (U.2 b mb).symm
    · exact e.symm
    · contradiction
    · exact (W.2 b mb).symm
    · exact U.2 a ma
    · exact W.2 a ma
    exact T.clique ma mb d
  simp [U.1,W.1,e.ne,T.size]

omit [DecidableEq V] in
theorem finish (T : Triple G Q) {f : V → C} (o : Outside G Q f)
    {t : V → V} (tq : Third G Q u v t)
    (agree : f u = f v)
    (test : ∀ d, (∀ a ∈ Q, f (t a) = d) → d = f u) :
    G.Colorable 4 := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp T.size
  obtain ⟨i,j,k,ij,ik,jk,iu,ju,ku,ia,jb,kc⟩ := assign (f u) (f (t a)) (f (t b)) (f (t c)) (by
    intro h l
    apply test
    intro z m
    rw [eq] at m; simp at m
    rcases m with rfl|rfl|rfl
    · rfl
    · exact h.symm
    exact (h.trans l).symm)
  let p (x : V) := if x = a then i else if x = b then j else k
  have diff : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → p x ≠ p y := by
    rw [eq]
    simp [p,ab,ac,bc,ab.symm,ac.symm,bc.symm,ij,ik,jk,ij.symm,ik.symm,jk.symm]
  apply assemble o diff
  intro x m y n e
  have h : p x ≠ f u ∧ p x ≠ f (t x) := by
    rw [eq] at m; simp at m
    rcases m with rfl|rfl|rfl <;> simp [p,iu,ju,ku,ia,jb,kc,ab.symm,ac.symm,bc.symm]
  rcases tq.cover _ m _ n e with rfl|rfl|rfl
  · exact h.1
  · rw [← agree]; exact h.1
  exact h.2


theorem paintCommon (T : Triple G Q) (no : G.CliqueFree 5)
    (U : Common G Q u) (W : Common G Q v) {t : V → V} (tq : Third G Q u v t)
    {f : V → C} (o : Outside G Q f) {d : C}
    (free : ∀ w ∈ Rest G Q u ∪ Rest G Q v, f w ≠ d)
    (test : ∀ b, (∀ a ∈ Q, f (t a) = b) → b = d) : G.Colorable 4 := by
  let S : Finset V := {u,v}
  have full (a) (m : a ∈ S) : Common G Q a := by
    simp [S] at m
    rcases m with rfl|rfl <;> assumption
  have ok (a) (m : a ∈ S) (b) (n : b ∉ Q) (_ : b ∉ S) (e : G.Adj a b) : f b ≠ d := by
    have k : b ∈ Rest G Q a := mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr e,n⟩
    apply free
    simp [S] at m; rcases m with rfl|rfl
    · exact mem_union_left _ k
    exact mem_union_right _ k
  have p := blankFill o (fun a ma b mb => noPair T no (full a ma) (full b mb)) ok
  apply finish T p tq (by simp [S])
  intro b h
  simp only [show u ∈ S by simp [S],ite_true]
  apply test b
  intro a m
  have e := h a m
  have ne : t a ∉ S := by simp [S,(tq.valid a m).2]
  simpa only [ite_eq_right ne] using e

theorem allCommon (T : Triple G Q) (c : Cap G) (no : G.CliqueFree 5)
    (U : Common G Q u) (W : Common G Q v) {t : V → V} (tq : Third G Q u v t)
    {f : V → C} (o : Outside G Q f) (eq : ∀ a ∈ Q, t a = z) :
    G.Colorable 4 := by
  obtain ⟨a,m⟩ := T.ne
  have Z : Common G Q z := ⟨eq a m ▸ (tq.valid a m).1.1,fun i l => eq i l ▸ tq.edge i l⟩
  let S : Finset V := {u,v,z}
  let N := fun w => Rest G Q w
  have full (w) (h : w ∈ S) : Common G Q w := by
    simp [S] at h; rcases h with rfl|rfl|rfl <;> assumption
  have small : #(S.biUnion N) ≤ 3 := by
    have h := card_biUnion_le (s := S) (t := N)
    apply h.trans
    apply le_trans (sum_le_sum (fun w m => commonBound T c (full w m)))
    simp only [sum_const,smul_eq_mul,mul_one]
    have := card_insert_le u ({v,z} : Finset V)
    have l := card_insert_le v ({z} : Finset V)
    rw [card_singleton] at l
    unfold S; omega
  obtain ⟨d,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #((S.biUnion N).image f) < #(univ : Finset C) from
      card_image_le.trans_lt (small.trans_lt (by simp [C])))
  have ok (w) (h : w ∈ S) (b) (n : b ∉ Q) (_ : b ∉ S) (e : G.Adj w b) : f b ≠ d :=
    fun l => out (mem_image.mpr ⟨b,mem_biUnion.mpr ⟨w,h,mem_sdiff.mpr
      ⟨(mem_neighborFinset ..).mpr e,n⟩⟩,l⟩)
  have p := blankFill o (fun i h j k => noPair T no (full i h) (full j k)) ok
  apply finish T p tq (by simp [S])
  intro b h
  simpa [S,eq a m] using (h a m).symm

end Reopen.Door.Clear.Tri
