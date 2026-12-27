import Spare
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-! The greedy part of Brooks' argument with any number of final vertices.
The initial part may consist of independently switchable pieces. -/
namespace Spare
open Finset
variable {W C V R D : Type*} [DecidableEq W] [Fintype W] [Fintype C]
  [Fintype V] [DecidableEq V] [DecidableEq R] [Fintype R]
  [DecidableEq D] [Fintype D] [Nonempty D]

omit [DecidableEq W] [Fintype W] [Fintype C] in
/-- The selected offers force a collision in each specified neighborhood. -/
theorem save (a b : R → D → V) (sparse : Sparse a b) (rhs : R → D → K)
    (paint : (V → K) → W → C) (N : R → Finset W)
    (offer : ∀ r d z, z (a r d) - z (b r d) = rhs r d →
      ¬ Set.InjOn (paint z) (N r)) :
    ∃ z, ∀ r, ¬ Set.InjOn (paint z) (N r) := by
  obtain ⟨z,h⟩ := switches a b sparse rhs
  exact ⟨z,fun r => (h r).elim fun d hd => offer r d z hd⟩

def Proper (N : W → Finset W) (A : Finset W) (c : W → C) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, y ∈ N x → c x ≠ c y

/-- At a last vertex a repeated color among fixed neighbors pays for
the lack of an uncolored neighbor. The other steps are ordinary greedy. -/
theorem extend (N : W → Finset W) (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (irr : ∀ x, x ∉ N x) (A : Finset W) (c : W → C) (ok : Proper N A c)
    (step : ∀ S : Finset W, S.Nonempty → Disjoint S A → ∃ x ∈ S,
      (N x ∩ (S ∪ A)).card < Fintype.card C ∨
      ((N x ∩ (S ∪ A)).card ≤ Fintype.card C ∧ ¬ Set.InjOn c ↑(N x ∩ A))) :
    ∃ f : W → C, Proper N univ f ∧ ∀ i ∈ A, f i = c i := by
  classical
  suffices H : ∀ S : Finset W, Disjoint S A →
      ∃ f : W → C, Proper N (S ∪ A) f ∧ ∀ i ∈ A, f i = c i by
    simpa using H (univ \ A) (disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2)
  intro S
  refine Finset.strongInductionOn S ?_
  intro S ih dis
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx,h⟩ := step S ne dis
    let B := S.erase x ∪ A
    obtain ⟨f,hf,fix⟩ := ih _ (erase_ssubset hx) (dis.mono_left (erase_subset _ _))
    have xb : x ∉ B := fun e => (mem_union.mp e).elim (notMem_erase _ _)
      (disjoint_left.mp dis hx)
    have sub : A ⊆ B := subset_union_right
    have same : N x ∩ B = N x ∩ (S ∪ A) := by
      ext i
      by_cases e : i = x
      · subst i
        simp [irr]
      simp [B,e]
    rw [← same] at h
    have sz : ((N x ∩ B).image f).card < Fintype.card C := by
      rcases h with lt | ⟨le,rep⟩
      · exact lt_of_le_of_lt card_image_le lt
      refine lt_of_lt_of_le (lt_of_le_of_ne card_image_le ?_) le
      intro e
      have inj := card_image_iff.mp e
      apply rep
      intro i hi j hj eq
      have mem (v) (m : v ∈ N x ∩ A) : v ∈ N x ∩ B :=
        mem_inter.mpr ⟨(mem_inter.mp m).1,sub (mem_inter.mp m).2⟩
      exact inj (mem _ hi) (mem _ hj)
        ((fix i (mem_inter.mp hi).2).trans (eq.trans (fix j (mem_inter.mp hj).2).symm))
    obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card
      (show ((N x ∩ B).image f).card < (univ : Finset C).card by simpa using sz)
    let g := Function.update f x d
    have old (i) (m : i ∈ B) : g i = f i :=
      Function.update_of_ne (show i ≠ x by rintro rfl; contradiction) _ _
    have fresh (i) (m : i ∈ B) (n : i ∈ N x) : g x ≠ g i := by
      rw [old i m,show g x = d from Function.update_self _ _ _]
      exact fun eq => hd (mem_image.mpr ⟨_,mem_inter.mpr ⟨n,m⟩,eq.symm⟩)
    rw [show S ∪ A = insert x B by simp [B,← insert_union, hx]]
    refine ⟨g,?_,fun i ha => (old i (sub ha)).trans (fix i ha)⟩
    intro i hi j hj n
    rcases mem_insert.mp hi with rfl | mi <;> rcases mem_insert.mp hj with rfl | mj
    · exact (irr _ n).elim
    · exact fresh _ mj n
    · exact (fresh _ mi (sym _ _ n)).symm
    · rw [old i mi,old j mj]
      exact hf i mi j mj n
  · rw [not_nonempty_iff_eq_empty.mp ne,empty_union]
    exact ⟨c,ok,fun _ _ => rfl⟩

/-- A simultaneous version of the usual Brooks ordering. In the remainder,
every nonempty subset avoiding the roots has an edge to its complement
in the remainder. At a root we can instead use any offered agreement. -/
theorem rooted (N : W → Finset W) (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (irr : ∀ x, x ∉ N x) (deg : ∀ x, (N x).card ≤ Fintype.card C)
    (A : Finset W) (root : R → W)
    (cut : ∀ S : Finset W, S.Nonempty → Disjoint S A →
      (∀ r, root r ∉ S) → ∃ x ∈ S, ∃ y ∈ N x, y ∉ S ∧ y ∉ A)
    (a b : R → D → V) (sparse : Sparse a b) (rhs : R → D → K)
    (paint : (V → K) → W → C) (ok : ∀ z, Proper N A (paint z))
    (offer : ∀ r d z, z (a r d) - z (b r d) = rhs r d →
      ¬ Set.InjOn (paint z) ↑(N (root r) ∩ A)) :
    ∃ f : W → C, Proper N univ f := by
  obtain ⟨z,hz⟩ := save a b sparse rhs paint (fun r => N (root r) ∩ A) offer
  refine (extend N sym irr A _ (ok z) ?_).imp fun _ h => h.1
  intro S ne dis
  by_cases hit : ∃ r, root r ∈ S
  · obtain ⟨r,m⟩ := hit
    exact ⟨_,m,Or.inr ⟨(card_le_card inter_subset_left).trans (deg _),hz _⟩⟩
  push Not at hit
  obtain ⟨x,m,y,n,out,na⟩ := cut S ne dis hit
  exact ⟨x,m,Or.inl (lt_of_lt_of_le (card_lt_card ⟨inter_subset_left,
    fun h => (mem_union.mp (mem_inter.mp (h n)).2).elim out na⟩) (deg x))⟩

/-- Brooks' two neighbors. The cut hypothesis follows from connectivity
after deleting the two starters, with x as the final vertex. -/
theorem brooksPair (N : W → Finset W) (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (irr : ∀ x, x ∉ N x) (deg : ∀ x, (N x).card ≤ Fintype.card C)
    (x p q : W) (hp : p ∈ N x) (hq : q ∈ N x) (pq : p ≠ q) (free : q ∉ N p)
    (cut : ∀ S : Finset W, S.Nonempty → Disjoint S {p,q} →
      x ∉ S → ∃ i ∈ S, ∃ j ∈ N i, j ∉ S ∧ j ∉ ({p,q} : Finset W)) :
    ∃ f : W → C, Proper N univ f := by
  classical
  have two : 1 < Fintype.card C := by
    have le := card_le_card (show ({p,q} : Finset W) ⊆ N x from insert_subset hp (singleton_subset_iff.mpr hq))
    have := le.trans (deg x)
    simp [pq] at this
    omega
  let := Fintype.one_lt_card_iff_nontrivial.mp two
  obtain ⟨c,d,_⟩ := exists_pair_ne C
  let paint := fun z : Bool → K => fun v : W =>
    if z (decide (v = q)) = 0 then c else d
  have sp : Sparse (fun (_ _ : Unit) => false) (fun _ _ => true) := by
    intro S h
    by_cases m : false ∈ S ∧ true ∈ S
    · have all : S = univ := by
        ext i
        cases i <;> simp [m.1,m.2]
      rw [all]
      decide
    · have emp : inside (fun (_ _ : Unit) => false) (fun _ _ => true) S = ∅ := by
        simp [inside,m]
      rw [emp]
      simpa using card_pos.mpr h
  refine rooted N sym irr deg {p,q} (fun _ : Unit => x)
    (fun s h d m => cut s h d (m ())) _ _ sp (fun _ _ => 0) paint ?_ ?_
  · intro z i hi j hj n
    simp at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact (irr _ n).elim
    · contradiction
    · exact (free (sym _ _ n)).elim
    · exact (irr _ n).elim
  · intro r d z e inj
    apply pq
    exact inj (mem_inter.mpr ⟨hp,by simp⟩) (mem_inter.mpr ⟨hq,by simp⟩) (by simp [paint,pq,sub_eq_zero.mp e])

#print axioms rooted
#print axioms brooksPair
end Spare
