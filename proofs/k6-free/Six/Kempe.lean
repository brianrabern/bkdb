import Six.Fork

/-! # Five forced two-colour connections after deleting the three lows -/
open Finset Relation BK9.GallaiForest
namespace BK9.Six
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {H S A B : Finset V} {p u v x a b c d : V} {k : V → ℕ}

def Link (G : SimpleGraph V) (H : Finset V) (k : V → ℕ) (s t : V) (m n : ℕ) :=
  Reach G (H.filter fun z => k z = m ∨ k z = n) s t

omit [DecidableEq V] in
/-- Swap just the component of s. -/
theorem Proper.switch (h : Proper G H k) {s : V} (hs : s ∈ H) {n : ℕ} (ln : n < 3) :
    ∃ l, Proper G H l ∧ l s = n ∧
      (∀ z, ¬ Link G H k s z (k s) n → l z = k z) ∧
      ∀ z, k z ≠ k s → k z ≠ n → l z = k z := by
  classical
  let R := fun z => Link G H k s z (k s) n
  let σ := Equiv.swap (k s) n
  let l := fun z => if R z then σ (k z) else k z
  have fixed : ∀ z, k z ≠ k s → k z ≠ n → l z = k z := by
    intro z i j
    simp [l,σ,Equiv.swap_apply_def,i,j]
  have step : ∀ i ∈ H, ∀ j ∈ H, G.Adj i j → R i → l i ≠ l j := by
    intro i hi j hj e ri
    have eq : l j = σ (k j) := by
      by_cases t : k j = k s ∨ k j = n
      · have rj : R j := ReflTransGen.tail ri ⟨e,mem_filter.mpr ⟨hj,t⟩⟩
        exact ite_eq_left rj
      push Not at t
      rw [fixed j t.1 t.2]
      simp [σ,Equiv.swap_apply_def,t.1,t.2]
    rw [eq,show l i = σ (k i) from ite_eq_left ri]
    exact σ.injective.ne (h.2 _ hi _ hj e)
  refine ⟨l,⟨?_,?_⟩,?_,fun _ m => ite_eq_right m,fixed⟩
  · intro i hi
    have := h.1 _ hi
    have := h.1 _ hs
    unfold l σ
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  · intro i hi j hj e
    by_cases m : R i
    · exact step i hi j hj e m
    by_cases t : R j
    · exact (step j hj i hi e.symm t).symm
    simpa only [l,ite_eq_right m,ite_eq_right t] using h.2 i hi j hj e
  have rs : R s := ReflTransGen.refl
  simp [l,rs,σ]

variable [DecidableRel G.Adj]
namespace Fork
variable (g : Fork G S H p u v x A B)
include g

theorem order_pairs (h : Proper G H k) :
    ∃ a b c d, A = {a,b} ∧ B = {c,d} ∧ k a = k x ∧ k c = k x ∧
      k b ≠ k x ∧ k d ≠ k x ∧ k b ≠ k d := by
  have orient : ∀ P : Finset V, P.card = 2 → ∀ m, k x ≠ m → P.image k = {k x,m} →
      ∃ s t, P = {s,t} ∧ k s = k x ∧ k t = m := by
    intro P size m n eq
    obtain ⟨s,hs,i⟩ := mem_image.mp (show k x ∈ P.image k by rw [eq]; simp)
    obtain ⟨t,ht,j⟩ := mem_image.mp (show m ∈ P.image k by rw [eq]; simp)
    have st : s ≠ t := by intro z; exact n (i.symm.trans ((congrArg k z).trans j))
    exact ⟨s,t,(eq_of_subset_of_card_le (insert_subset hs (singleton_subset_iff.mpr ht))
      (by rw [card_pair st,size])).symm,i,j⟩
  obtain ⟨m,n,mn,xm,xn,i,j⟩ := g.pattern h
  obtain ⟨a,b,l,ka,kb⟩ := orient A g.sizeA m xm i
  obtain ⟨c,d,r,kc,kd⟩ := orient B g.sizeB n xn j
  exact ⟨a,b,c,d,l,r,ka,kc,by rw [kb]; exact xm.symm,by rw [kd]; exact xn.symm,
    by rwa [kb,kd]⟩

/-- Around x,a,b,d,c,x the colours are X,X,Y,Z,X. The links can
intersect. In particular this does not assert a simple cycle. -/
theorem chains (h : Proper G H k) :
    ∃ a b c d, A = {a,b} ∧ B = {c,d} ∧ k a = k x ∧ k c = k x ∧
      k b ≠ k x ∧ k d ≠ k x ∧ k b ≠ k d ∧
      Link G H k x a (k x) (k d) ∧ Link G H k a b (k a) (k b) ∧
      Link G H k b d (k b) (k d) ∧ Link G H k c d (k c) (k d) ∧
      Link G H k x c (k x) (k b) := by
  obtain ⟨a,b,c,d,rfl,rfl,ka,kc,bx,dx,bd⟩ := g.order_pairs h
  have ha : a ∈ H := g.aH (by simp)
  have hb : b ∈ H := g.aH (by simp)
  have hc : c ∈ H := g.bH (by simp)
  have hd : d ∈ H := g.bH (by simp)
  have rule : ∀ l, Proper G H l → l a ≠ l b ∧ l c ≠ l d ∧
      (l a = l x ∨ l b = l x) ∧ (l c = l x ∨ l d = l x) ∧
      (l b = l d → l b = l x) := by
    intro l hl
    obtain ⟨m,n,mn,xm,xn,i,j⟩ := g.pattern hl
    have eq : ∀ r s t : ℕ, l x ≠ t → ({r,s} : Finset ℕ) = {l x,t} →
        (r = l x ∧ s = t) ∨ (r = t ∧ s = l x) := by
      intro r s t ne e
      have h1 : l x ∈ ({r,s} : Finset ℕ) := by rw [e]; simp
      have h2 : t ∈ ({r,s} : Finset ℕ) := by rw [e]; simp
      simp only [mem_insert,mem_singleton] at h1 h2
      grind only
    simp only [image_insert,image_singleton] at i j
    have := eq _ _ _ xm i
    have := eq _ _ _ xn j
    grind only
  refine ⟨a,b,c,d,rfl,rfl,ka,kc,bx,dx,bd,?_,?_,?_,?_,?_⟩
  · by_contra no
    obtain ⟨l,hl,z,fix,other⟩ := h.switch g.xH (h.1 _ hd)
    have := (rule l hl).2.2.1
    rw [fix a no,other b bx bd,z,ka] at this
    exact this.elim dx.symm bd
  · by_contra no
    obtain ⟨l,hl,z,fix,_⟩ := h.switch ha (h.1 _ hb)
    exact (rule l hl).1 (z.trans (fix b no).symm)
  · by_contra no
    obtain ⟨l,hl,z,fix,other⟩ := h.switch hb (h.1 _ hd)
    have := (rule l hl).2.2.2.2 (z.trans (fix d no).symm)
    rw [z,other x bx.symm dx.symm] at this
    exact dx this
  · by_contra no
    obtain ⟨l,hl,z,fix,_⟩ := h.switch hc (h.1 _ hd)
    exact (rule l hl).2.1 (z.trans (fix d no).symm)
  by_contra no
  obtain ⟨l,hl,z,fix,other⟩ := h.switch g.xH (h.1 _ hb)
  have := (rule l hl).2.2.2.1
  rw [fix c no,other d dx bd.symm,z,kc] at this
  exact this.elim bx.symm bd.symm

end Fork
end BK9.Six
