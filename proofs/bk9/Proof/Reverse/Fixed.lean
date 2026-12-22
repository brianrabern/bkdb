import Reverse.Stable

/-! A moving mark has a unique fixed six-clique. If the release is
restricted, all members are cores and the omission has degree three. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J D Q R E P : Finset V} {x y z : V} {X Y Z : Finset (Finset V)}

def Fixed (G : SimpleGraph V) (Q : Finset V) (X : Finset (Finset V)) : Prop :=
  G.IsNClique 6 Q ∧ ∃ y ∈ core G Q, Q.erase y ∈ X

omit [Fintype V] [DecidableRel G.Adj] in
theorem Fixed.eq (a : Fixed G Q X) (b : Fixed G R X) (ov : Overlap G)
    (n : Nodes G D X) (h : Hit Q R) : Q = R := by
  obtain ⟨c,x,u,p⟩ := a
  obtain ⟨d,y,v,r⟩ := b
  have xq := core_sub _ _ u
  have yr := core_sub _ _ v
  have s := ov _ _ c d h
  have l := card_union_add_card_inter Q R
  rw [c.card_eq,d.card_eq] at l
  have le := card_le_card (union_subset_union (erase_subset x Q) (erase_subset y R))
  have t := card_union_add_card_inter (Q.erase x) (R.erase y)
  rw [(unique_minus c xq).card_eq,(unique_minus d yr).card_eq] at t
  have e := (n _ p).unique (n _ r) (fun dj => by
    rw [card_union_of_disjoint dj,(unique_minus c xq).card_eq,(unique_minus d yr).card_eq] at le
    omega)
  by_contra ne
  exact (ov.unique c xq).mpr u ⟨Q,R,c,d,ne,erase_subset ..,e ▸ erase_subset ..⟩

theorem Marked.fixed (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (ov : Overlap G) (f : G.CliqueFree 7) : Fixed G Q X :=
  ⟨a.whole.six,y,a.is_core s ov f,a.node⟩

theorem Fixed.detect (a : Fixed G Q X) (s : Stable G D X)
    (g : Minimum G) (f : G.CliqueFree 7) (c : G.IsNClique 6 R) (h : Hit Q R)
    (yr : y ∈ R) (hy : y ∈ removable G Dᶜ 3) :
    ∃ E Z, Marked G (insert y D) y X Q E Z := by
  have ov := g.overlap f
  obtain ⟨x,t,p⟩ := a.2
  have h' : Hit (Q.erase x) R := by
    intro dj
    have e := card_le_card (union_subset_union (erase_subset x Q) (Subset.refl R))
    rw [card_union_of_disjoint dj,(unique_minus a.1 (core_sub _ _ t)).card_eq,c.card_eq] at e
    have k := card_union_add_card_inter Q R
    rw [a.1.card_eq,c.card_eq] at k
    have := ov _ _ a.1 c h
    omega
  obtain ⟨W,E,Z,m,e⟩ := s.toBest.detect g f hy c yr p h'
  have eq : Q = W := by
    by_contra ne
    exact (ov.unique a.1 (core_sub _ _ t)).mpr t
      ⟨Q,W,a.1,m.whole.six,ne,erase_subset ..,e ▸ erase_subset ..⟩
  exact ⟨E,Z,eq ▸ m⟩

theorem Marked.pure (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (g : Minimum G) (f : G.CliqueFree 7) (hy : y ∈ removable G (J.erase y)ᶜ 3)
    (d : degIn G (J.erase y)ᶜ y = 3) : core G Q = Q := by
  have ov := g.overlap f
  have yc := a.is_core s ov f
  apply Subset.antisymm (core_sub ..)
  intro u hu
  refine in_core.mpr ⟨hu,fun R c h => ?_⟩
  by_contra no
  have nr : ¬ R ⊆ Q := by
    intro sr
    have e := eq_of_subset_of_card_le sr (by rw [c.card_eq,a.whole.six.card_eq])
    exact no (e ▸ hu)
  obtain ⟨v,vr,vq⟩ := not_subset.mp nr
  have yr := (in_core.mp yc).2 R c h
  have vj : v ∉ J := fun m => vq (a.whole.trace R c h (mem_inter.mpr ⟨vr,m⟩))
  have vH := mem_compl.mpr (show v ∉ J.erase y by simp [vj])
  have rem := low_propagates (s.split.1.not_three g) hy d.le vH
    (c.isClique yr vr (by rintro rfl; exact vq a.present))
  obtain ⟨_,_,m⟩ := (a.fixed s ov f).detect s g f c (fun e => h e.symm) vr rem
  exact vq m.present

theorem Marked.release (a : Marked G J y X Q E Z) (s : Stable G (J.erase y) X)
    (g : Minimum G) (f : G.CliqueFree 7) (hy : y ∈ removable G (J.erase y)ᶜ 3) :
    y ∈ E ∩ core G Q ∧ 2 ≤ (E ∩ core G Q).card ∧
    (E = Q ∨ degIn G (J.erase y)ᶜ y = 3) ∧
    ∀ v ∈ E ∩ core G Q, Stable G (J.erase v) (insert (Q.erase v) Z) := by
  have ov := g.overlap f
  refine ⟨mem_inter.mpr ⟨a.self,a.is_core s ov f⟩,?_,?_,fun v hv => (a.core_move s ov hv).2⟩
  · rcases a.alt with eq|h
    · rw [eq,inter_eq_right.mpr (core_sub ..)]
      exact le_trans (by decide : 2 ≤ 5) (ov.core_count f a.whole.six)
    have e := s.toBest.charge g hy (h y a.self)
    rw [a.pure s g f hy e,inter_eq_left.mpr a.sub]
    exact a.many
  exact a.alt.imp_right fun w => s.toBest.charge g hy (w y a.self)

end BK9.Reverse
