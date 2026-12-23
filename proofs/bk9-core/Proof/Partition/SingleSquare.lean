import Partition.TransportStep

/-! # A353 v2 VII §2. Commuting the two exchanges, including all label records -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p q r s : Position V} {x y u v : V}

omit [Fintype V] in
theorem revise_commute {F : Book V} (xy : x ≠ y) (vu : v ≠ u)
    (sep : ∀ i R z, F i = some (R,z) → u ∈ R → y ∉ R) :
    revise (revise F x u) v y = revise (revise F v y) x u := by
  funext i
  cases lab : F i with
  | none => simp [revise,lab]
  | some t =>
    obtain ⟨R,z⟩ := t
    by_cases hit : u ∈ R
    · simp [revise,lab,hit,sep _ _ _ lab hit,xy.symm]
    by_cases mem : y ∈ R <;> simp [revise,lab,hit,mem,vu.symm]

omit [Fintype V] in
theorem exchange_commute (B : Finset V) (xy : x ≠ y) (vu : v ≠ u) :
    insert v (((insert x B).erase u).erase y) = (insert x (insert v (B.erase y))).erase u := by
  ext w
  simp only [mem_insert,mem_erase]
  grind

namespace Wide

theorem disjoint_labels (a : Wide G p q x u r) (b : Wide G p.flip q.flip y v s.flip)
    (m : Reverse.Minimum G) :
    ∀ i R z, q.left i = some (R,z) → u ∈ R → y ∉ R := by
  intro i R z lab ur yr
  have g := a.source.stable m
  have e := a.effect m
  have label := g.left.label _ _ _ lab
  have eq := g.primary.flip.opp_coincide m.degree_le e.own e.saves label.sub label.four ur
    (mem_anchors.mp e.hit).2
  exact (a.avoids b m).1 (eq ▸ yr)

theorem commute (a : Wide G p q x u r) (b : Wide G p.flip q.flip y v s.flip)
    (m : Reverse.Minimum G) : (r.flip.turn y v).flip = s.turn x u := by
  have a' : Wide G p.flip.flip q.flip.flip x u r.flip.flip := by simpa
  have xy : x ≠ y := (a.apart b m _ (by simp) _ (by simp)).1
  have vu : v ≠ u := (b.apart a' m _ (by simp) _ (by simp)).1
  have left := revise_commute xy vu (a.disjoint_labels b m)
  have right := revise_commute xy.symm vu.symm (b.disjoint_labels a' m)
  change revise (revise q.right y v) u x = revise (revise q.right u x) y v at right
  have target : s = (q.flip.turn y v).flip := by rw [← b.target_eq,Position.flip_flip]
  rw [a.target_eq,target]
  simp only [Position.turn_eq,Position.flip,image_image,Function.comp_def,Prod.swap_swap,
    image_id',Position.mk.injEq]
  exact ⟨exchange_commute q.B xy vu,(exchange_commute q.H xy.symm vu.symm).symm,left,
    right.symm,trivial⟩

theorem square (a : Wide G p q x u r) (b : Wide G p.flip q.flip y v s.flip)
    (m : Reverse.Minimum G) :
    (∀ j ∈ ({x,u} : Finset V), ∀ k ∈ ({y,v} : Finset V), j ≠ k ∧ ¬ G.Adj j k) ∧
    ∃ z, Wide G p s x u z ∧ Wide G p.flip r.flip y v z.flip := by
  have a' : Wide G p.flip.flip q.flip.flip x u r.flip.flip := by simpa
  refine ⟨a.apart b m,s.turn x u,by simpa using b.after a' m,?_⟩
  rw [← a.commute b m,Position.flip_flip]
  exact a.after b m

end Wide
end BK9.V3.Partition
