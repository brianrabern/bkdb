import InactiveProjection

/-! XII §2. Whole eights are impossible even with one new edge.
The contact argument follows Static.OneProjection, allowing low endpoints. -/
namespace BK9.V3.Inactive
open Finset SimpleGraph Static
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
variable {S U X Q : Finset V} {P : Finset (Finset V)} {T : V → Finset V} {q a b v u : V}

theorem Data.end_cost (m : Data G S P U T) (h : Q ∈ P) (hu : u ∈ Q) (hv : v ∈ Q)
    (ne : u ≠ v) (miss : ¬G.Adj u v) (out : u ∉ labels U T)
    (z : incoming G S P U u = 0) : cost G S P U T u = 2 := by
  have no : u ∉ active G S U := fun k => miss (m.star _ h _ hu k _ hv ne)
  simp [cost,no,out,z]

namespace Project
variable {x y : V} [DecidableRel H.Adj] (p : Project G S P U T q x y H X)
include p

theorem intact [Finite V] (hq : Q ∈ eights P) (qx : Q ⊆ X) : CliqueOn G Q := by
  obtain ⟨h,f⟩ := mem_filter.mp hq
  have two (a) (ha : a ∈ Q) (b) (hb : b ∈ Q) (ne : a ≠ b) (k : ¬G.Adj a b) :=
    p.end_cost h ha hb ne k (disjoint_left.mp (p.eight_off _ h f) ha) (p.zero _ h f _ ha _ hb ne k)
  intro a ha b hb ne
  by_contra no
  have le := sum_le_sum_of_subset (f := cost G S P U T)
    (show ({a,b} : Finset V) ⊆ X from insert_subset (qx ha) (singleton_subset_iff.mpr (qx hb)))
  rw [sum_pair ne,two _ ha _ hb ne no,two _ hb _ ha ne.symm (fun e => no e.symm)] at le
  have := p.cheap
  unfold total at this
  omega

theorem contact_bound (hq : Q ∈ eights P) (qx : Q ⊆ X) (hv : v ∈ X) (out : v ∉ Q) :
    degIn H Q v ≤ 2 ∧ (2 ≤ degIn H Q v → (v = x ∧ y ∈ Q) ∨ (v = y ∧ x ∈ Q)) := by
  have old := p.single _ (mem_filter.mp hq).1 (mem_filter.mp hq).2 v
    (mem_sdiff.mpr ⟨p.xs.1 hv,out⟩)
  have extra (u) (hu : u ∈ anchors H Q v) (no : u ∉ anchors G Q v) :
      (v = x ∧ u = y) ∨ (v = y ∧ u = x) := by
    obtain ⟨uq,e⟩ := mem_anchors.mp hu
    exact p.new_edge hv (qx uq) e (fun k => no (mem_anchors.mpr ⟨uq,k⟩))
  by_cases sub : anchors H Q v ⊆ anchors G Q v
  · have le : degIn H Q v ≤ 1 := (card_le_card sub).trans old
    exact ⟨by omega,fun _ => by omega⟩
  obtain ⟨a,ha,no⟩ := not_subset.mp sub
  have alt := extra a ha no
  have ne := p.ne
  have cover : anchors H Q v ⊆ insert a (anchors G Q v) := by
    intro b hb
    by_cases yes : b ∈ anchors G Q v
    · exact mem_insert_of_mem yes
    · have := extra b hb yes
      exact mem_insert.mpr (.inl (by grind))
  have le := (card_le_card cover).trans (card_insert_le ..)
  refine ⟨le.trans (Nat.add_le_add_right old _),?_⟩
  intro _
  have := (mem_anchors.mp ha).1
  grind

theorem no_whole [Finite V] (hq : Q ∈ eights P) : ¬ Q ⊆ X := by
  intro qx
  obtain ⟨qp,four⟩ := mem_filter.mp hq
  have cl : CliqueOn H Q := fun u hu v hv ne =>
    no_removed p.bounds.2.2.1 (qx hu) (qx hv) (p.intact hq qx _ hu _ hv ne)
  have nf : X.card ≠ 5 := by
    intro size
    obtain ⟨v,hv,out⟩ := (ssubset_iff_of_subset qx).mp
      (ssubset_of_subset_of_ne qx (by intro eq; rw [eq] at four;omega))
    have sub : Q ⊆ anchors H Q v := fun u hu =>
      mem_anchors.mpr ⟨hu,p.crit.five_clique size _ hv _ (qx hu) (fun eq => out (eq.symm ▸ hu))⟩
    have le := (card_le_card sub).trans (p.contact_bound hq qx hv out).1
    omega
  rcases p.bounds.1.zero_contacts qx cl four (show budget H X = 0 from sum_eq_zero fun v hv => Nat.sub_eq_zero_of_le (p.maximum v hv)) nf with ⟨v,hv,out,_,hi⟩ |
      ⟨u,v,ne,⟨hu,uo,_,a⟩,⟨hv,vo,_,b⟩,_⟩
  · have := (p.contact_bound hq qx hv out).1
    omega
  · have := (p.contact_bound hq qx hu uo).2 a
    have := (p.contact_bound hq qx hv vo).2 b
    grind



end Project
end BK9.V3.Inactive
