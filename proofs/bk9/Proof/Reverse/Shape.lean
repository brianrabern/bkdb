import Reverse.Paths

/-! The purely graph-theoretic specialisation of nested-013 needed below.
The high graph is a union of paths and triangles. Every triangle lacks
a common neighbour, even among vertices that are not removable. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L J : Finset V} {x y z p q : V}
  {a b c d : Board V}

structure Shape (G : SimpleGraph V) [DecidableRel G.Adj] (L E : Finset V) : Prop where
  degree : ∀ x ∈ E, degIn G E x ≤ 2
  cycles : ∀ S ⊆ E, S.Nonempty → (∀ x ∈ S, 2 ≤ degIn G S x) →
    ∃ Q ⊆ S, G.IsNClique 3 Q
  apart : ∀ Q ⊆ E, G.IsNClique 3 Q → ∀ x ∈ L, ¬ ∀ v ∈ Q, G.Adj x v

/-- Isolated as a proposition, not postulated as an axiom. -/
def Nested : Prop := ∀ (V : Type) [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (J L : Finset V),
    Kernel G J L → Shape G L (highs G L) → False

omit [DecidableEq V] [Fintype V] in
theorem Shape.restrict (a : Shape G J E) (l : L ⊆ J) : Shape G L E :=
  ⟨a.degree,a.cycles,fun Q s c x hx => a.apart Q s c x (l hx)⟩

omit [Fintype V] in
theorem Paths.shape (p : Paths G E) (J : Finset V) : Shape G J E := by
  refine ⟨p.1,?_,?_⟩
  · intro S s n l
    obtain ⟨x,hx,d⟩ := p.2 S s n
    have := l x hx
    omega
  intro Q s c
  exact False.elim (p.no_clique s c.card_eq.ge (fun _ ha _ hb => c.isClique ha hb))

theorem Menu.impossible (m : Menu G J y E) (n : Nested) (u : Shape G J E) : False := by
  rcases m with ⟨L,k,rfl⟩|⟨K,s,c,t,_,l⟩
  · exact n V G J L k (u.restrict k.sub)
  obtain ⟨Q,q,e⟩ := exists_subset_card_eq l
  have sub := q.trans t
  obtain ⟨x,xk,h⟩ := exists_mem_notMem_of_card_lt_card (s := Q) (t := K)
    (by rw [e,c.card_eq]; decide)
  exact u.apart Q q ⟨fun _ a _ b => c.isClique (sub a) (sub b),e⟩ x (s xk)
    (fun v hv => c.isClique xk (sub hv) (by grind))

theorem Top.no_charged (t : Top G a b) (g : Minimum G) (f : G.CliqueFree 7)
    (n : Nested) (r : x ∈ removable G b.H 3) : ¬ Charged G a x := by
  intro h
  obtain ⟨_,o,p,m,e,_⟩ := id h
  have al := t.reach.agree.groups
  have touch : Touch G b.X x := al.touch.mp ⟨p,m,e⟩
  have step := t.reach.ready.repoint g f r (.inr touch)
  have k : Top G a ⟨b.D,b.X,x⟩ :=
    ⟨⟨t.reach.step step,t.orig⟩,t.fresh,t.charge⟩
  obtain ⟨E,w⟩ := step.target.play g f (fun u => o (al.member.mpr u))
  have paths := w.paths k.toDisplaced g f Subset.rfl (fun _ hz => k.all_charged w g f h hz)
  exact w.opt.menu.impossible n (paths.shape _)

theorem Top.clean (t : Top G a b) (g : Minimum G) (f : G.CliqueFree 7) (n : Nested) :
    ∃ Q, Clean G b.X b.H Q :=
  t.toDisplaced.clean g f (fun _ r => t.no_charged g f n r)

def Origin (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (x : V) :=
  ∃ T ∈ tags G a.X a.U, x ∈ T ∧ ∃ S, Label G T S

structure Last (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) : Prop
    extends Top G a b where
  few : ∀ c, Top G a c → count (Origin G a) b.U ≤ count (Origin G a) c.U

theorem Ready.last (r : Ready G a) : ∃ b, Last G a b := by
  classical
  obtain ⟨v,h⟩ := r.top
  let S := univ.filter (Top G a)
  have p : v ∈ S := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨b,u,m⟩ := exists_min_image S (fun b => count (Origin G a) b.U) ⟨v,p⟩
  exact ⟨b,(mem_filter.mp u).2,fun c t => m c (mem_filter.mpr ⟨mem_univ _,t⟩)⟩

end BK9.Reverse
