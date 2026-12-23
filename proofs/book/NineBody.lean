import NineTags

/-! # The four opposite the triangle is intrinsic to a representative -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {F : SimpleGraph V} [DecidableRel F.Adj]

open Relation LowTriangle

variable {t h : Sides V}

abbrev Kind (V : Type) := Finset V × Finset V

def OfKind (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V)
    (K : Holds V) (b : Bool) (h : Sides V) (x : V) (k : Kind V) : Prop :=
  ∃ s, ReflTransGen (P.Spin G r K b) h s ∧
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj), ∃ W y,
      P.Appears G r K b s J W k.1 x y ∧ k.2 = rest W k.1 x y

variable (m : Reverse.Minimum G) (sel : P.Selected G r K) {k l : Kind V}

theorem Appears.kind (i : P.Appears G r K b s J W T x y) (p : ReflTransGen (P.Spin G r K b) h s) :
    P.OfKind G r K b h x (T,rest W T x y) :=
  ⟨s,p,J,inferInstance,W,y,i,rfl⟩

theorem OfKind.rep (a : P.OfKind G r K b h x k) : P.Rep G r K b h x k.1 := by
  obtain ⟨s,p,J,dec,W,y,i,_⟩ := a
  exact i.rep p

namespace Appears
variable (i : P.Appears G r K b s J W T x y)
include i

theorem body : G.IsNClique 4 (rest W T x y) := by
  obtain ⟨size,c,_⟩ := i.d.low_four i.q.1.critical i.q.2.1
  exact ⟨fun _ hv _ hw ne => i.q.1.edges (c _ hv _ hw ne),size⟩

include m in
theorem pair : degIn G (rest W T x y) x = 2 := by
  classical
  have cap := capJ m i.few.1 i.q.1
  have eq : anchors G (rest W T x y) x = anchors J (rest W T x y) x := by
    ext v
    simp only [mem_anchors]
    exact and_congr_right fun hv => ⟨induced_of_slack m i.few.1 i.q.1 (by simp [i.q.2.2.2])
      i.d.hx (mem_sdiff.mp hv).1,fun e => i.q.1.edges e⟩
  unfold degIn
  rw [eq]
  exact (i.d.degrees i.q.1.critical (cap _ i.d.hx) (cap _ i.d.hy)).2.2.1

include m sel
theorem still (v) (hv : v ∈ rest W T x y) : ¬ (P.chosen G r).Potential G K b v := by
  have vs := i.q.1.sub (mem_sdiff.mp hv).1
  rcases (i.d.low_four i.q.1.critical i.q.2.1).2.2 _ hv with h | h
  · exact i.fixed m sel vs (i.q.1.edges h.1)
  exact i.swap.fixed m sel vs (i.q.1.edges h.1)

/-- A competing four contains two neighbours of the tip. An outside
vertex of that four would attach twice to the quiet witness. -/
theorem same_body (p : ReflTransGen (P.Spin G r K b) h s)
    (q : ReflTransGen (P.Spin G r K b) h t) (j : P.Appears G r K b t F U T x z) :
    rest U T x z = rest W T x y := by
  classical
  let D := rest U T x z
  have sub (v) (hv : v ∈ D) : v ∈ s b := by
    have no := j.still m sel _ hv
    exact (spin_fixed m sel no p).mpr ((spin_fixed m sel no q).mp (j.q.1.sub (mem_sdiff.mp hv).1))
  have hit (a) (ha : a ∈ anchors G D x) : a ∈ W := by
    obtain ⟨ad,e⟩ := mem_anchors.mp ha
    have hx := (i.d.tip_high i.q.1.critical (capJ m i.few.1 i.q.1)).1
    exact (mem_anchors.mp ((i.q.1.saturated (i.few.1.1.1.1 b).1 (m.degree_le _) i.d.hx
      hx.2.ge).2.2.1.ge (mem_anchors.mpr ⟨sub _ ad,e⟩))).1
  apply eq_of_subset_of_card_le _ (i.body.card_eq.le.trans j.body.card_eq.ge)
  intro v hv
  have vy : v ≠ y := fun e => j.still m sel _ hv (e.symm ▸ i.swap.pot m sel)
  have out := (mem_sdiff.mp hv).2
  simp at out
  refine mem_sdiff.mpr ⟨?_,by simp [vy,out]⟩
  by_contra vo
  obtain ⟨a,ha,c,hc,ne⟩ := one_lt_card.mp
    (show 1 < (anchors G D x).card from (j.pair m).ge)
  have av := j.body.isClique (mem_anchors.mp ha).1 hv (fun e => vo (e ▸ hit _ ha))
  have cv := j.body.isClique (mem_anchors.mp hc).1 hv (fun e => vo (e ▸ hit _ hc))
  obtain ⟨C,tree,vc,dis,_⟩ := quiet_boundary m i.few.1 i.q.1 i.q.2.2.2 _ (hit _ ha) _ (sub _ hv) av vo
  exact Finset.disjoint_left.mp dis ((mem_counted.mp tree).2.2 _ vc _
    (mem_erase.mpr ⟨ne.symm,i.q.1.sub (hit _ hc)⟩) cv.symm) (hit _ hc)

end Appears

include m sel

theorem OfKind.unique (a : P.OfKind G r K b h x k) (c : P.OfKind G r K b h x l) :
    k = l := by
  rcases k with ⟨T,D⟩
  rcases l with ⟨R,E⟩
  have eq : T = R := a.rep.unique m sel c.rep
  subst R
  obtain ⟨s,p,J,dec,W,y,i,eq⟩ := a
  obtain ⟨t,q,F,ins,U,z,j,eq'⟩ := c
  exact Prod.ext rfl (eq.trans ((i.same_body m sel p q j).symm.trans eq'.symm))

theorem first_kind (p : ReflTransGen (P.Spin G r K b) h s)
    (xs : x ∈ s b) (a : P.OfKind G r K b h x k) :
    ∃ v ∈ h b, P.OfKind G r K b h v k := by
  induction p generalizing x with
  | refl => exact ⟨x,xs,a⟩
  | @tail s t p step ih =>
    obtain ⟨J,dec,W,R,u,z,w,i,e,rfl⟩ := step
    by_cases eq : x = w
    · subst x
      obtain ⟨F,ins,U,L,y,j⟩ := i.enter m sel e
      have path := p.tail (show P.Spin G r K b s (exchange s b u w) from
        ⟨J,dec,W,R,u,z,w,i,e,rfl⟩)
      have ys := j.q.1.sub j.d.hy
      simp [exchange,j.d.ne.symm] at ys
      apply ih ys.2
      rw [a.unique m sel (j.kind path)]
      simpa only [LowTriangle.rest,insert_comm y w] using j.swap.kind path
    simp [exchange,eq] at xs
    exact ih xs.2 a

#print axioms first_kind
end ThreeEdges.Support.Policy
