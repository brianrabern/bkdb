import HoleOverlap

/-! # Extending a transversal, or three obstructions with private components -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

/-- The fixed component of z misses both other sets. -/
def PrivateMark (G : SimpleGraph V) (F D A B : Finset V) (z : V) : Prop :=
  z ∈ D ∧ ∀ C ⊆ F, ConnOn G C → z ∈ C → Disjoint C A ∧ Disjoint C B

/-- The two marks of D need not lie in different components from one another. -/
def PrivateTriple (G : SimpleGraph V) (F D A B : Finset V) : Prop :=
  ¬ Disjoint D A ∧ ¬ Disjoint D B ∧ A ≠ B ∧
  (∃ u v, u ≠ v ∧ PrivateMark G F D A B u ∧ PrivateMark G F D A B v) ∧
  (∃ a, PrivateMark G F A D B a) ∧ (∃ b, PrivateMark G F B D A b)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
include m sel sink
theorem private_of_holes (ta : ReflTransGen (P.Move G r K b) s t)
    (ub : ReflTransGen (P.Move G r K b) s u)
    (a : CoreAt G t b A) (c : CoreAt G u b B) (zd : z ∈ D)
    (ht : z ∈ P.holes G r K t b) (hu : z ∈ P.holes G r K u b) :
    PrivateMark G (fixed G s b) D A B z := by
  classical
  have sep {v E} (p : ReflTransGen (P.Move G r K b) s v)
      (e : CoreAt G v b E) (h : z ∈ P.holes G r K v b)
      (C) (fc : C ⊆ fixed G s b) (conn : ConnOn G C) (zc : z ∈ C) : Disjoint C E := by
    apply Finset.disjoint_left.mpr
    intro i ic ie
    exact Finset.disjoint_left.mp (component_clear m sel (sink_again sink p)
      (fc.trans (fixed_eq m sel sink p).ge) conn ic (e.seen ie)) zc h
  exact ⟨zd,fun _ fc conn zc => ⟨sep ta a ht _ fc conn zc,sep ub c hu _ fc conn zc⟩⟩

variable {q : V} {W : Finset V} (o : P.Offer G r K s b q W)
    (supp : W ∩ fixed G s b = D)
include o supp

/-- Any two revivals under distinct choices produce a private triple. -/
theorem Offer.triple (d : CoreAt G s b D) {i j : V}
    (hi : i ∈ o.pool) (hj : j ∈ o.pool) (ne : i ≠ j)
    (ha : ¬ Disjoint A (P.holes G r K s b)) (a : CoreAt G (o.afterSwap i) b A)
    (hb : ¬ Disjoint B (P.holes G r K s b)) (c : CoreAt G (o.afterSwap j) b B) :
    PrivateTriple G (fixed G s b) D A B := by
  classical
  have pi := ReflTransGen.single (o.choose_spare m sel hi)
  have pj := ReflTransGen.single (o.choose_spare m sel hj)
  obtain ⟨u,hu,v,hv,uv,both⟩ := o.common_losses m sel sink
  obtain ⟨y,ya,hy⟩ := not_disjoint_iff.mp ha
  obtain ⟨z,zb,hz⟩ := not_disjoint_iff.mp hb
  have noY := Finset.disjoint_left.mp (a.clear m sel (sink_again sink pi)) ya
  have noZ := Finset.disjoint_left.mp (c.clear m sel (sink_again sink pj)) zb
  have yj : y ∈ P.holes G r K (o.afterSwap j) b :=
    by_contra fun h => ne (o.one_filler m sel sink hi hj hy noY h)
  have zi : z ∈ P.holes G r K (o.afterSwap i) b :=
    by_contra fun h => ne (o.one_filler m sel sink hi hj hz h noZ)
  have da := (o.sibling i hi).revived_overlap m sel sink a ha
  have db := (o.sibling j hj).revived_overlap m sel sink c hb
  rw [supp] at da db
  have ab : A ≠ B := fun eq => Finset.disjoint_left.mp (c.clear m sel (sink_again sink pj))
    (eq ▸ ya) yj
  exact ⟨da,db,ab,⟨u,v,uv,
    private_of_holes m sel sink pi pj a c (supp.le hu) (both i hi).1 (both j hj).1,
    private_of_holes m sel sink pi pj a c (supp.le hv) (both i hi).2 (both j hj).2⟩,
    ⟨y,private_of_holes m sel sink .refl pj d c ya hy yj⟩,
    ⟨z,private_of_holes m sel sink .refl pi d a zb hz zi⟩⟩

/-- D can be inserted into an existing transversal by one swap
unless it heads a private triple with two earlier members. -/
theorem Offer.augment (d : CoreAt G s b D) {L : Finset (Finset V)}
    (cat : ∀ A ∈ L, P.InCatalogue G r K s b A)
    (hit : ∀ A ∈ L, ¬ Disjoint A (P.holes G r K s b))
    (free : ∀ A ∈ L, ∀ B ∈ L, ¬ PrivateTriple G (fixed G s b) D A B) :
    ∃ i ∈ o.pool, ∀ A ∈ insert D L, ¬ Disjoint A (P.holes G r K (o.afterSwap i) b) := by
  classical
  by_contra! no
  obtain ⟨u,hu,v,hv,uv,both⟩ := o.common_losses m sel sink
  have returns (i) (hi : i ∈ o.pool) : ∃ A ∈ L, CoreAt G (o.afterSwap i) b A := by
    obtain ⟨A,k,clear⟩ := no i hi
    have mem := (mem_insert.mp k).resolve_left (fun eq =>
      Finset.disjoint_left.mp clear (eq.symm ▸ supp.le hu) (both i hi).1)
    exact ⟨A,mem,(catalogue_iff m sel sink (.single (o.choose_spare m sel hi))
      (cat A mem)).mpr clear⟩
  have size := o.ready.size
  have many := o.size
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (show 1 < o.pool.card by omega)
  obtain ⟨A,ha,a⟩ := returns i hi
  obtain ⟨B,hb,c⟩ := returns j hj
  exact free _ ha _ hb (o.triple m sel sink supp d hi hj ne (hit _ ha) a (hit _ hb) c)

#print axioms Offer.augment
end ThreeEdges.Support.Policy
