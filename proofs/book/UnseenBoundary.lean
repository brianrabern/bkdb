import ImmediateReturn
import RivalPassage
import ProperFour

/-! # A common boundary for every row of a sink -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

/-- We can start with one support, all current supports, or any union. -/
def Base (G : SimpleGraph V) (X : Finset V) (H : V → Prop) :=
  ∀ v, H v → ∃ F A, Witness G X F A ∧ v ∈ A ∧ ∀ y ∈ A, H y

noncomputable def outside (X : Finset V) (H : V → Prop) : Finset V :=
  X.filter fun v => ¬ H v

noncomputable abbrev unseen (G : SimpleGraph V) (X : Finset V) :=
  outside X (Seen G X)

variable {H : V → Prop}

/-- C can be the entire outside or any union of its components. -/
structure Region (G : SimpleGraph V) (X : Finset V) (H : V → Prop) (C : Finset V) : Prop where
  sub : C ⊆ outside X H
  closed : ∀ z ∈ C, ∀ y ∈ outside X H, G.Adj z y → y ∈ C

/-- Keep only releases with a neighbour in C. An old release can
contribute to at most one component, even across different rows. -/
noncomputable def bank (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (C : Finset V) :=
  (s b \ fixed G s b).filter fun v => ∃ z ∈ C, G.Adj v z

variable {L : V → Finset V}

/-- Only the chosen support for each spare is drawn, together with the
chosen base. -/
def Ink (H : V → Prop) (L : V → Finset V) (Q : Finset V) (v : V) :=
  H v ∨ ∃ i ∈ Q, v ∈ L i

omit [Fintype V] [DecidableEq V] in
theorem Ink.mono (h : Ink H L Q v) (sub : Q ⊆ R) : Ink H L R v := by
  rcases h with a|⟨j,k,t⟩
  · exact .inl a
  exact .inr ⟨j,sub k,t⟩

/-- A new source must belong to two of the chosen returns which
disagree about an outside neighbour. The earlier return must belong to E.
An old one already has an
earlier witness, but must still meet the chosen return. -/
noncomputable def disputed (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (H : V → Prop) (C : Finset V) (L : V → Finset V) (E Q : Finset V) :=
  (bank G s b C).filter fun v =>
    ∃ i ∈ Q, v ∈ L i ∧ ∃ z ∈ C, G.Adj v z ∧ z ∈ L i ∧
      (H v ∨ ∃ j ∈ Q, j ∈ E ∧ v ∈ L j ∧ z ∉ L j)

noncomputable def settled (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (H : V → Prop) (C : Finset V) (L : V → Finset V) (E Q : Finset V) :=
  (disputed G s b H C L E Q).filter fun v => ∀ y ∈ s b, G.Adj v y → Ink H L Q y

theorem settled_mono {E : Finset V} (sub : Q ⊆ R) :
    settled G s b H C L E Q ⊆ settled G s b H C L E R := by
  intro v k
  obtain ⟨h,e⟩ := mem_filter.mp k
  obtain ⟨a,i,u,l,z,p,adj,t,g⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨a,i,sub u,l,z,p,adj,t,?_⟩,
    fun y b c => (e _ b c).mono sub⟩
  rcases g with old|⟨j,f,r⟩
  · exact .inl old
  exact .inr ⟨j,sub f,r⟩

omit [DecidableEq V] [Fintype V] in
theorem unseen_of_fresh (k : z ∈ s b) (no : ¬ Ink H L Q z) : z ∈ outside (s b) H :=
  mem_filter.mpr ⟨k,fun h => no (.inl h)⟩

/-- A release already in a witness can miss at most one vertex
available at that position. -/
theorem only_missing (m : Reverse.Minimum G) (cur : (P.chosen G r).current K t)
    (j : Witness G (t b) J T) (k : v ∈ T) (rel : v ∉ fixed G t b)
    (zt : z ∈ t b) (zn : z ∉ T) (vz : G.Adj v z)
    (yt : y ∈ t b) (yn : y ∉ T) (vy : G.Adj v y) : z = y := by
  by_contra d
  have inc : insert z (insert y (anchors G T v)) ⊆ anchors G (t b) v :=
    insert_subset (mem_anchors.mpr ⟨zt,vz⟩) (insert_subset (mem_anchors.mpr ⟨yt,vy⟩)
      (filter_subset_filter _ j.sub))
  have r : Release G (t b) v := by_contra fun n => rel (mem_filter.mpr ⟨j.sub k,n⟩)
  have big := (card_le_card inc).trans ((cur.1.1.1 b).1.opposite (m.degree_le _) r.1 r.2).1.le
  rw [card_insert_of_notMem (by simp [d,mem_anchors,zn]),
    card_insert_of_notMem (by simp [mem_anchors,yn])] at big
  have := j.lower k
  unfold degIn at *
  omega

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
include m sel sink

/-- If a drawn vertex sees a new vertex in a later witness, both
positions contain that new vertex. Fixed vertices keep such neighbours. -/
theorem last_neighbour
    (d : ∃ u, ReflTransGen (P.Move G r K b) s u ∧ (P.chosen G r).current K u ∧
      outside (s b) H ⊆ u b ∧ ∃ F A, Witness G (u b) F A ∧ v ∈ A ∧
      ∀ y ∈ A, Ink H L Q y)
    (p : ReflTransGen (P.Move G r K b) s t) (now : (P.chosen G r).current K t)
    (j : Witness G (t b) J T) (k : v ∈ T) (l : z ∈ T) (zs : z ∈ s b)
    (off : ¬ Ink H L Q z) (e : G.Adj v z) :
    v ∉ fixed G s b ∧ ∀ y ∈ s b, ¬ Ink H L Q y → G.Adj v y → z = y := by
  obtain ⟨u,path,c,keep,F,A,f,a,sub⟩ := d
  have outside (y) (no : ¬ Ink H L Q y) : y ∉ A :=
    fun h => no (sub y h)
  have zu := keep (unseen_of_fresh zs off)
  have n : v ∉ fixed G s b := fun vf => outside z off (fixed_keeps m sel now c ((sink _ p).trans path)
    j f k a ((fixed_eq m sel sink path).ge vf) zu (.inl l) e)
  refine ⟨n,?_⟩
  intro y ys no adj
  exact only_missing m c f a (fun h => n ((fixed_eq m sel sink path).le h)) zu (outside z off) e (keep (unseen_of_fresh ys no))
    (outside y no) adj

#print axioms last_neighbour
end ThreeEdges.Support.Policy
