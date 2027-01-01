import CleanClass

/-! # A finite obstruction on the exchanged names -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {u : Sides V} {n : ℕ}

/-- An arc is labelled by the core authorizing an exchange.
Every occurrence requires x, and excludes y. The two contacts
witnessing the first requirement are independent of the position. -/
def ArcCore (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (x y : V) (D : Finset V) : Prop :=
  G.Adj x y ∧ P.InCatalogue G r K s b D ∧
  (∃ n, P.Recorded G r K s b D n ∧ 4 ≤ n) ∧
  (∃ Z ⊆ D, 2 ≤ Z.card ∧
    ∀ t, ReflTransGen (P.Move G r K b) s t → x ∉ t b → Z ⊆ P.holes G r K t b) ∧
  (∀ t, ReflTransGen (P.Move G r K b) s t → CoreAt G t b D → y ∉ t b) ∧
  ∃ t, ReflTransGen (P.Move G r K b) s t ∧ CoreAt G t b D ∧
    ∃ W, ∃ o : P.Offer G r K t b y W, o.high = x ∧ W ∩ fixed G t b = D ∧
      P.Clean G r K b t (o.afterSwap y)

/-- All possible incoming names in the terminal class of t. -/
def Incoming (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (b : Bool) (t : Sides V) (i : V) : Prop :=
  ∃ u, ReflTransGen (P.Clean G r K b) t u ∧
    ∃ W, ∃ o : P.Offer G r K u b i W, P.Clean G r K b u (o.afterSwap i)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
include m sel sink

theorem ArcCore.requires (a : P.ArcCore G r K s b x y D)
    (p : ReflTransGen (P.Move G r K b) s t) (c : CoreAt G t b D) : x ∈ t b := by
  obtain ⟨Z,h,n,k⟩ := a.2.2.2.1
  obtain ⟨v,l⟩ := card_pos.mp (show 0 < Z.card by omega)
  exact by_contra fun no => Finset.disjoint_left.mp (c.clear m sel (sink_again sink p))
    (h l) (k _ p no l)

theorem ArcCore.opposed (a : P.ArcCore G r K s b x y D)
    (c : P.ArcCore G r K s b y z A) : P.Opposed G r K s b D A y :=
  fun _ p => ⟨a.2.2.2.2.1 _ p,c.requires m sel sink p⟩

/-- Follow an incoming name until it leaves again. -/
theorem Incoming.next (p : ReflTransGen (P.Move G r K b) s t)
    (term : Sink (P.Clean G r K b) t) (h : P.Incoming G r K b t i) :
    ∃ j, P.Incoming G r K b t j ∧ ∃ D, P.ArcCore G r K s b i j D := by
  obtain ⟨u,path,W,o,step⟩ := h
  have k := path.tail step
  have home := (term _ k).trans path
  obtain ⟨l,v,walk,a,j,T,c,d,eq,hi⟩ := clean_loss home
    (show i ∈ o.afterSwap i b by simp [Offer.afterSwap,exchange]) o.away
  subst v
  have reach := k.trans walk
  have pu := p.trans (clean_path path)
  have pl := p.trans (clean_path reach)
  have su := sink_again sink pu
  have sl := sink_again sink pl
  have back := (term _ (reach.tail a)).trans reach
  obtain ⟨n,rn,big⟩ := c.recurrent m sel sl d back
  have dep := (c.move_data m sel).1
  rw [hi] at dep
  obtain ⟨Z,sub,num,force⟩ := o.later_departure m sel su
    (clean_path ((ReflTransGen.single step).trans walk)) dep
  refine ⟨j,⟨l,reach,T,c,a⟩,_,(mem_anchors.mp dep.hit).2,⟨l,pl,d⟩,
    ⟨n,rn.before pl,big⟩,⟨Z,sub,num,fun v q => force v ((sink _ pu).trans q)⟩,
    fun _ q => c.away_when_live m sel sl ((sink _ pl).trans q) rfl,
    l,pl,d,T,c,hi,rfl,a⟩

/-- If every position admits an offer on a live core, some nonempty
finite set of vertices has a certified outgoing arc at every vertex. -/
theorem spare_cycle
    (supply : ∀ t, ReflTransGen (P.Move G r K b) s t →
      ∃ i W, Nonempty (P.Offer G r K t b i W) ∧ CoreAt G t b (W ∩ fixed G t b)) :
    ∃ Q : Finset V, Q.Nonempty ∧
      ∀ i ∈ Q, ∃ j ∈ Q, ∃ D, P.ArcCore G r K s b i j D := by
  classical
  obtain ⟨t,h,term⟩ := terminal_exists (P.Clean G r K b) s
  have p := clean_path h
  obtain ⟨i,W,⟨o⟩,d⟩ := supply t p
  obtain ⟨j,l,step⟩ := o.choose_clean m sel (sink_again sink p) d
  refine ⟨univ.filter (P.Incoming G r K b t),
    ⟨j,mem_filter.mpr ⟨mem_univ _,t,.refl,W,o.sibling j l,step⟩⟩,?_⟩
  intro x k
  obtain ⟨y,a,c⟩ := Incoming.next m sel sink p term (mem_filter.mp k).2
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,a⟩,c⟩

#print axioms ArcCore.opposed
#print axioms spare_cycle
end ThreeEdges.Support.Policy
