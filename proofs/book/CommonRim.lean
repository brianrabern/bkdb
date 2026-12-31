import ExteriorAlternative
import LowShore

/-! # Every rival witness keeps the erased set and its whole boundary -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool} {K : Holds V}
    {Y W D U S T R B : Finset V} {w i j z u : V}
    {J L : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel L.Adj]
    {o : P.Offer G r K s b w W}

structure Erasure (o : P.Offer G r K s b w W) (S D : Finset V) : Prop where
  here : S ⊆ (s b).erase o.high
  sub : D ⊆ S
  ne : D.Nonempty
  conn : ConnOn G D
  cap : ∀ z ∈ D, degIn G S z ≤ 4
  miss : ∀ i ∈ o.pool, ∀ z ∈ D, ¬G.Adj i z
  closed : ∀ y ∈ S \ D, ∀ z ∈ S \ D, (y,z) ∉ exitSet G s b W

structure ReturnOn (o : P.Offer G r K s b w W) (S : Finset V)
    (i : V) (J : SimpleGraph V) (T : Finset V) : Prop where
  spare : i ∈ o.pool
  wit : Witness G (o.afterSwap i b) J T
  sub : T ⊆ insert i S
  mem : i ∈ T

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (a : o.Erasure S D) (f : o.ReturnOn S i J T)

include f in
omit [DecidableRel J.Adj] in
theorem ReturnOn.rest : T.erase i ⊆ S :=
  fun _ h => (mem_insert.mp (f.sub (mem_of_mem_erase h))).resolve_left (mem_erase.mp h).1

include a in
omit [DecidableRel J.Adj] in
theorem Erasure.side : S ⊆ o.afterSwap j b := by
  intro v h
  simp [afterSwap,exchange,a.here h]

include m sel sink a f

/-- Otherwise deleting the spare leaves four neighbours connected
outside D, forcing an old exit. -/
theorem ReturnOn.touches : (D ∩ T).Nonempty := by
  by_contra no
  have sub : T.erase i ⊆ S \ D := fun v k =>
    mem_sdiff.mpr ⟨f.rest k,fun d => no ⟨v,mem_inter.mpr ⟨d,mem_of_mem_erase k⟩⟩⟩
  have four : 4 ≤ degIn G (T.erase i) i := by
    apply (f.wit.critical.min_degree f.mem).trans
    apply card_le_card
    intro z h
    obtain ⟨t,e⟩ := mem_anchors.mp h
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨e.ne.symm,t⟩,f.wit.edges e⟩
  have cn : ConnOn G (T.erase i) := by
    intro x k y l
    exact ReflTransGen.mono (fun _ _ e => ⟨f.wit.edges e.1,e.2⟩) _ _
      (f.wit.critical.two_connected.2 i f.mem x k y l)
  obtain ⟨y,h,z,k,_,ex⟩ := (o.sibling i f.spare).four_exit m sel sink le_rfl
    (f.rest.trans a.here) cn four
  exact a.closed _ (sub h) _ (sub k) ex

omit m sel sink in
theorem ReturnOn.full (d : z ∈ D) (t : z ∈ T) :
    degIn J T z = 4 ∧ anchors J T z = anchors G S z := by
  have inc : anchors J T z ⊆ anchors G S z := by
    intro y h
    obtain ⟨l,e⟩ := mem_anchors.mp h
    have g := f.wit.edges e
    exact mem_anchors.mpr ⟨(mem_insert.mp (f.sub l)).resolve_left
      (fun eq => a.miss i f.spare _ d (eq ▸ g.symm)),g⟩
  have lo := f.wit.critical.min_degree t
  have hi := a.cap _ d
  exact ⟨le_antisymm ((card_le_card inc).trans hi) lo,
    eq_of_subset_of_card_le inc (hi.trans lo)⟩

theorem ReturnOn.contains : D ⊆ T := by
  obtain ⟨x,h⟩ := f.touches m sel sink a
  obtain ⟨xd,xt⟩ := mem_inter.mp h
  intro v k
  have path := a.conn x xd v k
  clear k
  induction path with
  | refl => exact xt
  | @tail u l p e ih =>
    exact (mem_anchors.mp ((f.full a (Reach.mem p xd) ih).2.ge
      (mem_anchors.mpr ⟨a.sub e.2,e.1⟩))).1

theorem ReturnOn.rim (d : z ∈ D) (v : u ∈ S) (e : G.Adj z u) : u ∈ T ∧ J.Adj z u :=
  mem_anchors.mp ((f.full a d (f.contains m sel sink a d)).2.ge (mem_anchors.mpr ⟨v,e⟩))

theorem ReturnOn.connected : ConnOn J D := by
  intro x k y l
  have path := a.conn x k y l
  clear l
  induction path with
  | refl => exact .refl
  | tail p e ih => exact ih.tail ⟨(f.rim m sel sink a (Reach.mem p k) (a.sub e.2) e.1).2,e.2⟩

/- A fixed contact private to i cannot occur in any rival witness. -/
omit a [DecidableRel J.Adj] in
theorem ReturnOn.private_owner (hi : j ∈ o.pool) (zt : z ∈ T)
    (fix : z ∈ fixed G s b \ W) (e : G.Adj j z) : j = i := by
  by_contra n
  have off : j ∉ o.afterSwap i b := by
    simp only [afterSwap,exchange,↓reduceIte,mem_insert,mem_erase]
    exact fun h => (o.sibling j hi).away ((h.resolve_left n).2)
  obtain ⟨C,c,y⟩ := component_exists G (mem_sdiff.mp fix).1
  exact disjoint_left.mp ((o.sibling j hi).absent m sel sink c.sub c.conn y
    (mem_sdiff.mp fix).2 e (.single (o.choose_spare m sel f.spare)) off f.wit) y zt

#print axioms ReturnOn.rim
end ThreeEdges.Support.Policy.Offer
