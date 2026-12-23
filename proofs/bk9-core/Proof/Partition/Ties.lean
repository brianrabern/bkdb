import Partition.Substitution

/-! # A353 v2 VI §4. Two successive minima on the filled part of Y -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x y : V} {p q r s : Position V} {K : Finset V}

noncomputable def componentCount (G : SimpleGraph V) (q : Position V) : ℕ :=
  (counted G q.B).card + (counted G q.H).card

/-- A missing-edge eight is counted in both orientations of its tips.
Consequently its tie score is twice the number of actual displays. -/
noncomputable def together (G : SimpleGraph V) (q : Position V) :
    Finset (Finset V × V × V) := by
  classical
  exact univ.filter fun ⟨K,x,y⟩ => K.card = 6 ∧ Tips.Display G K x y ∧
    ((x ∈ q.B ∧ y ∈ q.B) ∨ (x ∈ q.H ∧ y ∈ q.H))

omit [DecidableRel G.Adj] in
@[simp] theorem mem_together :
    (K,x,y) ∈ together G q ↔ K.card = 6 ∧ Tips.Display G K x y ∧
      ((x ∈ q.B ∧ y ∈ q.B) ∨ (x ∈ q.H ∧ y ∈ q.H)) := by
  classical
  simp [together]

omit [DecidableRel G.Adj] in
@[simp] theorem together_flip (G : SimpleGraph V) (q : Position V) :
    together G q.flip = together G q := by
  ext ⟨K,u,v⟩
  rw [mem_together,mem_together,or_comm]
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
@[simp] theorem componentCount_flip (G : SimpleGraph V) (q : Position V) :
    componentCount G q.flip = componentCount G q := Nat.add_comm _ _

omit [Fintype V] [DecidableEq V] in
theorem Filled.flip {B H : Finset V} (f : Filled B H) : Filled H B :=
  fun v => (f v).symm

structure Tied (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Position V) : Prop
    extends Chosen G p q where
  filled : Filled q.B q.H
  least : ∀ r, ReflTransGen (Restricted G p) q r → Filled r.B r.H → componentCount G q ≤ componentCount G r
  few : ∀ r, ReflTransGen (Restricted G p) q r → Filled r.B r.H → componentCount G r = componentCount G q →
    (together G q).card ≤ (together G r).card

theorem Tied.flip (t : Tied G p q) : Tied G p.flip q.flip := by
  refine ⟨t.toChosen.flip,t.filled.flip,?_,?_⟩
  · intro r path fill
    have walk : ReflTransGen (Restricted G p) q r.flip := by simpa using restricted_flip path
    simpa using t.least _ walk fill.flip
  intro r path fill eq
  have walk : ReflTransGen (Restricted G p) q r.flip := by simpa using restricted_flip path
  simpa using t.few _ walk fill.flip (by simpa using eq)

theorem Tied.reached (t : Tied G p q) (path : ReflTransGen (Restricted G p) q r)
    (fill : Filled r.B r.H) (eq : componentCount G r = componentCount G q)
    (same : together G r = together G q) : Tied G p r := by
  refine ⟨t.toChosen.reached path,fill,?_,?_⟩
  · intro s up f
    rw [eq]
    exact t.least _ (path.trans up) f
  intro s up f n
  rw [same]
  exact t.few _ (path.trans up) f (n.trans eq)

theorem Chosen.tied (c : Chosen G p q) (fill : Filled q.B q.H) :
    ∃ r, ReflTransGen (Restricted G p) q r ∧ Tied G p r := by
  classical
  let _ := Fintype.ofFinite (Position V)
  let states := univ.filter fun r => ReflTransGen (Restricted G p) q r ∧ Filled r.B r.H
  obtain ⟨r,hr,least⟩ := exists_min_image states (componentCount G)
    ⟨q,mem_filter.mpr ⟨mem_univ _,.refl,fill⟩⟩
  let minima := states.filter fun s => componentCount G s = componentCount G r
  obtain ⟨s,hs,few⟩ := exists_min_image minima (fun s => (together G s).card)
    ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨mem,eq⟩ := mem_filter.mp hs
  obtain ⟨up,f⟩ := (mem_filter.mp mem).2
  refine ⟨s,up,c.reached up,f,?_,?_⟩
  · intro a path fa
    rw [eq]
    exact least _ (mem_filter.mpr ⟨mem_univ _,up.trans path,fa⟩)
  intro a path fa n
  exact few _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,up.trans path,fa⟩,n.trans eq⟩)

theorem tied_exists (m : Reverse.Minimum G) : ∃ p q, Tied G p q := by
  obtain ⟨p,q,c,f⟩ := filled_exists m
  obtain ⟨r,_,t⟩ := c.tied f
  exact ⟨p,r,t⟩

end BK9.V3.Partition
