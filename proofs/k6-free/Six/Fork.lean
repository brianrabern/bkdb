import Six.Compare

/-! # The colour constraints at a drop with disjoint retained pairs -/
open Finset Relation BK9.GallaiForest
namespace BK9.Six
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H S A B : Finset V} {p u v x : V} {k : V → ℕ}

/-- The three deleted lows are u-p-v. The two retained pairs A,B
and the departing high x all lie in H. -/
structure Fork (G : SimpleGraph V) [DecidableRel G.Adj] (S H : Finset V)
    (p u v x : V) (A B : Finset V) : Prop where
  crit : Crit G 3 S
  high : High G S x
  centre : anchors G S p = {u,v,x}
  left : anchors G S u = insert p A
  right : anchors G S v = insert p B
  pu : G.Adj p u
  pv : G.Adj p v
  uv : u ≠ v
  rest : H = ((S.erase p).erase u).erase v
  xH : x ∈ H
  aH : A ⊆ H
  bH : B ⊆ H
  xa : x ∉ A
  xb : x ∉ B
  sizeA : A.card = 2
  sizeB : B.card = 2
  dis : Disjoint A B

def Proper (G : SimpleGraph V) (H : Finset V) (k : V → ℕ) : Prop :=
  (∀ z ∈ H, k z < 3) ∧ ∀ z ∈ H, ∀ w ∈ H, G.Adj z w → k z ≠ k w

omit [DecidableRel G.Adj] in
theorem Proper.add (h : Proper G H k) (z : V) {m : ℕ} (l : m < 3)
    (miss : ∀ i ∈ H, G.Adj z i → k i ≠ m) :
    Proper G (insert z H) (Function.update k z m) := by
  constructor
  · intro i hi
    by_cases n : i = z
    · subst i; simpa using l
    rw [Function.update_of_ne n]
    exact h.1 _ ((mem_insert.mp hi).resolve_left n)
  intro i hi j hj e
  by_cases n : i = z
  · subst i
    rw [Function.update_self,Function.update_of_ne e.ne.symm]
    exact (miss j ((mem_insert.mp hj).resolve_left e.ne.symm) e).symm
  rw [Function.update_of_ne n]
  have ih := (mem_insert.mp hi).resolve_left n
  by_cases m' : j = z
  · subst j
    rw [Function.update_self]
    exact miss _ ih e.symm
  rw [Function.update_of_ne m']
  exact h.2 _ ih _ ((mem_insert.mp hj).resolve_left m') e

namespace Fork
variable (g : Fork G S H p u v x A B)
include g

theorem outside : H ⊆ S ∧ p ∉ H ∧ u ∉ H ∧ v ∉ H := by
  rw [g.rest]
  exact ⟨(erase_subset ..).trans ((erase_subset ..).trans (erase_subset ..)),
    fun h => (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl,
    fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl,notMem_erase v _⟩

theorem parts : S = insert p (insert u (insert v H)) := by
  have us : u ∈ S := (mem_anchors.mp (show u ∈ anchors G S p by rw [g.centre]; simp)).1
  have vs : v ∈ S := (mem_anchors.mp (show v ∈ anchors G S p by rw [g.centre]; simp)).1
  have ps : p ∈ S := (mem_anchors.mp (show p ∈ anchors G S u by rw [g.left]; simp)).1
  rw [g.rest,insert_erase (mem_erase.mpr ⟨g.uv.symm,mem_erase.mpr ⟨g.pv.ne.symm,vs⟩⟩),
    insert_erase (mem_erase.mpr ⟨g.pu.ne.symm,us⟩),insert_erase ps]

theorem paintable : ∃ k, Proper G H k := by
  have ps : p ∈ S := (mem_anchors.mp (show p ∈ anchors G S u by rw [g.left]; simp)).1
  exact (g.crit.2 p ps).mono (by rw [g.rest]; exact (erase_subset ..).trans (erase_subset ..))

theorem blocked (h : Proper G H k) {m n r : ℕ}
    (lm : m < 3) (ln : n < 3) (lr : r < 3)
    (a : m ∉ A.image k) (b : n ∉ B.image k)
    (rm : m ≠ r) (rn : n ≠ r) (rx : k x ≠ r) : False := by
  obtain ⟨s,ph,uh,vh⟩ := g.outside
  have one := h.add v ln (by
    intro i hi e
    have j : i ∈ anchors G S v := mem_anchors.mpr ⟨s hi,e⟩
    rw [g.right] at j
    exact fun z => b (mem_image.mpr ⟨i,(mem_insert.mp j).resolve_left (fun t => ph (t ▸ hi)),z⟩))
  have two := one.add u lm (by
    intro i hi e
    have ih : i ∈ H := (mem_insert.mp hi).resolve_left (by
      rintro rfl
      have j : i ∈ anchors G S u := mem_anchors.mpr
        ⟨(mem_anchors.mp (show i ∈ anchors G S p by rw [g.centre]; simp)).1,e⟩
      rw [g.left] at j
      exact vh (g.aH ((mem_insert.mp j).resolve_left g.pv.ne.symm)))
    have j : i ∈ anchors G S u := mem_anchors.mpr ⟨s ih,e⟩
    rw [g.left] at j
    rw [Function.update_of_ne (show i ≠ v from fun t => vh (t ▸ ih))]
    exact fun z => a (mem_image.mpr ⟨i,(mem_insert.mp j).resolve_left (fun t => ph (t ▸ ih)),z⟩))
  have three := two.add p lr (by
    intro i hi e
    have j : i ∈ anchors G S p :=
      mem_anchors.mpr ⟨by rw [g.parts]; exact mem_insert_of_mem hi,e⟩
    rw [g.centre,mem_insert,mem_insert,mem_singleton] at j
    have xu : x ≠ u := fun t => uh (t ▸ g.xH)
    have xv : x ≠ v := fun t => vh (t ▸ g.xH)
    rcases j with rfl|rfl|rfl
    · simpa using rm
    · simpa [g.uv.symm] using rn
    simpa [xu,xv] using rx)
  apply g.crit.1
  rw [g.parts]
  exact ⟨_,three⟩

theorem rainbow (h : Proper G H k) {m n : ℕ} (lm : m < 3) (ln : n < 3)
    (a : m ∉ A.image k) (b : n ∉ B.image k) :
    m ≠ n ∧ k x ≠ m ∧ k x ≠ n := by
  have r0 := g.blocked h lm ln (show 0 < 3 by decide) a b
  have r1 := g.blocked h lm ln (show 1 < 3 by decide) a b
  have r2 := g.blocked h lm ln (show 2 < 3 by decide) a b
  have l := h.1 _ g.xH
  grind only

theorem pattern (h : Proper G H k) :
    ∃ m n, m ≠ n ∧ k x ≠ m ∧ k x ≠ n ∧
      A.image k = {k x,m} ∧ B.image k = {k x,n} := by
  have a : (A.image k).card ≤ 2 := card_image_le.trans g.sizeA.le
  have b : (B.image k).card ≤ 2 := card_image_le.trans g.sizeB.le
  obtain ⟨m,lm,ma⟩ := exists_mem_notMem_of_card_lt_card
    (show (A.image k).card < (range 3).card by rw [card_range]; omega)
  obtain ⟨n,ln,nb⟩ := exists_mem_notMem_of_card_lt_card
    (show (B.image k).card < (range 3).card by rw [card_range]; omega)
  have i := mem_range.mp lm
  have j := mem_range.mp ln
  obtain ⟨mn,xm,xn⟩ := g.rainbow h i j ma nb
  refine ⟨n,m,mn.symm,xn,xm,?_,?_⟩
  · symm
    refine eq_of_subset_of_card_le (insert_subset ?_ (singleton_subset_iff.mpr ?_))
      (by rw [card_pair xn]; exact a)
    · by_contra z
      exact (g.rainbow h (h.1 _ g.xH) j z nb).2.1 rfl
    by_contra z
    exact (g.rainbow h j j z nb).1 rfl
  symm
  refine eq_of_subset_of_card_le (insert_subset ?_ (singleton_subset_iff.mpr ?_))
    (by rw [card_pair xm]; exact b)
  · by_contra z
    exact (g.rainbow h i (h.1 _ g.xH) ma z).2.2 rfl
  by_contra z
  exact (g.rainbow h i i ma z).1 rfl

end Fork

namespace Trace
variable [Fintype V] {J R C : Finset V} {i j : V}
  (r : Trace G J R C p) (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
  (b : Trace G J R C i) (a : Trace G J R C j)
include d f r b a

/-- Extract the five boundary vertices from three traces. The pairs
are defined by the final critical subsets of the neighbouring runs. -/
theorem fork (o : OddCycleOn G C) (c : Crit G 2 C)
    (e : G.Adj p i) (g : G.Adj p j) (n : i ≠ j)
    (dis : Disjoint (anchors G b.D b.t ∩ r.S) (anchors G a.D a.t ∩ r.S)) :
    ∃ x, Fork G r.S (((r.S.erase p).erase b.t).erase a.t) p b.t a.t x
      (anchors G b.D b.t ∩ r.S) (anchors G a.D a.t ∩ r.S) := by
  obtain ⟨x,T,_,cr,h,_,px,lp,_,_⟩ := r.drop
  obtain ⟨_,lb,eqb,ca,_,_⟩ := r.split d f b o e
  obtain ⟨_,la,eqa,cb,_,_⟩ := r.split d f a o g
  have pu := (b.twin.2.2 p r.root).mpr e
  have pv := (a.twin.2.2 p r.root).mpr g
  have ne := b.distinct a c n
  obtain ⟨us,ud⟩ := low_mem.mp lb
  obtain ⟨vs,vd⟩ := low_mem.mp la
  have ux : b.t ≠ x := by intro z; rw [z,h.2] at ud; contradiction
  have vx : a.t ≠ x := by intro z; rw [z,h.2] at vd; contradiction
  refine ⟨x,cr,h,?_,eqb,eqa,pu,pv,ne,rfl,?_,?_,?_,?_,?_,ca,cb,dis⟩
  · symm
    refine eq_of_subset_of_card_le (insert_subset (mem_anchors.mpr ⟨us,pu⟩)
      (insert_subset (mem_anchors.mpr ⟨vs,pv⟩) (singleton_subset_iff.mpr
        (mem_anchors.mpr ⟨h.1,px⟩)))) ?_
    rw [card_insert_of_notMem (by simp [ne,ux]),card_pair vx]
    exact (low_mem.mp lp).2.le
  · exact mem_erase.mpr ⟨vx.symm,mem_erase.mpr ⟨ux.symm,mem_erase.mpr ⟨px.ne.symm,h.1⟩⟩⟩
  · intro w hw
    obtain ⟨wd,bw⟩ := mem_anchors.mp (mem_inter.mp hw).1
    exact mem_erase.mpr ⟨fun z => no_common f pv pu.symm (z ▸ bw),mem_erase.mpr
      ⟨bw.ne.symm,mem_erase.mpr ⟨fun z => (b.external d bw).mp wd (z ▸ r.root),
        (mem_inter.mp hw).2⟩⟩⟩
  · intro w hw
    obtain ⟨wd,aw⟩ := mem_anchors.mp (mem_inter.mp hw).1
    exact mem_erase.mpr ⟨aw.ne.symm,mem_erase.mpr
      ⟨fun z => no_common f pu pv.symm (z ▸ aw),mem_erase.mpr
        ⟨fun z => (a.external d aw).mp wd (z ▸ r.root),(mem_inter.mp hw).2⟩⟩⟩
  · exact fun z => no_common f px pu.symm (mem_anchors.mp (mem_inter.mp z).1).2
  · exact fun z => no_common f px pv.symm (mem_anchors.mp (mem_inter.mp z).1).2

end Trace
end BK9.Six
