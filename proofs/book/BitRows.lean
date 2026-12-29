import BitLoad

/-! # What remains to be done after fixing one bit

Each row of a blocked piece reads the very same set of colours,
without repetitions. Hence the number of first bits set is constant.
Every relevant switch can spoil the pattern by prescribing its
relation to one other switch.
-/
namespace ThreeEdges.Bits
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H D : Finset V} {x : V} {c : V → Colour}

def ports (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) :=
  H.filter fun x => 0 < degIn G D x

def Pattern (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (c : V → Colour) :=
  (∀ i ∈ D, Set.InjOn c ↑(anchors G H i)) ∧
  ∀ i ∈ D, ∀ j ∈ D, (anchors G H i).image c = (anchors G H j).image c

def ones (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) (c : V → Colour) (i : V) :=
  ((anchors G H i).filter fun x => (c x).1 = true).card

def Flat (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (c : V → Colour) :=
  ∀ i ∈ D, ∀ j ∈ D, ones G H c i = ones G H c j

omit [DecidableEq V] in
theorem Pattern.flat (p : Pattern G H D c) : Flat G H D c := by
  have eq (i) (h : i ∈ D) : ones G H c i =
      (((anchors G H i).image c).filter fun u => u.1 = true).card := by
    rw [filter_image,card_image_of_injOn ((p.1 i h).mono (by exact_mod_cast filter_subset ..))]
    rfl
  intro i hi j hj
  rw [eq _ hi,eq _ hj,p.2 _ hi _ hj]

omit [DecidableEq V] in
theorem Pattern.match_at (p : Pattern G H D c) {i j} (a : i ∈ D) (b : j ∈ D)
    (h : x ∈ anchors G H i) : ∃ y ∈ anchors G H j, c y = c x := by
  apply mem_image.mp
  rw [← p.2 i a j b]
  exact mem_image_of_mem c h

/-- A usable port touches one row without seeing a clique mate there,
and misses at least one other row. -/
def Usable (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) (x : V) :=
  ∃ i ∈ D, ∃ j ∈ D, x ∈ anchors G H i ∧ x ∉ anchors G H j ∧
    ∀ y ∈ anchors G H i, ¬G.Adj x y

theorem changed (c d : V → Colour)
    (x : V) (diff : (d x).1 ≠ (c x).1) (same : ∀ v, v ≠ x → d v = c v) :
    (Usable G H D x → Flat G H D c → ¬Flat G H D d) ∧
    (x ∉ ports G H D → Flat G H D d → Flat G H D c) := by
  have eq (i) (n : x ∉ anchors G H i) : ones G H c i = ones G H d i := by
    unfold ones
    exact congrArg Finset.card (filter_congr fun v hv => by rw [same _ (by rintro rfl; exact n hv)])
  constructor
  · intro hx left right
    obtain ⟨i,a,j,b,u,v,_⟩ := hx
    have count : ones G H c i = ones G H d i :=
      (left i a j b).trans ((eq j v).trans (right j b i a))
    unfold ones at count
    rw [card_filter,card_filter,← add_sum_erase _ _ u,← add_sum_erase _ _ u] at count
    have rem : (∑ z ∈ (anchors G H i).erase x, if (c z).1 = true then 1 else 0) =
        ∑ z ∈ (anchors G H i).erase x, if (d z).1 = true then 1 else 0 :=
      sum_congr rfl fun z hz => by rw [same z (mem_erase.mp hz).1]
    rw [rem] at count
    have := Nat.add_right_cancel count
    cases hc : (c x).1 <;> cases hd : (d x).1 <;> simp_all only [↓reduceIte,
      Bool.false_eq_true,ne_eq,not_true_eq_false,Nat.zero_ne_one,Nat.one_ne_zero]
  intro hx p i a j b
  have miss (t) (e : t ∈ D) (h : x ∈ anchors G H t) : False :=
    hx (mem_filter.mpr ⟨(mem_anchors.mp h).1,degIn_pos_iff.mpr ⟨t,e,(mem_anchors.mp h).2.symm⟩⟩)
  rw [eq _ (miss i a),eq _ (miss j b),p _ a _ b]

private theorem setBit {y : V} (a : Bool) (Y : Finset V) (same : (c x).1 = (c y).1)
    (target : Bool) : ∃ b, ∀ f, f (cell G H c x) = b → f Y = a →
      (paint G H c f x = ((c y).1,(c y).2 ^^ f Y) ↔ target = true) := by
  use (c x).2 ^^ ((c y).2 ^^ a) ^^ (!target)
  intro f u v
  simp only [paint,u,v,same,Prod.mk.injEq,true_and]
  generalize (c x).2 = i
  generalize (c y).2 = j
  cases i <;> cases j <;> cases a <;> cases target <;> decide

theorem request (fr : Frame G H) (proper : Good G H c) (use : Usable G H D x) :
    Can (fun f => ¬ Pattern G H D (paint G H c f)) (cell G H c x) := by
  classical
  obtain ⟨i,a,j,b,u,v,ind⟩ := use
  have xh := (mem_anchors.mp u).1
  by_cases pair : ∃ y ∈ anchors G H i, y ≠ x ∧ (c x).1 = (c y).1
  · obtain ⟨y,h,ne,s⟩ := pair
    have n : cell G H c y ≠ cell G H c x := by
      intro k
      have t := self_cell (G := G) (c := c) (mem_anchors.mp h).1
      rw [k] at t
      exact ind y h (((mem_filter.mp t).2.1.resolve_left ne).symm)
    refine ⟨_,n,fun r => ?_⟩
    obtain ⟨w,p⟩ := setBit (G := G) (H := H) r (cell G H c y) s true
    exact ⟨w,fun f m l q => ne (q.1 i a h u ((p f m l).mpr rfl).symm)⟩
  push Not at pair
  have unique (z) (h : z ∈ anchors G H i) (s : (c z).1 = (c x).1) : z = x :=
    Classical.byContradiction fun n => pair z h n s.symm
  have transfer (f) (p : Pattern G H D (paint G H c f))
      (y) (h : y ∈ anchors G H j) (s : (c x).1 = (c y).1) :
      paint G H c f x = paint G H c f y := by
    obtain ⟨z,k,e⟩ := p.match_at b a h
    have first : (c z).1 = (c y).1 := (congrArg Prod.fst e : (paint G H c f z).1 = _)
    rwa [unique _ k (first.trans s.symm)] at e
  by_cases works : ∃ f, Pattern G H D (paint G H c f)
  · obtain ⟨g,q⟩ := works
    obtain ⟨y,h,e⟩ := q.match_at a b u
    have s : (c x).1 = (c y).1 := (congrArg Prod.fst e.symm : (paint G H c g x).1 = _)
    have n : cell G H c y ≠ cell G H c x := by
      intro k
      have t := self_cell (G := G) (c := c) (mem_anchors.mp h).1
      rw [k] at t
      have ne : y ≠ x := by rintro rfl; contradiction
      exact painted fr proper g _ (mem_anchors.mp h).1 _ xh
        ((mem_filter.mp t).2.1.resolve_left ne) e
    refine ⟨_,n,fun r => ?_⟩
    obtain ⟨w,p⟩ := setBit (G := G) (H := H) r (cell G H c y) s false
    exact ⟨w,fun f m l z => Bool.false_ne_true ((p f m l).mp (transfer f z y h s))⟩
  have nonempty : cell G H c x ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨x,self_cell xh⟩
  exact ⟨∅,nonempty.symm,fun _ => ⟨false,fun f _ _ h => works ⟨f,h⟩⟩⟩

end ThreeEdges.Bits
