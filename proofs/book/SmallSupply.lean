import VacancySurplus

/-! # One more partner than private vertices on the releasing side -/

namespace ThreeEdges.Support
open Finset SimpleGraph BK9 BK9.V3.Partition

variable {V I L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq I]
    [DecidableEq L] {G : SimpleGraph V} [DecidableRel G.Adj] {A : Rows V I L}
    {s t r : Sides V} {b : Bool} {x y : V} {i j : L}

namespace Rows

/-- On a filled state the summand is the positive part of p + 1 + bonus - q. -/
def deficit (A : Rows V I L) (bonus : L → ℕ) (s : Sides V) (i : L) :=
  2 * (A.outside s i).card + 1 + bonus i - (A.pool i univ).card

def shortfall (A : Rows V I L) (bonus : L → ℕ) (s : Sides V) := ∑ i, A.deficit bonus s i

variable {bonus : L → ℕ}

omit [DecidableEq L] in
theorem shortfall_swap (dis : Disjoint (s b) (s (!b))) (hx : x ∈ s b) (hy : y ∈ s (!b))
    (same : ∀ j, A.index x ∈ A.codes j ↔ A.index y ∈ A.codes j) :
    A.shortfall bonus (exchange s b x y) = A.shortfall bonus s := by
  apply sum_congr rfl
  intro k _
  simp only [deficit,outside_swap dis hx hy same k]

/-- Move one private vacancy from a row with q ≤ p + bonus to a row with
q ≥ p + 3 + bonus. The latter still has q ≥ p + 1 + bonus after the filling. -/
theorem shortfall_drop (full : ∀ b, Disjoint (s b) (s (!b)) ∧ ∀ v, v ∈ s b ∨ v ∈ s (!b))
    (hx : x ∈ A.outside s i) (bad : (A.inside s i).card ≤ (A.outside s i).card + bonus i)
    (hy : y ∈ A.outside t j) (spare : (A.outside s j).card + 3 + bonus j ≤ (A.inside s j).card)
    (eq : ∀ k, (A.outside t k).erase y = (A.outside s k).erase x) :
    A.shortfall bonus t < A.shortfall bonus s := by
  have ne : i ≠ j := by rintro rfl; omega
  have drop : A.deficit bonus t i < A.deficit bonus s i := by
    have e := eq i
    rw [unchanged hy ne] at e
    have less := congrArg card e
    rw [card_erase_of_mem hx] at less
    have pos := card_pos.mpr (show (A.outside s i).Nonempty from ⟨_,hx⟩)
    unfold deficit
    rw [A.total s i full]
    omega
  apply sum_lt_sum _ ⟨i,mem_univ _,drop⟩
  intro k _
  by_cases a : k = i
  · exact a.symm ▸ drop.le
  have e := eq k
  rw [unchanged hx a] at e
  by_cases c : k = j
  · subst k
    have le := congrArg card e
    rw [card_erase_of_mem hy] at le
    unfold deficit
    rw [A.total s j full]
    omega
  rw [unchanged hy c] at e
  simp [deficit,e]

end Rows

namespace Policy
variable {P : Policy V} (d : Division V)

def optimal (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj] (r : Sides V)
    (d : Division V) (s : Sides V) :=
  P.With G r s ∧ ∀ t, P.With G r t →
    (P.rows G r d).shortfall (extra G) s ≤ (P.rows G r d).shortfall (extra G) t

theorem optimal_exists (br : P.Best G r) : ∃ s, P.optimal G r d s := by
  classical
  obtain ⟨s,c,h⟩ := exists_min_image (univ.filter (P.With G r)) ((P.rows G r d).shortfall (extra G))
    ⟨r,mem_filter.mpr ⟨mem_univ _,br.1,rfl⟩⟩
  exact ⟨s,(mem_filter.mp c).2,fun t ht => h t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

variable {d} (m : Reverse.Minimum G) (br : P.Best G r) (a : P.Backed G r)
    (cs : P.optimal G r d s) (rx : Release G (s b) x) (mob : P.mobile G s b x)

include m br a in
/-- Clearance alone now implies mobility. A deletion has a filling
that keeps its records, so the removed vertex sees the whole carrier. -/
theorem mobile_of_clear (c : P.With G r s) (rel : Release G (s b) x) (off : P.clear G s b x) :
    P.mobile G s b x := by
  obtain ⟨u,h,_,_,_⟩ := start m br a c rel off
  let Q := anchors G (s (!b)) x
  have f := rel.face m c.1
  have cx : Completes G Q x := fun _ hv => (mem_anchors.mp hv).2
  have xd := mem_carrier.mpr (show x ∈ Q ∨ Completes G Q x from .inr cx)
  have mark := (a.transfer br c).forced c.1 off rel.1 f.sub f.four (contained G Q) xd
  have d : P.has G s (!b) (carrier G Q) := ⟨mark,Q,f,rfl⟩
  have k : carrier G Q ∈ P.key G u (!b) x := mem_key.mpr
    ⟨transfer_record (c.1 _).1.left (c.2.trans h.eq.symm) d,xd⟩
  have core := universal m h.peak (mem_holesAt.mpr ⟨_,.start h.gap⟩) k
  refine ⟨off,mark,?_⟩
  intro v out hit
  rw [erase_insert cx.outside] at hit
  exact ((mem_core.mp core).2 _ (mem_carrier.mpr (.inr hit))
    (fun e => out (mem_insert.mpr (.inl e)))).symm

include m br a cs rx mob

/-- No vacancy routes, bare edge or exceptional-case rules are assumed. -/
theorem weighted_supply (small : (carrier G (anchors G (s (!b)) x)).card ≤ 6) :
    let i := (b,carrier G (anchors G (s (!b)) x))
    ((P.rows G r d).outside s i).card + extra G i + 1 ≤ ((P.rows G r d).inside s i).card := by
  intro i
  by_contra! few
  rcases improve_or_supply d m br a cs.1 rx mob small with ok | ⟨j,⟨t,y,c,hy,e⟩,more⟩
  · exact (Nat.not_lt_of_ge ok) few
  have drop := Rows.shortfall_drop cs.1.1.full (source d m br cs.1 mob rx)
    (Nat.le_of_lt_succ few) hy more e
  exact drop.not_ge (cs.2 t c)

theorem small_supply (small : (carrier G (anchors G (s (!b)) x)).card ≤ 6) :
    let i := (b,carrier G (anchors G (s (!b)) x))
    ((P.rows G r d).outside s i).card + 1 ≤ ((P.rows G r d).inside s i).card := by
  exact le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
    (weighted_supply m br a cs rx mob small)

/-- The partners in the row give mobile releases in new optima.
In particular five and six both have at least two distinct trials. -/
theorem small_trials (small : (carrier G (anchors G (s (!b)) x)).card ≤ 6) :
    ∃ R : Finset V, 2 ≤ R.card ∧ ∀ y ∈ R, P.trial G s b x y ∧
      P.optimal G r d (exchange s b x y) ∧
      P.mobile G (exchange s b x y) b y ∧ Release G (exchange s b x y b) y := by
  let i := (b,carrier G (anchors G (s (!b)) x))
  let A := P.rows G r d
  have src : x ∈ A.outside s i := source d m br cs.1 mob rx
  have bound : (A.outside s i).card + 1 ≤ (A.inside s i).card := small_supply m br a cs rx mob small
  have pos := card_pos.mpr (show (A.outside s i).Nonempty from ⟨x,src⟩)
  refine ⟨A.inside s i,by omega,?_⟩
  intro y hy
  obtain ⟨mem,pl⟩ := (candidates d m br cs.1 mob rx).mp hy
  have test := partner m br a cs.1 mob rx pl mem
  obtain ⟨ct,tag,rel⟩ := realized m br cs.1 mob rx test
  refine ⟨test,⟨ct,?_⟩,tag,rel⟩
  rw [Rows.shortfall_swap (cs.1.1 b).1.disj rx.1 (mem_anchors.mp mem).1
    (Rows.same (mem_filter.mp src).2 (mem_filter.mp hy).2)]
  exact cs.2

#print axioms mobile_of_clear
#print axioms optimal_exists
#print axioms small_supply
#print axioms small_trials
end Policy
end ThreeEdges.Support
