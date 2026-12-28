import ThreeEdges
import CriticalDensity

/-! # Covering the lows after separation

Use sets throughout. Singles and doubles are sets of distinct triangles,
classified by the number of designated ends. No triangle is counted twice
in a union. The only overlaps left to count are choices on single triangles.
-/

namespace ThreeEdges
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lows, active highs, isolated highs together with the other ends of
reserved pairs, two choices per active high, and the two kinds of triangles. -/
structure Census (V : Type) where
  vertices : Finset V
  low : Finset V
  high : Finset V
  independent : Finset V
  pick : V → Finset V
  single : Finset (Finset V)
  double : Finset (Finset V)

namespace Census
variable (C : Census V)
def pairs := C.single.card + 2 * C.double.card
def chosen := C.high.biUnion C.pick
def once := C.single.biUnion id
def twice := C.double.biUnion id
def covered := (C.chosen ∪ C.once) ∪ C.twice
def overlap := (C.chosen ∩ C.once) ∪ C.twice
def group := C.high ∪ C.independent
def designated := (C.vertices \ C.low) \ C.group
def available := C.low \ C.overlap

/-- The incidence hypotheses concern the original witness. In particular
the two contacts already used at a double low exclude an edge to I. -/
structure Shape (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  critical : CriticalOn G C.vertices
  nonOre : ¬ FiveOreOn G C.vertices
  lows : C.low ⊆ C.vertices
  degree : ∀ v ∈ C.low, degIn G C.vertices v = 4
  other : ∀ v ∈ C.vertices \ C.low, degIn G C.vertices v = 5
  order : (C.vertices \ C.low).card = C.high.card + C.pairs + C.independent.card
  large : 3 ≤ C.high.card
  partners : ∃ R ⊆ C.independent, R.card = C.pairs ∧ ∀ x ∈ C.independent,
    5 ≤ degIn G C.low x + if x ∈ R then 1 else 0
  distinct : Disjoint C.high C.independent
  sees : ∀ x ∈ C.high, ∀ y ∈ C.pick x, G.Adj x y
  active : C.high ⊆ C.vertices \ C.low
  two : ∀ x ∈ C.high, (C.pick x).card = 2
  targets : C.chosen ⊆ C.low
  triangles : ∀ T ∈ C.single ∪ C.double, T ⊆ C.low ∧ T.card = 3 ∧ G.IsClique (T : Set V)
  apart : (C.single : Set (Finset V)).PairwiseDisjoint id
  apart' : (C.double : Set (Finset V)).PairwiseDisjoint id
  disjoint : Disjoint C.once C.twice
  first : ∀ y ∈ C.once, 1 ≤ degIn G C.designated y
  second : ∀ y ∈ C.twice, 2 ≤ degIn G C.designated y
  base : C.independent ⊆ C.vertices \ C.low
  stable : ∀ x ∈ C.independent, ∀ y ∈ C.independent, ¬ G.Adj x y
  triple : C.high.card = 3 → ∀ x ∈ C.high,
    (∀ y ∈ C.independent, ¬ G.Adj x y) ∧ 3 ≤ degIn G C.low x

def Thin (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) :=
  degIn G (C.vertices \ C.low) y ≤ 1

def Separate (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x ∈ C.high, ∀ y ∈ C.high, x ≠ y →
    ∀ v ∈ C.pick x, ∀ w ∈ C.pick y, C.Thin G v ∨ C.Thin G w ∨ (v ≠ w ∧ ∀ T ∈ C.single, v ∈ T → w ∉ T)

variable {C} (h : C.Shape G) (sep : C.Separate G)
include h

private theorem contacts :
    C.pairs ≤ C.independent.card ∧
    5 * C.independent.card ≤ crossing G C.low C.independent + C.pairs := by
  obtain ⟨R,sub,size,localBound⟩ := h.partners
  rw [← size]
  refine ⟨card_le_card sub,?_⟩
  have bound := sum_le_sum localBound
  rw [sum_const,nsmul_eq_mul,mul_comm,sum_add_distrib,← card_filter,
    filter_mem_eq_inter,inter_eq_right.mpr sub] at bound
  exact bound

/-- Two neighbours lie in the triangle. Each designated end uses one
more place, leaving at most one for the active and independent highs. -/
private theorem room {y : V} (hy : y ∈ C.once ∪ C.twice) :
    degIn G C.group y + degIn G C.designated y ≤ 2 := by
  obtain ⟨T,ht,yt⟩ : ∃ T ∈ C.single ∪ C.double, y ∈ T := by
    rcases mem_union.mp hy with m | m
    · obtain ⟨T,t,v⟩ := mem_biUnion.mp m
      exact ⟨T,mem_union_left _ t,v⟩
    · obtain ⟨T,t,v⟩ := mem_biUnion.mp m
      exact ⟨T,mem_union_right _ t,v⟩
  obtain ⟨sub,size,cl⟩ := h.triangles T ht
  have low : (T.erase y).card ≤ degIn G C.low y := by
    apply card_le_card
    intro z hz
    obtain ⟨ne,m⟩ := mem_erase.mp hz
    exact mem_anchors.mpr ⟨sub m,cl yt m ne.symm⟩
  rw [card_erase_of_mem yt,size] at low
  have groups : C.group ⊆ C.vertices \ C.low := union_subset h.active h.base
  have total := degIn_union (G := G) (disjoint_sdiff (s := C.low) (t := C.vertices)) y
  rw [union_sdiff_of_subset h.lows,h.degree _ (sub yt)] at total
  rw [designated,← degIn_union disjoint_sdiff,union_sdiff_of_subset groups]
  omega

private theorem no_third {y : V} (hy : y ∈ C.twice)
    {x : V} (hx : x ∈ C.group) (adj : G.Adj x y) : False := by
  have b := room h (mem_union_right C.once hy)
  have d := h.second _ hy
  have pos : 0 < degIn G C.group y := card_pos.mpr ⟨x,mem_anchors.mpr ⟨hx,adj.symm⟩⟩
  omega

private theorem saturated : Disjoint (C.chosen ∪ C.once) C.twice := by
  apply disjoint_union_left.mpr
  refine ⟨Finset.disjoint_left.mpr ?_,h.disjoint⟩
  intro y m hy
  obtain ⟨x,hx,xy⟩ := mem_biUnion.mp m
  exact no_third h hy (mem_union_left _ hx) (h.sees x hx y xy)

/-- The only possible contact with these highs at a double count is
the high that chose this very vertex on a single triangle. -/
private theorem forced {x y : V} (hx : x ∈ C.group) (hy : y ∈ C.overlap)
    (adj : G.Adj x y) : x ∈ C.high ∧ y ∈ C.pick x ∧ y ∈ C.once := by
  rcases mem_union.mp hy with m | m
  · obtain ⟨chosen,single⟩ := mem_inter.mp m
    obtain ⟨u,hu,uy⟩ := mem_biUnion.mp chosen
    have b := room h (mem_union_left C.twice single)
    have d := h.first _ single
    have cap : degIn G C.group y ≤ 1 := by omega
    have eq : x = u := card_le_one.mp cap x (mem_anchors.mpr ⟨hx,adj.symm⟩) u
      (mem_anchors.mpr ⟨mem_union_left _ hu,(h.sees _ hu _ uy).symm⟩)
    exact eq.symm ▸ And.intro hu ⟨uy,single⟩
  · exact (no_third h m hx adj).elim

theorem density [Finite V] :
    C.low.card ≤ C.high.card + C.pairs + C.independent.card + 2 := by
  have bound := h.critical.non_ore_bound h.nonOre
  have split : potential G C.vertices =
      (C.low.card : ℤ) - (C.vertices \ C.low).card := by
    unfold potential
    rw [← sum_sdiff h.lows]
    have one : ∀ v ∈ C.low, (9 - 2 * (degIn G C.vertices v : ℤ)) = 1 :=
      fun v hv => by rw [h.degree v hv]; decide
    have minus : ∀ v ∈ C.vertices \ C.low, (9 - 2 * (degIn G C.vertices v : ℤ)) = -1 :=
      fun v hv => by rw [h.other v hv]; decide
    rw [sum_congr rfl one,sum_congr rfl minus]
    simp [sub_eq_add_neg,add_comm]
  rw [split,h.order] at bound
  omega

theorem cover_sub : C.covered ⊆ C.low := by
  refine union_subset (union_subset h.targets ?_) ?_
  · intro v hv
    obtain ⟨T,ht,m⟩ := mem_biUnion.mp hv
    exact (h.triangles T (mem_union_left _ ht)).1 m
  · intro v hv
    obtain ⟨T,ht,m⟩ := mem_biUnion.mp hv
    exact (h.triangles T (mem_union_right _ ht)).1 m

omit h in
private theorem single_contact {x y z : V} (t : C.Thin G z)
    (a : x ∈ C.vertices \ C.low) (b : y ∈ C.vertices \ C.low)
    (e : G.Adj x z) (f : G.Adj y z) : x = y :=
  card_le_one.mp t x (mem_anchors.mpr ⟨a,e.symm⟩) y (mem_anchors.mpr ⟨b,f.symm⟩)

private theorem mark_misses {y x : V} (t : C.Thin G y) (a : x ∈ C.group)
    (e : G.Adj x y) : y ∉ C.once ∪ C.twice := by
  intro inT
  have pos : 0 < degIn G C.designated y := by
    rcases mem_union.mp inT with l|r
    · exact h.first _ l
    exact lt_of_lt_of_le (by decide : 0 < 2) (h.second _ r)
  obtain ⟨v,hv⟩ := card_pos.mp pos
  obtain ⟨m,edge⟩ := mem_anchors.mp hv
  have eq := single_contact t ((union_subset h.active h.base) a) (mem_sdiff.mp m).1 e edge.symm
  exact (mem_sdiff.mp m).2 (eq ▸ a)

include sep in
private theorem owner {T : Finset V} (ht : T ∈ C.single)
    {x y : V} (hx : x ∈ C.high) (hy : y ∈ C.high)
    {v w : V} (hv : v ∈ C.pick x) (hw : w ∈ C.pick y) (vt : v ∈ T) (wt : w ∈ T) :
    x = y := by
  by_contra ne
  rcases sep x hx y hy ne v hv w hw with t|t|⟨_,no⟩
  · exact mark_misses h t (mem_union_left _ hx) (h.sees _ hx _ hv)
      (mem_union_left _ (mem_biUnion.mpr ⟨T,ht,vt⟩))
  · exact mark_misses h t (mem_union_left _ hy) (h.sees _ hy _ hw)
      (mem_union_left _ (mem_biUnion.mpr ⟨T,ht,wt⟩))
  exact no T ht vt wt

include sep in
theorem accounting :
    C.low.card + C.overlap.card =
      2 * C.high.card + 3 * C.pairs + (C.low \ C.covered).card ∧
    C.overlap.card ≤ 2 * C.pairs := by
  have dis : (C.high : Set V).PairwiseDisjoint C.pick := by
    intro x hx y hy ne
    refine disjoint_left.mpr fun v hv hw => ?_
    rcases sep x hx y hy ne v hv v hw with t|t|diff
    · exact ne (single_contact t (h.active hx) (h.active hy) (h.sees _ hx _ hv) (h.sees _ hy _ hw))
    · exact ne (single_contact t (h.active hx) (h.active hy) (h.sees _ hx _ hv) (h.sees _ hy _ hw))
    exact diff.1 rfl
  have a : C.chosen.card = C.high.card * 2 := by
    rw [chosen,card_biUnion dis,sum_congr rfl h.two]; simp
  have b : C.once.card = C.single.card * 3 := by
    rw [once,card_biUnion h.apart]
    simp only [id_eq]
    rw [sum_congr rfl (fun T ht => (h.triangles T (mem_union_left _ ht)).2.1)]; simp
  have c : C.twice.card = C.double.card * 3 := by
    rw [twice,card_biUnion h.apart']
    simp only [id_eq]
    rw [sum_congr rfl (fun T ht => (h.triangles T (mem_union_right _ ht)).2.1)]; simp
  have small : (C.chosen ∩ C.once).card ≤ C.single.card * 2 := by
    have sub : C.chosen ∩ C.once ⊆ C.single.biUnion (fun T => C.chosen ∩ T) := by
      intro v hv
      obtain ⟨u,m⟩ := mem_inter.mp hv
      obtain ⟨T,ht,vt⟩ := mem_biUnion.mp m
      exact mem_biUnion.mpr ⟨T,ht,mem_inter.mpr ⟨u,vt⟩⟩
    apply (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ ?_)
    intro T ht
    rcases (C.chosen ∩ T).eq_empty_or_nonempty with e | ⟨v,hv⟩
    · simp [e]
    obtain ⟨m,vt⟩ := mem_inter.mp hv
    obtain ⟨x,hx,vx⟩ := mem_biUnion.mp m
    rw [← h.two x hx]
    apply card_le_card
    intro w hw
    obtain ⟨n,wt⟩ := mem_inter.mp hw
    obtain ⟨y,hy,wy⟩ := mem_biUnion.mp n
    exact owner h sep ht hy hx wy vx wt vt ▸ wy
  have leftover := card_sdiff_add_card_eq_card (cover_sub h)
  have meet := card_union_add_card_inter C.chosen C.once
  have sub : C.chosen ∩ C.once ⊆ C.chosen ∪ C.once := inter_subset_left.trans subset_union_left
  have cov : C.covered.card = (C.chosen ∪ C.once).card + C.twice.card := card_union_of_disjoint (saturated h)
  rw [overlap,card_union_of_disjoint ((saturated h).mono_left sub),pairs]
  omega

/- Each triangle can meet the choices of at most one high. -/
include sep in
private theorem extra (small : C.pairs ≤ 2) :
    ∃ x ∈ C.high, Disjoint (C.pick x) C.once := by
  classical
  let hits (T : Finset V) := C.high.filter (fun x => ¬ Disjoint (C.pick x) T)
  have bound : (C.single.biUnion hits).card ≤ C.single.card * 1 := by
    apply card_biUnion_le_card_mul
    intro T ht
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,a⟩ := mem_filter.mp hx
    obtain ⟨hy,b⟩ := mem_filter.mp hy
    obtain ⟨v,hv,vt⟩ := not_disjoint_iff.mp a
    obtain ⟨w,hw,wt⟩ := not_disjoint_iff.mp b
    exact owner h sep ht hx hy hv hw vt wt
  unfold pairs at small
  obtain ⟨x,hx,no⟩ := exists_mem_notMem_of_card_lt_card
    (show (C.single.biUnion hits).card < C.high.card by have := h.large; omega)
  refine ⟨x,hx,disjoint_left.mpr ?_⟩
  intro v hv hm
  obtain ⟨T,ht,vt⟩ := mem_biUnion.mp hm
  exact no (mem_biUnion.mpr ⟨T,ht,mem_filter.mpr ⟨hx,not_disjoint_iff.mpr ⟨v,hv,vt⟩⟩⟩)

omit h in
private theorem unchanged {x : V} (miss : ∀ y ∈ C.overlap, ¬ G.Adj x y) :
    degIn G C.available x = degIn G C.low x := by
  apply le_antisymm (degIn_mono sdiff_subset x)
  apply card_le_card
  intro y hy
  obtain ⟨m,e⟩ := mem_anchors.mp hy
  exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨m,fun o => miss y o e⟩,e⟩

/-- The inequality for I or for I with one extra high. -/
private theorem kernel (I : Finset V) (sub : I ⊆ C.vertices \ C.low)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (pos : 0 < I.card) :
    crossing G C.available I + C.overlap.card < C.low.card + 2 * I.card := by
  have inside : C.available ⊆ C.low := sdiff_subset
  have bound := h.critical.crossing_strict (inside.trans h.lows) (sub.trans sdiff_subset)
    (fun _ hv => h.degree _ (inside hv)) (fun _ hv => h.other _ (sub hv)) (.inr ind) (by omega)
  have ov : C.overlap ⊆ C.covered :=
    union_subset_union (inter_subset_left.trans subset_union_left) Subset.rfl
  have total := card_sdiff_add_card_eq_card (ov.trans (cover_sub h))
  change C.available.card + _ = _ at total
  omega

include sep in
theorem all_covered [Finite V] : C.low ⊆ C.covered := by
  obtain ⟨count,bound⟩ := accounting h sep
  have density := density h
  have large := h.large
  obtain ⟨ends,pay⟩ := contacts h
  have pos : 0 < C.independent.card := by omega
  have base : 5 * C.independent.card ≤ crossing G C.available C.independent + C.pairs := by
    have same : crossing G C.available C.independent = crossing G C.low C.independent :=
      sum_congr rfl fun _ hx => unchanged (fun _ hy e =>
        Finset.disjoint_left.mp h.distinct (forced h (mem_union_right _ hx) hy e).1 hx)
    rw [same]
    exact pay
  let n := C.independent.card - C.pairs
  have sizes : C.independent.card = n + C.pairs := by unfold n; omega
  suffices q : (C.low \ C.covered).card = 0 from
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp q)
  by_cases triple : C.high.card = 3 ∧ C.pairs ≤ 2
  · obtain ⟨x,hx,off⟩ := extra h sep triple.2
    have out := Finset.disjoint_left.mp h.distinct hx
    obtain ⟨free,many⟩ := h.triple triple.1 x hx
    have miss : ∀ y ∈ C.overlap, ¬ G.Adj x y := by
      intro y hy adj
      obtain ⟨_,pick,once⟩ := forced h (mem_union_left _ hx) hy adj
      exact Finset.disjoint_left.mp off pick once
    have stable : ∀ a ∈ insert x C.independent, ∀ b ∈ insert x C.independent, ¬ G.Adj a b := by
      intro a ha b hb
      rcases mem_insert.mp ha with rfl | aI <;> rcases mem_insert.mp hb with rfl | bI
      · exact G.loopless.irrefl _
      · exact free b bI
      · exact fun e => free a aI e.symm
      · exact h.stable a aI b bI
    have more := kernel h _ (insert_subset (h.active hx) h.base) stable
      (by rw [card_insert_of_notMem out]; omega)
    rw [card_insert_of_notMem out,crossing,sum_insert out,unchanged miss] at more
    unfold crossing at base
    exact no_uncovered _ _ n 1 _ _ _ large bound count (by omega) (by omega) (by simp)
  · have less := kernel h _ h.base h.stable pos
    exact no_uncovered _ _ n 0 _ _ _ large bound count (by omega) (by omega) (by omega)

/- A low with at most one high neighbour cannot be marked twice,
or be both marked and adjacent to the independent set. Four such
vertices use up the entire slack of the density bound. -/
include sep in
theorem no_four [Finite V] {T : Finset V} (sub : T ⊆ C.low) (size : T.card = 4)
    (thin : ∀ y ∈ T, C.Thin G y) : False := by
  have one {y} (yt : y ∈ T) : y ∈ C.available ∧ ∀ x ∈ C.independent, ¬ G.Adj x y := by
    have t := thin _ yt
    have cov := all_covered h sep (sub yt)
    have no : y ∉ C.twice := fun m => by
      have := (h.second _ m).trans ((degIn_mono (show C.designated ⊆ C.vertices \ C.low
        from sdiff_subset) _).trans t)
      omega
    have marked := (mem_union.mp cov).resolve_right no
    refine ⟨mem_sdiff.mpr ⟨sub yt,fun m => ?_⟩,?_⟩
    · obtain ⟨hit,once⟩ := mem_inter.mp ((mem_union.mp m).resolve_right no)
      obtain ⟨x,hx,e⟩ := mem_biUnion.mp hit
      exact mark_misses h t (mem_union_left _ hx) (h.sees _ hx _ e) (mem_union_left _ once)
    intro x hx e
    have hit := (mem_union.mp marked).resolve_right (fun m =>
      mark_misses h t (mem_union_right _ hx) e (mem_union_left _ m))
    obtain ⟨u,hu,a⟩ := mem_biUnion.mp hit
    exact Finset.disjoint_left.mp h.distinct hu
      (single_contact t (h.base hx) (h.active hu) e (h.sees _ hu _ a) ▸ hx)
  obtain ⟨count,bound⟩ := accounting h sep
  have den := density h
  have large := h.large
  obtain ⟨ends,pay⟩ := contacts h
  have pos : 0 < C.independent.card := by omega
  let A := C.available \ T
  have inc := h.critical.crossing_strict
    (show A ⊆ C.vertices from sdiff_subset.trans (sdiff_subset.trans h.lows))
    (h.base.trans sdiff_subset) (fun _ hv => h.degree _ (mem_sdiff.mp (mem_sdiff.mp hv).1).1)
    (fun _ hv => h.other _ (h.base hv)) (.inr h.stable) (by omega)
  have eq : crossing G A C.independent = crossing G C.low C.independent := by
    apply sum_congr rfl
    intro x hx
    have same := unchanged (G := G) (C := C) (x := x) (fun _ hy e =>
      Finset.disjoint_left.mp h.distinct (forced h (mem_union_right _ hx) hy e).1 hx)
    rw [← same]
    refine le_antisymm (degIn_mono sdiff_subset x) (card_le_card ?_)
    intro v hv
    obtain ⟨m,e⟩ := mem_anchors.mp hv
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨m,fun k => (one k).2 _ hx e⟩,e⟩
  rw [eq] at inc
  have sub' : T ⊆ C.available := fun _ k => (one k).1
  have sz : A.card + 4 = C.available.card := size ▸ card_sdiff_add_card_eq_card sub'
  have ov : C.overlap ⊆ C.covered :=
    union_subset_union (inter_subset_left.trans subset_union_left) Subset.rfl
  have total : C.available.card + C.overlap.card = C.low.card :=
    card_sdiff_add_card_eq_card (ov.trans (cover_sub h))
  omega

#print axioms no_four
#print axioms all_covered
end Census
end ThreeEdges
