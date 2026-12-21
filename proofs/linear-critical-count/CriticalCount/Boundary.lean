import CriticalCount.Low

/-!
# Charging the cost of adding one member of a critical family

The potential is a positive linear combination of the size of the
processed union and the number of edges leaving it.
-/

open Finset
namespace BK9.Linear

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {P H L E : Finset V}

/-- The size of the cut from the processed union to its complement. -/
def boundary (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :=
  ∑ x ∈ P, degIn G (univ \ P) x

/-- Coefficient for a cut edge when clearing denominators. -/
def weight (d : ℕ) := d-2 + d*(d+2)

def potential (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : Finset V) :=
  (d-2) * P.card + weight d * boundary G P

omit [Fintype V] [DecidableEq V] in
private theorem exchange (S T : Finset V) :
    ∑ u ∈ S, degIn G T u = ∑ v ∈ T, degIn G S v := by
  unfold degIn anchors
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [G.adj_comm]

/-- Edges that stop crossing the cut are precisely those joining
the old union to the newly inserted vertices. -/
theorem boundary_delta (G : SimpleGraph V) [DecidableRel G.Adj] (P H : Finset V) :
    boundary G (P ∪ H) + ∑ x ∈ H \ P, degIn G P x =
    boundary G P + ∑ x ∈ H \ P, degIn G (univ \ (P ∪ H)) x := by
  let R := univ \ (P ∪ H)
  have hd : Disjoint (H \ P) R := by
    exact disjoint_left.mpr fun x hx hx' =>
      (mem_sdiff.mp hx').2 (mem_union_right _ (mem_sdiff.mp hx).1)
  have he : (H \ P) ∪ R = univ \ P := by ext x; simp [R]; tauto
  have hP : boundary G P = (∑ x ∈ H \ P, degIn G P x) + ∑ x ∈ P, degIn G R x := by
    unfold boundary
    rw [← he, exchange (G := G) (H \ P) P, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => degIn_union hd x
  have hQ : boundary G (P ∪ H) = (∑ x ∈ P, degIn G R x) + ∑ x ∈ H \ P, degIn G R x := by
    rw [← sum_union disjoint_sdiff, union_sdiff_self_eq_union]
    rfl
  rw [hP,hQ]
  unfold R
  omega

/-- A vertex outside the exceptional set has a neighbour in the old
union outside H. At zero gain it is low and has no neighbour in P ∩ H. -/
private theorem vertex_budget (hdeg : ∀ x, G.degree x ≤ d+2) (hc : Crit G d H)
    {x : V} (hx : x ∈ H)
    (hn : x ∉ E → 0 < degIn G (P \ H) x) :
    let out := degIn G (univ \ (P ∪ H)) x
    let old := degIn G P x
    out ≤ 2 ∧ (x ∉ E → old ≤ out →
      out = old ∧ degIn G H x = d ∧ degIn G (P ∩ H) x = 0) := by
  have h1 : degIn G H x + degIn G (P \ H) x + degIn G (univ \ (P ∪ H)) x = G.degree x := by
    rw [← degIn_union disjoint_sdiff, union_sdiff_self_eq_union, union_comm H,
      ← degIn_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _), degIn_univ]
  have h2 : degIn G (P \ H) x + degIn G (P ∩ H) x = degIn G P x := by
    have hj : Disjoint (P \ H) (P ∩ H) :=
      disjoint_left.mpr fun y hy hy' => (mem_sdiff.mp hy).2 (mem_inter.mp hy').2
    have hu : (P \ H) ∪ (P ∩ H) = P := by ext y; simp
    rw [← degIn_union hj, hu]
  have h3 := hdeg x
  have h4 := hc.le_degIn hx
  dsimp
  refine ⟨by omega,fun hxE hle => ?_⟩
  have := hn hxE
  omega

/-- Separate the vertices which consume no cut budget and count
the remaining ones using the exact change of boundary size. -/
private theorem split_increment (hdeg : ∀ x, G.degree x ≤ d+2) (hc : Crit G d H)
    (he : E ⊆ H \ P)
    (hn : ∀ x ∈ H \ P, x ∉ E → 0 < degIn G (P \ H) x) :
    ∃ L ⊆ H \ P, Disjoint L E ∧
      (∀ x ∈ L, degIn G H x = d ∧ degIn G (P ∩ H) x = 0) ∧
      ((H \ P) \ L).card + boundary G (P ∪ H) ≤ boundary G P + 3*E.card := by
  let D := H \ P
  let R := univ \ (P ∪ H)
  let L := D.filter (fun x => x ∉ E ∧ degIn G P x ≤ degIn G R x)
  have hL : L ⊆ D := filter_subset _ _
  have hv (x) (hx : x ∈ D) := vertex_budget hdeg hc (mem_sdiff.mp hx).1 (hn x hx)
  refine ⟨L,hL,disjoint_left.mpr (fun x hx => (mem_filter.mp hx).2.1),?_,?_⟩
  · intro x hx
    obtain ⟨hxD,hxE,hx'⟩ := mem_filter.mp hx
    exact ((hv x hxD).2 hxE hx').2
  have hsum : ∑ x ∈ D, (1 + degIn G R x) ≤
      ∑ x ∈ D, (degIn G P x + 3 * (if x ∈ E then 1 else 0) + (if x ∈ L then 1 else 0)) := by
    refine sum_le_sum fun x hx => ?_
    have ho : degIn G R x ≤ 2 := (hv x hx).1
    by_cases he' : x ∈ E
    · rw [ite_eq_left he']; omega
    rw [ite_eq_right he']
    by_cases hl : degIn G P x ≤ degIn G R x
    · rw [ite_eq_left (show x ∈ L from mem_filter.mpr ⟨hx,he',hl⟩)]
      have ho' : degIn G R x = degIn G P x := ((hv x hx).2 he' hl).1
      omega
    omega
  have fe : D.filter (fun x => x ∈ E) = E := by
    ext x
    exact mem_filter.trans ⟨And.right,fun hx => ⟨he hx,hx⟩⟩
  have fl : D.filter (fun x => x ∈ L) = L := by
    ext x
    exact mem_filter.trans ⟨And.right,fun hx => ⟨hL hx,hx⟩⟩
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum, ← card_filter,
    fe,fl] at hsum
  have hdelta := boundary_delta G P H
  have hdl := card_sdiff_add_card_eq_card hL
  change (D \ L).card + _ ≤ _
  change boundary G (P ∪ H) + (∑ x ∈ D, degIn G P x) =
    boundary G P + ∑ x ∈ D, degIn G R x at hdelta
  omega

/-- Charge the zero-gain vertices to the other new vertices, using
the low-vertex estimate inside the critical member. -/
private theorem charge_low (hdeg : ∀ x, G.degree x ≤ d+2) (hc : Crit G d H)
    (hd : 4 ≤ d) (hsize : d+1 < H.card)
    (hL : L ⊆ H \ P) (hlow : ∀ x ∈ L, degIn G H x = d ∧ degIn G (P ∩ H) x = 0) :
    (d-2)*L.card ≤ d*(d+2)*((H \ P) \ L).card := by
  let W := (H \ P) \ L
  have hle : ∑ x ∈ L, degIn G (H \ L) x ≤ ∑ x ∈ L, degIn G W x := by
    refine sum_le_sum fun x hx => ?_
    have hs : H \ L ⊆ W ∪ (P ∩ H) := by
      intro y hy
      obtain ⟨hyH,hyL⟩ := mem_sdiff.mp hy
      by_cases hyP : y ∈ P
      · exact mem_union_right _ (mem_inter.mpr ⟨hyP,hyH⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH,hyP⟩,hyL⟩)
    have hj : Disjoint W (P ∩ H) := disjoint_left.mpr fun y hy hy' =>
      (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (mem_inter.mp hy').1
    have hb := degIn_mono (G := G) hs x
    rwa [degIn_union hj, (hlow x hx).2, add_zero] at hb
  rw [exchange (G := G) L W] at hle
  have hw : (∑ x ∈ W, degIn G L x) ≤ W.card * (d+2) :=
    sum_le_card_nsmul _ _ _ (fun x _ => (degIn_le_degree L x).trans (hdeg x))
  exact (low_edges hd hc hsize (hL.trans sdiff_subset) (fun x hx => (hlow x hx).1)).trans
    ((Nat.mul_le_mul_left d (hle.trans hw)).trans_eq (show d*(W.card*(d+2)) =
      d*(d+2)*W.card by ring))

private theorem scale (hL : L ⊆ H \ P)
    (hcharge : (d-2)*L.card ≤ d*(d+2)*((H \ P) \ L).card)
    (hcut : ((H \ P) \ L).card + boundary G (P ∪ H) ≤ boundary G P + 3*E.card) :
    potential G d (P ∪ H) ≤ potential G d P + 3*weight d*E.card := by
  let W := (H \ P) \ L
  have hu : (P ∪ H).card = P.card + (W.card + L.card) := by
    unfold W
    rw [card_sdiff_add_card_eq_card hL, ← card_union_of_disjoint disjoint_sdiff,
      union_sdiff_self_eq_union]
  have h' : weight d * (W.card + boundary G (P ∪ H)) ≤
      weight d * (boundary G P + 3*E.card) := Nat.mul_le_mul_left _ hcut
  unfold potential
  rw [hu]
  change (d-2)*L.card ≤ d*(d+2)*W.card at hcharge
  unfold weight at *
  linarith only [hcharge,h']

/-- Potential cost per member. The first allowance covers all vertices
of small members. The remaining allowance only counts fresh vertices of Y. -/
theorem add_member (hdeg : ∀ x, G.degree x ≤ d+2) (hc : Crit G d H)
    (hd : 4 ≤ d) {Y : Finset V}
    (hn : ∀ x ∈ H \ P, x ∉ Y → 0 < degIn G (P \ H) x) :
    potential G d (P ∪ H) ≤ potential G d P +
      3*weight d*((d+1) + ((H \ P) ∩ Y).card) := by
  let E := if d+1 < H.card then (H \ P) ∩ Y else H \ P
  have he : E ⊆ H \ P := by unfold E; split; exact inter_subset_left; exact Subset.rfl
  have hn' : ∀ x ∈ H \ P, x ∉ E → 0 < degIn G (P \ H) x := by
    intro x hx hx'
    apply hn x hx
    intro hy
    exact hx' (by unfold E; split; exact mem_inter.mpr ⟨hx,hy⟩; exact hx)
  obtain ⟨L,hL,hdis,hlow,hcut⟩ := split_increment hdeg hc he hn'
  have hcharge : (d-2)*L.card ≤ d*(d+2)*((H \ P) \ L).card := by
    by_cases hs : d+1 < H.card
    · exact charge_low hdeg hc hd hs hL hlow
    have hz : L = ∅ := eq_empty_of_forall_notMem fun x hx =>
      disjoint_left.mp hdis hx (by simpa only [E,ite_eq_right hs] using hL hx)
    simp [hz]
  have hcard : E.card ≤ (d+1) + ((H \ P) ∩ Y).card := by
    unfold E
    split
    · omega
    · have : (H \ P).card ≤ H.card := card_le_card sdiff_subset
      omega
  exact (scale hL hcharge hcut).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcard) _)

end BK9.Linear
