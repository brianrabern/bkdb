import BK9.Charge

/-! # The sharp independence bound for m ≥ 5g + 3

Sum the charges over disjoint private sets. Each selected clique Z can
supply at most (m-g)(2g+1) times its rate. Its rate is covered by twice
its size deficit plus the contacts from the remaining independent set.
-/

open Finset
namespace BK9

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m g : ℕ}

private theorem product_bound {L c t b : ℕ} (h : c ≤ L) (ht : L ≤ t)
    (hb : b+t ≤ L+c) : t*b ≤ L*c := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  calc
    (L+j)*b = L*b + j*b := Nat.add_mul _ _ _
    _ ≤ L*b + j*L := Nat.add_le_add_left (Nat.mul_le_mul_left j (by omega)) _
    _ = L*(b+j) := by ring
    _ ≤ L*c := Nat.mul_le_mul_left _ (by omega)

namespace Choice
variable {A : Finset V} {R : Finset (Finset V)} (hC : Choice G m g A R)
include hC

theorem rate_le {Z : Finset V} (hz : Z ∈ R) :
    rate G m g (A \ cup R) Z + 2 * Z.card ≤ 2*m + ∑ u ∈ A \ cup R, degIn G Z u := by
  have hm := hC.hG.hm
  have hi := hC.hG.big_card_le (hC.adm.1 Z hz)
  have lo := (hC.adm.1 Z hz).large
  have av := hC.adm.2.2 Z hz
  let W := Z.filter fun z => ∀ u ∈ A \ cup R, ¬ G.Adj z u
  have sub : Z ⊆ W ∪ ((A \ cup R).biUnion fun u => anchors G Z u) := by
    intro z hzZ
    by_cases h : ∀ u ∈ A \ cup R, ¬ G.Adj z u
    · exact mem_union_left _ (mem_filter.mpr ⟨hzZ, h⟩)
    push Not at h
    obtain ⟨u, hu, hu'⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_anchors.mpr ⟨hzZ, hu'.symm⟩⟩)
  have h1 := (card_le_card sub).trans (card_union_le _ _)
  have h2 : ((A \ cup R).biUnion fun u => anchors G Z u).card ≤
      ∑ u ∈ A \ cup R, degIn G Z u := card_biUnion_le
  unfold rate surplus
  unfold W at h1
  omega

theorem capacity {Z : Finset V} (hz : Z ∈ R) :
    (∑ z ∈ univ \ cup R, degIn G Z z) ≤ (m-g)*(2*g+1) := by
  have hm := hC.hG.hm
  have lo := (hC.adm.1 Z hz).large
  have hi := hC.hG.big_card_le (hC.adm.1 Z hz)
  rw [sum_degIn_comm]
  have h1 : ∀ z ∈ Z, degIn G (univ \ cup R) z ≤ m+g+1-Z.card := by
    intro z hzZ
    have h2 : degIn G (univ \ cup R) z ≤ (G.neighborFinset z \ Z).card := by
      refine card_le_card ?_
      intro t ht
      obtain ⟨h3, h4⟩ := mem_anchors.mp ht
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset z t).mpr h4,
        fun h => (mem_sdiff.mp h3).2 (mem_cup.mpr ⟨Z, hz, h⟩)⟩
    have h3 := hC.hG.out_le (hC.adm.1 Z hz) hzZ
    omega
  have b := sum_le_card_nsmul Z _ (m+g+1-Z.card) h1
  rw [smul_eq_mul] at b
  exact b.trans (product_bound (by omega) lo (by omega))

/-- The total charge required by the private sets exceeds the supply. -/
theorem false : False := by
  have hm := hC.hG.hm
  have hg := hC.hG.hg
  set A' := A \ cup R with hA'
  set V' := univ \ cup R with hV'
  set P := priv G A' R with hP
  have hA'V' : A' ⊆ V' := sdiff_subset_sdiff (subset_univ _) Subset.rfl
  have hPV' : ∀ u, P u ⊆ V' := fun u w hw => mem_sdiff.mpr ⟨mem_univ _, (mem_priv.mp hw).1⟩
  -- sizes
  have hn := hC.hG.card_eq hC.hA
  have hsplit := hC.card_split
  have hV'card : V'.card + (cup R).card = Fintype.card V := by
    rw [hV', card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  let r := rate G m g A'
  have hcup : (∑ Z ∈ R, r Z) + 2*(cup R).card ≤
      2*m*R.card + ∑ u ∈ A', degIn G (cup R) u := by
    have eq : (cup R).card = ∑ Z ∈ R, Z.card :=
      card_biUnion (t := id) (fun Z hZ Z' hZ' hne =>
        hC.hG.big_disjoint (hC.adm.1 Z hZ) (hC.adm.1 Z' hZ') hne)
    have h := sum_le_sum (s := R) (fun Z hZ => hC.rate_le hZ)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul,
      mul_comm R.card, sum_comm (s := R) (t := A')] at h
    rw [eq]
    simp_rw [hC.hG.split_contacts hC.adm.1]
    exact h
  -- every vertex outside the cliques is counted at least twice
  have hpoint : ∀ w ∈ V', 2 ≤ degIn G A' w + (if w ∈ A' then 1 else 0) +
      (A'.filter fun u => w ∈ P u).card := by
    intro w hw
    have hwR := (mem_sdiff.mp hw).2
    by_cases hwA : w ∈ A'
    · have : 0 < (A'.filter fun u => w ∈ P u).card :=
        card_pos.mpr ⟨w, mem_filter.mpr ⟨hwA, mem_priv.mpr ⟨hwR, Or.inl rfl⟩⟩⟩
      simp only [hwA, ite_true]; omega
    · have h1 : 1 ≤ degIn G A' w :=
        hC.dominates hwR (fun h => hwA (mem_sdiff.mpr ⟨h, hwR⟩))
      by_cases h2 : degIn G A' w = 1
      · obtain ⟨u, hu⟩ := card_eq_one.mp h2
        have huA : u ∈ A' := (mem_anchors.mp (by rw [hu]; exact mem_singleton_self u)).1
        have : 0 < (A'.filter fun u => w ∈ P u).card :=
          card_pos.mpr ⟨u, mem_filter.mpr ⟨huA, mem_priv.mpr ⟨hwR, Or.inr ⟨hwA, hu⟩⟩⟩⟩
        omega
      · omega
  have hlower : 2 * V'.card ≤ ∑ u ∈ A', ((P u).card + degIn G V' u + 1) := by
    have h1 := card_nsmul_le_sum V' _ 2 hpoint
    rw [smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_degIn_comm V' A'] at h1
    have h2 : ∑ w ∈ V', (if w ∈ A' then 1 else 0) = A'.card := by
      rw [← card_filter]
      congr 1
      ext w
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => hA'V' h
    have h3 : ∑ w ∈ V', (A'.filter fun u => w ∈ P u).card = ∑ u ∈ A', (P u).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← card_filter]
      congr 1
      ext w
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun h => hPV' u h
    rw [h2, h3] at h1
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    omega
  let excess := fun u => (P u).card + 1 - (m-g)
  have hupper : (∑ u ∈ A', ((P u).card + degIn G V' u + 1)) +
      (∑ u ∈ A', degIn G (cup R) u) ≤ 2*m*A'.card + ∑ u ∈ A', excess u := by
    rw [← sum_add_distrib, mul_comm (2*m), ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro u hu
    have h := (degIn_le_degree (G := G) (V' ∪ cup R) u).trans (hC.hG.deg u)
    rw [degIn_union (show Disjoint V' (cup R) from sdiff_disjoint)] at h
    unfold excess
    omega
  have deficit : ∑ Z ∈ R, r Z < ∑ u ∈ A', excess u := by
    have e : 2*(m*A.card) = 2*m*A'.card + 2*m*R.card := by rw [← hsplit]; ring
    omega
  let scale := (m-g)*(2*g+1)
  have hdemand : (∑ u ∈ A', excess u)*scale ≤ ∑ z ∈ V', charge G m g A R z := by
    rw [sum_mul]
    refine (sum_le_sum (s := A') (fun u hu => hC.private_charge hu)).trans ?_
    rw [← sum_biUnion]
    · exact sum_le_sum_of_subset (biUnion_subset.mpr fun u _ => hPV' u)
    · intro u hu u' hu' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw hw'
      rcases (mem_priv.mp hw).2 with rfl | ⟨h1, h2⟩
      · rcases (mem_priv.mp hw').2 with h3 | ⟨h3, -⟩
        · exact hne h3
        · exact h3 hu
      · rcases (mem_priv.mp hw').2 with rfl | ⟨-, h3⟩
        · exact h1 hu'
        · rw [h2] at h3; exact hne (singleton_injective h3)
  have hsupply : (∑ z ∈ V', charge G m g A R z) ≤ (∑ Z ∈ R, r Z)*scale := by
    unfold charge
    rw [sum_comm, sum_mul]
    apply sum_le_sum
    intro Z hZ
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (hC.capacity hZ)
  exact (not_lt_of_ge (hdemand.trans hsupply))
    (Nat.mul_lt_mul_of_pos_right deficit (Nat.mul_pos (by omega) (by omega)))

end Choice

/-- An independent set witnessing the bound for any positive gap g. -/
theorem independence_bound_gap (G : SimpleGraph V) [DecidableRel G.Adj] {m g : ℕ}
    (hg : 1 ≤ g) (hm : 5 * g + 3 ≤ m)
    (hdeg : ∀ v, G.degree v ≤ m + g) (hcf : G.CliqueFree (m + 1)) :
    ∃ J, Indep G J ∧ Fintype.card V ≤ m * J.card := by
  classical
  have key : ∀ R : Finset V, ∃ J ⊆ R, Indep G J ∧ R.card ≤ m * J.card := by
    intro R
    induction R using Finset.strongInduction with
    | H R ih =>
    by_contra hno
    push Not at hno
    let e : {x // x ∈ R} ↪ V := Function.Embedding.subtype _
    let G' : SimpleGraph {x // x ∈ R} := G.comap e
    have hind : ∀ J : Finset {x // x ∈ R}, Indep G' J → Indep G (J.map e) := by
      intro J hJ a ha b hb hab
      obtain ⟨a', ha', rfl⟩ := mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_map.mp hb
      exact hJ a' ha' b' hb' hab
    have hmin : MinFail G' m g := by
      refine ⟨hm, hg, ?_, hcf.comap ⟨(SimpleGraph.Embedding.comap e G).toCopy⟩, ?_, ?_⟩
      · intro v
        refine le_trans ?_ (hdeg v.1)
        rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
          ← card_map e]
        refine card_le_card ?_
        intro u hu
        obtain ⟨u', hu', rfl⟩ := mem_map.mp hu
        exact (G.mem_neighborFinset v.1 u'.1).mpr ((G'.mem_neighborFinset v u').mp hu')
      · intro S hS
        have hlt : S.map e ⊂ R := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x hx
            obtain ⟨x', -, rfl⟩ := mem_map.mp hx
            exact x'.2
          · intro heq
            apply hS
            ext x
            simp only [mem_univ, iff_true]
            have : e x ∈ S.map e := by rw [heq]; exact x.2
            exact (mem_map' e).mp this
        obtain ⟨J, hJS, hJ, hc⟩ := ih _ hlt
        refine ⟨J.subtype (· ∈ R), ?_, ?_, ?_⟩
        · intro x hx
          have := hJS (mem_subtype.mp hx)
          exact (mem_map' e).mp this
        · intro a ha b hb hab
          exact hJ a.1 (mem_subtype.mp ha) b.1 (mem_subtype.mp hb) hab
        · rw [card_map] at hc
          rw [card_subtype, filter_true_of_mem (fun x hx => hlt.1 (hJS hx))]
          exact hc
      · intro J hJ
        have h1 := hno (J.map e) (by
          intro x hx
          obtain ⟨x', -, rfl⟩ := mem_map.mp hx
          exact x'.2) (hind J hJ)
        rw [card_map] at h1
        simpa using h1
    obtain ⟨A, S, hC⟩ := hmin.exists_choice
    exact hC.false
  obtain ⟨J, -, hJ, hc⟩ := key univ
  exact ⟨J, hJ, by rwa [card_univ] at hc⟩

/-- **Theorem A.** If `m ≥ 8`, `Δ(G) ≤ m + 1` and `G` has no `K_{m+1}`, then some independent set
`J` has `|V(G)| ≤ m |J|`.  With `m = D - 1` this is `α ≥ n / (D - 1)` for `D ≥ 9`. -/
theorem independence_bound (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 8 ≤ m)
    (hdeg : ∀ v, G.degree v ≤ m + 1) (hcf : G.CliqueFree (m + 1)) :
    ∃ J, Indep G J ∧ Fintype.card V ≤ m * J.card := by
  exact independence_bound_gap G (g := 1) le_rfl hm hdeg hcf

/-- **Corollary B.** A counterexample to BK at `Δ = 9` has at most `8 α` vertices. -/
theorem Counterexample.card_le {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : Counterexample G) {A : Finset V} (hA : MaxIndep G A) :
    Fintype.card V ≤ 8 * A.card := by
  classical
  obtain ⟨J, hJ, hc⟩ := independence_bound G (m := 8) le_rfl hG.degree_le hG.cliqueFree
  exact hc.trans (Nat.mul_le_mul_left 8 (hA.maximum J hJ))

end BK9
