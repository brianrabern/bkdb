import Hall
open Finset
namespace BK9.F
open MuleLemmas MuleLists Reverse K6Free
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem fill {Q : Finset V} {c : V → ℕ} (good : Good G c (univ \ Q)) {g : Q → ℕ}
    (inj : Function.Injective g) (legal : ∀ i, g i ∈ range 8 \ seen G c (univ \ Q) i.val) :
    ColOn G univ 8 := by
  let f := fun v => if h : v ∈ Q then g ⟨v,h⟩ else c v
  have cross : ∀ u, ∀ hu : u ∈ Q, ∀ v ∉ Q, G.Adj u v → g ⟨u,hu⟩ ≠ c v := by
    intro u hu v hv e h
    exact (mem_sdiff.mp (legal ⟨u,hu⟩)).2
      (mem_seen.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩,e,h.symm⟩)
  refine ⟨f,?_,?_⟩
  · intro u uh
    by_cases h : u ∈ Q
    · simpa [f,h] using mem_range.mp (mem_sdiff.mp (legal ⟨u,h⟩)).1
    · simpa [f,h] using good.1 u (mem_sdiff.mpr ⟨uh,h⟩)
  · intro u uh v vh e
    by_cases hu : u ∈ Q <;> by_cases hv : v ∈ Q <;> simp only [f,hu,hv,dite_true,dite_false]
    · exact fun eq => e.ne (congrArg Subtype.val (inj eq))
    · exact cross u hu v hv e
    · exact (cross v hv u hu e.symm).symm
    · exact good.2 u (mem_sdiff.mpr ⟨uh,hu⟩) v (mem_sdiff.mpr ⟨vh,hv⟩) e

/-- C002. If x misses two members of a clique, at most two colours
are available outside it, for each colouring with x deleted. -/
theorem two_colours (m : Minimum G) {Q : Finset V} {n : ℕ} (q : G.IsNClique n Q)
    {x a b : V} (hx : x ∉ Q) (ha : a ∈ Q) (hb : b ∈ Q) (ab : a ≠ b)
    (xa : ¬ G.Adj x a) (xb : ¬ G.Adj x b)
    {c : V → ℕ} (hc : Good G c (univ.erase x)) :
    (range 8 \ seen G c ((univ \ Q).erase x) x).card ≤ 2 := by
  let R := (univ \ Q).erase x
  have ex : x ∈ univ \ Q := mem_sdiff.mpr ⟨mem_univ _,hx⟩
  have sub : R ⊆ univ.erase x := erase_subset_erase x (subset_univ _)
  have mem (i : Q) : i.val ∈ univ.erase x :=
    mem_erase.mpr ⟨fun e => hx (e ▸ i.property),mem_univ _⟩
  let L (i : Q) := range 8 \ seen G c R i.val
  let f (i : Q) := c i.val
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    exact by_contra fun ne => hc.2 _ (mem i) _ (mem j) (q.isClique i.property j.property ne) e
  have legal : ∀ i, f i ∈ L i := by
    intro i
    refine mem_sdiff.mpr ⟨mem_range.mpr (hc.1 _ (mem i)),?_⟩
    intro s
    obtain ⟨y,hy,e,h⟩ := mem_seen.mp s
    exact hc.2 _ (mem i) _ (sub hy) e h.symm
  refine two_missed inj legal (fun i => G.Adj x i.val) ?_ ?_
    (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) xa xb (fun e => ab (congrArg Subtype.val e))
  · intro i
    change Fintype.card Q ≤ (range 8 \ seen G c R i.val).card + _
    rw [Fintype.card_coe,q.card_eq]
    have d := outer q i.property
    have k := m.degree_le i.val
    have h := degIn_insert_of_notMem (G := G) (x := i.val) (notMem_erase x (univ \ Q))
    rw [insert_erase ex] at h
    have l := le_card_sdiff (seen G c R i.val) (range 8)
    rw [card_range] at l
    have r := card_seen_le (G := G) c R i.val
    change degIn G (univ \ Q) i.val = degIn G R i.val + _ at h
    split
    · rename_i e
      rw [ite_eq_left e.symm] at h
      omega
    · rename_i e
      rw [ite_eq_right (fun k => e k.symm)] at h
      omega
  · intro t ht
    rintro ⟨g,gi,gl⟩
    have d := extend_one (hc.mono sub) (notMem_erase x (univ \ Q))
      (mem_range.mp (mem_sdiff.mp ht).1) (mem_sdiff.mp ht).2
    rw [insert_erase ex] at d
    apply m.crit.1
    refine fill d gi ?_
    intro i
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp (gl i).1).1,?_⟩
    intro h
    obtain ⟨y,hy,e,ey⟩ := mem_seen.mp h
    by_cases eq : y = x
    · subst y
      rw [Function.update_self] at ey
      exact (gl i).2 e.symm ey.symm
    rw [Function.update_of_ne eq] at ey
    exact (mem_sdiff.mp (gl i).1).2 (mem_seen.mpr ⟨y,mem_erase.mpr ⟨eq,hy⟩,e,ey⟩)

theorem three (m : Minimum G) {Q : Finset V} {n : ℕ} (q : G.IsNClique n Q)
    {x a b : V} (hx : x ∉ Q) (ha : a ∈ Q) (hb : b ∈ Q) (ab : a ≠ b)
    (xa : ¬ G.Adj x a) (xb : ¬ G.Adj x b) : degIn G Q x ≤ 3 := by
  obtain ⟨c,hc⟩ := m.crit.2 x (mem_univ _)
  have small := two_colours m q hx ha hb ab xa xb (c := c) hc
  have h := le_card_sdiff (seen G c ((univ \ Q).erase x) x) (range 8)
  rw [card_range] at h
  have seenle := (card_seen_le (G := G) c ((univ \ Q).erase x) x).trans
    (degIn_mono (erase_subset _ _) x)
  have total := deg_compl m.childMinimal Q x
  omega
end BK9.F
