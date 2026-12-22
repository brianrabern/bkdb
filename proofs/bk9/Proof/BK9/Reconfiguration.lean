import BK9.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# The mobile graph is claw-free (finding 12, §1)

Source: `findings/12-mobile-claws.md`, §1, "A claw-free criterion for a family of independent
sets".

`S` is a family of maximum independent sets of `G` that covers the vertices, is connected under
single replacements inside `S`, in which every outside vertex has at most two neighbours in the
set ("anchors"), and in which a vertex with exactly one anchor can always replace it.  If in every
state the vertices with two anchors induce neither a diamond nor a six-cycle, then `G` has no
induced claw.

Nothing is quoted: the only inputs are the fields of `ExchangeFamily` and the two exclusions.
The two exclusions are what Gallai's theorem supplies in the application.
-/

open Finset

namespace BK9

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One replacement inside the family `S`. -/
def Step (S : Set (Finset V)) (A B : Finset V) : Prop :=
  B ∈ S ∧ ∃ x ∈ A, ∃ y ∉ A, B = insert y (A.erase x)

/-- Properties 1 and 2 of finding 12, §1. -/
structure ExchangeFamily (S : Set (Finset V)) : Prop where
  indep : ∀ J ∈ S, ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b
  maximum : ∀ J ∈ S, ∀ K : Finset V, (∀ a ∈ K, ∀ b ∈ K, ¬ G.Adj a b) → K.card ≤ J.card
  cover : ∀ v, ∃ J ∈ S, v ∈ J
  connected : ∀ J ∈ S, ∀ K ∈ S, Relation.ReflTransGen (Step S) J K
  atMostTwo : ∀ J ∈ S, ∀ v ∉ J, (anchors G J v).card ≤ 2
  move : ∀ J ∈ S, ∀ v ∉ J, ∀ u, anchors G J v = {u} → insert v (J.erase u) ∈ S

variable {G}

namespace ExchangeFamily

variable {S : Set (Finset V)} (hS : ExchangeFamily G S)
include hS

/-- An outside vertex has an anchor, since the state is a maximum independent set. -/
theorem anchors_pos {J : Finset V} (hJ : J ∈ S) {v : V} (hv : v ∉ J) :
    1 ≤ (anchors G J v).card := by
  by_contra hlt
  have h0 : anchors G J v = ∅ := card_eq_zero.mp (by omega)
  have hno : ∀ u ∈ J, ¬ G.Adj v u := fun u hu h => by
    have : u ∈ anchors G J v := mem_anchors.mpr ⟨hu, h⟩
    simp [h0] at this
  have := hS.maximum J hJ (insert v J) (by
    intro a ha b hb hab
    rcases mem_insert.mp ha with h1 | h1 <;> rcases mem_insert.mp hb with h2 | h2
    · exact hab.ne (h1.trans h2.symm)
    · exact hno b h2 (h1 ▸ hab)
    · exact hno a h1 (h2 ▸ hab.symm)
    · exact hS.indep J hJ a h1 b h2 hab)
  rw [card_insert_of_notMem hv] at this
  omega

/-- A *double* is an outside vertex with two anchors; every other outside vertex is single. -/
theorem single_or_double {J : Finset V} (hJ : J ∈ S) {v : V} (hv : v ∉ J) :
    (∃ u, anchors G J v = {u}) ∨ (anchors G J v).card = 2 := by
  have h1 := hS.anchors_pos hJ hv
  have h2 := hS.atMostTwo J hJ v hv
  rcases Nat.lt_or_ge (anchors G J v).card 2 with h | h
  · exact Or.inl (card_eq_one.mp (by omega))
  · exact Or.inr (by omega)

/-- **Support rule, single/double.** An adjacent single and double share an anchor. -/
theorem single_double_share {J : Finset V} (hJ : J ∈ S) {v w u : V} (hv : v ∉ J) (hw : w ∉ J)
    (hvw : G.Adj v w) (hvu : anchors G J v = {u}) (hw2 : (anchors G J w).card = 2) :
    u ∈ anchors G J w := by
  by_contra hu
  have hJ' := hS.move J hJ v hv u hvu
  have hw' : w ∉ insert v (J.erase u) := by
    simp only [mem_insert, mem_erase, not_or, not_and]
    exact ⟨hvw.ne', fun _ => hw⟩
  have hsub : insert v (anchors G J w) ⊆ anchors G (insert v (J.erase u)) w := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_anchors.mpr ⟨mem_insert_self _ _, hvw.symm⟩
    · have hxJ := mem_anchors.mp hx
      have hxu : x ≠ u := fun h => hu (h ▸ hx)
      exact mem_anchors.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hxu, hxJ.1⟩), hxJ.2⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (fun h => hv (mem_anchors.mp h).1), hw2] at hcard
  have := hS.atMostTwo _ hJ' w hw'
  omega

/-- The path argument behind the support rule for two doubles: adjacent doubles with disjoint
supports can never be selected later. -/
theorem no_path_of_disjoint {v w : V} (hvw : G.Adj v w) {K : Finset V} (hvK : v ∈ K) :
    ∀ {J : Finset V}, Relation.ReflTransGen (Step S) J K → J ∈ S → v ∉ J → w ∉ J →
      (anchors G J v).card = 2 → (anchors G J w).card = 2 →
      Disjoint (anchors G J v) (anchors G J w) → False := by
  intro J hpath
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ hv; exact absurd hvK hv
  | @head J J₁ hstep _ ih =>
    intro hJ hv hw hv2 hw2 hdis
    obtain ⟨hJ₁, x, hxJ, y, hyJ, rfl⟩ := hstep
    -- a double cannot be the incoming vertex
    have key : ∀ t : V, t ∉ J → (anchors G J t).card = 2 → t ∉ insert y (J.erase x) := by
      intro t ht ht2 hmem
      have hsub : anchors G J t ⊆ {x} := by
        intro a ha
        have haJ := mem_anchors.mp ha
        by_contra hax
        have hax' : a ≠ x := fun h => hax (mem_singleton.mpr h)
        exact hS.indep _ hJ₁ t hmem a
          (mem_insert_of_mem (mem_erase.mpr ⟨hax', haJ.1⟩)) haJ.2
      have := card_le_card hsub
      simp at this
      omega
    have hv₁ := key v hv hv2
    have hw₁ := key w hw hw2
    -- supports after the move
    have keep : ∀ t a : V, a ∈ anchors G J t → a ≠ x → a ∈ anchors G (insert y (J.erase x)) t := by
      intro t a ha hax
      have haJ := mem_anchors.mp ha
      exact mem_anchors.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hax, haJ.1⟩), haJ.2⟩
    have back : ∀ t a : V, a ∈ anchors G (insert y (J.erase x)) t → a = y ∨ a ∈ anchors G J t := by
      intro t a ha
      have h := mem_anchors.mp ha
      rcases mem_insert.mp h.1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (mem_anchors.mpr ⟨(mem_erase.mp h1).2, h.2⟩)
    -- a double gaining `y` must lose `x`
    have gain : ∀ t : V, t ∉ insert y (J.erase x) → (anchors G J t).card = 2 →
        y ∈ anchors G (insert y (J.erase x)) t → x ∈ anchors G J t := by
      intro t ht ht2 hy
      by_contra hx
      have hsub : insert y (anchors G J t) ⊆ anchors G (insert y (J.erase x)) t := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact hy
        · exact keep t a ha (fun h => hx (h ▸ ha))
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem (fun h => hyJ (mem_anchors.mp h).1), ht2] at h1
      have := hS.atMostTwo _ hJ₁ t ht
      omega
    have nogain : ∀ t : V, t ∉ insert y (J.erase x) → (anchors G J t).card = 2 →
        x ∉ anchors G J t → (anchors G (insert y (J.erase x)) t).card = 2 := by
      intro t ht ht2 hx
      have hsub : anchors G J t ⊆ anchors G (insert y (J.erase x)) t :=
        fun a ha => keep t a ha (fun h => hx (h ▸ ha))
      have h1 := card_le_card hsub
      have h2 := hS.atMostTwo _ hJ₁ t ht
      omega
    have hdis₁ : Disjoint (anchors G (insert y (J.erase x)) v)
        (anchors G (insert y (J.erase x)) w) := by
      rw [Finset.disjoint_left]
      intro a hav haw
      rcases back v a hav with rfl | h1
      · exact Finset.disjoint_left.mp hdis (gain v hv₁ hv2 hav) (gain w hw₁ hw2 haw)
      · rcases back w a haw with rfl | h2
        · exact hyJ (mem_anchors.mp h1).1
        · exact Finset.disjoint_left.mp hdis h1 h2
    rcases hS.single_or_double hJ₁ hv₁ with ⟨u, hu⟩ | hv2'
    · -- `v` lost an anchor, so `w` did not
      have hxv : x ∈ anchors G J v := by
        by_contra hx
        have := nogain v hv₁ hv2 hx
        rw [hu] at this
        simp at this
      have hxw : x ∉ anchors G J w := Finset.disjoint_left.mp hdis hxv
      have hw2' := nogain w hw₁ hw2 hxw
      have := hS.single_double_share hJ₁ hv₁ hw₁ hvw hu hw2'
      exact Finset.disjoint_left.mp hdis₁ (by rw [hu]; exact mem_singleton_self u) this
    · rcases hS.single_or_double hJ₁ hw₁ with ⟨u, hu⟩ | hw2'
      · have := hS.single_double_share hJ₁ hw₁ hv₁ hvw.symm hu hv2'
        exact Finset.disjoint_left.mp hdis₁ this (by rw [hu]; exact mem_singleton_self u)
      · exact ih hJ₁ hv₁ hw₁ hv2' hw2' hdis₁

/-- **Support rule, double/double.** Adjacent doubles share an anchor. -/
theorem double_double_share {J : Finset V} (hJ : J ∈ S) {v w : V} (hv : v ∉ J) (hw : w ∉ J)
    (hvw : G.Adj v w) (hv2 : (anchors G J v).card = 2) (hw2 : (anchors G J w).card = 2) :
    ∃ u, u ∈ anchors G J v ∧ u ∈ anchors G J w := by
  by_contra hno
  obtain ⟨K, hK, hvK⟩ := hS.cover v
  refine hS.no_path_of_disjoint hvw hvK (hS.connected J hJ K hK) hJ hv hw hv2 hw2 ?_
  rw [Finset.disjoint_left]
  exact fun u h1 h2 => hno ⟨u, h1, h2⟩

/-- Both support rules together: if `w` is double and adjacent to the outside vertex `v`, they
share an anchor. -/
theorem share_of_double {J : Finset V} (hJ : J ∈ S) {v w : V} (hv : v ∉ J) (hw : w ∉ J)
    (hvw : G.Adj v w) (hw2 : (anchors G J w).card = 2) :
    ∃ u, u ∈ anchors G J v ∧ u ∈ anchors G J w := by
  rcases hS.single_or_double hJ hv with ⟨u, hu⟩ | hv2
  · exact ⟨u, by rw [hu]; exact mem_singleton_self u, hS.single_double_share hJ hv hw hvw hu hw2⟩
  · exact hS.double_double_share hJ hv hw hvw hv2 hw2

end ExchangeFamily

/-- An induced claw with centre `z` and leaves `a, b, c`. -/
structure IsClaw (G : SimpleGraph V) (z a b c : V) : Prop where
  za : G.Adj z a
  zb : G.Adj z b
  zc : G.Adj z c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  nab : ¬ G.Adj a b
  nac : ¬ G.Adj a c
  nbc : ¬ G.Adj b c

namespace IsClaw

omit [DecidableEq V] [DecidableRel G.Adj]

theorem rotate {z a b c : V} (h : IsClaw G z a b c) : IsClaw G z b c a :=
  ⟨h.zb, h.zc, h.za, h.bc, h.ab.symm, h.ac.symm, h.nbc, fun t => h.nab t.symm,
    fun t => h.nac t.symm⟩

theorem swap {z a b c : V} (h : IsClaw G z a b c) : IsClaw G z a c b :=
  ⟨h.za, h.zc, h.zb, h.ac, h.ab, h.bc.symm, h.nac, h.nab, fun t => h.nbc t.symm⟩

end IsClaw

namespace ExchangeFamily

variable {S : Set (Finset V)} (hS : ExchangeFamily G S)
include hS

/-- No state contains two leaves of a claw. -/
theorem no_two_leaves {z a b c : V} (h : IsClaw G z a b c) {J : Finset V} (hJ : J ∈ S)
    (ha : a ∈ J) (hb : b ∈ J) : False := by
  have hz : z ∉ J := fun hz => hS.indep J hJ z hz a ha h.za
  have hsub : ({a, b} : Finset V) ⊆ anchors G J z := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_anchors.mpr ⟨ha, h.za⟩
    · rw [mem_singleton] at hx
      exact mem_anchors.mpr ⟨hx ▸ hb, hx ▸ h.zb⟩
  have hab : ({a, b} : Finset V).card = 2 := card_pair h.ab
  have hz2 := hS.atMostTwo J hJ z hz
  have heq : ({a, b} : Finset V) = anchors G J z := eq_of_subset_of_card_le hsub (by omega)
  have hc : c ∉ J := by
    intro hc
    have : c ∈ ({a, b} : Finset V) := heq ▸ mem_anchors.mpr ⟨hc, h.zc⟩
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1
    · exact h.ac h1.symm
    · exact h.bc h1.symm
  obtain ⟨u, hu1, hu2⟩ := hS.share_of_double hJ hc hz h.zc.symm (by rw [← heq, hab])
  rw [← heq] at hu2
  have huc := (mem_anchors.mp hu1).2
  simp only [mem_insert, mem_singleton] at hu2
  rcases hu2 with rfl | rfl
  · exact h.nac huc.symm
  · exact h.nbc huc.symm

/-- If one leaf is selected, another leaf is double. -/
theorem leaf_double {z a b c : V} (h : IsClaw G z a b c) {J : Finset V} (hJ : J ∈ S)
    (ha : a ∈ J) : b ∉ J ∧ (anchors G J b).card = 2 := by
  have hb : b ∉ J := fun hb => hS.no_two_leaves h hJ ha hb
  refine ⟨hb, ?_⟩
  rcases hS.single_or_double hJ hb with ⟨u, hu⟩ | h2
  · exfalso
    have hua : a ≠ u := by
      rintro rfl
      have : a ∈ anchors G J b := by rw [hu]; exact mem_singleton_self a
      exact h.nab (mem_anchors.mp this).2.symm
    exact hS.no_two_leaves h (hS.move J hJ b hb u hu)
      (mem_insert_of_mem (mem_erase.mpr ⟨hua, ha⟩)) (mem_insert_self _ _)
  · exact h2

/-- The witness opposite a selected leaf `a`: a selected vertex adjacent to the centre and to the
other two leaves, but not to `a`. -/
theorem exists_witness {z a b c : V} (h : IsClaw G z a b c) {J : Finset V} (hJ : J ∈ S)
    (ha : a ∈ J) : z ∉ J ∧ (anchors G J z).card = 2 ∧
      ∃ x ∈ J, G.Adj z x ∧ G.Adj x b ∧ G.Adj x c ∧ ¬ G.Adj x a ∧ x ≠ a := by
  have hz : z ∉ J := fun hz => hS.indep J hJ z hz a ha h.za
  obtain ⟨hb, hb2⟩ := hS.leaf_double h hJ ha
  obtain ⟨hc, hc2⟩ := hS.leaf_double h.swap hJ ha
  have haz : a ∈ anchors G J z := mem_anchors.mpr ⟨ha, h.za⟩
  obtain ⟨x, hxz, hxb⟩ := hS.share_of_double hJ hz hb h.zb hb2
  obtain ⟨y, hyz, hyc⟩ := hS.share_of_double hJ hz hc h.zc hc2
  have hxa : x ≠ a := by
    rintro rfl; exact h.nab (mem_anchors.mp hxb).2.symm
  have hya : y ≠ a := by
    rintro rfl; exact h.nac (mem_anchors.mp hyc).2.symm
  have hsub : ({a, x} : Finset V) ⊆ anchors G J z := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact haz
    · rw [mem_singleton] at ht; exact ht ▸ hxz
  have hcard : ({a, x} : Finset V).card = 2 := card_pair hxa.symm
  have hz2 := hS.atMostTwo J hJ z hz
  have heq : ({a, x} : Finset V) = anchors G J z := eq_of_subset_of_card_le hsub (by omega)
  have hyx : y = x := by
    have : y ∈ ({a, x} : Finset V) := heq ▸ hyz
    simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left hya
  subst hyx
  have hy := mem_anchors.mp hyz
  exact ⟨hz, by rw [← heq, hcard], y, hy.1, hy.2, (mem_anchors.mp hxb).2.symm,
    (mem_anchors.mp hyc).2.symm, fun hadj => hS.indep J hJ y hy.1 a ha hadj, hya⟩

/-- If the centre of a claw is selected, its leaves are all double. -/
theorem leaf_double_of_centre {z a b c : V} (h : IsClaw G z a b c) {K : Finset V} (hK : K ∈ S)
    (hz : z ∈ K) : a ∉ K ∧ (anchors G K a).card = 2 := by
  have haK : a ∉ K := fun ha => hS.indep K hK z hz a ha h.za
  have hbK : b ∉ K := fun hb => hS.indep K hK z hz b hb h.zb
  refine ⟨haK, ?_⟩
  rcases hS.single_or_double hK haK with ⟨u, hu⟩ | h2
  · exfalso
    have hzu : z = u := by
      have : z ∈ anchors G K a := mem_anchors.mpr ⟨hz, h.za.symm⟩
      rw [hu] at this; exact mem_singleton.mp this
    subst hzu
    have hK' := hS.move K hK a haK z hu
    obtain ⟨-, hb2⟩ := hS.leaf_double h hK' (mem_insert_self _ _)
    have hsub : insert z (anchors G (insert a (K.erase z)) b) ⊆ anchors G K b := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact mem_anchors.mpr ⟨hz, h.zb.symm⟩
      · have ht' := mem_anchors.mp ht
        rcases mem_insert.mp ht'.1 with rfl | h1
        · exact absurd ht'.2.symm h.nab
        · exact mem_anchors.mpr ⟨(mem_erase.mp h1).2, ht'.2⟩
    have hzn : z ∉ anchors G (insert a (K.erase z)) b := by
      intro hmem
      rcases mem_insert.mp (mem_anchors.mp hmem).1 with h1 | h1
      · exact h.za.ne h1
      · exact (mem_erase.mp h1).1 rfl
    have h3 := card_le_card hsub
    rw [card_insert_of_notMem hzn, hb2] at h3
    have := hS.atMostTwo K hK b hbK
    omega
  · exact h2

/-- No two vertices that are double in some state, and lie together with two further doubles in an
induced diamond. -/
def NoDoubleDiamond (_ : ExchangeFamily G S) : Prop :=
  ∀ J ∈ S, ∀ p q r s : V,
    (∀ t ∈ ({p, q, r, s} : Finset V), t ∉ J ∧ (anchors G J t).card = 2) →
    G.Adj p q → G.Adj p r → G.Adj q r → G.Adj p s → G.Adj q s → r ≠ s → G.Adj r s

/-- No six doubles of a state induce a six-cycle `p₁p₂p₃p₄p₅p₆`. -/
def NoDoubleHexagon (_ : ExchangeFamily G S) : Prop :=
  ∀ J ∈ S, ∀ p₁ p₂ p₃ p₄ p₅ p₆ : V,
    (∀ t ∈ ({p₁, p₂, p₃, p₄, p₅, p₆} : Finset V), t ∉ J ∧ (anchors G J t).card = 2) →
    [p₁, p₂, p₃, p₄, p₅, p₆].Nodup →
    G.Adj p₁ p₂ → G.Adj p₂ p₃ → G.Adj p₃ p₄ → G.Adj p₄ p₅ → G.Adj p₅ p₆ → G.Adj p₆ p₁ →
    ¬ G.Adj p₁ p₃ → ¬ G.Adj p₁ p₄ → ¬ G.Adj p₁ p₅ → ¬ G.Adj p₂ p₄ → ¬ G.Adj p₂ p₅ →
    ¬ G.Adj p₂ p₆ → ¬ G.Adj p₃ p₅ → ¬ G.Adj p₃ p₆ → ¬ G.Adj p₄ p₆ → False

/-- Two witnesses of a claw are nonadjacent: in the state selecting the third leaf `a`, an edge
between them completes a diamond of doubles. -/
theorem witnesses_not_adj (hD : hS.NoDoubleDiamond) {z a b c xb xc : V} (h : IsClaw G z a b c)
    (hzb : G.Adj z xb) (hba : G.Adj xb a) (hbc : G.Adj xb c)
    (hzc : G.Adj z xc) (hca : G.Adj xc a) (hcb : G.Adj xc b) (hcc : ¬ G.Adj xc c) :
    ¬ G.Adj xb xc := by
  intro hadj
  obtain ⟨J, hJ, ha⟩ := hS.cover a
  obtain ⟨hz, hz2, -⟩ := hS.exists_witness h hJ ha
  obtain ⟨hb, hb2⟩ := hS.leaf_double h hJ ha
  obtain ⟨hc, hc2⟩ := hS.leaf_double h.swap hJ ha
  -- a vertex seeing the selected leaf `a` and a double leaf missing `a` is double
  have dbl : ∀ x l : V, G.Adj x a → G.Adj x l → ¬ G.Adj l a → l ∉ J →
      (anchors G J l).card = 2 → x ∉ J ∧ (anchors G J x).card = 2 := by
    intro x l hxa hxl hla hl hl2
    have hx : x ∉ J := fun hx => hS.indep J hJ x hx a ha hxa
    refine ⟨hx, ?_⟩
    rcases hS.single_or_double hJ hx with ⟨u, hu⟩ | h2
    · exfalso
      have hau : a = u := by
        have : a ∈ anchors G J x := mem_anchors.mpr ⟨ha, hxa⟩
        rw [hu] at this; exact mem_singleton.mp this
      subst hau
      exact hla (mem_anchors.mp (hS.single_double_share hJ hx hl hxl hu hl2)).2
    · exact h2
  have hxb := dbl xb c hba hbc (fun t => h.nac t.symm) hc hc2
  have hxc := dbl xc b hca hcb (fun t => h.nab t.symm) hb hb2
  have hne : xc ≠ c := by
    rintro rfl; exact h.nbc hcb.symm
  refine hcc (hD J hJ z xb xc c ?_ hzb hzc hadj h.zc hbc hne)
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨hz, hz2⟩
  · exact hxb
  · exact hxc
  · exact ⟨hc, hc2⟩

/-- **Finding 12, §1.** Under properties 1–3 the graph has no induced claw. -/
theorem clawFree (hD : hS.NoDoubleDiamond) (hH : hS.NoDoubleHexagon) (z a b c : V) :
    ¬ IsClaw G z a b c := by
  intro h
  obtain ⟨Ja, hJa, haJ⟩ := hS.cover a
  obtain ⟨Jb, hJb, hbJ⟩ := hS.cover b
  obtain ⟨Jc, hJc, hcJ⟩ := hS.cover c
  obtain ⟨-, -, xa, -, hza, hab, hac, haa, -⟩ := hS.exists_witness h hJa haJ
  obtain ⟨-, -, xb, -, hzb, hbc, hba, hbb, -⟩ := hS.exists_witness h.rotate hJb hbJ
  obtain ⟨-, -, xc, -, hzc, hca, hcb, hcc, -⟩ := hS.exists_witness h.rotate.rotate hJc hcJ
  have nbc : ¬ G.Adj xb xc := hS.witnesses_not_adj hD h hzb hba hbc hzc hca hcb hcc
  have nca : ¬ G.Adj xc xa := hS.witnesses_not_adj hD h.rotate hzc hcb hca hza hab hac haa
  have nab : ¬ G.Adj xa xb := hS.witnesses_not_adj hD h.rotate.rotate hza hac hab hzb hbc hba hbb
  have eab : xa ≠ xb := fun e => haa (e ▸ hba)
  have eac : xa ≠ xc := fun e => haa (e ▸ hca)
  have ebc : xb ≠ xc := fun e => hbb (e ▸ hcb)
  -- the witnesses are the leaves of a second claw at `z`
  have h' : IsClaw G z xa xb xc :=
    ⟨hza, hzb, hzc, eab, eac, ebc, nab, fun t => nca t.symm, nbc⟩
  obtain ⟨K, hK, hz⟩ := hS.cover z
  have d1 := hS.leaf_double_of_centre h hK hz
  have d2 := hS.leaf_double_of_centre h.rotate hK hz
  have d3 := hS.leaf_double_of_centre h.rotate.rotate hK hz
  have e1 := hS.leaf_double_of_centre h' hK hz
  have e2 := hS.leaf_double_of_centre h'.rotate hK hz
  have e3 := hS.leaf_double_of_centre h'.rotate.rotate hK hz
  -- leaves and witnesses form the six-cycle `a, xb, c, xa, b, xc`
  have l1 : a ≠ xa := by rintro rfl; exact h.nab hab
  have l2 : b ≠ xb := by rintro rfl; exact h.nbc hbc
  have l3 : c ≠ xc := by rintro rfl; exact h.nac hca.symm
  refine hH K hK a xb c xa b xc ?_ ?_ hba.symm hbc hac.symm hab hcb.symm hca
    h.nac (fun t => haa t.symm) h.nab (fun t => nab t.symm) hbb nbc (fun t => h.nbc t.symm)
    (fun t => hcc t.symm) (fun t => nca t.symm)
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [d1, e2, d3, e1, d2, e3]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hba.ne', h.ac, l1, h.ab, hca.ne'⟩, ⟨hbc.ne, eab.symm, l2.symm, ebc⟩,
      ⟨hac.ne', h.bc.symm, l3⟩, ⟨hab.ne, eac⟩, hcb.ne'⟩

end ExchangeFamily

end BK9
