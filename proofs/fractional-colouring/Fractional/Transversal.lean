import Fractional.Sampling

/-!
# Completing an outside choice

The only transversal input below is the four-element case of the
Aharoni–Berger–Ziv fractional transversal theorem. To pass from four
to variable class sizes, repeatedly delete one uniformly chosen
vertex of an oversized class, and average the resulting covers.
-/

open Finset
open scoped Classical
noncomputable section
namespace FractionalNine

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Four-element fractional independent transversal theorem, in the
form used by Edwards and King. K indexes disjoint four-cliques. Each
vertex has at most two neighbours in the other classes. The law is
supported on stable sets in their union and has uniform marginals. -/
def ABZ (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (M : Finset (Finset V)) (K : Finset V → Finset V),
    (∀ B ∈ M, G.IsNClique 4 (K B)) →
    (∀ B ∈ M, ∀ D ∈ M, B ≠ D → Disjoint (K B) (K D)) →
    (∀ B ∈ M, ∀ x ∈ K B,
      (G.neighborFinset x ∩ (M.biUnion K \ K B)).card ≤ 2) →
    ∃ (I : Type) (_ : Fintype I) (μ : Law I) (S : I → Finset V),
      (∀ i, S i ⊆ M.biUnion K ∧ G.IsIndepSet ↑(S i)) ∧
      ∀ v ∈ M.biUnion K, μ.avg (fun i => bit (S i) v) = 1/4

namespace Transversal

variable {T : Finset V} {K : Finset V → Finset V}

def portion (C : Finset V) (v : V) : ℚ := if v ∈ C then 1 / C.card else 0

def Exact (G : SimpleGraph V) (T : Finset V) (K : Finset V → Finset V) : Prop :=
  ∃ p, Covers G 1 p ∧ (∀ v, Outside G v → p v = bit T v) ∧
    ∀ B, G.IsNClique 8 B → ∀ v ∈ B, p v = portion (K B) v

omit [DecidableRel G.Adj] [Fintype V] in
private lemma combine {I : Type} [Fintype I] (μ : Law I) (S : I → Finset V)
    (h : ∀ i, G.IsIndepSet ↑(S i)) :
    Covers G 1 (fun v => μ.avg (fun i => bit (S i) v)) := by
  refine ⟨I,inferInstance,S,μ.mass,h,μ.pos,μ.total.le,?_⟩
  intro v
  apply sum_le_sum
  intro i _
  unfold bit
  split <;> simp_all

omit [DecidableRel G.Adj] in
lemma avail_iff {B : Finset V} {x : V} :
    x ∈ available G T B ↔ x ∈ B ∧ ∀ y ∈ T, ¬ G.Adj x y := by
  simp [available]

lemma unique_block (deg : ∀ v, G.degree v ≤ 9) (sep : Separated G)
    {B C : Finset V} {x : V} (hb : G.IsNClique 8 B) (hc : G.IsNClique 8 C)
    (hx : x ∈ B) (hy : x ∈ C) : B = C :=
  Subset.antisymm (large_inside deg sep hb.isClique (by rw [hb.card_eq]; decide) hc hx hy)
    (large_inside deg sep hc.isClique (by rw [hc.card_eq]; decide) hb hy hx)

def blocks (G : SimpleGraph V) := univ.filter (fun B => G.IsNClique 8 B)

private lemma four (deg : ∀ v, G.degree v ≤ 9) (sep : Separated G) (abz : ABZ G)
    (ht : Good G T) (hs : ∀ B, G.IsNClique 8 B → K B ⊆ available G T B)
    (hk : ∀ B, G.IsNClique 8 B → (K B).card = 4) : Exact G T K := by
  let M := blocks G
  let U := M.biUnion K
  have bm (B : Finset V) : B ∈ M ↔ G.IsNClique 8 B := by simp [M,blocks]
  have kin {B : Finset V} (h : B ∈ M) : K B ⊆ B :=
    fun _ hx => (avail_iff.mp (hs B ((bm B).mp h) hx)).1
  have kb : ∀ B ∈ M, G.IsNClique 4 (K B) := by
    intro B h
    have hb := (bm B).mp h
    exact ⟨fun _ hx _ hy => hb.isClique (kin h hx) (kin h hy),hk B hb⟩
  have kd : ∀ B ∈ M, ∀ D ∈ M, B ≠ D → Disjoint (K B) (K D) := by
    intro B hb D hd h
    exact disjoint_left.mpr fun x hx hy => h (unique_block deg sep
      ((bm B).mp hb) ((bm D).mp hd) (kin hb hx) (kin hd hy))
  have onlyK {B : Finset V} {x : V} (hb : G.IsNClique 8 B) (hx : x ∈ B) (hu : x ∈ U) :
      x ∈ K B := by
    obtain ⟨D,hd,hxD⟩ := mem_biUnion.mp hu
    have he := unique_block deg sep hb ((bm D).mp hd) hx (kin hd hxD)
    rwa [he]
  have kl : ∀ B ∈ M, ∀ x ∈ K B, (G.neighborFinset x ∩ (U \ K B)).card ≤ 2 := by
    intro B hb x hx
    have hB := (bm B).mp hb
    refine (card_le_card ?_).trans (outside_limit deg hB (kin hb hx))
    intro y hy
    obtain ⟨hadj,hy'⟩ := mem_inter.mp hy
    obtain ⟨hyU,hyK⟩ := mem_sdiff.mp hy'
    exact mem_sdiff.mpr ⟨mem_insert_of_mem hadj, fun hyB => hyK (onlyK hB hyB hyU)⟩
  obtain ⟨I,iI,μ,S,hS,hm⟩ := abz M K kb kd kl
  have cross (i) : ∀ x ∈ S i, ∀ y ∈ T, ¬ G.Adj x y := by
    intro x hx
    obtain ⟨B,hb,hxB⟩ := mem_biUnion.mp ((hS i).1 hx)
    exact (avail_iff.mp (hs B ((bm B).mp hb) hxB)).2
  have hi (i) : G.IsIndepSet ↑(S i ∪ T) := by
    intro x hx y hy he
    rcases mem_union.mp hx with h₁|h₁ <;> rcases mem_union.mp hy with h₂|h₂
    · exact (hS i).2 h₁ h₂ he
    · exact cross i x h₁ y h₂
    · exact fun e => cross i y h₂ x h₁ e.symm
    · exact ht.stable h₁ h₂ he
  refine ⟨_,combine μ _ hi,?_,?_⟩
  · intro v hv
    have hn (i) : v ∉ S i := by
      intro h
      obtain ⟨B,hb,hx⟩ := mem_biUnion.mp ((hS i).1 h)
      exact hv B ((bm B).mp hb) (kin hb hx)
    simpa only [bit,mem_union,hn,false_or] using μ.const (bit T v)
  intro B hb v hv
  have hn : v ∉ T := fun h => ht.outside _ h B hb hv
  simp only [bit,mem_union,hn,or_false,portion,hk B hb]
  by_cases hx : v ∈ K B
  · have h := hm v (mem_biUnion.mpr ⟨B,(bm B).mpr hb,hx⟩)
    norm_num [hx]
    exact h
  · have hn' (i) : v ∉ S i := fun h => hx (onlyK hb hv ((hS i).1 h))
    simp [hn',hx]

def uniform (C : Finset V) (h : 4 < C.card) : Law ↥C where
  mass := fun _ => 1 / C.card
  pos := fun _ => by positivity
  total := by
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_div_cancel₀]
    positivity

omit [Fintype V] in
lemma avg_erase (C : Finset V) (h : 4 < C.card) (v : V) :
    (uniform C h).avg (fun x => portion (C.erase x.val) v) = portion C v := by
  by_cases hv : v ∈ C
  · have hpos : (0 : ℚ) < C.card := by positivity
    have ht : (0 : ℚ) < (C.card - 1 : ℕ) := by
      exact_mod_cast (show 0 < C.card-1 by omega)
    have e (x : ↥C) : portion (C.erase x.val) v =
        (1 / (C.card-1 : ℕ) : ℚ) - if (⟨v,hv⟩ : ↥C) = x then (1 / (C.card-1 : ℕ) : ℚ) else 0 := by
      unfold portion
      rw [card_erase_of_mem x.property]
      simp only [mem_erase,hv,and_true,Subtype.ext_iff]
      by_cases he : v = x.val <;> simp [he]
    simp only [Law.avg,e,uniform,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,
      nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true]
    rw [portion,ite_eq_left hv]
    have hn : ((C.card - 1 : ℕ) : ℚ) = C.card - 1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    rw [hn] at ht ⊢
    field_simp
  · simp [portion,hv]

/-- Enlarge any class beyond four elements by averaging its one-vertex
deletions. The measure of the induction is total class size. -/
lemma vary (deg : ∀ v, G.degree v ≤ 9) (sep : Separated G) (abz : ABZ G)
    (ht : Good G T) (hs : ∀ B, G.IsNClique 8 B → K B ⊆ available G T B)
    (hk : ∀ B, G.IsNClique 8 B → 4 ≤ (K B).card) : Exact G T K := by
  generalize hm : (∑ B ∈ blocks G, (K B).card) = m
  induction m using Nat.strong_induction_on generalizing K with
  | ind m ih =>
    by_cases h : ∀ B, G.IsNClique 8 B → (K B).card = 4
    · exact four deg sep abz ht hs h
    push Not at h
    obtain ⟨C,hc,hne⟩ := h
    have h4 := hk C hc
    have hlt : 4 < (K C).card := by omega
    let J := fun (x : ↥(K C)) (B : Finset V) => if B = C then (K C).erase x.val else K B
    have hex (x : ↥(K C)) : Exact G T (J x) := by
      refine ih (∑ B ∈ blocks G, (J x B).card) ?_ ?_ ?_ rfl
      · rw [← hm]
        apply sum_lt_sum
        · intro B hb
          by_cases he : B = C
          · subst B; simp [J,card_erase_of_mem x.property]
          · simp [J,he]
        · refine ⟨C,by simp [blocks,hc],?_⟩
          simp only [J,ite_true,card_erase_of_mem x.property]
          omega
      · intro B hb
        by_cases he : B = C
        · subst B
          simp only [J,ite_true]
          exact (erase_subset _ _).trans (hs C hc)
        · simp only [J,ite_eq_right he]; exact hs B hb
      · intro B hb
        by_cases he : B = C
        · subst B; simp only [J,ite_true,card_erase_of_mem x.property]; omega
        · simp only [J,ite_eq_right he]; exact hk B hb
    unfold Exact at hex
    choose p hp ho hw using hex
    let μ := uniform (K C) hlt
    refine ⟨_,μ.mix hp,?_,?_⟩
    · intro v hv
      simp only [show ∀ x, p x v = bit T v from fun x => ho x v hv,Law.const]
    intro B hb v hv
    simp only [show ∀ x, p x v = portion (J x B) v from fun x => hw x B hb v hv]
    by_cases he : B = C
    · subst B; simp only [J,ite_true]; exact avg_erase _ hlt v
    · simp [J,he]

end Transversal

/-- Given a good outside set, add a fractional transversal of the
available parts of the blocks, obtaining all required marginals. -/
theorem complete (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v ≤ 9) (sep : Separated G) (abz : ABZ G)
    (T : Finset V) (ht : Good G T) : ∃ p, Completion G T p := by
  obtain ⟨p,hp,ho,hk⟩ := Transversal.vary (K := available G T) deg sep abz ht
    (fun _ _ => Subset.rfl) ht.space
  have hcard (B) (hb : G.IsNClique 8 B) : (4 : ℚ) ≤ (available G T B).card := by
    exact_mod_cast ht.space B hb
  have hsub (B) : available G T B ⊆ B := fun _ h => (Transversal.avail_iff.mp h).1
  refine ⟨p,hp,ho,?_,?_,?_⟩
  · intro B hb v hv
    rw [hk B hb v hv,Transversal.portion]
    split
    · exact one_div_le_one_div_of_le (by norm_num) (hcard _ hb)
    · norm_num
  · intro B hb v hv
    rw [hk B hb v hv,Transversal.portion]
    have hnn (u) : 0 ≤ bit T u := by unfold bit; split <;> norm_num
    by_cases ha : v ∈ available G T B
    · rw [ite_eq_left ha]
      have he := (card_le_card (hsub B)).trans_eq hb.card_eq
      have hc : ((available G T B).card : ℚ) ≤ 8 := by exact_mod_cast he
      have hpos : (0 : ℚ) < (available G T B).card := by linarith [hcard B hb]
      have hl := one_div_le_one_div_of_le hpos hc
      have hsum := sum_nonneg (s := publicNbr G v) (fun u _ => hnn u)
      linarith only [hl,hsum]
    · rw [ite_eq_right ha,mul_zero,zero_add]
      rw [Transversal.avail_iff] at ha
      have hx : ¬ ∀ y ∈ T, ¬ G.Adj v y := fun h => ha ⟨hv,h⟩
      push Not at hx
      obtain ⟨y,hy,e⟩ := hx
      have hym : y ∈ publicNbr G v :=
        mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ht.outside y hy⟩
      have hl := single_le_sum (f := bit T) (fun u _ => hnn u) hym
      rwa [bit,ite_eq_left hy] at hl
  · intro B hb
    rw [sum_congr rfl (hk B hb),show (∑ v ∈ B, Transversal.portion (available G T B) v) =
      ∑ v ∈ B, if v ∈ available G T B then (1 / (available G T B).card : ℚ) else 0 from rfl,
      sum_ite_mem,inter_eq_right.mpr (hsub B),sum_const,nsmul_eq_mul,mul_div_cancel₀]
    · linarith [hcard B hb]

end FractionalNine
