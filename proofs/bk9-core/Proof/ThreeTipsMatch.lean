import ThreeTipsRows

/-! A353 v2 XII §1. When all three tips are low, each end triangle
matches to them and a single occupied node is impossible. -/

namespace BK9.V3.Partition.ThreeTips
open Finset

variable {V : Type} [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]
  {D W U Y T : Finset V} {x p q t : V}

structure Match (J : SimpleGraph V) [DecidableRel J.Adj] (W Y T : Finset V) : Prop where
  low : T ⊆ lowPart J 4 W
  size : T.card = 3
  clique : CliqueOn J T
  one : ∀ u ∈ T, degIn J Y u = 1
  hit : ∀ y ∈ Y, ∃ u ∈ T, J.Adj y u

def GoodRow (J : SimpleGraph V) [DecidableRel J.Adj] (W Y U : Finset V) (u : V) : Prop :=
  u ∈ lowPart J 4 W ∧ degIn J Y u = 1 ∧ ∀ v ∈ U, u ≠ v → J.Adj u v

namespace Remainder
variable (r : Remainder J W Y D x) (free : Free J W) (low : Y ⊆ lowPart J 4 W)
include r free low

theorem no_repeat (sub : U ⊆ D) (size : U.card = 4) (ht : t ∈ U)
    (good : ∀ u ∈ U, u ≠ t → GoodRow J W Y U u)
    (hp : p ∈ U.erase t) (hq : q ∈ U.erase t) (ne : p ≠ q)
    {y : V} (hy : y ∈ Y) (ep : J.Adj y p) (eq : J.Adj y q) : False := by
  have three : (U.erase t).card = 3 := by rw [card_erase_of_mem ht,size]
  have l : U.erase t ⊆ lowPart J 4 W := fun u hu =>
    (good _ (mem_erase.mp hu).2 (mem_erase.mp hu).1).1
  have c : CliqueOn J (U.erase t) := fun u hu v hv diff =>
    (good _ (mem_erase.mp hu).2 (mem_erase.mp hu).1).2.2 v (mem_erase.mp hv).2 diff
  have tw := (mem_sdiff.mp (r.sub (sub ht))).1
  have comp : ∀ u ∈ U.erase t, J.Adj t u := by
    intro u hu
    obtain ⟨ut,uu⟩ := mem_erase.mp hu
    exact ((good _ uu ut).2.2 t ht ut).symm
  have out : y ∉ U := fun h => (mem_sdiff.mp (r.sub (sub h))).2 hy
  obtain ⟨yw,ly⟩ := mem_filter.mp (low hy)
  by_cases hi : degIn J W t = 5
  · exact r.crit.low_triangle_exclusion three l c tw hi comp yw ly
      (fun h => out (mem_erase.mp h).2) hp hq ne ep eq
  have lt : t ∈ lowPart J 4 W := mem_filter.mpr ⟨tw,by
    have := r.cap t (sub ht)
    have := r.crit.min_degree tw
    omega⟩
  have allLow : U ⊆ lowPart J 4 W := by
    intro u hu
    by_cases ut : u = t
    · exact ut.symm ▸ lt
    exact l (mem_erase.mpr ⟨ut,hu⟩)
  have clique : J.IsNClique 4 U := by
    refine ⟨?_,size⟩
    intro u hu v hv uv
    by_cases ut : u = t
    · subst u
      exact comp v (mem_erase.mpr ⟨uv.symm,hv⟩)
    exact (good u hu ut).2.2 v hv uv
  apply free _ (insert_subset yw (sub.trans (r.sub.trans sdiff_subset)))
  apply clique.insert
  intro u hu
  by_cases up : u = p
  · exact up.symm ▸ ep
  by_cases uq : u = q
  · exact uq.symm ▸ eq
  exact r.crit.low_gallai.no_diamond (l hp) (l hq) (low hy) (allLow hu) (c _ hp _ hq ne)
    ep.symm eq.symm (clique.isClique (mem_erase.mp hp).2 hu (Ne.symm up))
    (clique.isClique (mem_erase.mp hq).2 hu (Ne.symm uq)) (fun e => out (e.symm ▸ hu))

theorem matching (sub : U ⊆ D) (leaf : Leaf J D U) :
    ∃ T ⊆ U, Match J W Y T := by
  classical
  obtain ⟨ne,small,p,q,last⟩ := leaf
  obtain ⟨sz,_,rows⟩ := r.rows sub ne small last
  obtain ⟨t,ht,good⟩ : ∃ t ∈ U, ∀ u ∈ U, u ≠ t → GoodRow J W Y U u := by
    by_cases hp : p ∈ U
    · exact ⟨p,hp,rows⟩
    obtain ⟨t,ht⟩ := ne
    exact ⟨t,ht,fun u hu _ => rows u hu (fun eq => hp (eq ▸ hu))⟩
  have g (u) (hu : u ∈ U.erase t) := good u (mem_erase.mp hu).2 (mem_erase.mp hu).1
  have three : (U.erase t).card = 3 := by rw [card_erase_of_mem ht,sz]
  refine ⟨U.erase t,erase_subset ..,fun _ hu => (g _ hu).1,three,
    fun _ hu _ hv diff => (g _ hu).2.2 _ (mem_erase.mp hv).2 diff,
    fun _ hu => (g _ hu).2.1,?_⟩
  have contact (u) (hu : u ∈ U.erase t) : ∃ y ∈ Y, J.Adj u y :=
    degIn_pos_iff.mp (by rw [(g _ hu).2.1];decide)
  choose! f mem adj using contact
  have sur := surjOn_of_injOn_of_card_le (s := U.erase t) (t := Y) f
    (fun _ hu => mem _ hu) (by
      intro u hu v hv eq
      by_contra diff
      exact r.no_repeat free low sub sz ht good hu hv diff (mem _ hu)
        (adj _ hu).symm (eq.symm ▸ (adj _ hv).symm)) (by rw [three,r.size])
  intro y hy
  obtain ⟨u,hu,rfl⟩ := sur hy
  exact ⟨u,hu,(adj _ hu).symm⟩

theorem not_small (ne : D.Nonempty) (small : D.card ≤ 4) : False := by
  classical
  have last : EndPart J D D x x := fun _ _ _ h n => (n h).elim
  obtain ⟨sz,out,rows⟩ := r.rows Subset.rfl ne small last
  have good (u) (hu : u ∈ D) := rows u hu (fun eq => out (eq ▸ hu))
  have contact (u) (hu : u ∈ D) : ∃ y ∈ Y, J.Adj u y :=
    degIn_pos_iff.mp (by rw [(good _ hu).2.1];decide)
  choose! f mem adj using contact
  obtain ⟨p,hp,q,hq,diff,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show Y.card < D.card by rw [r.size,sz];decide) (f := f) (fun _ hu => mem _ hu)
  obtain ⟨t,ht,n⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,q} : Finset V).card < D.card by rw [card_pair diff,sz];decide)
  simp only [mem_insert,mem_singleton,not_or] at n
  exact r.no_repeat free low Subset.rfl sz ht (fun _ h _ => good _ h)
    (mem_erase.mpr ⟨Ne.symm n.1,hp⟩) (mem_erase.mpr ⟨Ne.symm n.2,hq⟩) diff
    (mem _ hp) (adj _ hp).symm (eq.symm ▸ (adj _ hq).symm)

end Remainder
end BK9.V3.Partition.ThreeTips
