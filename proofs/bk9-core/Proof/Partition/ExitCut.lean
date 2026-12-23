import Partition.Exit
import NoBridge
import FourCut

/-! # A353 v2 V §1. Only two links can cross from the four to the witness exterior -/

namespace BK9.V3.Partition

open Finset

variable {V : Type} [DecidableEq V] {G J : SimpleGraph V}
  {A B H R W : Finset V} {x : V} {E : Finset (V × V)} {e f : V × V}

/-- With charge at most one there are at most two edges that do not
run singly into a counted component. -/
theorem nonplain_count (bound : charge G A E ≤ 1)
    (F : Finset (V × V)) (sub : F ⊆ E) (bad : ∀ e ∈ F, ¬ Single G A E e) :
    F.card ≤ 2 := by
  rcases F.eq_empty_or_nonempty with empty | ⟨e,he⟩
  · simp [empty]
  have present := sub he
  have drop := charge_mono G A (erase_subset e E)
  have strict : charge G A (E.erase e) ≠ charge G A E :=
    fun eq => bad e he (single_of_equal present eq)
  have zero : charge G A (E.erase e) = 0 := by omega
  have other (f : V × V) (hf : f ∈ F.erase e) :
      ∃ C ∈ counted G A, e.2 ∈ C ∧ f.2 ∈ C ∧
        ∀ g ∈ F.erase e, g.2 ∈ C → g = f := by
    obtain ⟨ne, mem⟩ := mem_erase.mp hf
    obtain ⟨C, hc, hit, only⟩ := charge_zero.mp zero f (mem_erase.mpr ⟨ne, sub mem⟩)
    have linked : e.2 ∈ C := by
      by_contra no
      apply bad f mem
      exact ⟨C,hc,hit,fun g hg h => only g
        (mem_erase.mpr ⟨fun eq => no (eq ▸ h), hg⟩) h⟩
    exact ⟨C,hc,linked,hit,fun g hg => only g (erase_subset_erase e sub hg)⟩
  have one : (F.erase e).card ≤ 1 := by
    apply card_le_one.mpr
    intro f hf g hg
    obtain ⟨C,hc,ec,fc,_⟩ := other f hf
    obtain ⟨D,hd,ed,_,only⟩ := other g hg
    exact only f hf (counted_unique hc hd ec ed ▸ fc)
  have := card_erase_add_one he
  omega

variable [DecidableRel G.Adj] [DecidableRel J.Adj]

omit [DecidableRel G.Adj] in
theorem Witness.no_exit (w : Witness G H J W) (hx : x ∈ W) (cap : degIn J W x ≤ 5)
    (a : e.1 ∈ W.erase x) (b : e.2 ∈ W.erase x)
    (cut : OnlyExit G (H.erase x) e) : False := by
  obtain ⟨T, _, out, hit, only⟩ := cut
  let D := W.erase x
  have cov : D = D \ T ∪ D ∩ T := by ext v; simp
  have dis : Disjoint (D \ T) (D ∩ T) :=
    disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 (mem_inter.mp m).2
  have two := w.critical.erase_cut hx cap cov dis
    ⟨_,mem_sdiff.mpr ⟨a,out⟩⟩ ⟨_,mem_inter.mpr ⟨b,hit⟩⟩
  have sub : cutEdges J (D \ T) (D ∩ T) ⊆ {e} := by
    rintro ⟨u,v⟩ h
    obtain ⟨hu, hv, adj⟩ := mem_cutEdges.mp h
    obtain ⟨ud, ut⟩ := mem_sdiff.mp hu
    exact mem_singleton.mpr (only u (erase_subset_erase x w.sub ud) ut v
      (mem_inter.mp hv).2 (w.edges adj))
  have := card_le_card sub
  rw [card_cutEdges, card_singleton] at this
  omega

theorem Witness.links_bound (w : Witness G H J W) (hx : x ∈ W) (cap : degIn J W x ≤ 5)
    (data : ExitData G (H.erase x) R)
    (inR : A ⊆ R) (outR : B ⊆ H.erase x \ R)
    (a : A ⊆ W.erase x) (b : B ⊆ W.erase x) :
    crossing J A B ≤ 2 := by
  have sub : cutEdges J A B ⊆ links G (H.erase x \ R) R := by
    intro e h
    obtain ⟨u,v,adj⟩ := mem_cutEdges.mp h
    exact mem_links.mpr ⟨⟨inR u, outR v⟩, w.edges adj⟩
  rw [← card_cutEdges]
  apply nonplain_count data.bound _ sub
  intro e he single
  obtain ⟨u,v,adj⟩ := mem_cutEdges.mp he
  have cut := single_exit disjoint_sdiff (sub he) single
  rw [union_sdiff_of_subset data.sub] at cut
  exact w.no_exit hx cap (a u) (b v) cut

end BK9.V3.Partition
