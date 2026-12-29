import PairCore
import OreMarks

/-! # At most two old highs can fall to degree four in an Ore core -/

namespace ThreeEdges.TwoExits.PairCore
open Finset SimpleGraph BK9 BK9.V3 Support.Policy
variable {V : Type} [DecidableEq V] {K F : SimpleGraph V} [DecidableRel K.Adj]
    [DecidableRel F.Adj] {S B U T : Finset V} {w u z v t a b : V}
    (h : Triple K T S B w u z v t) (d : PairCore K F S U w u)
include h d

omit [DecidableRel F.Adj] in
theorem interior (au : a ∈ U) (bu : b ∈ U) (as' : a ∈ S) (bs : b ∈ S)
    (e : F.Adj a b) : K.Adj a b :=
  d.old au bu (fun k => h.ws (k ▸ as')) (fun k => h.ws (k ▸ bs)) e

theorem clusters : HighClusters F U := by
  intro i j k hi hj hk ne ik jk
  obtain ⟨is',iK,back⟩ := d.high h hi
  obtain ⟨js,jK,_⟩ := d.high h hj
  obtain ⟨ks,kK,_⟩ := d.high h hk
  exact back _ js (h.cl _ _ _ iK jK kK ne (d.interior h hi.1 hk.1 is' ks ik)
    (d.interior h hj.1 hk.1 js ks jk))

/-- The only new edge is wu. If u belongs to a high four-clique, w
could not already have seen another member, by transitivity in K. -/
theorem sparse : SparseFours F U := by
  intro Q size cq hi i iu out
  have qs {a} (aq : a ∈ Q) := (d.high h (hi a aq)).1
  have old : CliqueOn K Q := fun _ aa _ bb ne =>
    d.interior h (hi _ aa).1 (hi _ bb).1 (qs aa) (qs bb) (cq _ aa _ bb ne)
  have bound := h.sp Q size old (fun _ k => (d.high h (hi _ k)).2.1) i (h.st (d.sub iu)) out
  rcases mem_insert.mp (d.sub iu) with rfl | is'
  · by_cases uq : u ∈ Q
    · have only (a) (ha : a ∈ anchors F Q i) : a = u := by
        obtain ⟨aq,ia⟩ := mem_anchors.mp ha
        by_contra ne
        have k := (d.edges i iu a (hi a aq).1 ia).resolve_right
          (fun r => r.elim (fun k => ne k.2) (fun k => ia.ne k.2.symm))
        exact h.missing (h.cl _ _ _ ⟨h.wt,h.high⟩ (d.high h (hi _ uq)).2.1
          (d.high h (hi _ aq)).2.1 h.forced.2.2.1 k (old _ uq _ aq (Ne.symm ne)))
      exact card_le_one.mpr fun _ k _ l => (only _ k).trans (only _ l).symm
    apply le_trans _ bound
    apply card_le_card
    intro a ha
    obtain ⟨aq,ia⟩ := mem_anchors.mp ha
    exact mem_anchors.mpr ⟨aq,(d.edges i iu a (hi a aq).1 ia).resolve_right
      (fun r => r.elim (fun k => uq (k.2 ▸ aq)) (fun k => ia.ne k.2.symm))⟩
  apply le_trans _ bound
  apply card_le_card
  intro a ha
  obtain ⟨aq,ia⟩ := mem_anchors.mp ha
  exact mem_anchors.mpr ⟨aq,d.interior h iu (hi _ aq).1 is' (qs aq) ia⟩

omit h d in
def dropped (K F : SimpleGraph V) [DecidableRel K.Adj] [DecidableRel F.Adj]
    (T S U : Finset V) := ((lowPart F 4 U) ∩ S).filter (fun i => degIn K T i = 5)

theorem data (ad : a ∈ dropped K F T S U) : a ∈ S ∧ HighAt K T a ∧ Eligible F U a := by
  obtain ⟨k,da⟩ := mem_filter.mp ad
  obtain ⟨al,as'⟩ := mem_inter.mp k
  have ag : HighAt K T a := ⟨h.st (mem_insert_of_mem as'),da⟩
  have au := (mem_filter.mp al).1
  refine ⟨as',ag,al,?_,?_⟩
  · intro i j hi hj ai ij
    obtain ⟨is',ig,_⟩ := d.high h hi
    obtain ⟨js,jg,back⟩ := d.high h hj
    have ne : j ≠ a := by
      rintro rfl
      have := (mem_filter.mp al).2
      have := hj.2
      omega
    exact (back a as' (h.cl _ _ _ jg ag ig ne
      (d.interior h hj.1 hi.1 js is' ij.symm) (d.interior h au hi.1 as' is' ai))).symm
  intro i j hi hj ne ai aj
  obtain ⟨is',ig,back⟩ := d.high h hi
  obtain ⟨js,jg,_⟩ := d.high h hj
  exact back _ js (h.cl _ _ _ ig jg ag ne
    (d.interior h hi.1 au is' as' ai.symm) (d.interior h hj.1 au js as' aj.symm))

variable (ore : FiveOreOn F U)
include ore

theorem adjacent (ad : a ∈ dropped K F T S U) (bd : b ∈ dropped K F T S U)
    (ne : a ≠ b) : F.Adj a b :=
  (marks ore (d.cap h) (d.clusters h)).2 _ _ (d.data h ad).2.2 (d.data h bd).2.2 ne

theorem few : (dropped K F T S U).card ≤ 2 := by
  by_contra! big
  obtain ⟨D,sub,sz⟩ := exists_subset_card_eq (show 3 ≤ (dropped K F T S U).card from big)
  obtain ⟨i,ii⟩ := card_pos.mp (show 0 < D.card by omega)
  have low {a} (aD : a ∈ D) := (d.data h (sub aD)).2.2.low
  have mem {a} (aD : a ∈ D) := (mem_filter.mp (low aD)).1
  have loc {a} (aD : a ∈ D) := (d.data h (sub aD)).1
  have top {a} (aD : a ∈ D) := (d.data h (sub aD)).2.1
  have cd : CliqueOn K D := fun _ p _ q ne => d.interior h (mem p) (mem q) (loc p) (loc q)
    (d.adjacent h ore (sub p) (sub q) ne)
  obtain ⟨r,rh,ir⟩ := (ore_contact ore (d.cap h)).resolve_left
    (fun k => d.not_five h k.1) _ (low ii)
  have no : r ∉ D := by
    intro rd
    have := (mem_filter.mp (low rd)).2
    have := rh.2
    omega
  have complete {a} (ah : HighAt F U a) (ia : F.Adj i a) (out : a ∉ D) :
      ∀ b ∈ D, K.Adj a b := by
    obtain ⟨as',ak,_⟩ := d.high h ah
    have ai := d.interior h ah.1 (mem ii) as' (loc ii) ia.symm
    intro b bd
    by_cases eq : b = i
    · exact eq.symm ▸ ai
    exact h.cl _ _ _ ak (top bd) (top ii) (fun e => out (e.symm ▸ bd)) ai (cd _ bd _ ii eq)
  let Q := insert r D
  have size : Q.card = 4 := by rw [card_insert_of_notMem no,sz]
  have cq : CliqueOn K Q := by
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl | p <;> rcases mem_insert.mp hb with e | q
    · exact (ne e.symm).elim
    · exact complete rh ir no _ q
    · subst b; exact (complete rh ir no _ p).symm
    exact cd _ p _ q ne
  have highs (a) (ha : a ∈ Q) : HighAt K T a := by
    rcases mem_insert.mp ha with rfl | ad
    · exact (d.high h rh).2.1
    exact top ad
  obtain ⟨a,ka,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (Q.erase i).card < (anchors F U i).card by
      rw [card_erase_of_mem (mem_insert_of_mem ii),size]
      exact d.crit.min_degree (mem ii))
  obtain ⟨au,ia⟩ := mem_anchors.mp ka
  have aq : a ∉ Q := fun k => out (mem_erase.mpr ⟨ia.ne.symm,k⟩)
  have ad : a ∉ D := fun k => aq (mem_insert_of_mem k)
  have bound := h.sp Q size cq highs a (h.st (d.sub au)) aq
  have inc : D.erase u ⊆ anchors K Q a := by
    intro b hb
    obtain ⟨bu,bd⟩ := mem_erase.mp hb
    refine mem_anchors.mpr ⟨mem_insert_of_mem bd,?_⟩
    by_cases hi : degIn F U a = 5
    · exact complete ⟨au,hi⟩ ia ad _ bd
    have al : a ∈ lowPart F 4 U := mem_filter.mpr ⟨au,by
      have := d.cap h a au; have := d.crit.min_degree au; omega⟩
    have ab : F.Adj a b := by
      by_cases e : b = i
      · exact e.symm ▸ ia.symm
      exact (marks ore (d.cap h) (d.clusters h)).1 _ _ _ al (low ii) (low bd)
        (fun q => ad (q.symm ▸ bd)) ia.symm (d.adjacent h ore (sub ii) (sub bd) (Ne.symm e))
    exact (d.edges _ au _ (mem bd) ab).resolve_right (fun k =>
      k.elim (fun r => bu r.2) (fun r => h.ws (r.2 ▸ loc bd)))
  have lim := (card_le_card inc).trans bound
  by_cases ud : u ∈ D
  · rw [card_erase_of_mem ud] at lim; omega
  rw [erase_eq_of_notMem ud] at lim
  omega

end ThreeEdges.TwoExits.PairCore
