import Reverse.Unique

/-! Smallest induced obstruction that lifts its removable vertices, A-089 §3. -/
open Finset
namespace BK9.Reverse
open K6Free

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B Q : Finset V} {x y z : V}

def Lifts (G : SimpleGraph V) (J L : Finset V) : Prop :=
  L ⊆ J ∧ ¬ ColOn G L 5 ∧ removable G L 5 ⊆ removable G J 5

structure Kernel (G : SimpleGraph V) [DecidableRel G.Adj] (J L : Finset V) : Prop where
  sub : L ⊆ J
  bad : ¬ ColOn G L 5
  rem : removable G L 5 ⊆ removable G J 5
  least : ∀ S, Lifts G J S → L.card ≤ S.card
  deg : ∀ x ∈ J, degIn G J x ≤ 6
  hole : (removable G J 5).Nonempty
  free : ∀ Q ⊆ J, ¬ G.IsNClique 6 Q

theorem kernel_exists (bad : ¬ ColOn G J 5)
    (deg : ∀ x ∈ J, degIn G J x ≤ 6) (hole : (removable G J 5).Nonempty)
    (free : ∀ Q ⊆ J, ¬ G.IsNClique 6 Q) : ∃ L, Kernel G J L := by
  classical
  let S := J.powerset.filter (Lifts G J)
  have h : J ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,Subset.rfl,bad,Subset.rfl⟩
  obtain ⟨L,hl,m⟩ := exists_min_image S card ⟨J,h⟩
  obtain ⟨a,b,c⟩ := (mem_filter.mp hl).2
  exact ⟨L,a,b,c,fun T ht => m _ (mem_filter.mpr ⟨mem_powerset.mpr ht.1,ht⟩),deg,hole,free⟩

namespace Kernel
theorem restrict (k : Kernel G J L) (hx : x ∈ removable G J 5) : x ∈ removable G L 5 := by
  obtain ⟨_,c⟩ := mem_removable.mp hx
  refine mem_removable.mpr ⟨?_,c.mono (erase_subset_erase x k.sub)⟩
  by_contra h
  apply k.bad (c.mono ?_)
  intro v hv
  exact mem_erase.mpr ⟨by grind,k.sub hv⟩

theorem low (k : Kernel G J L) (hx : x ∈ L) : 5 ≤ degIn G L x := by
  by_contra! d
  refine (card_lt_card (erase_ssubset hx)).not_ge (k.least (L.erase x)
    ⟨(erase_subset ..).trans k.sub,fun c => k.bad (colOn_of_degIn_lt c d),?_⟩)
  intro v hv
  obtain ⟨h,c⟩ := mem_removable.mp hv
  rw [erase_right_comm] at c
  exact k.rem (mem_removable.mpr ⟨(mem_erase.mp h).2,colOn_of_degIn_lt c
    ((degIn_mono (erase_subset ..) x).trans_lt d)⟩)

theorem high (k : Kernel G J L) (hx : x ∈ L) : degIn G L x ≤ 6 :=
  (degIn_mono k.sub x).trans (k.deg x (k.sub hx))

theorem full (k : Kernel G J L) (hx : x ∈ highs G L) :
    x ∈ removable G J 5 ∧ degIn G J x = 6 ∧ ∀ y ∈ J, G.Adj x y → y ∈ L := by
  obtain ⟨a,b,d⟩ := mem_highs.mp hx
  have e := le_antisymm (k.deg x (k.sub a)) (d ▸ degIn_mono k.sub x)
  have ee : anchors G L x = anchors G J x :=
    eq_of_subset_of_card_le (filter_subset_filter _ k.sub) (show degIn G J x ≤ degIn G L x by omega)
  refine ⟨k.rem (mem_removable.mpr ⟨a,b⟩),e,fun y hy he => ?_⟩
  have h : y ∈ anchors G L x := by rw [ee]; exact mem_anchors.mpr ⟨hy,he⟩
  exact (mem_anchors.mp h).1

theorem high_fork (k : Kernel G J L) : ∃ x ∈ highs G L, 2 ≤ degIn G (highs G L) x := by
  obtain ⟨y,hy⟩ := k.hole
  by_contra! h
  obtain ⟨Q,s,c⟩ := matchingTheorem_of_hyper (G := G) Hyper.hyperMatching L k.bad
    ⟨y,k.restrict hy⟩ (fun _ hx => k.high (mem_removable.mp hx).1)
    (fun v hv => Nat.le_of_lt_succ (h v hv))
  exact k.free Q (s.trans k.sub) c

theorem high_count (k : Kernel G J L) : 3 ≤ (highs G L).card := by
  obtain ⟨x,hx,d⟩ := k.high_fork
  have s : anchors G (highs G L) x ⊆ (highs G L).erase x :=
    fun _ h => mem_erase_of_mem_anchors h
  have := d.trans (card_le_card s)
  have := card_erase_add_one hx
  omega

theorem total (k : Kernel G J L) : 5 * L.card + 3 ≤ e2 G L := by
  have sub : highs G L ⊆ L := fun v h => (mem_highs.mp h).1
  have h := k.high_count
  have hc := card_sdiff_add_card_eq_card sub
  have e := sum_sdiff (f := degIn G L) sub
  have s := sum_le_sum (s := L \ highs G L) (fun v hv => k.low (mem_sdiff.mp hv).1)
  have t := sum_congr (s₁ := highs G L) rfl (fun v hv => (mem_highs.mp hv).2.2)
  rw [sum_const,smul_eq_mul] at s t
  unfold e2
  change (∑ i ∈ highs G L, degIn G L i) = (highs G L).card * 6 at t
  omega

/-- If fewer than five edges separate A and B, every colouring after
an omission in the uncolourable side extends to both sides. -/
theorem cut_aux (k : Kernel G J L) (eq : A ∪ B = L) (dj : Disjoint A B)
    (hn : A.Nonempty) (ha : ColOn G A 5) : 5 ≤ links G A B := by
  by_contra! h
  have sb : B ⊆ L := eq ▸ subset_union_right
  have lt : B ⊂ L := by
    obtain ⟨v,hv⟩ := hn
    exact (ssubset_iff_of_subset sb).mpr ⟨v,eq ▸ mem_union_left _ hv,disjoint_left.mp dj hv⟩
  refine (card_lt_card lt).not_ge (k.least B ⟨sb.trans k.sub,?_,?_⟩)
  · intro hb
    exact k.bad (eq ▸ color_join ha hb h)
  · intro v hv
    obtain ⟨b,hc⟩ := mem_removable.mp hv
    apply k.rem
    refine mem_removable.mpr ⟨sb b,?_⟩
    have hl := (links_mono G (Subset.rfl (s := A)) (erase_subset v B)).trans_lt h
    have hh := color_join ha hc hl
    rwa [← eq,erase_union_distrib,erase_eq_of_notMem (disjoint_right.mp dj b)]

theorem cut_lower (k : Kernel G J L) (eq : A ∪ B = L) (dj : Disjoint A B)
    (a : A.Nonempty) (b : B.Nonempty) : 5 ≤ links G A B := by
  obtain ⟨v,hv⟩ := k.hole
  obtain ⟨hl,hc⟩ := mem_removable.mp (k.restrict hv)
  rw [← eq] at hl hc
  rcases mem_union.mp hl with ha|hb
  · rw [links_symm]
    exact k.cut_aux ((union_comm _ _).trans eq) dj.symm b (hc.mono fun u hu =>
      mem_erase.mpr ⟨by rintro rfl; exact disjoint_left.mp dj ha hu,mem_union_right _ hu⟩)
  · exact k.cut_aux eq dj a (hc.mono fun u hu =>
      mem_erase.mpr ⟨by rintro rfl; exact disjoint_left.mp dj hu hb,mem_union_left _ hu⟩)

end Kernel
end BK9.Reverse
