import PairMarks
import OreThird

/-! # The equality core at a first return cannot be Ore -/
namespace ThreeEdges.TwoExits
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {K F : SimpleGraph V} [DecidableRel K.Adj]
    [DecidableRel F.Adj] {S B U T : Finset V} {w u z v t a b : V}
    (h : Triple K T S B w u z v t) (d : PairCore K F S U w u)

namespace PairCore
include h d

theorem loses (au : a ∈ U) (as' : a ∈ S) (bt : b ∈ T) (bz : b ≠ z)
    (ab : K.Adj a b) (absent : b ∉ U ∨ ¬ F.Adj a b) :
    a ∈ dropped K F T S U ∧ degIn K (S \ U) a ≤ 1 := by
  obtain ⟨D,sub,size,loc,back⟩ := d.account h au (fun e => h.ws (e ▸ as'))
  have strict : D ⊂ anchors K T a := by
    refine (ssubset_iff_of_subset sub).mpr ⟨b,mem_anchors.mpr ⟨bt,ab⟩,fun i => ?_⟩
    exact absent.elim (fun no => no ((mem_insert.mp (loc i)).resolve_left bz))
      (fun no => no (back _ i bz))
  have lt : D.card < degIn K T a := card_lt_card strict
  have lo := d.crit.min_degree au
  have hi := h.cap _ (h.st (d.sub au))
  refine ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨au,by omega⟩,as'⟩,by omega⟩,?_⟩
  have inc : D ∪ anchors K (S \ U) a ⊆ anchors K T a :=
    union_subset sub (filter_subset_filter _ (sdiff_subset.trans ((subset_insert ..).trans h.st)))
  have dis : Disjoint D (anchors K (S \ U) a) := by
    apply Finset.disjoint_left.mpr
    intro i id ik
    obtain ⟨is',io⟩ := mem_sdiff.mp (mem_anchors.mp ik).1
    exact disjoint_left.mp h.dis (((mem_insert.mp (loc id)).resolve_right io) ▸ is')
      (mem_cutEdges.mp h.uz).2.1
  have le := (card_le_card inc).trans hi
  rw [card_union_of_disjoint dis,size] at le
  change (anchors K (S \ U) a).card ≤ 1
  omega

variable (ore : FiveOreOn F U)
include ore

/-- A nonempty remainder would need four edges out. At most one
goes to B and at most two enter the core. -/
theorem spans : U = insert w S := by
  apply Subset.antisymm d.sub
  apply insert_subset d.wu_mem
  by_contra no
  have non := sdiff_nonempty.mpr no
  have cov : T = (U ∪ B) ∪ (S \ U) := by
    rw [h.all]
    ext a
    have aa := fun k : a ∈ U => mem_insert.mp (d.sub k)
    have aw := fun k : a = w => k.symm ▸ d.wu_mem
    simp only [mem_union,mem_sdiff,mem_insert]
    tauto
  have sep : Disjoint (U ∪ B) (S \ U) := disjoint_union_left.mpr
    ⟨disjoint_sdiff,h.dis.symm.mono_right sdiff_subset⟩
  have bound := h.crit.cut_lower cov sep ⟨w,mem_union_left _ d.wu_mem⟩ non
  let E := cutEdges K U (S \ U)
  have pay {i j} (k : (i,j) ∈ E) :
      i ∈ dropped K F T S U ∧ degIn K (S \ U) i ≤ 1 := by
    obtain ⟨iu,jr,ij⟩ := mem_cutEdges.mp k
    obtain ⟨js,jo⟩ := mem_sdiff.mp jr
    have is' := (mem_insert.mp (d.sub iu)).resolve_left (by
      rintro rfl
      exact jo (mem_anchors.mp ((d.apex h).ge
        (mem_insert_of_mem (mem_anchors.mpr ⟨js,ij⟩)))).1)
    exact d.loses h iu is' (h.st (mem_insert_of_mem js))
      (fun e => disjoint_left.mp h.dis (e ▸ js) (mem_cutEdges.mp h.uz).2.1) ij (.inl jo)
  have limit : E.card ≤ (dropped K F T S U).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨i,j⟩ k
      exact (pay k).1
    rintro ⟨i,j⟩ k ⟨m,n⟩ l (eq : i = m)
    subst m
    exact Prod.ext rfl (card_le_one.mp (pay k).2 _ (mem_anchors.mpr (mem_cutEdges.mp k).2)
      _ (mem_anchors.mpr (mem_cutEdges.mp l).2))
  have inc : cutEdges K (U ∪ B) (S \ U) ⊆ insert (t,v) E := by
    rintro ⟨i,j⟩ k
    obtain ⟨ii,jr,ij⟩ := mem_cutEdges.mp k
    rcases mem_union.mp ii with iu | ib
    · exact mem_insert_of_mem (mem_cutEdges.mpr ⟨iu,jr,ij⟩)
    obtain ⟨js,jo⟩ := mem_sdiff.mp jr
    have hit := h.edges.ge (show (j,i) ∈ cutEdges K S B from mem_cutEdges.mpr ⟨js,ib,ij.symm⟩)
    have eq := mem_singleton.mp ((mem_insert.mp hit).resolve_left
      (fun e => jo ((Prod.mk.inj e).1.symm ▸ d.uu)))
    exact mem_insert.mpr (.inl (congrArg Prod.swap eq))
  have hi := (card_le_card inc).trans (card_insert_le ..)
  rw [card_cutEdges] at hi
  have := d.few h ore
  omega

theorem intact (au : a ∈ U) (bu : b ∈ U) (ab : K.Adj a b) : F.Adj a b := by
  have keep {i} (iu : i ∈ U) (wi : K.Adj w i) : F.Adj w i :=
    (mem_anchors.mp ((d.apex h).ge (mem_insert_of_mem
      (mem_anchors.mpr ⟨(mem_insert.mp (d.sub iu)).resolve_left wi.ne.symm,wi⟩)))).2
  rcases mem_insert.mp (d.sub au) with rfl | as'
  · exact keep bu ab
  rcases mem_insert.mp (d.sub bu) with rfl | bs
  · exact (keep au ab.symm).symm
  by_contra no
  have nz {i} (is' : i ∈ S) : i ≠ z := fun e =>
    disjoint_left.mp h.dis (e ▸ is') (mem_cutEdges.mp h.uz).2.1
  exact no (d.adjacent h ore
    (d.loses h au as' (h.st (d.sub bu)) (nz bs) ab (.inr no)).1
    (d.loses h bu bs (h.st (d.sub au)) (nz as') ab.symm (.inr fun e => no e.symm)).1 ab.ne)

omit ore in
theorem nonOre : ¬ FiveOreOn F U := by
  intro o
  have eq := d.spans h o
  have vu := eq.ge (mem_insert_of_mem h.vs)
  have low := (mem_inter.mp (mem_filter.mp (d.loses h vu h.vs (h.sub (mem_cutEdges.mp h.vt).2.1)
    h.ne.symm (mem_cutEdges.mp h.vt).2.2 (.inl (fun k =>
      disjoint_left.mp (disjoint_insert_left.mpr ⟨h.wb,h.dis⟩)
        (d.sub k) (mem_cutEdges.mp h.vt).2.1))).1).1).1
  obtain ⟨c,col,ne⟩ := Switch.separate_low (p := w) (q := u) o (d.cap h) low
    (fun e => h.ws (e ▸ h.vs)) h.diff.symm d.wu_mem d.uu d.wu
    (d.crit.edge _ d.wu_mem _ d.uu d.wu)
  apply ne
  refine (h.equal (c := c) (col.restrict eq.ge ?_)).2
  intro a ha b hb ab
  refine deleteEdges_adj.mpr ⟨d.intact h o (eq.ge ha) (eq.ge hb) ab,?_⟩
  intro bad
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp bad) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.missing ab
  exact h.missing ab.symm

end PairCore
#print axioms PairCore.nonOre
end ThreeEdges.TwoExits
