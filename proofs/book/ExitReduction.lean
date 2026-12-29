import TwinCores
import ExitStar
import OreWitness

/-! # The exterior of an actual first return -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {x v z w y u a : V} {J F : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel F.Adj]
    {W T B : Finset V} {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
include m sel cur f

/-- A high four-clique and its common opposite face form an eight. -/
theorem sparse_fours : SparseFours F T := by
  intro Q size cl high y yt yq
  obtain ⟨i,iq⟩ := card_pos.mp (show 0 < Q.card by omega)
  have ri := release_high m cur f (high i iq)
  let R := anchors G (t (!b)) i
  have face := ri.face m cur.1.1.1
  have sub : Q ⊆ t b := fun a h => f.sub (high a h).1
  have dis := ((cur.1.1.1 b).1.disj.mono_left sub).mono_right face.sub
  have cross {a c} (aq : a ∈ Q) (cr : c ∈ R) : G.Adj a c := by
    by_cases eq : i = a
    · exact eq ▸ (mem_anchors.mp cr).2
    have same := sel.separated.common t cur b i a ri (release_high m cur f (high a aq))
      (f.edges (cl _ iq _ aq eq))
    exact (mem_anchors.mp (same.le cr)).2
  have eight : G.IsNClique 8 (Q ∪ R) := by
    refine ⟨?_,by rw [card_union_of_disjoint dis,size,face.four.card_eq]⟩
    intro a ha c hc ne
    rcases mem_union.mp ha with p | p <;> rcases mem_union.mp hc with q | q
    · exact f.edges (cl _ p _ q ne)
    · exact cross p q
    · exact (cross q p).symm
    exact face.four.isClique p q ne
  have out : y ∉ Q ∪ R := fun h => disjoint_left.mp (cur.1.1.1 b).1.disj
    (f.sub yt) (face.sub ((mem_union.mp h).resolve_left yq))
  apply le_trans _ (m.childMinimal.degIn_eight_le_one _ eight y out)
  apply card_le_card
  intro a ha
  obtain ⟨aq,e⟩ := mem_anchors.mp ha
  exact mem_anchors.mpr ⟨mem_union_left _ aq,f.edges e⟩

namespace Departure
variable (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (sink : Sink (P.Move G r K b) s)
    (h : Boundary F T (W.erase x ∩ T) B w u z v a)
include d next path sink h

/-- A release beside w would see its stationary mate. The mate's
unchanged star puts this release back in the old part. -/
theorem exterior_fixed (yb : y ∈ B) (wy : F.Adj w y) : y ∈ fixed G t b := by
  classical
  have yt := h.sub yb
  have out : y ∉ W.erase x := fun i => disjoint_left.mp h.dis (mem_inter.mpr ⟨i,yt⟩) yb
  have rw := release_high m cur f (show HighAt F T w from ⟨h.wt,h.high⟩)
  obtain ⟨i,ri,xi⟩ := d.mate
  have ia := mem_erase.mpr ⟨xi.ne.symm,(d.all_contacts m ri.1 xi).1⟩
  have wi := (d.meets m sel ri xi.ne.symm).mp xi
  have star := quiet_star m sel path ia (d.persists m sel next ri xi.ne.symm)
  refine mem_filter.mpr ⟨f.sub yt,fun ry => ?_⟩
  have iy := link m cur sel star.1 ry rw (fun e => out (e ▸ ia)) wi (f.edges wy)
  have old := (mem_anchors.mp (star.2.le (mem_anchors.mpr ⟨ry.1,iy⟩))).1
  simp only [exchange,↓reduceIte,mem_insert,mem_erase] at old
  obtain ⟨yx,ys⟩ := old.resolve_left wy.ne.symm
  have orig : Release G (s b) y := by
    by_contra no
    exact (mem_filter.mp ((fixed_eq m sel sink (d.return_path next path)).ge
      (mem_filter.mpr ⟨ys,no⟩))).2 ry
  exact out (mem_erase.mpr ⟨yx,(d.all_contacts m ys ((d.meets m sel orig yx).mpr (f.edges wy))).1⟩)

theorem contact_fixed (fz : z ∈ fixed G t b) (fa : a ∈ fixed G t b) :
    ∀ i ∈ B, (∃ j ∈ insert w (W.erase x ∩ T), F.Adj j i) → i ∈ fixed G t b := by
  intro i ib hit
  rcases (h.contact ib).mp hit with k | rfl | rfl
  · exact d.exterior_fixed m sel cur f next path sink h ib (mem_anchors.mp k).2
  · exact fz
  exact fa

theorem outside_low (fz : z ∈ fixed G t b) (fa : a ∈ fixed G t b) :
    ∀ i ∈ B, (∃ j ∈ insert w (W.erase x ∩ T), F.Adj j i) → degIn F T i = 4 :=
  fun i ib hit => (fixed_low m cur.1.1.1 f (h.sub ib)
    (d.contact_fixed m sel cur f next path sink h fz fa i ib hit)).1

/-- Either this very witness was present immediately after the move,
or the exterior yields a strictly smaller obstruction to Conjecture 12.1. -/
theorem fixed_targets (fz : z ∈ fixed G t b) (fa : a ∈ fixed G t b) :
    (B.card = 4 ∧ CliqueOn F B ∧ degIn F B w = 2 ∧ B ⊆ fixed G s b ∧
      Witness G (exchange s b x w b) F T) ∨
      ∃ (U : Finset V) (I : SimpleGraph V) (_ : DecidableRel I.Adj),
        U.card < T.card ∧ U ⊆ insert w B ∧ z ∈ U ∧ Obstruction I U w := by
  classical
  have low := d.outside_low m sel cur f next path sink h fz fa
  rcases h.reduce low (clusters m cur f sel) (sparse_fours m sel cur f) with k | k
  · obtain ⟨D,forced,_,_,contacts,_⟩ := h.force_colours low
    have eq : D = B := eq_of_subset_of_card_le forced.sub (by rw [forced.size,k.1])
    have old : B ⊆ fixed G s b := by
      intro i ib
      apply (fixed_eq m sel sink (d.return_path next path)).le
      exact d.contact_fixed m sel cur f next path sink h fz fa i ib (contacts i (eq.ge ib))
    refine .inl ⟨k.1,k.2.1,k.2.2,old,?_,f.edges,f.critical⟩
    intro i it
    simp only [exchange,↓reduceIte,mem_insert,mem_erase]
    rcases mem_union.mp (h.all.le it) with is' | ib
    · rcases mem_insert.mp is' with rfl | ia
      · exact .inl rfl
      obtain ⟨ne,iw⟩ := mem_erase.mp (mem_inter.mp ia).1
      exact .inr ⟨ne,d.witness.sub iw⟩
    have fix := mem_filter.mp (old ib)
    exact .inr ⟨fun e => fix.2 (e.symm ▸ d.source m),fix.1⟩
  exact .inr k

theorem fixed_regions (fz : z ∈ fixed G t b) (fa : a ∈ fixed G t b)
    (three : degIn F B w = 3) :
    ∃ X Y : Finset V, X ⊆ B ∧ Y ⊆ B ∧ z ∈ X ∧ a ∈ Y ∧ Disjoint X Y ∧
      (∀ i ∈ X, ∀ j ∈ Y, ¬ F.Adj i j) ∧ Disjoint (anchors F B w) (X ∪ Y) ∧
      Boundary.Rim F T B X ∧ Boundary.Rim F T B Y :=
  h.regions three (d.outside_low m sel cur f next path sink h fz fa)

end Departure
#print axioms Departure.fixed_targets
#print axioms Departure.fixed_regions
end ThreeEdges.Support.Policy
