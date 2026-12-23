import CriticalSplit
import ForcedEdge

/-! # Boundary vertices in a minimum density counterexample -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S R X T : Finset V} {f : V → V}

def border (G : SimpleGraph V) [DecidableRel G.Adj] (S R : Finset V) :=
  R.filter fun u => ∃ v ∈ S \ R, G.Adj u v

theorem mem_border {u : V} :
    u ∈ border G S R ↔ u ∈ R ∧ ∃ v ∈ S \ R, G.Adj u v := mem_filter

theorem border_sub : border G S R ⊆ R := filter_subset _ _

theorem DensityMinimum.remove_pair (m : DensityMinimum G S) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) : ConnOn G ((S.erase u).erase v) := by
  by_contra sep
  obtain ⟨F,A,K,B,j,a,b,_⟩ := m.critical.ore_split hu hv ne sep
  exact m.no_join j a b

theorem DensityMinimum.border_three (m : DensityMinimum G S) (sub : R ⊂ S)
    (large : 3 ≤ R.card) : 3 ≤ (border G S R).card := by
  by_contra! small
  obtain ⟨P, cov, ps, two⟩ := exists_subsuperset_card_eq border_sub
    (show (border G S R).card ≤ 2 by omega) (by omega)
  have less := ssubset_of_subset_of_ne ps (by intro e; rw [e] at two; omega)
  obtain ⟨a,ha,ap⟩ := (ssubset_iff_of_subset ps).mp less
  obtain ⟨b,hb,br⟩ := (ssubset_iff_of_subset sub.1).mp sub
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
  let D := (S.erase x).erase y
  have mem (t : V) : t ∈ D ↔ t ∈ S ∧ t ∉ ({x,y} : Finset V) := by
    simp [D]; tauto
  have hpath := m.remove_pair (sub.1 (ps (by simp))) (sub.1 (ps (by simp))) ne a
    ((mem a).mpr ⟨sub.1 ha,ap⟩) b ((mem b).mpr ⟨hb, fun h => br (ps h)⟩)
  have step (v : V) (path : Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ∈ D) a v) :
      v ∈ D ∧ v ∈ R := by
    induction path with
    | refl => exact ⟨(mem a).mpr ⟨sub.1 ha,ap⟩,ha⟩
    | @tail t w _ e ih =>
      refine ⟨e.2, ?_⟩
      by_contra no
      exact ((mem t).mp ih.1).2 (cov (mem_border.mpr
        ⟨ih.2,w,mem_sdiff.mpr ⟨((mem w).mp e.2).1, no⟩,e.1⟩))
  exact br (step b hpath).2

theorem potential_medium (G : SimpleGraph V) [DecidableRel G.Adj]
    (lo : 2 ≤ X.card) (hi : X.card ≤ 4) : 12 ≤ potential G X := by
  apply le_trans _ (potential_lower G X)
  interval_cases n : X.card <;> norm_num

section Contraction
variable [DecidableRel (contractClasses G R f).Adj]

theorem contractClasses_degree (sub : X ⊆ R) {v : V} (out : v ∉ R) :
    degIn (contractClasses G R f) X v ≤ degIn G R v := by
  have incl : anchors (contractClasses G R f) X v ⊆ (anchors G R v).image f := by
    intro w hw
    obtain ⟨hw, e⟩ := mem_anchors.mp hw
    obtain ⟨a, ha, eq, edge⟩ := (contractClasses_links out (sub hw)).mp e
    exact mem_image.mpr ⟨a, mem_anchors.mpr ⟨ha, edge.symm⟩, eq⟩
  exact (card_le_card incl).trans card_image_le

theorem contractClasses_all_links (sub : X ⊆ R) (dis : Disjoint R T)
    (full : crossing (contractClasses G R f) X T = crossing G R T)
    {v : V} (hv : v ∈ T) {u : V} (hu : u ∈ R) (a : G.Adj u v) : f u ∈ X := by
  by_contra no
  have out : v ∉ R := fun h => Finset.disjoint_left.mp dis h hv
  have incl : anchors (contractClasses G R f) X v ⊆ ((anchors G R v).erase u).image f := by
    intro w hw
    obtain ⟨hw, e⟩ := mem_anchors.mp hw
    obtain ⟨b, hb, eq, edge⟩ := (contractClasses_links out (sub hw)).mp e
    have ne : b ≠ u := by rintro rfl; exact no (eq.symm ▸ hw)
    exact mem_image.mpr ⟨b, mem_erase.mpr ⟨ne,mem_anchors.mpr ⟨hb, edge.symm⟩⟩, eq⟩
  apply (ne_of_lt (show crossing (contractClasses G R f) X T < crossing G R T from ?_)) full
  apply sum_lt_sum
  · exact fun w hw => contractClasses_degree sub (fun h => Finset.disjoint_left.mp dis h hw)
  · exact ⟨v, hv, lt_of_le_of_lt ((card_le_card incl).trans card_image_le)
      (card_erase_lt_of_mem (mem_anchors.mpr ⟨hu, a.symm⟩))⟩

/-- Exact accounting, including any loss of incidences when a colour is omitted
or two neighbours are mapped to the same representative. -/
theorem contractClasses_exact (sub : X ⊆ R) (dis : Disjoint R T) :
    potential G (R ∪ T) + potential (contractClasses G R f) X +
      4 * ((crossing G R T : ℤ) - crossing (contractClasses G R f) X T) =
      potential G R + potential (contractClasses G R f) (X ∪ T) := by
  have out {u} (hu : u ∈ T) : u ∉ R := fun h => Finset.disjoint_left.mp dis h hu
  have eq : potential G T = potential (contractClasses G R f) T := by
    exact le_antisymm (potential_mono_edges T (fun _ h _ k =>
        (contractClasses_outside (out h) (out k)).mp))
      (potential_mono_edges T (fun _ h _ k => (contractClasses_outside (out h) (out k)).mpr))
  rw [potential_union G dis, potential_union _ (dis.mono_left sub)]
  omega

end Contraction

namespace DensityMinimum
variable [Finite V]

/-- Every contracted critical witness uses the entire exterior whenever no
proper superset can save four units of potential. -/
theorem contract_all (m : DensityMinimum G S) (sub : R ⊂ S) (large : 5 ≤ R.card)
    (gap : ∀ Z ⊂ S, R ⊂ Z → potential G R < potential G Z + 4)
    (p : ClassMap G R f) :
    ∃ X ⊆ R.image f, X.Nonempty ∧ ∃ H ≤ contractClasses G R f,
      CriticalOn H (X ∪ (S \ R)) ∧ (X ∪ (S \ R)).card < S.card := by
  classical
  obtain ⟨T, ts, X, xs, xn, tn, H, le, crit, lt⟩ := m.contracted_witness sub.1 large p
  have dis : Disjoint R T := (disjoint_sdiff (s := R) (t := S)).mono_right ts
  have all : S \ R ⊆ T := by
    intro u hu
    by_contra no
    have strict : R ∪ T ⊂ S := (ssubset_iff_of_subset
      (union_subset sub.1 (ts.trans sdiff_subset))).mpr
        ⟨u,(mem_sdiff.mp hu).1,fun r => no ((mem_union.mp r).resolve_left (mem_sdiff.mp hu).2)⟩
    obtain ⟨t, ht⟩ := tn
    have g := gap _ strict ((ssubset_iff_of_subset subset_union_left).mpr
      ⟨t, mem_union_right _ ht, (mem_sdiff.mp (ts ht)).2⟩)
    have boundH := (m.smaller_order lt crit).upper
    have upper := potential_mono_edges (G := H) (H := contractClasses G R f)
      (X ∪ T) (fun _ _ _ _ a => le a)
    have lower := potential_small (contractClasses G R f) xn ((card_le_card xs).trans p.four)
    have eq := contractClasses_potential (G := G) (f := f) (xs.trans p.image_sub) dis
    omega
  rw [Subset.antisymm all ts]
  exact ⟨X,xs,xn,H,le,crit,lt⟩

theorem monochromatic (m : DensityMinimum G S) (sub : R ⊂ S) (large : 5 ≤ R.card)
    (low : potential G R ≤ 9) {c : V → ℕ} (hc : FourOn G R c)
    {u v : V} (hu : u ∈ border G S R) (hv : v ∈ border G S R) : c u = c v := by
  classical
  obtain ⟨f,p,rep⟩ := hc.classMap ⟨u,border_sub hu⟩
  have gap (Z) (zs : Z ⊂ S) (rz : R ⊂ Z) : potential G R < potential G Z + 4 := by
    have := m.proper_lower zs ⟨u,rz.1 (border_sub hu)⟩
    omega
  obtain ⟨X,xs,xn,H,le,crit,lt⟩ := m.contract_all sub large gap p
  have xr := xs.trans p.image_sub
  have four := (card_le_card xs).trans p.four
  have boundH := (m.smaller_order lt crit).upper
  have upper := potential_mono_edges (G := H) (H := contractClasses G R f)
    (X ∪ (S \ R)) (fun _ _ _ _ a => le a)
  have eq := contractClasses_exact (G := G) (f := f) xr (disjoint_sdiff (t := S))
  rw [union_sdiff_of_subset sub.1] at eq
  have less := contractClasses_crossing (G := G) (f := f) xr (disjoint_sdiff (t := S))
  have := m.large
  have one : X.card ≤ 1 := by
    by_contra! ge
    have := potential_medium (contractClasses G R f) ge four
    omega
  have lower := potential_small (contractClasses G R f) xn four
  have kept (w) (hw : w ∈ border G S R) : f w ∈ X := by
    obtain ⟨hr,t,ht,a⟩ := mem_border.mp hw
    exact contractClasses_all_links (G := G) xr disjoint_sdiff (by omega) ht hr a
  rw [← rep u (border_sub hu), ← rep v (border_sub hv), card_le_one.mp one _ (kept u hu) _ (kept v hv)]


/-- Every pair in a proper subset can be separated by a four-colouring.
Equivalently, adding any single edge on a proper subset is safe. -/
theorem separate_all (m : DensityMinimum G S) : ProperSeparation G S := by
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro sub u hu v hv ne
    by_contra no
    have force : ForcedPair G R u v :=
      ⟨hu,hv,ne,fun c hc => by_contra fun h => no ⟨c,hc,h⟩⟩
    have sep : ProperSeparation G R := fun D dr => ih D dr (ssubset_trans dr sub)
    obtain ⟨large,eq,_⟩ := m.forced_ore sub force sep
    obtain ⟨B, bs, n⟩ := exists_subset_card_eq (m.border_three sub (by omega))
    obtain ⟨a,b,w,ab,aw,bw,rfl⟩ := card_eq_three.mp n
    have ha : a ∈ border G S R := bs (by simp)
    have hb : b ∈ border G S R := bs (by simp)
    have hw : w ∈ border G S R := bs (by simp)
    have f : ForcedPair G R a b :=
      ⟨border_sub ha, border_sub hb, ab, fun _ hc => m.monochromatic sub large eq.le hc ha hb⟩
    obtain ⟨_,_,J,ore,h⟩ := m.forced_ore sub f sep
    obtain ⟨c,bc,oc⟩ := m.critical.colour_proper sub
    obtain ⟨z,hz,d⟩ := ore.separate_third h sep (FourOn.mk bc oc) (border_sub hw) aw.symm bw.symm
    exact d (m.monochromatic sub large eq.le hz ha hw)

/-- Larger proper subsets cannot have potential at most nine. -/
theorem ten (m : DensityMinimum G S) (sub : R ⊂ S) (large : 5 ≤ R.card) :
    10 ≤ potential G R := by
  by_contra! low
  obtain ⟨B, bs, n⟩ := exists_subset_card_eq (show 2 ≤ (border G S R).card by
    have := m.border_three sub (by omega)
    omega)
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp n
  have ha : a ∈ border G S R := bs (by simp)
  have hb : b ∈ border G S R := bs (by simp)
  obtain ⟨c,hc,d⟩ := m.separate_all R sub a (border_sub ha) b (border_sub hb) ne
  exact d (m.monochromatic sub large (by omega) hc ha hb)

end DensityMinimum
end BK9.V3
