import StaticCores
import FiveReplay

/-! # Minimise the number of minimal obstructions, once for all departures -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

variable {W T : Finset V} {x w q : V} {J F : SimpleGraph V}

def MinimalBad (G : SimpleGraph V) (W : Finset V) : Prop :=
  ¬ ColOn G W 4 ∧ ∀ U ⊂ W, ColOn G U 4

noncomputable def minimalSupports (G : SimpleGraph V) (A : Finset V) : Finset (Finset V) := by
  classical
  exact A.powerset.filter (MinimalBad G)

omit [Fintype V] in
/-- A finite set system observation. If the number of contained sets
does not decrease, each loss forces a gain at the incoming point. -/
theorem incoming_support {G : SimpleGraph V} (low : (minimalSupports G A).card ≤
    (minimalSupports G (insert w (A.erase x))).card) (bad : MinimalBad G W)
    (wa : W ⊆ A) (xw : x ∈ W) (ne : x ≠ w) :
    ∃ T ⊆ insert w (A.erase x), MinimalBad G T ∧ w ∈ T := by
  classical
  by_contra! no
  have strict : minimalSupports G (insert w (A.erase x)) ⊂ minimalSupports G A := by
    constructor
    · intro T h
      obtain ⟨k,m⟩ := mem_filter.mp h
      have sub := mem_powerset.mp k
      have out := no T sub m
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,m⟩
      intro v hv
      exact mem_of_mem_erase ((mem_insert.mp (sub hv)).resolve_left (fun e => out (e ▸ hv)))
    · intro back
      have k := back (mem_filter.mpr ⟨mem_powerset.mpr wa,bad⟩)
      exact notMem_erase x A ((mem_insert.mp (mem_powerset.mp (mem_filter.mp k).1 xw)).resolve_left ne)
  exact (card_lt_card strict).not_ge low

/-- The same minimum works for all moves on this side. -/
def LeastSupports (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) : Prop :=
  ∀ t, P.Move G r K b s t → (minimalSupports G (s b)).card ≤ (minimalSupports G (t b)).card

theorem least_in_sink (sink : Sink (P.Move G r K b) s) :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧ Sink (P.Move G r K b) t ∧
      P.LeastSupports G r K t b := by
  classical
  let L := univ.filter fun t => ReflTransGen (P.Move G r K b) s t
  obtain ⟨t,h,low⟩ := exists_min_image L (fun t => (minimalSupports G (t b)).card)
    ⟨s,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  have path := (mem_filter.mp h).2
  exact ⟨t,path,sink_again sink path,fun u k =>
    low u (mem_filter.mpr ⟨mem_univ _,path.tail k⟩)⟩

/-- A minimal support determines a minimal fixed obstruction. -/
theorem MinimalBad.core (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (j : Witness G (s b) J W)
    (h : MinimalBad G W) : CoreAt G s b (W ∩ fixed G s b) := by
  classical
  have sub : W ⊆ slice G s b (W ∩ fixed G s b) := by
    intro i k
    by_cases f : i ∈ fixed G s b
    · exact mem_union_right _ (mem_inter.mpr ⟨k,f⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨j.sub k,f⟩)
  refine ⟨inter_subset_right,fun paint => h.1 (colOn_of_subgraph paint sub
    (fun _ _ _ _ e => e)),?_⟩
  intro C small
  by_contra bad
  obtain ⟨U,k,I,le,crit,_⟩ := exists_criticalOn bad
  have side : slice G s b C ⊆ s b :=
    union_subset sdiff_subset (small.1.trans (inter_subset_right.trans (filter_subset ..)))
  have f : Witness G (s b) I U := ⟨k.trans side,le,crit⟩
  have fix : U ∩ fixed G s b ⊆ C := by
    intro i hi
    obtain ⟨iu,ifx⟩ := mem_inter.mp hi
    exact (mem_union.mp (k iu)).resolve_left (fun l => (mem_sdiff.mp l).2 ifx)
  have inside := fixed_determines m sel cur j f (fix.trans (small.1.trans inter_subset_left))
  have proper : U ⊂ W := ⟨inside,fun back => small.2
    ((inter_subset_inter_right back).trans fix)⟩
  exact crit.bad (colOn_of_subgraph (h.2 _ proper) Subset.rfl (fun _ _ _ _ e => le e))

theorem MinimalBad.realise {G : SimpleGraph V} (h : MinimalBad G W) (sub : W ⊆ A) :
    ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj), Witness G A F W := by
  classical
  obtain ⟨U,k,I,le,crit,_⟩ := exists_criticalOn h.1
  have eq : U = W := by
    by_contra ne
    exact crit.bad (colOn_of_subgraph (h.2 _ (ssubset_of_subset_of_ne k ne)) Subset.rfl
      (fun _ _ _ _ e => le e))
  subst U
  exact ⟨I,inferInstance,sub,le,crit⟩

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (o : P.Offer G r K s b w W)
include m sel o
/-- Every spare now gives an immediate minimal return. There is
no assumption on the number or the destinations of the exits. -/
theorem Offer.immediate (least : P.LeastSupports G r K s b) (bad : MinimalBad G W) :
    ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj) (T : Finset V),
      Witness G (exchange s b o.high w b) F T ∧ MinimalBad G T ∧
      w ∈ T ∧ (W.erase o.high ∩ T).Nonempty := by
  classical
  obtain ⟨d,next⟩ := o.move_data m sel
  have step : P.Move G r K b s (exchange s b o.high w) :=
    ⟨o.graph,o.dec,W,o.high,w,d,rfl,next⟩
  have lo := least _ step
  simp only [exchange,↓reduceIte] at lo
  obtain ⟨T,sub,h,wt⟩ := incoming_support lo bad o.j.sub o.first.1 (mem_anchors.mp d.hit).2.ne
  have part : T ⊆ exchange s b o.high w b := by simpa only [exchange,↓reduceIte] using sub
  obtain ⟨F,dec,f⟩ := h.realise part
  refine ⟨F,dec,T,f,h,wt,?_⟩
  by_contra miss
  have dis : Disjoint (W.erase o.high) T := disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp miss)
  have rw := (d.enters m next).1
  have cap := ((next.1.1.1 b).1.opposite (m.degree_le _) rw.1 rw.2).1
  have inc := degIn_mono (G := G) (union_subset (d.still_out m sel next .refl).2.2 f.sub) w
  rw [degIn_union dis,cap] at inc
  have := f.lower wt
  have := o.two_stay m sel d
  omega

#print axioms Offer.immediate
end ThreeEdges.Support.Policy
