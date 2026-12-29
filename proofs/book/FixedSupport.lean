import ArtificialEdge

/-! # Fixed vertices determine witness supports -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {x : V} {K : Holds V} {T U X A : Finset V}
    {J F I : SimpleGraph V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s)
include m sel cur

/-- Four releasing neighbours of a release would give a five on this side. -/
theorem touches_fixed (f : Witness G (s b) F U) (xu : x ∈ U)
    (rx : Release G (s b) x) : ∃ y ∈ U ∩ fixed G s b, G.Adj x y := by
  classical
  by_contra! no
  obtain ⟨N,sub,n⟩ := exists_subset_card_eq (f.lower xu)
  have adj (y) (yn : y ∈ N) := mem_anchors.mp (sub yn)
  have rel (y) (yn : y ∈ N) : Release G (s b) y := by
    by_contra miss
    obtain ⟨yu,xy⟩ := adj _ yn
    exact no y (mem_inter.mpr ⟨yu,mem_filter.mpr ⟨f.sub yu,miss⟩⟩) xy
  have out : x ∉ N := fun k => (adj x k).2.ne rfl
  apply (cur.1.1.1 b).1.left (insert x N)
    (insert_subset rx.1 (fun _ h => (rel _ h).1))
  refine ⟨?_,by simp [out,n]⟩
  intro i hi k hk ne
  rcases mem_insert.mp hi with rfl | a
  · exact (adj _ ((mem_insert.mp hk).resolve_left ne.symm)).2
  rcases mem_insert.mp hk with rfl | c
  · exact (adj _ a).2.symm
  exact link m cur sel (rel _ a) (rel _ c) rx ne (adj _ a).2 (adj _ c).2

/-- On one side, containment of fixed parts implies containment of supports. -/
theorem fixed_determines (j : Witness G (s b) J T) (f : Witness G (s b) F U)
    (sub : U ∩ fixed G s b ⊆ T) : U ⊆ T := by
  classical
  intro x xu
  by_cases rx : Release G (s b) x
  · obtain ⟨y,yh,xy⟩ := touches_fixed m sel cur f xu rx
    exact release_closed m cur j (sub yh) (mem_inter.mp yh).2 rx xy.symm
  exact sub (mem_inter.mpr ⟨xu,mem_filter.mpr ⟨f.sub xu,rx⟩⟩)

variable (sink : Sink (P.Move G r K b) s) (path : ReflTransGen (P.Move G r K b) s t)
include sink path

/-- Only containment on fixed vertices is assumed. Arbitrarily many
releases, including ones outside every old witness, may be used. -/
theorem fixed_descent (j : Witness G (s b) J T) (f : Witness G (t b) F U)
    (sub : U ∩ fixed G t b ⊆ T) :
    ∃ I X, Witness G (s b) I X ∧ X ⊆ T ∧ X.card ≤ U.card ∧
      X ∩ fixed G s b ⊆ U ∩ fixed G t b := by
  obtain ⟨p,q⟩ := sink_projection m sel sink path
  obtain ⟨I,X,i,_,n,h⟩ := q.pull f (fun y yu yf => ⟨J,T,j,sub (mem_inter.mpr ⟨yu,yf⟩)⟩)
  exact ⟨I,X,i,fixed_determines m sel cur j i (h.trans sub),n,h⟩

/-- Fixed parts of inclusion-minimal supports form an antichain in the sink.
If they agree, applying this in both directions gives equality of orders. -/
theorem fixed_antichain (j : Witness G (s b) J T)
    (minimal : ∀ X ⊂ T, ColOn G X 4) (f : Witness G (t b) F U)
    (sub : U ∩ fixed G t b ⊆ T) :
    T ∩ fixed G s b = U ∩ fixed G t b ∧ T.card ≤ U.card := by
  obtain ⟨I,X,i,xt,n,h⟩ := fixed_descent m sel cur sink path j f sub
  have eq : X = T := by
    by_contra ne
    exact i.critical.bad (colOn_of_subgraph (minimal X (ssubset_of_subset_of_ne xt ne))
      Subset.rfl (fun _ _ _ _ e => i.edges e))
  subst X
  exact ⟨Subset.antisymm h (subset_inter sub
    (inter_subset_right.trans (fixed_eq m sel sink path).le)),n⟩

/-- Delete a fixed four from the fixed part of a witness. If the
remainder is colourable, it stays colourable with ALL later releases. -/
theorem four_free (j : Witness G (s b) J T)
    {B : Finset V} (fix : B ⊆ fixed G s b) (size : B.card = 4) (cl : CliqueOn G B)
    (paint : ColOn G (T \ B) 4) (at_t : A ⊆ t b) (old : A ∩ fixed G t b ⊆ T)
    (miss : ¬ B ⊆ A) : ColOn G A 4 := by
  classical
  by_contra bad
  obtain ⟨U,ua,F,le,c,_⟩ := exists_criticalOn bad
  have f : Witness G (t b) F U := ⟨ua.trans at_t,le,c⟩
  obtain ⟨I,X,i,xt,_,h⟩ := fixed_descent m sel cur sink path j f
    (fun _ k => old (mem_inter.mpr ⟨ua (mem_inter.mp k).1,(mem_inter.mp k).2⟩))
  have dis : Disjoint B X := by
    by_contra hit
    have all := four_closed m cur i fix size cl hit
    exact miss fun y yb => ua (mem_inter.mp (h (mem_inter.mpr ⟨all yb,fix yb⟩))).1
  exact i.critical.bad (colOn_of_subgraph paint
    (fun _ k => mem_sdiff.mpr ⟨xt k,disjoint_right.mp dis k⟩) (fun _ _ _ _ e => i.edges e))

/-- The entire region still colours if w is across. Even the fixed four
may now be included in full. -/
theorem Domain.off_colours (j : Witness G (s b) J T)
    {B D L : Finset V} {w : V} (a : P.Domain G r K b D L s)
    (many : 1 < (L ∩ s b).card) (wl : w ∈ L) (two : degIn G B w = 2)
    (fix : B ⊆ fixed G s b) (size : B.card = 4) (cl : CliqueOn G B)
    (paint : ColOn G (T \ B) 4) (at_t : A ⊆ t b) (old : A ∩ fixed G t b ⊆ T)
    (off : w ∉ t b) : ColOn G A 4 := by
  classical
  by_contra bad
  obtain ⟨U,ua,F,le,c,_⟩ := exists_criticalOn bad
  have f : Witness G (t b) F U := ⟨ua.trans at_t,le,c⟩
  have miss : ¬ B ⊆ U := by
    intro bu
    have hit : ¬ Disjoint B U := by
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < B.card by omega)
      exact not_disjoint_iff.mpr ⟨z,hz,bu hz⟩
    have now := a.along m sel path
    have high := a.four_return m sel now.cur f
      (fix.trans (fixed_eq m sel sink path).ge) size cl path many wl two hit
    exact off (f.sub high.2.1.1)
  have col := four_free m sel cur sink path j fix size cl paint f.sub
    (fun _ k => old (mem_inter.mpr ⟨ua (mem_inter.mp k).1,(mem_inter.mp k).2⟩)) miss
  exact c.bad (colOn_of_subgraph col Subset.rfl (fun _ _ _ _ e => le e))

#print axioms Domain.off_colours
#print axioms fixed_antichain
#print axioms four_free
end ThreeEdges.Support.Policy
