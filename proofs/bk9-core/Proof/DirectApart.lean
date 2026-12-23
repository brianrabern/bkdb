import DirectPair

/-! # XIV §4.1. Protected tips cannot be adjacent. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips HighLabels
variable {V : Type} [DecidableEq V] [Fintype V] {G J K : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {A B S R L : Finset V} {q y p z a b : V}
    {f : Frame G A q y} {g : Frame G B p z}

/-- A B centre on a disjoint opposite four misses every high, and has no B exit. -/
def Away (f : Frame G A q y) (g : Frame G B p z) :=
  ∀ x ∈ f.E f.w, x ∈ g.block → x ∈ B

omit [Fintype V] [DecidableRel G.Adj] in
theorem Wing.across (w : Wing f p) (s : Wing g q) (h : g.w ∈ f.B) :
    ∀ x ∈ g.T, ∀ y ∈ f.T, G.Adj x y := by
  intro x i y j
  have same : g.T = {p,g.w} := (eq_of_subset_of_card_le
    (insert_subset g.tip (singleton_subset_iff.mpr g.other)) (by rw [card_pair g.ne,s.twin.two])).symm
  rw [same,mem_insert,mem_singleton] at i
  rcases i with rfl|i
  · exact w.twin.hit w.ext _ j
  rw [i]
  exact (f.centre.full _ j _ (mem_union_right _ h)).symm

theorem Wing.choose (w : Wing f p) (s : Wing g q) (m : Minimum G)
    (i : a ∈ f.E q) (n : a ≠ p) :
    ∃ v ∈ f.B, v ∉ g.T ∧ ¬ G.Adj v a := by
  have lo := w.twin.one_wing m i w.ext n w.hit
  have bound := (degIn_mono (G := G) (subset_insert p f.B) a).trans lo
  have sz := le_card_sdiff (insert g.w (anchors G f.B a)) f.B
  have up := card_insert_le g.w (anchors G f.B a)
  rw [w.twin.three] at sz
  unfold degIn at bound
  obtain ⟨v,k⟩ := card_pos.mp (show 0 < (f.B \ insert g.w (anchors G f.B a)).card by omega)
  obtain ⟨j,l⟩ := mem_sdiff.mp k
  refine ⟨v,j,?_,fun e => l (mem_insert_of_mem (mem_anchors.mpr ⟨j,e.symm⟩))⟩
  intro u
  have same : g.T = {p,g.w} := (eq_of_subset_of_card_le
    (insert_subset g.tip (singleton_subset_iff.mpr g.other)) (by rw [card_pair g.ne,s.twin.two])).symm
  rw [same,mem_insert,mem_singleton] at u
  rcases u with rfl|u
  · exact (w.hit _ j).ne rfl
  exact l (mem_insert.mpr (.inl u))

theorem Link.shared (l : Link J S L f g) (m : Minimum G)
    (w : Wing f p) (s : Wing g q) (h : g.w ∈ f.B) (take : g.B ⊆ f.block)
    (ai : a ∈ f.E q) (bi : b ∈ g.E p) (al : a ∈ L) (bl : b ∈ L) : False := by
  have ap : a ≠ p := fun e => (mem_sdiff.mp (l.inside _ al).2).2 (mem_insert.mpr (.inl e))
  have an : ¬ J.Adj p a := by
    intro e
    have j := l.flip.contact al e
    have lo := w.twin.one_wing m ai w.ext ap w.hit
    have low := le_degIn_of_subset (G := G) (v := a)
      (insert_subset (mem_insert_self p f.B) (singleton_subset_iff.mpr (mem_insert_of_mem h)))
      (by simp [s.twin.hit j _ g.tip,s.twin.hit j _ g.other])
    rw [card_pair g.ne] at low
    omega
  have ab : a ≠ b := fun e => an (e.symm ▸ l.flip.edge bi)
  have bn : ¬ J.Adj q b := by
    intro k
    have hz := l.contact bl k
    have eq : f.E q = {a,p} := (eq_of_subset_of_card_le
      (insert_subset ai (singleton_subset_iff.mpr w.ext)) (by rw [f.pair _ f.tip,card_pair ap])).symm
    simp [eq,ab.symm,show b ≠ p from (l.flip.edge bi).ne.symm] at hz
  have clean : Disjoint A g.block := disjoint_left.mpr (fun _ i =>
    (mem_sdiff.mp (l.rows.1 (mem_insert_of_mem (mem_insert_of_mem i)))).2)
  have other : Disjoint B f.block := disjoint_left.mpr (fun _ i =>
    (mem_sdiff.mp (l.rows.2 (mem_insert_of_mem (mem_insert_of_mem i)))).2)
  have k : Shared f g a b :=
    ⟨w.twin,s.twin,ai,bi,l.out al,l.out bl,w.across s h,clean,other,
      (mem_sdiff.mp (l.rows.1 (mem_insert_of_mem (mem_insert_self ..)))).2,
      (mem_sdiff.mp (l.rows.2 (mem_insert_of_mem (mem_insert_self ..)))).2,take,
      l.fp.clean a (l.inside _ al).1,w.choose s m ai ap,
      l.sub (l.clique _ al _ bl ab),l.sub (((l.meet _ al).2.resolve_left an).symm),
      l.sub (((l.meet _ bl).1.resolve_left bn).symm)⟩
  exact k.exclude m

theorem Link.distinct (l : Link J S L f g) (m : Minimum G) (h : J.Adj q p)
    (dis : Disjoint f.block g.block) (away : Away f g)
    (diff : f.E q ≠ f.E f.w) (ai : a ∈ f.E q) (low : a ∈ lowPart J 4 S) : False := by
  have one := l.some_old diff ai (l.left _ ai low) away m
  exact by_stars (e := a) m dis l.gp.left one (.inl (l.flip.known h.symm))

end BK9.V3.Direct
