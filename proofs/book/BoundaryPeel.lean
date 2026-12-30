import BoundarySilent

/-! # Reversing an arbitrary sequence of repairs -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c d : V → ℕ} {P R : Finset V} {z r : V}


/-- Every colouring of T extends over R, with the colours on T kept. -/
structure Restores (G : SimpleGraph V) (R L : Finset V) : Prop where
  sub : L ⊆ R
  back : ∀ c, FourOn G L c → ∃ d, FourOn G R d ∧ ∀ v ∈ L, d v = c v

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Restores.trans (p : Restores G R L) (q : Restores G L P) : Restores G R P := by
  refine ⟨q.sub.trans p.sub,fun c h => ?_⟩
  obtain ⟨d,t,l⟩ := q.back c h
  obtain ⟨f,u,m⟩ := p.back d t
  exact ⟨f,u,fun v i => (m v (q.sub i)).trans (l v i)⟩

/-- Remove a whole low piece and one responsive vertex with at most
two neighbours left. This rule can be iterated in any induced subgraph. -/
theorem peel_step (sub : R ⊆ S) (low : P ⊆ lo G S) (_inR : P ⊆ R) (ne : P.Nonempty)
    (xR : FreeAt G (R \ P) x) (hit : Responsive G P x) :
    Restores G R ((R \ P).erase x) := by
  refine ⟨(erase_subset ..).trans sdiff_subset,fun c h => ?_⟩
  let A := R \ P
  have size : ¬range 4 ⊆ (anchors G A x).image c := by
    intro k
    have t := (card_le_card k).trans (card_image_le.trans xR.2)
    rw [card_range] at t
    omega
  obtain ⟨a,j,m⟩ := not_subset.mp size
  have p : FourOn G A (update c x a) := by
    constructor
    · intro u i
      by_cases e : u = x
      · subst u; rw [update_self]; exact mem_range.mp j
      rw [update_of_ne e]; exact h.bound _ (mem_erase.mpr ⟨e,i⟩)
    intro u i v l e
    by_cases z : u = x
    · subst u; rw [update_self,update_of_ne e.ne.symm]
      exact fun t => m (mem_image.mpr ⟨_,mem_anchors.mpr ⟨l,e⟩,t.symm⟩)
    rw [update_of_ne z]
    by_cases b : v = x
    · subst v; rw [update_self]
      exact fun t => m (mem_image.mpr ⟨_,mem_anchors.mpr ⟨i,e.symm⟩,t⟩)
    rw [update_of_ne b]; exact h.valid _ (mem_erase.mpr ⟨z,i⟩) _ (mem_erase.mpr ⟨b,l⟩) e
  have solve : ∃ d, FourOn G A d ∧ ListCol G P (residual G R P d) ∧ ∀ v, v ≠ x → d v = c v := by
    have locked (f) (q : FourOn G A f) (bad : ¬ListCol G P (residual G R P f)) :
        Level G A P f := level_of_failure low ne (sdiff_subset.trans sub) disjoint_sdiff.symm q bad
    by_cases r : ListCol G P (residual G R P (update c x a))
    · exact ⟨_,p,r,fun _ n => update_of_ne n _ _⟩
    obtain ⟨b,l,q⟩ := spare p x xR.2
    exact ⟨_,q,by_contra (fun g => (locked _ p r).breaks hit p xR.1 l (locked _ q g)),
      fun _ n => by rw [update_of_ne n,update_of_ne n]⟩
  obtain ⟨d,q,s,g⟩ := solve
  obtain ⟨f,t,b⟩ := finish_piece q s
  exact ⟨f,t,fun v i => (b v (mem_erase.mp i).2).trans (g v (mem_erase.mp i).1)⟩

end ThreeEdges.Boundary
