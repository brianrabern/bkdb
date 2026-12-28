import AgreementExhaust
import PairClosure

/-! Three independent exterior turns require two separated obstructions.
Use the two-contact form of the minority argument, so that no bound on
the number of contacts in any one part is needed. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest Function
open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed
open Reopen.Door.Clear.Tri.Signed.Binary
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {R T D U : Finset V} {x y z : V} {c : V → ℕ} {τ : ℕ → ℕ}

def District (G : SimpleGraph V) [DecidableRel G.Adj] (R T D : Finset V) :=
  D ∈ T.image (region G T) ∧ Piece G R T D

theorem district (sub : T ⊆ R) (lo : ∀ i ∈ T, degIn G R i ≤ 4)
    (m : D ∈ T.image (region G T)) : District G R T D := by
  refine ⟨m,?_⟩
  obtain ⟨v,n,rfl⟩ := mem_image.mp m
  exact ⟨sub,regionSub n,linked n,fun _ a _ b e => inRegion.mpr ((inRegion.mp a).tail ⟨e,b⟩),
    fun _ a => lo _ (regionSub n a)⟩

theorem District.apart (p : District G R T D) (q : District G R T U) (ne : D ≠ U) :
    Apart G R D U := by
  have dis : Disjoint D U := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp p.1
    obtain ⟨j,n,rfl⟩ := mem_image.mp q.1
    apply disjointRegions n
    intro a
    apply ne
    ext k
    rw [inRegion,inRegion]
    exact ⟨fun b => (Reach.symm a m).trans b,fun b => a.trans b⟩
  exact ⟨p.2.inside.trans p.2.sub,q.2.inside.trans q.2.sub,p.2.low,q.2.low,dis,
    fun i m j n e => Finset.disjoint_left.mp dis (p.2.closed _ m _ (q.2.inside n) e) n⟩

omit [Fintype V] in
theorem restore (hc : FourOn G (R \ T) c) (good : ListCol G T (residual G R T c)) :
    ∃ d, FourOn G R d ∧ ∀ i ∈ R \ T, d i = c i := by
  obtain ⟨g,l,v⟩ := good
  let d i := if i ∈ T then g i else c i
  have keep (i) (m : i ∈ R \ T) : d i = c i := ite_eq_right (mem_sdiff.mp m).2
  have hit {i} (m : i ∈ T) : d i ∈ residual G R T c i := by simpa [d,m] using l i m
  have cross {i j} (m : i ∈ T) (n : j ∈ R \ T) (e : G.Adj i j) : d i ≠ d j := by
    rw [keep j n]
    exact fun eq => (mem_sdiff.mp (hit m)).2 (mem_image.mpr ⟨j,mem_anchors.mpr ⟨n,e⟩,eq.symm⟩)
  refine ⟨d,⟨?_,?_⟩,keep⟩
  · intro i m
    by_cases a : i ∈ T
    · exact mem_range.mp (mem_sdiff.mp (hit a)).1
    have b := mem_sdiff.mpr ⟨m,a⟩
    rw [keep _ b]
    exact hc.bound _ b
  intro i m j n e
  by_cases a : i ∈ T
  · by_cases b : j ∈ T
    · simpa [d,a,b] using v _ a _ b e
    exact cross a (mem_sdiff.mpr ⟨n,b⟩) e
  have u := mem_sdiff.mpr ⟨m,a⟩
  by_cases b : j ∈ T
  · exact (cross b u e.symm).symm
  have w := mem_sdiff.mpr ⟨n,b⟩
  rw [keep i u,keep j w]
  exact hc.valid i u j w e

theorem rejectTurn (sub : T ⊆ R) (lo : ∀ i ∈ T, degIn G R i ≤ 4)
    (mx : x ∈ R \ T) (my : y ∈ R \ T) (a : ForcedPair G R x y)
    (hc : FourOn G (R \ T) c) (ne : c x ≠ c y) :
    ∃ D, District G R T D ∧ ¬ListCol G D (residual G R T c) := by
  by_contra! no
  obtain ⟨d,g,k⟩ := restore hc (byRegion fun _ m => no _ (district sub lo m))
  exact ne ((k _ mx).symm.trans ((a.2.2.2 _ g).trans (k _ my)))

omit [Fintype V] in
theorem Piece.full (p : Piece G R T D) (bad : ¬ ListCol G D (residual G R T c)) :
    ∀ i ∈ D, degIn G R i = 4 := by
  intro i m
  apply (p.low i m).antisymm
  by_contra! small
  have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := R)) i
  rw [union_sdiff_of_subset p.sub] at sum
  have k : #(range 4) - #((anchors G (R \ T) i).image c) ≤ #(residual G R T c i) :=
    le_card_sdiff ..
  have card : #((anchors G (R \ T) i).image c) ≤ degIn G (R \ T) i := card_image_le
  rw [card_range] at k
  have := degIn_mono (G := G) p.inside i
  exact bad (listCol_of_surplus p.cn (fun _ n => p.room c n) m (by omega))

theorem District.guard (p : District G R T D) (hc : FourOn G R c)
    (inv : Involutive τ) (cl : ∀ i ∈ range 4, τ i ∈ range 4)
    {s : V → Bool} (bad : ¬ListCol G D (residual G R T (shift τ c s))) :
    ∃ u v, touches D (anchors G (R \ T)) u ∧ touches D (anchors G (R \ T)) v ∧
      s u ≠ s v ∧ τ (c u) ≠ c u ∧ τ (c v) ≠ c v ∧
      ∀ t, t u = t v → ListCol G D (residual G R T (shift τ c t)) := by
  obtain ⟨i,m,eq⟩ := mem_image.mp p.1
  have n : i ∈ D := eq ▸ inRegion.mpr .refl
  obtain ⟨w,b,_⟩ := rooted p.2.cn i n 0
  let H := anchors G (R \ T)
  let g := fun i => if i ∈ R then c i else 0
  have cap : ∀ u ∈ D, degIn G D u + #(H u) ≤ #(range 4) := by
    intro u k
    have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := R)) u
    rw [union_sdiff_of_subset p.2.sub] at sum
    rw [card_range]
    exact (Nat.add_le_add_right (degIn_mono (G := G) p.2.inside u) _).trans
      (sum.ge.trans (p.2.low u k))
  have col : ∀ i, g i ∈ range 4 := by
    intro j
    unfold g
    split
    · exact mem_range.mpr (hc.bound _ ‹_›)
    simp
  have good : ListCol G D (leftOver (range 4) H g) := by
    have ds := p.2.inside.trans p.2.sub
    refine ⟨c,fun j k => mem_sdiff.mpr ⟨mem_range.mpr (hc.bound _ (ds k)),?_⟩,
      fun _ a _ l => hc.valid _ (ds a) _ (ds l)⟩
    intro l
    obtain ⟨v,a,e⟩ := mem_image.mp l
    obtain ⟨vm,r⟩ := mem_anchors.mp a
    have s := (mem_sdiff.mp vm).1
    exact hc.valid _ s _ (ds k) r.symm (by simpa [g,s] using e)
  have same (t : V → Bool) : leftOver (range 4) H (shift τ g t) =
      residual G R T (shift τ c t) := by
    funext j
    unfold leftOver residual left
    congr 1
    apply image_congr
    intro v a
    have s := (mem_sdiff.mp (mem_anchors.mp a).1).1
    simp [shift,g,s]
  rcases protect b ⟨i,n⟩ inv cl cap col good with all|⟨u,v,l,r,_,f⟩
  · exact (bad (same s ▸ all s)).elim
  have guard (t : V → Bool) (e : t u = t v) : ListCol G D (residual G R T (shift τ c t)) :=
    same t ▸ f t e
  have miss {j} (a : τ (c j) = c j) (d : Bool) :
      shift τ c (update s j d) = shift τ c s := by
    ext k
    by_cases o : k = j
    · subst k; simp [shift,a]
    simp [shift,o]
  refine ⟨u,v,l,r,fun e => bad (guard s e),?_,?_,guard⟩
  · intro a
    apply bad
    rw [← miss a (s v)]
    apply guard
    simp [show v ≠ u by rintro rfl; exact bad (guard s rfl)]
  intro a
  apply bad
  rw [← miss a (s u)]
  apply guard
  simp [show u ≠ v by rintro rfl; exact bad (guard s rfl)]

end BK9.V3.Agreement
