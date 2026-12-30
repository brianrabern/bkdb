import BoundaryOutside

/-! # Recolour through an arbitrary connected region of zero weight -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c d : V → ℕ} {P R : Finset V} {z r : V}


theorem finish_piece (p : FourOn G (R \ P) c)
    (sol : ListCol G P (residual G R P c)) :
    ∃ d, FourOn G R d ∧ ∀ v ∈ R \ P, d v = c v := by
  obtain ⟨f,h,t⟩ := sol
  let d v := if v ∈ P then f v else c v
  have off (v) (n : v ∉ P) : d v = c v := ite_eq_right n
  have cross (u) (i : u ∈ P) (v) (k : v ∈ R) (n : v ∉ P) (e : G.Adj u v) : d u ≠ d v := by
    rw [off _ n,show d u = f u from ite_eq_left i]
    exact fun a => (mem_sdiff.mp (h _ i)).2 (mem_image.mpr
      ⟨v,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨k,n⟩,e⟩,a.symm⟩)
  refine ⟨d,⟨fun v i => ?_,fun u i v k e => ?_⟩,fun _ a => off _ (mem_sdiff.mp a).2⟩
  · by_cases m : v ∈ P
    · rw [show d v = f v from ite_eq_left m]
      exact mem_range.mp (mem_sdiff.mp (h _ m)).1
    rw [off _ m]; exact p.bound _ (mem_sdiff.mpr ⟨i,m⟩)
  by_cases m : u ∈ P
  · by_cases n : v ∈ P
    · simpa only [d,ite_eq_left m,ite_eq_left n] using t u m v n e
    exact cross _ m _ k n e
  by_cases n : v ∈ P
  · exact (cross _ n _ i m e.symm).symm
  rw [off _ m,off _ n]
  exact p.valid _ (mem_sdiff.mpr ⟨i,m⟩) _ (mem_sdiff.mpr ⟨k,n⟩) e

theorem extend_patch (sub : P ⊆ R) (cn : ConnOn G P) (cap : ∀ v ∈ P, degIn G R v ≤ 4)
    (j : y ∈ P) (small : degIn G R y ≤ 3) (p : FourOn G (R \ P) c) :
    ∃ d, FourOn G R d ∧ ∀ v, v ∉ P → d v = c v := by
  have l (v) (m : v ∈ P) : degIn G P v ≤ (residual G R P c v).card :=
    card_left sub c ((cap v m).trans (card_range _).ge)
  have extra : degIn G P y < (residual G R P c y).card := by
    have a := le_card_sdiff ((anchors G (R \ P) y).image c) (range 4)
    have b : ((anchors G (R \ P) y).image c).card ≤ degIn G (R \ P) y := card_image_le
    have h := degIn_union (G := G) (disjoint_sdiff (s := P) (t := R)) y
    rw [union_sdiff_of_subset sub] at h
    rw [card_range] at a
    change _ < (range 4 \ (anchors G (R \ P) y).image c).card
    omega
  obtain ⟨d,q,g⟩ := finish_piece p (listCol_of_surplus cn l j extra)
  exact ⟨fun v => if v ∈ R then d v else c v,
    ⟨fun _ m => by rw [ite_eq_left m]; exact q.bound _ m,
      fun _ m _ n e => by rw [ite_eq_left m,ite_eq_left n]; exact q.valid _ m _ n e⟩,
    fun v m => by
      by_cases n : v ∈ R
      · dsimp only; rw [ite_eq_left n]; exact g v (mem_sdiff.mpr ⟨n,m⟩)
      exact ite_eq_right n⟩

structure Patch (G : SimpleGraph V) [DecidableRel G.Adj] (R P : Finset V) (w : V → ℤ) : Prop where
  sub : P ⊆ R
  conn : ConnOn G P
  cap : ∀ v ∈ P, degIn G R v ≤ 4
  zero : ∀ v ∈ P, w v = 0

structure EndAt (G : SimpleGraph V) [DecidableRel G.Adj] (R P : Finset V) (x : V) : Prop where
  mem : x ∈ R
  out : x ∉ P
  small : degIn G R x ≤ 3
  touch : ∃ r ∈ P, G.Adj x r

theorem relay (k : Conserved G R w) (p : FourOn G R c) (u : Patch G R P w)
    (h : EndAt G R P x) (j : EndAt G R P y) (ne : x ≠ y) (nx : w x ≠ 0)
    (i : r ∈ P) (e : G.Adj x r) :
    ∃ d, FourOn G R d ∧ d x = c r ∧ ∀ v, v ∉ P → v ≠ x → v ≠ y → d v = c v := by
  let Q := insert y P
  have sub : Q ⊆ R := insert_subset j.mem u.sub
  have cn : ConnOn G Q := by
    obtain ⟨s,m,b⟩ := j.touch
    refine connOn_of_root (mem_insert_self y P) (fun v a => ?_)
    rcases mem_insert.mp a with rfl|l
    · exact .refl
    exact (show Reach G Q y s from Relation.ReflTransGen.single
      ⟨b,mem_insert_of_mem m⟩).trans (Reach.mono (u.conn s m v l) (subset_insert ..))
  have cap (v) (a : v ∈ Q) : degIn G R v ≤ 4 := by
    rcases mem_insert.mp a with rfl|l
    · exact j.small.trans (by decide)
    exact u.cap _ l
  have q : FourOn G (R \ Q) c :=
    ⟨fun _ a => p.bound _ (mem_sdiff.mp a).1,
     fun _ a _ b => p.valid _ (mem_sdiff.mp a).1 _ (mem_sdiff.mp b).1⟩
  have t := (k.rainbow p h.mem nx h.small).2
  have free (v) (a : v ∈ R \ Q) (b : G.Adj x v) (eq : c v = c r) : False := by
    have l := t (mem_anchors.mpr ⟨(mem_sdiff.mp a).1,b⟩)
      (mem_anchors.mpr ⟨u.sub i,e⟩) eq
    exact (mem_sdiff.mp a).2 (l.symm ▸ (show r ∈ Q from mem_insert_of_mem i))
  obtain ⟨d,f,g⟩ := extend_patch sub cn cap (mem_insert_self y P) j.small
    (repaint q (p.bound _ (u.sub i)) free)
  refine ⟨d,f,?_,fun v a b l => ?_⟩
  · rw [g _ (by simp [Q,ne,h.out]),update_self]
  rw [g _ (by simp [Q,l,a]),update_of_ne b]

end ThreeEdges.Boundary
