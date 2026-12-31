import BoundarySpare

/-! # Move a missing component upstream, preserving the boundary off the walk -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {c f : V → ℕ} {a : ℕ}

theorem low_piece (p : Component G Ll P) : Piece G Hh P := by
  refine ⟨p.nonempty,p.conn,fun v i => ?_⟩
  change degIn G P v + degIn G Hh v ≤ _
  rw [card_range,← (mem_filter.mp (p.sub i)).2,← part (G := G) (S := S) v]
  exact Nat.add_le_add_right (degIn_mono (G := G) p.sub v) _

theorem high_level (crit : CriticalOn G S) (d : Component G Ll D)
    (col : FourOn G (S \ D) c) : Level G Hh D c := by
  intro w b a h
  refine Eq.trans ?_ (exterior_sum crit d.sub b d.nonempty col h)
  have sub : Hh ⊆ S \ D := sdiff_subset_sdiff Subset.rfl d.sub
  apply sum_subset sub
  intro v i n
  have l : v ∈ Ll := by_contra fun k => n (mem_sdiff.mpr ⟨(mem_sdiff.mp i).1,k⟩)
  have z : weight G D w v = 0 :=
    sum_eq_zero fun x m => ite_eq_right fun e => (mem_sdiff.mp i).2 (d.closed _ m _ l e)
  simp [z]

theorem Passage.move (e : Passage G S D P x) (crit : CriticalOn G S)
    (col : FourOn G (S \ D) c) (hit : Responsive G D x)
    (n : c x ≠ a) (q : FourOn G Hh (update c x a)) :
    ∃ f, FourOn G (S \ P) f ∧ ∀ v ∈ Hh, f v = update c x a v := by
  let R := (S \ P) \ D
  have sub : Hh ⊆ R := fun _ i =>
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp i).1,fun k => (mem_sdiff.mp i).2 (e.right.sub k)⟩,
      fun k => (mem_sdiff.mp i).2 (e.left.sub k)⟩
  have h := (mem_filter.mp e.port).1
  have bound := q.bound _ h
  rw [update_self] at bound
  have inc : R ⊆ S \ D := sdiff_subset_sdiff sdiff_subset Subset.rfl
  have p : FourOn G R (update c x a) := by
    refine repaint ⟨fun _ i => col.bound _ (inc i),
      fun _ i _ j => col.valid _ (inc i) _ (inc j)⟩ bound ?_
    intro v i edge
    obtain ⟨l,k⟩ := mem_sdiff.mp i
    obtain ⟨u,j⟩ := mem_sdiff.mp l
    have z : v ∈ Hh := mem_sdiff.mpr ⟨u,fun m => (e.cover _ m edge).elim k j⟩
    have t := q.valid _ h _ z edge
    rw [update_self,update_of_ne edge.ne.symm] at t
    exact t.symm
  have ok : ListCol G D (palette G Hh (update c x a)) := by
    by_contra fail
    have l := level_of_failure e.left.sub e.left.nonempty (show Hh ⊆ S from sdiff_subset)
      (Finset.disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 (e.left.sub j)) q fail
    exact (high_level crit e.left col).breaks hit
      ⟨fun _ i => col.bound _ (inc (sub i)),fun _ i _ j => col.valid _ (inc (sub i)) _ (inc (sub j))⟩ h n l
  have rest : ListCol G D (residual G (S \ P) D (update c x a)) := by
    obtain ⟨g,l,r⟩ := ok
    refine ⟨g,fun v i => ?_,r⟩
    have eq : anchors G R v = anchors G Hh v := by
      apply Subset.antisymm _ (fun _ j => mem_anchors.mpr ⟨sub (mem_anchors.mp j).1,(mem_anchors.mp j).2⟩)
      intro y j
      obtain ⟨k,o⟩ := mem_anchors.mp j
      obtain ⟨u,m⟩ := mem_sdiff.mp (inc k)
      exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨u,fun z => m (e.left.closed _ i _ z o)⟩,o⟩
    change g v ∈ palette G R (update c x a) v
    unfold palette
    rw [eq]
    exact l _ i
  obtain ⟨g,r,t⟩ := finish_piece p rest
  exact ⟨g,r,fun v i => t v (sub i)⟩

/-- Keep all the high neighbours of P fixed. -/
def Off (G : SimpleGraph V) [DecidableRel G.Adj] (S P U W : Finset V) :=
  U ≠ P ∧ W ≠ P ∧ StepTo G S U W

abbrev Avoiding (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V) :=
  Relation.ReflTransGen (Off G S P)

theorem transport (crit : CriticalOn G S) (two : ∀ x ∈ Hh, degIn G Hh x ≤ 2)
    (p : Component G Ll P) (path : Avoiding G S P Q D) (col : FourOn G (S \ D) c) :
    ∃ f, FourOn G (S \ Q) f ∧ ∀ v ∈ ports G Hh P, f v = c v := by
  induction path generalizing c with
  | refl => exact ⟨_,col,fun _ _ => rfl⟩
  | @tail U W _ step ih =>
    obtain ⟨i,j,x,e,r⟩ := step
    have b : Base G S W := ⟨crit,e.right.sub,e.right.nonempty,two⟩
    obtain ⟨a,n,q⟩ := b.choice col (mem_filter.mp e.port).1
    obtain ⟨g,h,z⟩ := e.rev.move crit col r n q
    obtain ⟨f,l,t⟩ := ih h
    refine ⟨f,l,fun v m => ?_⟩
    obtain ⟨y,k,o⟩ := degIn_pos_iff.mp (mem_filter.mp m).2
    have d : v ≠ x := by
      rintro rfl
      rcases e.cover _ (p.sub k) o with u|u
      · exact i (e.left.unique p u k)
      exact j (e.right.unique p u k)
    rw [t v m,z v (mem_filter.mp m).1,update_of_ne d]

end ThreeEdges.Boundary
