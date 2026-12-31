import BoundaryPrivateColour

/-! # Three independent changes at any connected region of weight zero -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

def Sensitive (G : SimpleGraph V) [DecidableRel G.Adj] (R P : Finset V) (x : V) :=
  ∃ w : V → ℤ, Conserved G R w ∧ (∀ v ∈ P, w v = 0) ∧ w x ≠ 0

theorem Sensitive.pinned (s : Sensitive G R P x) (col : FourOn G R c) (j : x ∈ R \ P)
    (q : FourOn G (R \ P) d) (sol : ListCol G P (palette G (R \ P) d))
    (k : b < 4) (fixed : ∀ v ∈ R \ P, v ≠ x → (c v = b ↔ d v = b)) :
    c x = b ↔ d x = b := by
  obtain ⟨w,h,z,n⟩ := s
  obtain ⟨f,u,t⟩ := finish_piece q sol
  have e := h c f col u b k
  have l := (mem_sdiff.mp j).1
  have eq : (∑ v ∈ R.erase x, if c v = b then w v else 0) =
      ∑ v ∈ R.erase x, if f v = b then w v else 0 := by
    apply sum_congr rfl
    intro v i
    by_cases m : v ∈ P
    · simp [z v m]
    have a := mem_sdiff.mpr ⟨(mem_erase.mp i).2,m⟩
    simp only [t v a,fixed v a (mem_erase.mp i).1]
  rw [← sum_erase_add _ _ l,← sum_erase_add _ (fun v => if f v = b then w v else 0) l,
    eq,t x j] at e
  split_ifs at e <;> grind

omit [DecidableRel G.Adj] in
theorem independent_moves (sub : T ⊆ R) (ind : ∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y)
    (p : FourOn G R c) (q : ∀ x ∈ T, FourOn G R (update c x (d x))) :
    FourOn G R (together T c d) := by
  constructor
  · intro v i
    unfold together
    split
    next j => simpa using (q v j).bound v (sub j)
    exact p.bound _ i
  intro u i v j e
  unfold together
  split_ifs with k l l
  · exact (ind u k v l e).elim
  · simpa only [update_self,update_of_ne e.ne.symm] using (q _ k).valid _ i _ j e
  · simpa only [update_self,update_of_ne e.ne] using (q _ l).valid _ i _ j e
  exact p.valid _ i _ j e

theorem no_independent_three (p : Piece G (R \ P) P) (sub : P ⊆ R) (col : FourOn G R c)
    (s : T.card = 3) (ind : ∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y)
    (free : ∀ x ∈ T, FreeAt G (R \ P) x)
    (hit : ∀ x ∈ T, Sensitive G R P x) : False := by
  have ext : FourOn G (R \ P) c := ⟨fun _ j => col.bound _ (mem_sdiff.mp j).1,
    fun _ j _ k => col.valid _ (mem_sdiff.mp j).1 _ (mem_sdiff.mp k).1⟩
  have sol : ListCol G P (palette G (R \ P) c) := by
    refine ⟨c,fun v i => mem_sdiff.mpr ⟨mem_range.mpr (col.bound _ (sub i)),?_⟩,
      fun _ i _ j => col.valid _ (sub i) _ (sub j)⟩
    intro h
    obtain ⟨u,j,e⟩ := mem_image.mp h
    exact col.valid v (sub i) u (mem_sdiff.mp (mem_anchors.mp j).1).1 (mem_anchors.mp j).2 e.symm
  have inc : T ⊆ R \ P := fun x i => (free x i).1
  choose! d diff moves using fun x i => spare ext x (free x i).2
  have hd (x) (i : x ∈ T) : d x < 4 := by simpa using (moves x i).bound _ (inc i)
  have bad (x) (i : x ∈ T) : ¬ListCol G P (palette G (R \ P) (update c x (d x))) := by
    intro r
    have v := (hit x i).pinned col (inc i) (moves x i) r (hd x i)
      (fun y _ n => by rw [update_of_ne n])
    exact diff x i (v.mpr (update_self ..))
  obtain ⟨u,b,k,x,i,j,z⟩ := private_colour p ext.bound sol s inc hd diff bad
  have e := (hit x i).pinned col (inc i) (independent_moves inc ind ext moves) u k (by
    intro y _ n
    by_cases m : y ∈ T
    · have h := z y m n
      simp only [together,ite_eq_left m]
      unfold Uses at h
      tauto
    simp [together,m])
  rw [together,ite_eq_left i] at e
  rcases j with l|l
  · exact diff x i (l.trans (e.mp l).symm)
  exact diff x i ((e.mpr l).trans l.symm)

#print axioms no_independent_three
end ThreeEdges.Boundary
