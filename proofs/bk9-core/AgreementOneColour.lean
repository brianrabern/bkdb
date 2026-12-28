import AgreementRecombine

/-! One external color class certifies extension over a connected piece.
Only its contacts matter. All other colors can change simultaneously. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

variable {T : Finset V}

def Keeps (G : SimpleGraph V) [DecidableRel G.Adj] (R T D : Finset V)
    (c d : V → ℕ) (k : ℕ) :=
  ∀ i ∈ D, ∀ j ∈ anchors G (R \ T) i, c j = k ↔ d j = k

theorem Piece.oneColour (p : Piece G R T D)
    (bound : ∀ i ∈ R \ T, c i < 4) (good : ListCol G D (residual G R T c)) :
    ∃ k < 4, ∀ d, Keeps G R T D c d k → ListCol G D (residual G R T d) := by
  by_contra! no
  choose! d keep bad using no
  let F := fun (k : ℕ) => residual G R T (d (if k < 4 then k else 0))
  have stuck (k : ℕ) : Column.Stuck G D (F k) :=
    ⟨fun _ m => p.room _ m,bad _ (by split <;> omega)⟩
  have same (i) (m : i ∈ D) : Column.diag F i = residual G R T c i := by
    ext k
    simp only [Column.diag,mem_filter,mem_range]
    by_cases a : k < 4
    · have iff : k ∈ (anchors G (R \ T) i).image c ↔ k ∈ (anchors G (R \ T) i).image (d k) :=
        ⟨fun t => by
          obtain ⟨j,n,e⟩ := mem_image.mp t
          exact mem_image.mpr ⟨j,n,(keep k a i m j n).mp e⟩,
         fun t => by
          obtain ⟨j,n,e⟩ := mem_image.mp t
          exact mem_image.mpr ⟨j,n,(keep k a i m j n).mpr e⟩⟩
      simp only [F,ite_true,residual,left,mem_sdiff,mem_range,a,iff,true_and]
    simp [a,residual,left]
  have nonempty : D.Nonempty := by
    by_contra empty
    apply (stuck 0).no
    rw [not_nonempty_iff_eq_empty.mp empty]
    exact ⟨c,by simp,by simp⟩
  obtain ⟨v,m⟩ := nonempty
  obtain ⟨w,t,_⟩ := rooted p.cn v m 0
  have size (i) (a : i ∈ D) : #(Column.diag F i) = degIn G D i := by
    rw [same i a]
    have inj : Set.InjOn c ↑(anchors G (R \ T) i) := by
      intro j n u l eq
      have b := bound _ (mem_anchors.mp n).1
      exact p.inj (bad _ b) a n l (((keep _ b i a j n).mp rfl).trans
        ((keep _ b i a u l).mp eq.symm).symm)
    have inc : (anchors G (R \ T) i).image c ⊆ range 4 := by
      intro k n
      obtain ⟨j,l,rfl⟩ := mem_image.mp n
      exact mem_range.mpr (bound _ (mem_anchors.mp l).1)
    have eq : anchors G T i = anchors G D i := by
      ext j
      rw [mem_anchors,mem_anchors]
      exact ⟨fun h => ⟨p.closed _ a _ h.1 h.2,h.2⟩,fun h => ⟨p.inside h.1,h.2⟩⟩
    have sum := degIn_union (G := G) (disjoint_sdiff (s := T) (t := R)) i
    rw [union_sdiff_of_subset p.sub,p.full (bad 0 (by decide)) i a] at sum
    unfold degIn at sum
    rw [eq] at sum
    unfold residual left degIn
    rw [card_sdiff_of_subset inc,card_range,card_image_of_injOn inj]
    omega
  apply Column.recombine t stuck size
  obtain ⟨f,l,g⟩ := good
  exact ⟨f,fun i a => by rw [same i a]; exact l i a,g⟩

end BK9.V3.Agreement
