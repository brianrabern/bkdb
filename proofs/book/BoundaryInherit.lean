import BoundaryForms

/-! # A colouring of a connected piece violates a single integer test -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U T H : Finset V} {v : V} {w : V → ℤ}
    {c d f : V → ℕ} {a b : ℕ}

namespace Score
variable {I : Type} {g : I → V → ℕ} {M : I → V → Finset ℕ} {F : V → Form V}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem into_list {E : Finset ℕ} (le : (U.image f).card ≤ E.card)
    (proper : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≠ f y) :
    ListCol G U (fun _ => E) := by
  obtain ⟨h⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(U.image f) ≤ Fintype.card ↥E by simpa using le)
  let u (x) (i : x ∈ U) : ↥(U.image f) := ⟨_,mem_image_of_mem f i⟩
  refine ⟨fun x => if i : x ∈ U then (h (u x i)).val else 0,fun x i => ?_,fun x i y j e n => ?_⟩
  · simp [i]
  simp only [dite_true, i, j] at n
  exact proper _ i _ j e (congrArg Subtype.val (h.injective (Subtype.ext n)))

theorem Chart.excludes (t : Chart G U R g M F) (tree : Balanced G w U)
    (i : I) (hc : ∀ x ∈ R, c x < 4) (hg : ∀ x ∈ R, g i x < 4) (inh : Inherits R g c)
    (proper : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≠ f y)
    (ok : ∀ x ∈ U, f x < 4 ∧ read R (F x) c (f x) = 1) : False := by
  induction tree generalizing M F with
  | point x =>
    obtain ⟨a,l⟩ := ok x (mem_singleton_self _)
    have k : read R (F x) c (f x) = read R 0 c (f x) := by
      apply inh.equal a
      intro j
      rw [t.rep j _ (mem_singleton_self _) _ a,(t.bad j).empty]
      simp [read]
    simp [read] at k l
    omega
  | @block U ne cn _ =>
    obtain ⟨v,j⟩ := ne
    obtain ⟨E,d⟩ := lists_equal cn ⟨_,j⟩ (t.bad i).1 (t.bad i).2
    have bound (b) (k : b ∈ range 4) : Bit (read R (F v) c b) := by
      apply inh _ _ (mem_range.mp k)
      intro r
      rw [t.rep _ _ j _ (mem_range.mp k)]
      unfold Bit
      split <;> simp
    have hit (b) (k : b ∈ U.image f) : b ∈ range 4 ∧ read R (F v) c b = 1 := by
      obtain ⟨x,m,rfl⟩ := mem_image.mp k
      obtain ⟨l,a⟩ := ok x m
      refine ⟨mem_range.mpr l,Eq.trans (inh.equal l ?_) a⟩
      intro r
      obtain ⟨_,q⟩ := lists_equal cn ⟨_,j⟩ (t.bad r).1 (t.bad r).2
      rw [t.rep _ _ j _ l,t.rep _ _ m _ l,(q v j).1,(q x m).1]
    have le : ((U.image f).card : ℤ) ≤ E.card := by
      calc
        _ = ∑ b ∈ U.image f, read R (F v) c b := by
          rw [sum_congr rfl (fun b m => (hit b m).2)]; simp
        _ ≤ ∑ b ∈ range 4, read R (F v) c b :=
          sum_le_sum_of_subset_of_nonneg (fun b m => (hit b m).1) fun b k _ =>
            by rcases bound b k with r|r <;> omega
        _ = ∑ b ∈ range 4, read R (F v) (g i) b := by rw [total _ _ hc,total _ _ hg]
        _ = (((range 4) ∩ E).card : ℤ) := by
          rw [sum_congr rfl (fun b m => t.rep i v j b (mem_range.mp m))]
          simp [(d v j).1]
        _ ≤ _ := Int.ofNat_le.mpr (card_le_card inter_subset_right)
    obtain ⟨u,k,l⟩ := into_list (Int.ofNat_le.mp le) proper
    exact (t.bad i).2 ⟨u,fun x m => (d x m).1.symm ▸ k x m,l⟩
  | @cut U A B v p l r ih jh =>
    have cn := (Balanced.cut p l r).conn
    obtain ⟨u,h,o,_⟩ := rooted (p.conn cn) ⟨_,p.mem⟩ v p.mem
    obtain ⟨z,k,n,_⟩ := rooted (p.rev.conn cn) ⟨_,p.rev.mem⟩ v p.rev.mem
    obtain ⟨a,e⟩ := ok v (p.sub p.mem)
    rw [t.part p cn u z h k o n inh a] at e
    by_cases left : read R (restriction A v u F v) c (f v) = 1
    · apply ih (t.side p cn h o) (fun _ q _ s => proper _ (p.sub q) _ (p.sub s))
      intro x m
      by_cases g : x = v
      · subst x; exact ⟨a,left⟩
      simpa only [restriction,update_of_ne g] using ok _ (p.sub m)
    have bits := inh (restriction A v u F v) (f v) a (fun j => by
      rw [(t.side p cn h o).rep j v p.mem _ a]
      unfold Bit
      split <;> simp)
    apply jh (t.side p.rev cn k n) (fun _ q _ s => proper _ (p.rev.sub q) _ (p.rev.sub s))
    intro x m
    by_cases g : x = v
    · subst x; exact ⟨a,by unfold Bit at bits; omega⟩
    simpa only [restriction,update_of_ne g] using ok _ (p.rev.sub m)

end Score
end ThreeEdges.Boundary
