import BoundaryColumns

/-! # Three different moves to one spare cannot all block the same piece -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D S L P Q R : Finset V} {x y z : V}
local notation "Hh" => hi G S
local notation "Ll" => lo G S

variable {A B U : Finset V} {v : V} {w : V → ℤ}
    {M N : V → Finset ℕ} {a b : ℕ}

variable {T : Finset V} {c f : V → ℕ} {L : V → V → Finset ℕ} {pick : ℕ → V}

theorem Trials.block (t : Trials G U T c a pick L) (cn : TwoConnOn G U)
    (u : v ∈ U) (X : Finset ℕ) (sub : X ⊆ old a pick L v) (size : X.card ≤ U.card) :
    ∃ i ∈ T, X ⊆ L i v := by
  by_cases k : U.card ≤ 2
  · obtain ⟨b,bi,j⟩ := not_subset.mp (show ¬T.image c ⊆ X by
      intro s
      have h := card_le_card s
      rw [card_image_iff.mpr t.inj] at h
      have := t.size
      omega)
    obtain ⟨i,h,rfl⟩ := mem_image.mp bi
    refine ⟨i,h,fun b m => ?_⟩
    obtain ⟨z,r⟩ := mem_filter.mp (sub m)
    by_contra e
    have d := card_eq_zero.mp (t.same i h b (mem_erase.mp z).1 (by rintro rfl; contradiction))
    exact notMem_empty v (d ▸ (show v ∈ deltaAt U (L i) (L (pick b)) b from
      mem_filter.mpr ⟨u,fun l => e (l.mpr r)⟩))
  let i := pick a
  have l : i ∈ T := t.sel _
  refine ⟨i,l,fun b m => ?_⟩
  obtain ⟨z,r⟩ := mem_filter.mp (sub m)
  by_contra e
  obtain ⟨_,p⟩ := lists_equal cn ⟨v,u⟩ (t.bad i l).1 (t.bad i l).2
  obtain ⟨_,q⟩ := lists_equal cn ⟨v,u⟩ (t.bad _ (t.sel b)).1 (t.bad _ (t.sel b)).2
  apply k
  refine le_trans (card_le_card ?_) (t.thin _ l b (mem_erase.mp z).1)
  intro x j
  refine mem_filter.mpr ⟨j,?_⟩
  rw [(p _ j).1,← (p _ u).1,(q _ j).1,← (q _ u).1]
  exact fun h => e (h.mpr r)

theorem Trials.impossible (t : Trials G U T c a pick L) (tree : Balanced G w U)
    (proper : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≠ f y)
    (ok : ∀ x ∈ U, FitsOld G U a pick L f x) : False := by
  induction tree generalizing L with
  | point x =>
    have h := ok _ (mem_singleton_self _)
    have z : degIn G {x} x = 0 := by simp [degIn,anchors]
    unfold FitsOld at h
    split at h
    · omega
    have i := (mem_filter.mp h).2
    rw [(t.bad _ (t.sel _)).empty] at i
    exact notMem_empty _ i
  | @block U ne cn _ =>
    let X := (U.image f).erase a
    have sub (v) (u : v ∈ U) : X ⊆ old a pick L v := by
      intro b j
      obtain ⟨n,r⟩ := mem_erase.mp j
      obtain ⟨x,h,rfl⟩ := mem_image.mp r
      have g := ok x h
      rw [FitsOld,ite_eq_right n] at g
      obtain ⟨k,m⟩ := mem_filter.mp g
      obtain ⟨_,d⟩ := lists_equal cn ne (t.bad _ (t.sel (f x))).1 (t.bad _ (t.sel (f x))).2
      exact mem_filter.mpr ⟨k,by rw [(d v u).1,← (d x h).1]; exact m⟩
    obtain ⟨v,u⟩ := ne
    obtain ⟨i,j,s⟩ := t.block cn u X (sub v u) ((card_erase_le ..).trans card_image_le)
    obtain ⟨_,d⟩ := lists_equal cn ⟨_,u⟩ (t.bad i j).1 (t.bad i j).2
    have small (x) (h : x ∈ U) (n : f x ≠ a) : f x ∈ X := mem_erase.mpr ⟨n,mem_image_of_mem _ h⟩
    apply (t.bad i j).2
    by_cases hit : ∃ x ∈ U, f x = a
    · obtain ⟨x,h,e⟩ := hit
      have l := ok x h
      rw [FitsOld,ite_eq_left e,(d x h).2,← (d v u).1] at l
      obtain ⟨b,k,r⟩ := not_subset.mp (show ¬ L i v ⊆ X from fun p =>
        (not_le_of_gt l) ((card_le_card p).trans (card_le_card (sub x h))))
      refine ⟨fun y => if f y = a then b else f y,fun y m => ?_,fun y m z q g => ?_⟩
      · rw [(d y m).1,← (d v u).1]
        dsimp only
        split
        · exact k
        next n => exact s (small y m n)
      have n := proper y m z q g
      dsimp only
      split_ifs with y' z' z'
      · exact (n (y'.trans z'.symm)).elim
      · exact fun e => r (e.symm ▸ small z q z')
      · exact fun e => r (e ▸ small y m y')
      exact n
    exact ⟨f,fun y m => by rw [(d y m).1,← (d v u).1]
                           exact s (small _ m (fun e => hit ⟨_,m,e⟩)),proper⟩
  | @cut U A B v p l r i j =>
    have cn := (Balanced.cut p l r).conn
    have h := ok v (p.sub p.mem)
    have branch : FitsOld G A a pick (sideLists G A v L) f v ∨
        FitsOld G B a pick (sideLists G B v L) f v := by
      unfold FitsOld at *
      split_ifs at h ⊢
      · have := t.split p cn
        have := p.deg
        omega
      simp only [old,mem_filter,sideLists,restrictAt,update_self] at h ⊢
      rw [← partition p (t.bad _ (t.sel (f v))).2,mem_union] at h
      tauto
    rcases branch with b|b
    · apply i (t.side p cn) (fun _ h _ k => proper _ (p.sub h) _ (p.sub k))
      intro x h
      by_cases d : x = v
      · exact d.symm ▸ b
      exact fit_away p h d (ok _ (p.sub h))
    apply j (t.side p.rev cn) (fun _ h _ k => proper _ (p.rev.sub h) _ (p.rev.sub k))
    intro x h
    by_cases d : x = v
    · exact d.symm ▸ b
    exact fit_away p.rev h d (ok _ (p.rev.sub h))

end ThreeEdges.Boundary
