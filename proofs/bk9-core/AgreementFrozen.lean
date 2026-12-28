import AgreementTileCover

/-! Protect one color per other low component. Every recoloring of the
remaining colors must leave the target component blocked. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed Function
variable {T U : Finset V} {K : Finset ℕ} {k : ℕ}

def FixedOn (W : Finset V) (K : Finset ℕ) (c d : V → ℕ) :=
  ∀ i ∈ W, ∀ k ∈ K, c i = k ↔ d i = k

structure Frozen (G : SimpleGraph V) [DecidableRel G.Adj] (S T D : Finset V)
    (c : V → ℕ) (K : Finset ℕ) : Prop where
  piece : Piece G S T D
  proper : FourOn G (S \ T) c
  stuck : ∀ d, FourOn G (S \ T) d → FixedOn (S \ T) K c d →
    ¬ ListCol G D (residual G S T d)

theorem freeze (h : CriticalOn G S) (m : D ∈ components G (lowPart G 4 S)) :
    ∃ c K, Frozen G S (lowPart G 4 S) D c K ∧ K ⊆ range 4 ∧
      K.card < (components G (lowPart G 4 S)).card := by
  let T := lowPart G 4 S
  let C := components G T
  obtain ⟨c,hc,other⟩ := (irredundant h).2 D m
  have one (A) (a : A ∈ C.erase D) : ∃ k < 4, Opens G S T A c k := by
    obtain ⟨ne,n⟩ := mem_erase.mp a
    by_contra! no
    exact other A n ne no
  choose! f b o using one
  have sub : T ⊆ S := filter_subset ..
  refine ⟨c,(C.erase D).image f,⟨(district sub (fun _ n => (mem_filter.mp n).2.le) m).2,
    hc,?_⟩,?_,lt_of_le_of_lt card_image_le (card_erase_lt_of_mem m)⟩
  · intro d hd eq good
    apply h.bad
    have all : ListCol G T (residual G S T d) := by
      apply byRegion
      intro A a
      by_cases e : A = D
      · exact e.symm ▸ good
      have n := mem_erase.mpr (show A ≠ D ∧ A ∈ C from ⟨e,a⟩)
      exact o A n d (fun _ _ _ g => eq _ (mem_anchors.mp g).1 _ (mem_image_of_mem f n))
    obtain ⟨g,hg,_⟩ := restore hd all
    exact ⟨g,hg.bound,hg.valid⟩
  intro i n
  obtain ⟨A,a,rfl⟩ := mem_image.mp n
  exact mem_range.mpr (b A a)

namespace Frozen
variable (p : Frozen G S T D c K)
include p

omit [Fintype V] in
theorem base : ¬ ListCol G D (residual G S T c) :=
  p.stuck _ p.proper (fun _ _ _ _ => Iff.rfl)

/- At a single contact, either its color is protected or every other
unprotected color is already present on a neighbor in the exterior. -/
theorem occupied (m : x ∈ S \ T) (one : degIn G D x = 1)
    (free : c x ∉ K) (b : k < 4) (openK : k ∉ K) (diff : c x ≠ k) :
    ∃ i ∈ S \ T, G.Adj x i ∧ c i = k := by
  by_contra! no
  let d := update c x k
  have atX : d x = k := update_self ..
  have rest {i} (n : i ≠ x) : d i = c i := update_of_ne n ..
  have hd : FourOn G (S \ T) d := by
    constructor
    · intro i a
      by_cases n : i = x
      · rwa [n,atX]
      rw [rest n]; exact p.proper.bound _ a
    intro i a j l e
    by_cases r : i = x
    · subst i
      rw [atX,rest e.ne.symm]
      exact (no _ l e).symm
    rw [rest r]
    by_cases s : j = x
    · subst j
      rw [atX]
      exact no _ a e.symm
    rw [rest s]
    exact p.proper.valid _ a _ l e
  have fixed : FixedOn (S \ T) K c d := by
    intro i _ t a
    by_cases n : i = x
    · rw [n,atX]
      exact iff_of_false (fun e => free (e ▸ a)) (fun e => openK (e ▸ a))
    rw [rest n]
  exact p.piece.single m one _ b atX diff (fun _ _ n => by rw [rest n])
    (p.stuck _ hd fixed) p.base

omit [Fintype V] in
theorem clash (a : x ∈ anchors G (S \ T) i) (b : y ∈ anchors G (S \ T) i)
    (l : i ∈ D) (sep : ¬ Reach G (S \ T) x y) :
    (c x ∈ K ∨ c y ∈ K) ∧ c x ≠ c y := by
  have ne : x ≠ y := by rintro rfl; exact sep .refl
  refine ⟨?_,fun e => ne (p.piece.inj p.base l a b e)⟩
  by_contra! free
  have sw := swapShore p.proper x (p.proper.bound _ (mem_anchors.mp a).1)
    (p.proper.bound _ (mem_anchors.mp b).1)
  have bad := p.stuck _ sw (by
    intro j _ t m
    dsimp only
    split
    · have fix : Equiv.swap (c x) (c y) t = t :=
        Equiv.swap_apply_of_ne_of_ne (fun e => free.1 (e ▸ m)) (fun e => free.2 (e ▸ m))
      exact ⟨fun e => (congrArg _ e).trans fix,
        fun e => (Equiv.swap (c x) (c y)).injective (e.trans fix.symm)⟩
    exact Iff.rfl)
  exact ne (p.piece.inj bad l a b (by
    simp only [ite_eq_left (show Reach G (S \ T) x x from .refl),ite_eq_right sep,
      Equiv.swap_apply_left]))

end Frozen
end BK9.V3.Agreement
