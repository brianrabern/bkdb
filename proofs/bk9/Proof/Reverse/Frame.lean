import Reverse.Tags

/-! The designation is a removable vertex. Whenever there is an isolated
ordinary four-clique the designation must be permitted there. -/
open Finset
namespace BK9.Reverse
open K6Free

structure Board (V : Type) where
  D : Finset V
  X : Finset (Finset V)
  y : V
  deriving Fintype

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T : Finset V} {x y z : V} {X : Finset (Finset V)} {b : Board V}

def Board.H (b : Board V) := b.Dᶜ
def Board.U (b : Board V) := b.H.erase b.y

structure Focus (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V)
    (X : Finset (Finset V)) (y : V) : Prop where
  stable : Stable G D X
  rem : y ∈ removable G Dᶜ 3
  use : ∀ Q, Clean G X Dᶜ Q → Permitted G univ Q y

def Valid (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) :=
  Focus G b.D b.X b.y

theorem Clean.eq (a : Clean G X Dᶜ Q) (b : Clean G X Dᶜ R)
    (r : y ∈ removable G Dᶜ 3) : Q = R := by
  rw [← a.toBlock.mark_eq (a.toBlock.contains r),← b.toBlock.mark_eq (b.toBlock.contains r)]

theorem Clean.exists_focus (a : Clean G X Dᶜ Q) (s : Stable G D X)
    (g : Minimum G) (p : Permitted G univ Q y) : Focus G D X y := by
  have r := a.toBlock.rem s.split.1 g p.1
  exact ⟨s,r,fun _ b => a.eq b r ▸ p⟩

theorem Stable.focus (s : Stable G D X) (g : Minimum G) (f : G.CliqueFree 7) :
    ∃ y, Focus G D X y := by
  by_cases n : ∃ Q, Clean G X Dᶜ Q
  · obtain ⟨Q,a⟩ := n
    have u := a.toBlock.active s g f a.free
    obtain ⟨y,_,p⟩ := u.release3 g Subset.rfl (by rw [a.four.card_eq]; decide)
    exact ⟨y,a.exists_focus s g p⟩
  obtain ⟨y,h⟩ := s.split.1.2
  exact ⟨y,s,h,fun _ a => False.elim (n ⟨_,a⟩)⟩

theorem Member.focus (a : Member G X y) (s : Stable G D X) (r : y ∈ removable G Dᶜ 3) :
    Focus G D X y :=
  ⟨s,r,fun _ b => False.elim (b.free y (b.toBlock.contains r) a)⟩

theorem Focus.choices (a : Focus G D X y) (g : Minimum G) (f : G.CliqueFree 7)
    (r : z ∈ removable G Dᶜ 3) (m : Member G X z ∨ Touch G X z) :
    (∀ T, Tag G X (Dᶜ.erase y) T ↔ Tag G X (Dᶜ.erase z) T) ∧ Focus G D X z := by
  have n : ∀ Q, ¬ Clean G X Dᶜ Q := by
    intro Q q
    have t := q.toBlock.contains r
    exact m.elim (q.free _ t) (q.clear a.stable g f t)
  refine ⟨fun T => ?_,a.stable,r,fun Q q => False.elim (n Q q)⟩
  have eq (v : V) (h : v ∈ removable G Dᶜ 3) :
      Tag G X (Dᶜ.erase v) T ↔ Tag G X Dᶜ T := by
    constructor
    · intro t
      by_contra k
      exact n _ (t.complete h a.stable g f k)
    exact fun t => t.erase (t.avoid h g a.stable.split.1)
  exact (eq y a.rem).trans (eq z r).symm

noncomputable def tags (G : SimpleGraph V) (X : Finset (Finset V)) (H : Finset V) := by
  classical
  exact (univ : Finset (Finset V)).filter (Tag G X H)

omit [DecidableRel G.Adj] in
theorem mem_tags : T ∈ tags G X D ↔ Tag G X D T := by
  classical
  simp [tags]

theorem Clean.tag_set (a : Clean G X Dᶜ Q) (s : Stable G D X) (g : Minimum G)
    (f : G.CliqueFree 7) (h : y ∈ Q) :
    tags G X (Dᶜ.erase y) = insert (Q.erase y) (tags G X Dᶜ) := by
  ext T
  rw [mem_insert,mem_tags,mem_tags]
  constructor
  · intro t
    by_cases n : Tag G X Dᶜ T
    · exact .inr n
    have r := a.toBlock.rem s.split.1 g h
    have e := (t.complete r s g f n).eq a r
    have u : y ∉ T := fun m => (mem_erase.mp (t.sub m)).1 rfl
    exact .inl (by rw [← e,erase_insert u])
  rintro (rfl|k)
  · exact a.tag s g f h
  exact k.erase (k.avoid (a.toBlock.rem s.split.1 g h) g s.split.1)

theorem Clean.fresh (a : Clean G X Dᶜ Q) (_h : y ∈ Q) : Q.erase y ∉ tags G X Dᶜ := by
  intro t
  have m := mem_tags.mp t
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q.erase y).card by rw [m.three.card_eq]; decide)
  have := m.bound hx
  have := a.tight _ (mem_erase.mp hx).2
  omega

end BK9.Reverse
