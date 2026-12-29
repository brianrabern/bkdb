import SharedRows

/-! # One agreement and one disagreement

Match disjoint nonadjacent pairs. Any unused high can ask to differ
from one non-asking high, including a member of a pair. A blocked
quotient would need a four-cycle of requests.
-/
namespace ThreeEdges.Arrows
open Finset SimpleGraph BK9 BK9.V3 BK9.GallaiForest
open BK9.V3.Static ThreeEdges.Fours ThreeEdges.Cut
open scoped Classical
variable {T J V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H S L D : Finset V} {p f : V → V}

theorem stars (two : ∀ x ∈ H, degIn G H x ≤ 2)
    (join : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x y)
    (budget : Budget H p f) (stop : ∀ x, f (f x) = f x) :
    ColOn (extra (base G H p) f) (H.image p) 4 := by
  classical
  by_contra no
  obtain ⟨W,t,_⟩ := obstruction two join budget no
  obtain ⟨card,im,ne⟩ := t.permutes two budget
  obtain ⟨x,a⟩ := card_pos.mp (show 0 < (singles H p W).card by omega)
  have b : f x ∈ singles H p W := im.le (mem_image_of_mem _ a)
  exact ne _ b (stop (f x) |>.trans (stop x))

variable (a b : T → V) (c z : J → V)

def Settled (G : SimpleGraph V) [DecidableRel G.Adj] (H D : Finset V) :=
  (∃ i ∈ D, ∃ t, a t ∈ anchors G H i ∧ b t ∈ anchors G H i) ∨
  (TwoConnOn G D ∧ ∃ i ∈ D, ∃ j ∈ D, ∃ t, c t ∈ anchors G H i ∧
    ∀ y ∈ anchors G H j, (c t ≠ y ∧ y ∈ anchors G H i) ∨ y = z t) ∨
  (FourTree G D ∧ ∃ t, 0 < degIn G D (c t) ∧ 0 < degIn G D (z t))

/-- Different components may use the same request. The two rows in the
middle alternative can, for example, be {c,h} and {z,h}. -/
theorem patterns (ls : L ⊆ lo G S)
    (two : ∀ x ∈ S \ L, degIn G (S \ L) x ≤ 2)
    (join : ∀ x ∈ S \ L, ∀ y ∈ S \ L, ∀ w ∈ S \ L, x ≠ y → G.Adj x w → G.Adj y w → G.Adj x y)
    (ia : Function.Injective a) (ib : Function.Injective b)
    (sep : ∀ i j, a i ≠ b j) (apart : ∀ i, ¬ G.Adj (a i) (b i))
    (ic : Function.Injective c) (ch : ∀ j, c j ∈ S \ L) (zh : ∀ j, z j ∈ S \ L)
    (left : ∀ i j, a i ≠ c j) (right : ∀ i j, b i ≠ c j)
    (stop : ∀ i j, z i ≠ c j)
    (safe : ∀ D, Component G L D → Settled a b c z G (S \ L) D) :
    ColOn G S 4 := by
  classical
  let H := S \ L
  obtain ⟨p,cap,ind,eq,free⟩ := matching a b ia ib sep apart H
  have single (j) := free _ (ch j) (fun i => left i j) (fun i => right i j)
  have avoid (i j) : p (z i) ≠ c j := by
    intro e
    have u : z i ∈ bucket H p (c j) := mem_filter.mpr ⟨zh i,e⟩
    exact stop i j (mem_singleton.mp ((single j).2 ▸ u))
  let f := Function.extend c (p ∘ z) id
  have aim (j) : f (c j) = p (z j) := ic.extend_apply _ _ _
  have fixed (x) (h : ¬∃ i, c i = x) : f x = x := Function.extend_apply' _ _ _ h
  have done (x) : f (f x) = f x := by
    by_cases h : ∃ i, c i = x
    · obtain ⟨i,rfl⟩ := h
      rw [aim]
      exact fixed _ (fun ⟨j,e⟩ => avoid i j e.symm)
    exact congrArg f (fixed x h)
  have budget : Budget H p f := by
    intro x h
    refine ⟨cap x h,fun size => fixed x ?_⟩
    rintro ⟨j,rfl⟩
    rw [(single j).2,card_singleton] at size
    contradiction
  have arrow (j) : (extra (base G H p) f).Adj (p (c j)) (p (z j)) := by
    rw [(single j).1]
    exact .inr ⟨(avoid j j).symm,.inl (aim j)⟩
  refine Arrows.extend ls ind ?_ (stars two join budget done)
  intro D comp
  rcases safe D comp with ⟨i,h,t,l,r⟩|⟨conn,i,h,j,k,t,l,rule⟩|⟨tree,t,l,r⟩
  · exact .inl ⟨i,h,_,l,_,r,sep t t,eq t⟩
  · refine .inr (.inl ⟨conn,i,h,j,k,_,l,?_⟩)
    intro y u
    rcases rule y u with common|rfl
    · exact .inl common
    exact .inr (arrow t)
  exact .inr (.inr ⟨tree,_,ch t,_,zh t,l,r,arrow t⟩)

end ThreeEdges.Arrows
