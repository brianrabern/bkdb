import Reverse.Frame

/-! Unused triangles have weight |V| + 1. Once used, a triangle has a
well-defined support. Its weight can only decrease upon a new use. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q S T W D R : Finset V} {x y z : V} {X : Finset (Finset V)} {b c d : Board V}

noncomputable def weight (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : ℕ := by
  classical
  exact if h : ∃ S, Label G T S then h.choose.card else Fintype.card V + 1

theorem Label.weight_eq (g : Minimum G) (l : Label G T S) : weight G T = S.card := by
  classical
  have h : ∃ S, Label G T S := ⟨_,l⟩
  rw [weight,dite_eq_left h,h.choose_spec.unique l g]

theorem Active.weight_le (a : Active G Q) (g : Minimum G) (h : T ⊆ Q) :
    (roof G Q).card ≤ weight G T ∧ (weight G T ≤ (roof G Q).card → Label G T (roof G Q)) := by
  classical
  by_cases n : ∃ S, Label G T S
  · obtain ⟨S,l⟩ := n
    have s := l.limits g a h
    rw [l.weight_eq g]
    exact ⟨card_le_card s,fun d => eq_of_subset_of_card_le s d ▸ l⟩
  rw [weight,dite_eq_right n]
  have := card_le_univ (roof G Q)
  omega

def Present (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) (S : Finset V) :=
  ∃ T ∈ tags G b.X b.U, Label G T S

noncomputable def total (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) :=
  ∑ T ∈ tags G b.X b.U, weight G T

structure Ready (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) : Prop where
  focus : Focus G b.D b.X b.y
  least : ∀ c, Valid G c → total G b ≤ total G c

structure Align (G : SimpleGraph V) [DecidableRel G.Adj] (b c : Board V) : Prop where
  groups : SameGroups G b.X c.X
  labels : ∀ S, Present G b S ↔ Present G c S

theorem Align.refl (G : SimpleGraph V) [DecidableRel G.Adj] (b : Board V) : Align G b b :=
  ⟨SameGroups.refl _ _,fun _ => Iff.rfl⟩

theorem Align.trans (a : Align G b c) (e : Align G c d) : Align G b d :=
  ⟨a.groups.trans e.groups,fun S => (a.labels S).trans (e.labels S)⟩

theorem Minimum.ready (g : Minimum G) (f : G.CliqueFree 7) : ∃ b, Ready G b := by
  classical
  obtain ⟨D,X,s⟩ := g.stable
  obtain ⟨y,r⟩ := s.focus g f
  let A := univ.filter (Valid G)
  have t : Board.mk D X y ∈ A := mem_filter.mpr ⟨mem_univ _,r⟩
  obtain ⟨b,h,m⟩ := exists_min_image A (total G) ⟨_,t⟩
  exact ⟨b,(mem_filter.mp h).2,fun c v => m c (mem_filter.mpr ⟨mem_univ _,v⟩)⟩

theorem Ready.equal (a : Ready G b) (v : Valid G c) (e : total G b = total G c) :
    Ready G c :=
  ⟨v,fun x h => e ▸ a.least x h⟩

theorem Ready.transfer (a : Ready G b) (v : Valid G c)
    (s : SameGroups G b.X c.X) (e : tags G b.X b.U = tags G c.X c.U) :
    Ready G c ∧ Align G b c := by
  refine ⟨a.equal v (by unfold total; rw [e]),s,fun T => ?_⟩
  unfold Present
  rw [e]

theorem Ready.change (a : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (r : z ∈ removable G b.H 3) (t : Member G b.X z ∨ Touch G b.X z) :
    Ready G ⟨b.D,b.X,z⟩ ∧ Align G b ⟨b.D,b.X,z⟩ := by
  obtain ⟨e,w⟩ := a.focus.choices g f r t
  refine a.transfer w (SameGroups.refl _ _) ?_
  ext T
  rw [mem_tags,mem_tags]
  exact e T

theorem Ready.off (a : Ready G b) (g : Minimum G) (f : G.CliqueFree 7)
    (s : Stable G D b.X) (r : z ∈ removable G Dᶜ 3) (m : b.U = Dᶜ.erase z)
    (q : Clean G b.X Dᶜ Q) (h : Permitted G univ Q x) :
    Label G (Q.erase z) (roof G Q) ∧ Ready G ⟨D,b.X,x⟩ ∧ Align G b ⟨D,b.X,x⟩ := by
  have c := q.toBlock.active s g f q.free
  have zq := q.toBlock.contains r
  have yq := h.1
  have v : Valid G ⟨D,b.X,x⟩ := q.exists_focus s g h
  have w : Label G (Q.erase x) (roof G Q) := ⟨Q,x,c,h,rfl,rfl⟩
  let n := ∑ T ∈ tags G b.X Dᶜ, weight G T
  have old : total G b = weight G (Q.erase z) + n := by
    rw [total,m,q.tag_set s g f zq,sum_insert (q.fresh zq)]
  have new : total G ⟨D,b.X,x⟩ = (roof G Q).card + n := by
    change (∑ T ∈ tags G b.X (Dᶜ.erase x), weight G T) = _
    rw [q.tag_set s g f yq,sum_insert (q.fresh yq),w.weight_eq g]
  have l := a.least _ v
  obtain ⟨le,rw'⟩ := c.weight_le g (erase_subset z Q)
  have u := rw' (by omega)
  refine ⟨u,a.equal v (by omega),SameGroups.refl _ _,fun S => ?_⟩
  change (∃ T ∈ tags G b.X b.U, Label G T S) ↔
    (∃ T ∈ tags G b.X (Dᶜ.erase x), Label G T S)
  rw [m,q.tag_set s g f zq,q.tag_set s g f yq]
  simp only [exists_mem_insert]
  exact or_congr ⟨fun t => u.unique t g ▸ w,fun t => w.unique t g ▸ u⟩ Iff.rfl

end BK9.Reverse
