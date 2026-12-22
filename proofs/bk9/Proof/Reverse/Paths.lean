import Reverse.Forest

/-! The rest of the first-departure test. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L : Finset V} {x y z p q : V}
  {a b c d : Board V} {i j : ℕ}

theorem Play.paths (w : Play G b E) (t : Displaced G a b) (g : Minimum G)
    (f : G.CliqueFree 7) (s : T ⊆ E) (h : ∀ x ∈ T, Charged G a x) : Paths G T := by
  refine ⟨fun x hx => ?_,w.acyclic t g f s h⟩
  by_contra! hi
  let S := insert x (anchors G T x)
  have sub : S ⊆ T := insert_subset hx (filter_subset ..)
  have old : S ⊆ a.H := fun _ hv => (h _ (sub hv)).1
  have xt : x ∈ S := mem_insert_self ..
  obtain ⟨v,vs,off⟩ : ∃ v ∈ S, v ∉ b.H := by
    by_contra! n
    have small : S ⊆ {b.y} := fun u hu => mem_singleton.mpr
      ((mem_insert.mp (w.opt.menu.sub (s (sub hu)))).resolve_right (mem_compl.mp (n u hu)))
    have l := card_le_card ((subset_insert x (anchors G T x)).trans small)
    rw [card_singleton] at l
    unfold degIn at hi
    omega
  obtain ⟨i,c,k⟩ := first_exists t.reach.choose_spec old vs off
  have all := (k.intact g f).1
  obtain ⟨u,us,ur⟩ := k.hits
  have r : x ∈ removable G c.H 3 := by
    rcases mem_insert.mp us with rfl|uv
    · exact ur
    have l := mt k.walk.agree.groups.member.mpr (h u (sub us)).2.1
    exact Stable.follows (b := c) k.walk.ready.focus.stable g f ur l (all xt) (mem_anchors.mp uv).2
  obtain ⟨_,no,p,m,e,_⟩ := h x hx
  have xm := mt k.walk.agree.groups.member.mpr no
  have st := k.walk.ready.focus.stable
  have pm := (mem_removable.mp (st.contacts g f r xm (k.walk.agree.groups.member.mp m) e)).1
  have u : insert p (anchors G T x) ⊆ anchors G c.H x := by
    intro z hz
    rcases mem_insert.mp hz with rfl|zT
    · exact mem_anchors.mpr ⟨pm,e⟩
    exact mem_anchors.mpr ⟨all (mem_insert_of_mem zT),(mem_anchors.mp zT).2⟩
  have noP : p ∉ anchors G T x := fun h' => (h _ (mem_anchors.mp h').1).2.1 m
  have bnd : (insert p (anchors G T x)).card ≤ 3 :=
    (card_le_card u).trans (st.low g f r xm).1.le
  rw [card_insert_of_notMem noP] at bnd
  unfold degIn at hi
  omega

omit [Fintype V] in
theorem Paths.no_clique (a : Paths G T) (s : Q ⊆ T) (l : 3 ≤ Q.card)
    (c : CliqueOn G Q) : False := by
  obtain ⟨x,hx,u⟩ := a.2 Q s (card_pos.mp (by omega))
  have t := c.degIn_add_one hx
  omega

theorem Top.no_fresh (t : Top G a b) (w : Play G b E) (g : Minimum G)
    (f : G.CliqueFree 7) (n : ¬ Fresh G a b.y) (h : z ∈ E) : ¬ Fresh G a z := by
  obtain ⟨_,s⟩ := w.enter g f h
  exact fun p => (s.up n p).not_ge (t.fresh _ (t.toDisplaced.keep s w.free))

theorem Top.all_charged (t : Top G a b) (w : Play G b E) (g : Minimum G)
    (f : G.CliqueFree 7) (n : Charged G a b.y) (h : z ∈ E) : Charged G a z := by
  obtain ⟨_,s⟩ := w.enter g f h
  have m : ¬ Fresh G a b.y := fun q => mem_compl.mp n.1 q.1
  have e := s.tie (iff_of_false m (t.no_fresh w g f m h))
  by_contra h'
  exact (s.down n h').not_ge (t.charge _ (t.toDisplaced.keep s w.free) e.le)

end BK9.Reverse
