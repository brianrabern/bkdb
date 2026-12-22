import Reverse.Ring

/-! A charged effective set has degeneracy at most one. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q P R T E L : Finset V} {x y z p q : V}
  {a b c d : Board V} {i j : ℕ}

namespace Ring

theorem enclosed (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (k : First G a T i c) (xt : x ∈ T) (r : x ∈ removable G c.H 3)
    (e : Entry G a p j d L) (l : j < i) (xl : x ∈ L) :
    anchors G c.H x ⊆ L := by
  obtain ⟨eq,all,_⟩ := t.at_first g f k xt r
  have s : anchors G L x ⊆ anchors G c.H x := by
    intro u hu
    obtain ⟨ul,h⟩ := mem_anchors.mp hu
    refine mem_anchors.mpr ⟨?_,h⟩
    by_cases m : Member G a.X u
    · exact all u m h
    have old := ((k.quiet g f e.walk l).2 x xt u m h).mpr (e.sub ul)
    exact (k.intact g f).2 x xt u old m h
  have size : degIn G c.H x ≤ degIn G L x := eq.le.trans (e.crit.le_degIn xl)
  have u := eq_of_subset_of_card_le s size
  exact u ▸ (show anchors G L x ⊆ L from filter_subset ..)

theorem sole (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (k : First G a T i c) (xt : x ∈ T) (r : x ∈ removable G c.H 3)
    (m : Member G a.X p) (adj : G.Adj x p)
    (e : Entry G a p j d L) (xl : x ∈ L) (le : j ≤ i)
    (least : ∀ u ∈ T, u ∈ removable G c.H 3 → ∀ q, Member G a.X q → G.Adj u q →
      ∀ n v, Walk G a n v → q ∈ v.H → j ≤ n)
    (y : V) (hy : y ∈ T) (xy : G.Adj x y) : G.Adj y p := by
  obtain ⟨_,here,prop⟩ := t.at_first g f k xt r
  have ry := prop _ hy xy
  obtain ⟨_,_,q,mq,edge,_⟩ := t.charged y hy
  have qc := (t.at_first g f k hy ry).2.1 _ mq edge
  have po := (t.contact g f xt m adj).1
  by_cases ne : q = p
  · exact ne ▸ edge
  exfalso
  rcases le.lt_or_eq with l|eq
  · have yl := t.enclosed g f k xt r e l xl (mem_anchors.mpr ⟨(k.intact g f).1 hy,xy⟩)
    have ql := t.enclosed g f k hy ry e l yl (mem_anchors.mpr ⟨qc,edge⟩)
    obtain ⟨n,v,h,w,u⟩ := e.earlier po.1 (e.sub ql) ne
    exact h.not_ge (least y hy ry _ mq edge _ _ w u)
  · obtain ⟨C,s,h⟩ := exists_crit c.H (k.walk.ready.focus.stable.split.1.not_three g)
    have z : Entry G a p i c C :=
      ⟨k.walk,here p m adj,fun _ _ w b => eq ▸ e.first _ _ w b,s,h⟩
    obtain ⟨n,v,h,w,u⟩ := z.earlier po.1 qc ne
    have := least y hy ry _ mq edge _ _ w u
    omega

theorem impossible (t : Ring G a b E T) (g : Minimum G) (f : G.CliqueFree 7)
    (n : T.Nonempty) : False := by
  classical
  obtain ⟨i,c,k⟩ := t.first n
  let P := fun j => ∃ x ∈ T, x ∈ removable G c.H 3 ∧ ∃ p, Member G a.X p ∧ G.Adj x p ∧
    ∃ d, Walk G a j d ∧ p ∈ d.H
  have ex : ∃ j, P j := by
    obtain ⟨x,xt,r⟩ := k.hits
    obtain ⟨_,_,p,m,h,_⟩ := t.charged x xt
    exact ⟨i,x,xt,r,p,m,h,c,k.walk,(t.at_first g f k xt r).2.1 _ m h⟩
  obtain ⟨x,xt,r,p,m,h,w,u,o⟩ := Nat.find_spec ex
  obtain ⟨j,d,L,e,l,le⟩ := t.paid g f k xt r m h
  have minimal : ∀ x ∈ T, x ∈ removable G c.H 3 → ∀ p, Member G a.X p → G.Adj x p →
      ∀ n v, Walk G a n v → p ∈ v.H → j ≤ n := by
    intro x a r p m h n v s y
    exact (e.first _ _ u o).trans (Nat.find_min' ex ⟨x,a,r,p,m,h,v,s,y⟩)
  have seen := t.sole g f k xt r m h e l le minimal
  have sub : insert x (anchors G T x) ⊆ anchors G T p := by
    intro v hv
    rcases mem_insert.mp hv with rfl|z
    · exact mem_anchors.mpr ⟨xt,h.symm⟩
    obtain ⟨vT,xv⟩ := mem_anchors.mp z
    exact mem_anchors.mpr ⟨vT,(seen _ vT xv).symm⟩
  have up := (card_le_card sub).trans (t.contact g f xt m h).2
  have nd : x ∉ anchors G T x := fun h => (mem_anchors.mp h).2.ne rfl
  rw [card_insert_of_notMem nd] at up
  have lo := t.degree x xt
  unfold degIn at lo
  omega

end Ring

def Paths (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Prop :=
  (∀ x ∈ T, degIn G T x ≤ 2) ∧
  ∀ S ⊆ T, S.Nonempty → ∃ x ∈ S, degIn G S x ≤ 1

theorem Play.acyclic (w : Play G b E) (t : Displaced G a b) (g : Minimum G)
    (f : G.CliqueFree 7) (s : T ⊆ E) (h : ∀ x ∈ T, Charged G a x) :
    ∀ S ⊆ T, S.Nonempty → ∃ x ∈ S, degIn G S x ≤ 1 := by
  intro S u n
  by_contra! no
  exact Ring.impossible ⟨t,w,u.trans s,fun _ hx => h _ (u hx),fun x hx => no x hx⟩ g f n

end BK9.Reverse
