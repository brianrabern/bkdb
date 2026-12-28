import TriExtend

/-! A counterexample with the fewest highs cannot contain a
triangle with two common neighbors. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}

def Smaller (G : SimpleGraph V) (Q : Finset V) :=
  ∀ x y, Touch G Q x → Touch G Q y →
    (peel G Q x y).CliqueFree 5 → (peel G Q x y).Colorable 4

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
theorem outsideOf {f : (peel G Q x y).Coloring (Fin 4)} : Outside G Q f :=
  fun _ l _ r e => f.valid ⟨l,r,.inl e⟩

theorem reduce (T : Triple G Q) (c : Cap G) (no : G.CliqueFree 5)
    (dbl : Double G Q) (ih : Smaller G Q) : G.Colorable 4 := by
  obtain ⟨u,v,ne,U,W⟩ := dbl
  obtain ⟨t,tq⟩ := thirds T U W ne
  let D := Rest G Q u ∪ Rest G Q v
  have small : #D ≤ 2 := (card_union_le ..).trans
    (Nat.add_le_add (commonBound T c U) (commonBound T c W))
  let P := Q.image t
  have valid (x) (m : x ∈ P) : Touch G Q x := by
    obtain ⟨i,h,rfl⟩ := mem_image.mp m
    exact (tq.valid i h).1
  obtain ⟨a,ma⟩ := T.ne
  have nx : t a ∈ P := mem_image_of_mem _ ma
  have tx := valid _ nx
  obtain ⟨f⟩ := ih _ _ tx tx (plain no _ _)
  have o : Outside G Q f := outsideOf
  by_cases one : ∀ i ∈ Q, t i = t a
  · exact allCommon T c no U W tq o one
  have nonmono (g : V → C) (h : Outside G Q g)
      (diff : ¬∀ x ∈ P, ∀ y ∈ P, g x = g y) : G.Colorable 4 := by
    obtain ⟨d,_,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show #(D.image g) < #(univ : Finset C) from card_image_le.trans_lt (small.trans_lt (by simp [C])))
    apply paintCommon T no U W tq h (d := d) (fun w m l => miss (mem_image.mpr ⟨w,m,l⟩))
    intro b all
    exfalso
    apply diff
    intro x k y l
    obtain ⟨i,p,rfl⟩ := mem_image.mp k
    obtain ⟨j,r,rfl⟩ := mem_image.mp l
    exact (all i p).trans (all j r).symm
  by_cases same : ∀ x ∈ P, ∀ y ∈ P, f x = f y
  case neg => exact nonmono f o same
  -- Try each inequality separately. If all fail, all three contacts
  -- have the same three neighbors off Q.
  by_cases some : ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ (peel G Q x y).CliqueFree 5
  · obtain ⟨x,m,y,n,d,ok⟩ := some
    obtain ⟨g⟩ := ih _ _ (valid x m) (valid y n) ok
    exact nonmono g outsideOf (fun all => g.valid
      (show (peel G Q x y).Adj x y from ⟨(valid _ m).1,(valid _ n).1,.inr ⟨d,.inl ⟨rfl,rfl⟩⟩⟩)
      (all x m y n))
  push Not at some
  push Not at one
  obtain ⟨b,mb,d⟩ := one
  have nb : t b ∈ P := mem_image_of_mem _ mb
  let R := Rest G Q (t a)
  obtain ⟨sz,_,cl⟩ := forced T c no tx (valid _ nb) d.symm (some _ nx _ nb d.symm)
  have eq (x) (m : x ∈ P) : Rest G Q x = R := by
    by_cases h : x = t a
    · rw [h]
    exact (forced T c no (valid _ m) tx h (some _ m _ nx h)).2.1
  have inj : Set.InjOn t ↑Q := by
    intro i m j n e
    have mt : t i ∈ P := mem_image_of_mem _ m
    have le := saturated T c (valid _ mt) ((congrArg Finset.card (eq _ mt)).trans sz)
    apply card_le_one.mp le
    · exact mem_inter.mpr ⟨(mem_neighborFinset ..).mpr (tq.edge i m).symm,m⟩
    exact mem_inter.mpr ⟨(mem_neighborFinset ..).mpr (by rw [e]; exact (tq.edge _ n).symm),n⟩
  have big : #P = 3 := (card_image_iff.mpr inj).trans T.size
  have avoid {w} (h : Common G Q w) : Disjoint P (Rest G Q w) := by
    apply Finset.disjoint_left.mpr
    intro x m l
    have edge := (mem_neighborFinset ..).mp (mem_sdiff.mp l).1
    have j : w ∈ R := by
      rw [← eq x m]
      exact mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr edge.symm,h.1⟩
    have sub : P ⊆ Rest G Q w := by
      intro y n
      have r : w ∈ Rest G Q y := (eq y n).symm ▸ j
      exact mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr
        ((mem_neighborFinset ..).mp (mem_sdiff.mp r).1).symm,(valid _ n).1⟩
    have := (card_le_card sub).trans (commonBound T c h)
    omega
  obtain ⟨g,og,d,all,out⟩ := recolor c P R f o sz cl big.ge eq (fun x m => (valid x m).1)
    D small (disjoint_union_right.mpr ⟨avoid U,avoid W⟩) same
  exact paintCommon T no U W tq og out (fun _ h => (h a ma).symm.trans (all _ nx))

/-- Enough to treat triangles having at most one common neighbor.
The allowed remaining triangles are indexed on the original vertex set.
Taking fours = False keeps the pure triangle case closed. -/
theorem strip (fours : Prop) (allow : Finset V → Prop)
    (core : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], Cap H → H.CliqueFree 5 →
      (∀ v, H.degree v = 5 → ∃ R, v ∈ R ∧
        ((Block H R ∧ fours) ∨ (Triple H R ∧ ¬Double H R ∧ allow R))) → H.Colorable 4)
    (G : SimpleGraph V) [DecidableRel G.Adj] (cap : Cap G)
    (cov : Family G fours allow) (no : G.CliqueFree 5) : G.Colorable 4 := by
  induction k : #(highs G) using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases has : ∃ Q, Triple G Q ∧ Double G Q
    · obtain ⟨Q,T,d⟩ := has
      apply reduce T cap no d
      intro x y tx ty free
      apply ih _ (show #(highs (peel G Q x y)) < n by rw [← k]; exact smaller T cap tx ty)
        (peel G Q x y) (fun a => (drops a tx ty).trans (cap a)) (preserves T cap tx ty cov) free rfl
    apply core G cap no
    intro v hv
    obtain ⟨U,m,h⟩ := cov v hv
    refine ⟨U,m,h.imp_right ?_⟩
    rintro ⟨p,d⟩
    have nd : ¬Double G U := fun z => has ⟨U,p,z⟩
    exact ⟨p,nd,d.resolve_left nd⟩

/-- Arbitrary low edges and arbitrary multiple contacts with high
triangles. Each triangle has at least two common outside neighbors.
High fours with single contact can also be present. -/
theorem mixedColor (G : SimpleGraph V) [DecidableRel G.Adj] (cap : Cap G)
    (cov : ∀ a, G.degree a = 5 → ∃ R, a ∈ R ∧ (Block G R ∨ (Triple G R ∧ Double G R)))
    (no : G.CliqueFree 5) : G.Colorable 4 := by
  apply strip True (fun _ => False) _ G cap _ no
  · intro H _ c free cover
    apply LowEdge.fourColor H c _ free
    intro v hv
    obtain ⟨R,m,h⟩ := cover v hv
    exact ⟨R,(h.resolve_right (fun e => e.2.2)).1,m⟩
  intro v hv
  obtain ⟨R,m,h⟩ := cov v hv
  exact ⟨R,m,h.imp (fun p => ⟨p,trivial⟩) (fun p => ⟨p.1,.inl p.2⟩)⟩

theorem triangleReduction
    (core : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], Cap H → H.CliqueFree 5 →
      (∀ v, H.degree v = 5 → ∃ R, v ∈ R ∧ Triple H R ∧ ¬Double H R) → H.Colorable 4)
    (G : SimpleGraph V) [DecidableRel G.Adj] (cap : Cap G)
    (cov : ∀ a, G.degree a = 5 → ∃ R, a ∈ R ∧ Triple G R)
    (no : G.CliqueFree 5) : G.Colorable 4 := by
  apply strip False (fun _ => True) _ G cap _ no
  · intro H _ c free cover
    apply core H c free
    intro v hv
    obtain ⟨R,m,h⟩ := cover v hv
    obtain ⟨p,n,_⟩ := h.resolve_left (fun e => e.2)
    exact ⟨R,m,p,n⟩
  intro v hv
  obtain ⟨R,m,h⟩ := cov v hv
  exact ⟨R,m,.inr ⟨h,.inr trivial⟩⟩

end Reopen.Door.Clear.Tri
