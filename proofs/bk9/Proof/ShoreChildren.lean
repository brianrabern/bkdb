import FoldCritical

/-! # Criticality of the two smaller graphs in a separating-pair decomposition -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S L R : Finset V} {x y : V}

namespace OrderedShores
variable (p : OrderedShores G S L R x y)
include p

theorem missing (h : CriticalOn G S) : ¬ G.Adj x y := by
  obtain ⟨c, hc⟩ := p.colour h
  exact fun e => hc.valid _ (mem_insert_self ..) _ (mem_insert_of_mem (mem_insert_self ..))
    e (p.equal c hc)

theorem boundary_vertex (u) (hu : u ∈ S \ R) (v) (hv : v ∈ R) (e : G.Adj u v) :
    u = x ∨ u = y := by
  obtain ⟨hs, out⟩ := mem_sdiff.mp hu
  rw [p.cover, mem_union] at hs
  exact p.boundary _ (hs.resolve_right out) _ hv e

theorem intact {a b : V} (ne : foldTo R x a ≠ foldTo R x b)
    {c : V → ℕ} (hc : FourOn (G.deleteEdges {s(a,b)}) S c) : c x = c y := by
  apply p.equal
  apply hc.restrict p.subset
  intro i hi j hj e
  refine deleteEdges_adj.mpr ⟨e, ?_⟩
  intro eq
  have same : foldTo R x i = foldTo R x j :=
    (foldTo.outside (disjoint_left.mp p.disjoint hi)).trans
      (foldTo.outside (disjoint_left.mp p.disjoint hj)).symm
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ne same
  · exact ne same.symm

theorem separate (h : CriticalOn G S) (v) (hv : v ∈ R) (e : G.Adj x v) :
    ¬ G.Adj y v := by
  intro f
  obtain ⟨c, eq, b, valid⟩ := h.equal_after_deletion p.hx (p.rsub hv) e
  have ne : foldTo R x x ≠ foldTo R x v := by
    rw [foldTo.outside p.x_not, foldTo.inside hv]
    exact e.ne
  have same : c x = c y := p.intact ne ⟨b, fun _ hi _ hj adj =>
    valid _ hi _ hj (deleteEdges_adj.mp adj).1 (deleteEdges_adj.mp adj).2⟩
  apply valid _ p.hy _ (p.rsub hv) f _ (same.symm.trans eq)
  intro eq'
  rcases Sym2.eq_iff.mp eq' with t | t
  · exact p.ne t.1.symm
  · exact f.ne t.1

theorem split_adj {v : V} (hv : v ∈ R) :
    (foldGraph G S R x).Adj x v ↔ G.Adj x v ∨ G.Adj y v := by
  rw [foldGraph.boundary p.rsub p.x_not hv]
  constructor
  · rintro ⟨u, hu, e⟩
    rcases p.boundary_vertex u hu v hv e with rfl | rfl
    · exact .inl e
    · exact .inr e
  · rintro (e | e)
    · exact ⟨x, mem_sdiff.mpr ⟨p.hx, p.x_not⟩, e⟩
    · exact ⟨y, mem_sdiff.mpr ⟨p.hy, p.y_not⟩, e⟩

theorem split_critical (h : CriticalOn G S) :
    CriticalOn (foldGraph G S R x) (insert x R) := by
  apply foldGraph.critical p.rsub p.x_not h p.hx (p.touches h).1
  · rintro ⟨c, cb, cv⟩
    let f := foldTo R x
    have image_pair (u) (hu : u ∈ insert x (insert y R)) (ou : u ∉ R) :
        u = x ∨ u = y := by
      simp only [mem_insert, ou, or_false] at hu
      exact hu
    have good : FourOn G (insert x (insert y R)) (c ∘ f) := by
      refine ⟨fun u _ => cb _ (foldTo.mem ..), ?_⟩
      intro u hu v hv e
      apply cv _ (foldTo.mem ..) _ (foldTo.mem ..)
      apply foldGraph.mapped (p.swap.subset hu) (p.swap.subset hv) e
      intro eq
      by_cases iu : u ∈ R
      · rw [foldTo.inside iu] at eq
        exact e.ne (foldGraph.preimage p.x_not iu eq.symm).symm
      by_cases iv : v ∈ R
      · rw [foldTo.inside iv] at eq
        exact e.ne (foldGraph.preimage p.x_not iv eq)
      rcases image_pair u hu iu with rfl | rfl <;>
        rcases image_pair v hv iv with rfl | rfl
      · exact e.ne rfl
      · exact p.missing h e
      · exact p.missing h e.symm
      · exact e.ne rfl
    apply p.different _ good
    simp only [Function.comp_apply, f, foldTo.outside p.x_not, foldTo.outside p.y_not]
  · intro a _ b _ _ ne c hc u hu v hv e
    rcases p.boundary_vertex u hu v hv e with rfl | rfl
    · rfl
    · exact (p.intact ne hc).symm

theorem restored_adj (u v : V) :
    (G ⊔ edge x y).Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  rw [sup_adj, edge_adj]
  apply or_congr Iff.rfl
  refine ⟨And.left, fun e => ⟨e, ?_⟩⟩
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact p.ne
  · exact p.ne.symm

theorem ore_join (h : CriticalOn G S) :
    OreJoin G S (G ⊔ edge x y) (insert x (insert y L)) (foldGraph G S R x) R x y :=
  ⟨p.cover, p.disjoint, mem_insert_self .., mem_insert_of_mem (mem_insert_self ..), p.ne,
    p.missing h, fun u _ v _ => p.restored_adj u v,
    fun _ hu _ hv => foldGraph.interior p.rsub p.x_not hu hv,
    fun _ hv => p.split_adj hv, p.separate h, p.boundary, (p.touches h).1, (p.touches h).2⟩

theorem different_after (h : CriticalOn G S) {a b : V}
    (ha : a ∈ insert x (insert y L)) (hb : b ∈ insert x (insert y L)) (e : G.Adj a b)
    {c : V → ℕ} (hc : FourOn (G.deleteEdges {s(a,b)}) S c) : c x ≠ c y := by
  have pair (u) (hu : u ∈ insert x (insert y L)) (hr : u ∈ insert x (insert y R)) :
      u = x ∨ u = y := by
    simp only [mem_insert] at hu hr
    exact hu.imp_right fun hl => hl.elim id fun l =>
      (hr.resolve_left fun eq => p.swap.x_not (eq ▸ l)).resolve_right
        (disjoint_left.mp p.dis l)
  have no (ar : a ∈ insert x (insert y R)) (br : b ∈ insert x (insert y R)) : False := by
    rcases pair a ha ar with rfl | rfl <;> rcases pair b hb br with rfl | rfl
    · exact e.ne rfl
    · exact p.missing h e
    · exact p.missing h e.symm
    · exact e.ne rfl
  apply p.different
  apply hc.restrict p.swap.subset
  intro i hi j hj f
  refine deleteEdges_adj.mpr ⟨f, ?_⟩
  intro eq
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact no hi hj
  · exact no hj hi

theorem edge_critical (h : CriticalOn G S) :
    CriticalOn (G ⊔ edge x y) (insert x (insert y L)) := by
  let A := insert x (insert y L)
  have hx : x ∈ A := mem_insert_self ..
  have hy : y ∈ A := mem_insert_of_mem (mem_insert_self ..)
  have xy : (G ⊔ edge x y).Adj x y :=
    (p.restored_adj ..).mpr (.inr (.inl ⟨rfl, rfl⟩))
  apply criticalOn_of_edge
  · rintro ⟨c, b, valid⟩
    exact valid _ hx _ hy xy (p.equal c ⟨b, fun _ hu _ hv e =>
      valid _ hu _ hv ((p.restored_adj ..).mpr (.inl e))⟩)
  · intro u hu
    by_cases ux : u = x
    · exact ⟨y, hy, ux.symm ▸ xy⟩
    by_cases uy : u = y
    · exact ⟨x, hx, uy.symm ▸ xy.symm⟩
    obtain ⟨v, hv, e⟩ := h.link (p.subset hu)
    rw [p.cover, mem_union] at hv
    exact ⟨v, hv.resolve_right (fun hr => (p.boundary _ hu _ hr e).elim ux uy),
      (p.restored_adj ..).mpr (.inl e)⟩
  · intro a ha b hb edge'
    rcases (p.restored_adj ..).mp edge' with e | r
    · obtain ⟨c, bound, valid⟩ := h.edge _ (p.subset ha) _ (p.subset hb) e
      have ne := p.different_after h ha hb e (c := c) ⟨bound, valid⟩
      refine ⟨c, fun u hu => bound _ (p.subset hu), ?_⟩
      intro u hu v hv d
      obtain ⟨f, diff⟩ := deleteEdges_adj.mp d
      rcases (p.restored_adj ..).mp f with f | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact valid _ (p.subset hu) _ (p.subset hv) (deleteEdges_adj.mpr ⟨f,diff⟩)
      · exact ne
      · exact ne.symm
    · have eq : s(a,b) = s(x,y) := Sym2.eq_iff.mpr r
      rw [eq]
      apply colOn_of_subgraph (h.colour_proper p.smaller) (Subset.rfl)
      intro u hu v hv d
      obtain ⟨f, diff⟩ := deleteEdges_adj.mp d
      exact ((p.restored_adj ..).mp f).resolve_right
        (fun e => diff (Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr e)))

end OrderedShores
end BK9.V3
