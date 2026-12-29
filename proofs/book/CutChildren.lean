import LowCuts
import CutContraction

/-! # Splitting a critical graph at a four-edge cut

Cap the monochromatic shore with a clique on the four rainbow terminals.
On the opposite shore contract the monochromatic side to a single low.
-/
namespace ThreeEdges.Cut
open Finset SimpleGraph BK9 BK9.V3 TwoExits

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} {z : V}

def ends (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :=
  (cutEdges G A B).image Prod.snd

def cap (G : SimpleGraph V) (B : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ∈ B ∧ y ∈ B ∧ x ≠ y)
  symm := by
    constructor
    rintro x y (e|⟨a,b,n⟩)
    · exact .inl e.symm
    exact .inr ⟨b,a,n.symm⟩
  loopless := by constructor; rintro x (e|⟨_,_,n⟩); exact e.ne rfl; exact n rfl

theorem terminal {v} : v ∈ ends G A B ↔ v ∈ B ∧ ∃ u ∈ A, G.Adj u v := by
  constructor
  · intro hv
    obtain ⟨⟨u,w⟩,h,rfl⟩ := mem_image.mp hv
    obtain ⟨a,b,e⟩ := mem_cutEdges.mp h
    exact ⟨b,u,a,e⟩
  rintro ⟨b,u,a,e⟩
  exact mem_image.mpr ⟨(u,_),mem_cutEdges.mpr ⟨a,b,e⟩,rfl⟩

theorem within : ends G A B ⊆ B := fun _ hv => (terminal.mp hv).1

variable (m : MonoCut G S A B z) (h : CriticalOn G S)
include m h
local notation "T" => ends G A B
local notation "F" => cap G B

theorem four : (T).card = 4 := by
  rw [ends,card_image_of_injOn (m.endpoints h),card_cutEdges,m.four]

private theorem bad : ¬ ColOn F (A ∪ T) 4 := by
  rintro ⟨c,b,d⟩
  have left : FourOn G A c :=
    ⟨fun _ i => b _ (mem_union_left _ i),fun _ i _ j e =>
      d _ (mem_union_left _ i) _ (mem_union_left _ j) (.inl e)⟩
  have all : (T).image c = range 4 := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun _ i =>
      mem_range.mpr (b _ (mem_union_right _ i)))
    have inj : Set.InjOn c ↑T := by
      intro i hi j hj eq
      exact Classical.byContradiction fun ne => d _ (mem_union_right _ hi)
        _ (mem_union_right _ hj) (.inr ⟨within hi,within hj,ne⟩) eq
    rw [card_image_of_injOn inj,card_range,four m h]
  obtain ⟨v,hv,eq⟩ := mem_image.mp (all.ge (mem_range.mpr (left.bound z m.hz)))
  obtain ⟨vb,u,ua,e⟩ := terminal.mp hv
  obtain ⟨w,wb,g⟩ := m.touch
  exact d u (mem_union_left _ ua) v (mem_union_right _ hv) (.inl e)
    ((m.mono c left (u,v) (mem_cutEdges.mpr ⟨ua,vb,e⟩)
      (z,w) (mem_cutEdges.mpr ⟨m.hz,wb,g⟩)).trans eq.symm)

/-- Every old edge touching A remains indispensable. Deleting it leaves
the B colouring intact, hence already injective on the new clique. -/
private theorem essential {u v} (ua : u ∈ A) (vs : v ∈ S) (uv : G.Adj u v) :
    ColOn ((F).deleteEdges {s(u,v)}) (A ∪ T) 4 := by
  obtain ⟨c,b,d⟩ := h.edge u (m.left ua) v vs uv
  have right : FourOn G B c := by
    refine ⟨fun _ i => b _ (m.right i),?_⟩
    intro x hx y hy e
    refine d _ (m.right hx) _ (m.right hy) (deleteEdges_adj.mpr ⟨e,?_⟩)
    intro eq
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact disjoint_left.mp m.dis ua (by assumption)
  have sub := union_subset m.left (within.trans m.right : T ⊆ S)
  refine ⟨c,fun _ i => b _ (sub i),?_⟩
  intro x hx y hy e
  obtain ⟨g,k⟩ := deleteEdges_adj.mp e
  rcases g with g|⟨xb,yb,ne⟩
  · exact d _ (sub hx) _ (sub hy) (deleteEdges_adj.mpr ⟨g,k⟩)
  obtain ⟨_,a,ha,ax⟩ := terminal.mp ((mem_union.mp hx).resolve_left (disjoint_right.mp m.dis xb))
  obtain ⟨_,w,hw,wy⟩ := terminal.mp ((mem_union.mp hy).resolve_left (disjoint_right.mp m.dis yb))
  intro eq
  exact ne (congrArg Prod.fst (m.rainbow h c right
    (show (x,a) ∈ cutEdges G B A from mem_cutEdges.mpr ⟨xb,ha,ax.symm⟩)
    (show (y,w) ∈ cutEdges G B A from mem_cutEdges.mpr ⟨yb,hw,wy.symm⟩) eq))

variable [DecidableRel (cap G B).Adj]

theorem tip {x} (hx : x ∈ T) : degIn F (A ∪ T) x ≤ 4 := by
  rw [degIn_union (m.dis.mono_right within)]
  have same : degIn F A x = degIn G A x := by
    apply congrArg card
    apply filter_congr
    intro y hy
    exact ⟨fun e => e.resolve_right (fun r => disjoint_left.mp m.dis hy r.2.1), Or.inl⟩
  have q := degIn_card (G := F) hx
  rw [four m h] at q
  have := m.one h (within hx)
  omega

omit h in
theorem kept {x} (hx : x ∈ A) : degIn F (A ∪ T) x = degIn G S x := by
  apply congrArg card
  ext y
  rw [mem_anchors,mem_anchors]
  constructor
  · exact fun ⟨i,e⟩ => ⟨union_subset m.left (within.trans m.right) i,
      e.resolve_right (fun r => disjoint_left.mp m.dis hx r.1)⟩
  rintro ⟨i,e⟩
  exact ⟨mem_union.mpr ((mem_union.mp (m.cov.le i)).imp_right
    (fun j => terminal.mpr ⟨j,x,hx,e⟩)),.inl e⟩


theorem critical [Finite V] : CriticalOn F (A ∪ T) := by
  classical
  obtain ⟨W,sub,H,le,c,supp⟩ := exists_criticalOn (bad m h)
  have force {u v} (ua : u ∈ A) (vs : v ∈ S) (e : G.Adj u v) : H.Adj u v := by
    by_contra no
    apply c.bad
    apply colOn_of_subgraph (essential m h ua vs e) sub
    intro i _ j _ g
    refine deleteEdges_adj.mpr ⟨le g,?_⟩
    intro eq
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact no g
    exact no g.symm
  have eq : W = A ∪ T := by
    apply Subset.antisymm sub
    apply union_subset
    · intro u ua
      obtain ⟨v,vs,e⟩ := h.link (m.left ua)
      exact (supp (force ua vs e)).1
    intro v vt
    obtain ⟨b,u,ua,e⟩ := terminal.mp vt
    exact (supp (force ua (m.right b) e)).2
  subst W
  have old {u v} (ua : u ∈ A) (j : v ∈ A ∪ T) (e : (F).Adj u v) : H.Adj u v :=
    force ua (union_subset m.left (within.trans m.right) j)
      (e.resolve_right (fun t => disjoint_left.mp m.dis ua t.1))
  have back (u) (i : u ∈ A ∪ T) (v) (j : v ∈ A ∪ T) (e : (F).Adj u v) : H.Adj u v := by
    rcases mem_union.mp i with a|t
    · exact old a j e
    have eq : anchors H (A ∪ T) u = anchors F (A ∪ T) u := by
      refine eq_of_subset_of_card_le ?_ ((tip m h t).trans (c.min_degree i))
      exact fun y k => mem_anchors.mpr ⟨(mem_anchors.mp k).1,le (mem_anchors.mp k).2⟩
    exact (mem_anchors.mp (eq.ge (mem_anchors.mpr ⟨j,e⟩))).2
  refine ⟨bad m h,fun u hu => colOn_of_subgraph (c.vertex u hu) Subset.rfl
    (fun i hi j hj => back i (mem_erase.mp hi).2 j (mem_erase.mp hj).2),?_⟩
  intro i hi j hj e
  apply colOn_of_subgraph (c.edge i hi j hj (back i hi j hj e)) Subset.rfl
  intro x hx y hy g
  exact deleteEdges_adj.mpr ⟨back x hx y hy (deleteEdges_adj.mp g).1,(deleteEdges_adj.mp g).2⟩

variable [DecidableRel (foldGraph G S B z).Adj]
local notation "K" => foldGraph G S B z

theorem balance [Finite V] :
    potential G S = potential F (A ∪ T) + potential K (insert z B) - 5 := by
  have a (x) (hx : x ∈ A) : (9 - 2 * (degIn F (A ∪ T) x : ℤ)) =
      9 - 2 * (degIn G S x : ℤ) := by rw [kept m hx]
  have b (x) (hx : x ∈ B) : (9 - 2 * (degIn K (insert z B) x : ℤ)) =
      9 - 2 * (degIn G S x : ℤ) := by rw [m.preserved h hx]
  have t (x) (hx : x ∈ T) : (9 - 2 * (degIn F (A ∪ T) x : ℤ)) = 1 := by
    rw [le_antisymm (tip m h hx) ((critical m h).min_degree (mem_union_right _ hx))]
    decide
  unfold potential
  rw [sum_union (m.dis.mono_right within),sum_insert m.out,m.degree h,sum_congr rfl a,
    sum_congr rfl t,sum_congr rfl b,sum_const,four m h]
  conv => lhs; arg 1; rw [m.cov]
  rw [sum_union m.dis]
  norm_num; ring


end ThreeEdges.Cut
