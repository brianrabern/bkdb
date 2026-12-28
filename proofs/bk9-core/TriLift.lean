import TriFork

/-! Allow a degree-four vertex to serve as the fourth vertex of
a high clique. Give each such vertex a private leaf. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}

open Sum

def liftGraph (G : SimpleGraph V) (P : Finset V) : SimpleGraph (V ⊕ V) where
  Adj
    | inl a, inl b => G.Adj a b
    | inl a, inr b => a = b ∧ a ∈ P
    | inr a, inl b => b = a ∧ b ∈ P
    | inr _, inr _ => False
  symm := ⟨by rintro (a|a) (b|b) h <;> first | exact h | exact G.symm.symm a b h⟩
  loopless := ⟨by rintro (a|a) h <;> first | exact h | exact G.loopless.irrefl a h⟩

variable {P : Finset V} [DecidableRel (liftGraph G P).Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem leaf (x : V) : (liftGraph G P).degree (inr x) ≤ 1 := by
  rw [← card_neighborFinset_eq_degree]
  suffices (liftGraph G P).neighborFinset (inr x) ⊆ {inl x} from
    (card_le_card this).trans (by simp)
  rintro (a|a) m
  · exact mem_singleton.mpr (congrArg inl ((mem_neighborFinset ..).mp m).1)
  exact False.elim ((mem_neighborFinset ..).mp m)

theorem oldDegree (x : V) : (liftGraph G P).degree (inl x) =
    G.degree x + if x ∈ P then 1 else 0 := by
  let N : Finset (V ⊕ V) := (G.neighborFinset x).image inl
  have size : #N = G.degree x :=
    (card_image_of_injective _ inl_injective).trans (card_neighborFinset_eq_degree ..)
  rw [← card_neighborFinset_eq_degree]
  by_cases m : x ∈ P
  · have eq : (liftGraph G P).neighborFinset (inl x) = insert (inr x) N := by
      ext a
      rw [mem_neighborFinset]
      cases a <;> simp [N,liftGraph,m,eq_comm]
    rw [eq,card_insert_of_notMem (by simp [N]),size,ite_eq_left m]
  have eq : (liftGraph G P).neighborFinset (inl x) = N := by
    ext a
    rw [mem_neighborFinset]
    cases a <;> simp [N,liftGraph,m]
  rw [eq,size,ite_eq_right m,Nat.add_zero]

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] [DecidableRel (liftGraph G P).Adj] in
theorem liftFree (no : G.CliqueFree 5) : (liftGraph G P).CliqueFree 5 := by
  classical
  rintro A ⟨cl,n⟩
  have old (a) (m : a ∈ A) : ∃ v : V, a = inl v := by
    cases a with
    | inl v => exact ⟨v,rfl⟩
    | inr v =>
      have sub : A ⊆ ({inr v, inl v} : Finset (V ⊕ V)) := by
        intro y my
        by_cases e : inr v = y
        · exact mem_insert.mpr (.inl e.symm)
        have j := cl m my e
        cases y with
        | inl w => exact mem_insert_of_mem (mem_singleton.mpr (congrArg inl j.1))
        | inr w => exact False.elim j
      have := card_le_card sub
      rw [n,card_pair (by simp)] at this
      omega
  let B := A.image (Sum.elim id id)
  have inj : Set.InjOn (Sum.elim (id : V → V) id) ↑A := by
    intro a ma b mb eq
    obtain ⟨u,rfl⟩ := old a ma
    obtain ⟨v,rfl⟩ := old b mb
    exact congrArg inl (show u = v from eq)
  apply no B
  refine ⟨?_,(card_image_iff.mpr inj).trans n⟩
  intro a ma b mb ne
  obtain ⟨i,mi,rfl⟩ := mem_image.mp ma
  obtain ⟨j,mj,rfl⟩ := mem_image.mp mb
  obtain ⟨u,rfl⟩ := old i mi
  obtain ⟨v,rfl⟩ := old j mj
  exact cl mi mj (fun h => ne (congrArg _ h))


def Marked (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (a : V) :=
  G.degree a = 5 ∨ a ∈ P

structure Group (G : SimpleGraph V) [DecidableRel G.Adj] (P R : Finset V) : Prop where
  high : ∀ a ∈ R, Marked G P a
  clique : G.IsClique ↑R
  closed : ∀ a ∈ R, ∀ b, Marked G P b → G.Adj a b → b ∈ R
  shape : (#R = 4 ∧ ∀ b ∉ R, Single G R b) ∨ (#R = 3 ∧ Double G R)

omit [DecidableRel (liftGraph G P).Adj] in
/-- A common low can complete a triangle to a four-clique when
the enlarged groups have single contact and no edges between them.
Other triangles with two common neighbors are allowed. -/
theorem promote (G : SimpleGraph V) [DecidableRel G.Adj] (cap : Cap G)
    (P : Finset V) (low : ∀ a ∈ P, G.degree a = 4)
    (cover : ∀ a, Marked G P a → ∃ R, a ∈ R ∧ Group G P R)
    (no : G.CliqueFree 5) : G.Colorable 4 := by
  classical
  let H := liftGraph G P
  have bound : Cap H := by
    rintro (a|a)
    · rw [show H.degree (inl a) = _ from oldDegree (P := P) a]
      split
      · rw [low a (by assumption)]
      exact cap a
    exact (leaf a).trans (by decide)
  have iff (a : V) : H.degree (inl a) = 5 ↔ Marked G P a := by
    rw [show H.degree (inl a) = _ from oldDegree (P := P) a]
    by_cases m : a ∈ P
    · simp [Marked,m,low a m]
    simp [Marked,m]
  have cov (a) (ha : H.degree a = 5) : ∃ U, a ∈ U ∧
      (Block H U ∨ (Triple H U ∧ Double H U)) := by
    cases a with
    | inr a =>
      have l : H.degree (inr a) ≤ 1 := leaf a
      omega
    | inl a =>
      obtain ⟨R,m,g⟩ := cover a ((iff a).mp ha)
      let U : Finset (V ⊕ V) := R.image inl
      have size : #U = #R := card_image_of_injective _ inl_injective
      have high (i) (mi : i ∈ U) : H.degree i = 5 := by
        obtain ⟨v,mv,rfl⟩ := mem_image.mp mi
        exact (iff v).mpr (g.high _ mv)
      have cl : H.IsClique ↑U := by
        intro i mi j mj ne
        obtain ⟨v,mv,rfl⟩ := mem_image.mp mi
        obtain ⟨w,mw,rfl⟩ := mem_image.mp mj
        exact g.clique mv mw (fun e => ne (congrArg inl e))
      have closed (i) (mi : i ∈ U) (j) (hj : H.degree j = 5) (e : H.Adj i j) : j ∈ U := by
        obtain ⟨v,mv,rfl⟩ := mem_image.mp mi
        cases j with
        | inr w =>
          have l : H.degree (inr w) ≤ 1 := leaf w
          omega
        | inl w => exact mem_image_of_mem _ (g.closed _ mv w ((iff w).mp hj) e)
      refine ⟨U,mem_image_of_mem _ m,?_⟩
      rcases g.shape with ⟨four,s⟩|⟨three,x,y,ne,X,Y⟩
      · left
        refine ⟨size.trans four,high,cl,closed,?_⟩
        intro b n i mi j mj e f
        obtain ⟨v,mv,rfl⟩ := mem_image.mp mi
        obtain ⟨w,mw,rfl⟩ := mem_image.mp mj
        apply congrArg inl
        cases b with
        | inr b => exact e.1.trans f.1.symm
        | inl b =>
          exact s b (fun k => n (mem_image_of_mem _ k)) v mv w mw
            (G.symm.symm _ _ e) (G.symm.symm _ _ f)
      have keep (b) (t : Common G R b) : Common H U (inl b) := by
        refine ⟨by simp [U,t.1],?_⟩
        intro i mi
        obtain ⟨v,mv,rfl⟩ := mem_image.mp mi
        exact t.2 _ mv
      exact .inr ⟨⟨size.trans three,high,cl,closed⟩,inl x,inl y,
        fun e => ne (inl_injective e),keep x X,keep y Y⟩
  obtain ⟨f⟩ := mixedColor H bound cov (liftFree no)
  exact ⟨Coloring.mk (fun a => f (inl a)) (fun e => f.valid e)⟩

end Reopen.Door.Clear.Tri
