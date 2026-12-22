import BK9.Basic

/-! # A353 v2 IV. Counted components and their branches -/

namespace BK9.V3.Partition

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A B C S : Finset V} {p q x y : V}

/-- A single edge pq joins two disjoint sets. -/
structure Bridge (G : SimpleGraph V) (A B : Finset V) (p q : V) : Prop where
  disj : Disjoint A B
  left : p ∈ A
  right : q ∈ B
  adj : G.Adj p q
  only : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u = p ∧ v = q

omit [DecidableEq V] in
theorem Bridge.symm (b : Bridge G A B p q) : Bridge G B A q p :=
  ⟨b.disj.symm, b.right, b.left, b.adj.symm,
    fun u hu v hv e => (b.only v hv u hu e.symm).symm⟩

/-- Trees of disjoint four-cliques. Every node extends to a five in G.
Joining smaller trees across one edge also permits a one-node tree. -/
inductive Tree (G : SimpleGraph V) : Finset V → Prop where
  | node {A : Finset V} (four : G.IsNClique 4 A) (extendsFive : ∃ Q, G.IsNClique 5 Q ∧ A ⊆ Q) :
    Tree G A
  | join {A B : Finset V} {p q : V} (left : Tree G A) (right : Tree G B)
      (bridge : Bridge G A B p q) : Tree G (A ∪ B)

/-- Closure under adjacency on the assigned side. -/
def Closed (G : SimpleGraph V) (S A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ S, G.Adj u v → v ∈ A

theorem Tree.nonempty (h : Tree G A) : A.Nonempty := by
  cases h with
  | node four => exact card_pos.mp (by rw [four.card_eq]; decide)
  | join _ _ b => exact ⟨_, mem_union_left _ b.left⟩

/-- A counted tree is connected. If it meets a closed set, it lies in it. -/
theorem Tree.in_closed (h : Tree G A) (sub : A ⊆ S) (cl : Closed G S C)
    (hit : ∃ v ∈ A, v ∈ C) : A ⊆ C := by
  induction h with
  | node four =>
    obtain ⟨v, hv, inC⟩ := hit
    intro u hu
    by_cases h : v = u
    · exact h ▸ inC
    exact cl v inC u (sub hu) (four.isClique hv hu h)
  | join _ _ b ih jh =>
    obtain ⟨v, hv, inC⟩ := hit
    have l := ih (subset_union_left.trans sub)
    have r := jh (subset_union_right.trans sub)
    rcases mem_union.mp hv with ha | hb
    · have left := l ⟨v, ha, inC⟩
      exact union_subset left (r ⟨_, b.right, cl _ (left b.left) _
        (sub (mem_union_right _ b.right)) b.adj⟩)
    have right := r ⟨v, hb, inC⟩
    exact union_subset (l ⟨_, b.left, cl _ (right b.right) _
      (sub (mem_union_left _ b.left)) b.adj.symm⟩) right

/-- The component of y below the edge xy in a tree on A. -/
def Branch (G : SimpleGraph V) (A : Finset V) (x y : V) : Prop :=
  ∃ T ⊆ A, Tree G T ∧ x ∉ T ∧ y ∈ T ∧
    ∀ u ∈ A, u ∉ T → ∀ v ∈ T, G.Adj u v → u = x ∧ v = y

theorem Branch.extend (h : Branch G A x y) (b : Bridge G A B p q)
    (tb : Tree G B) (hx : x ∈ A) : Branch G (A ∪ B) x y := by
  obtain ⟨T, sub, tree, no, hy, only⟩ := h
  by_cases hp : p ∈ T
  · have link : Bridge G T B p q := ⟨b.disj.mono_left sub, hp, b.right, b.adj,
      fun u hu => b.only u (sub hu)⟩
    refine ⟨T ∪ B, union_subset_union sub (Subset.refl _), tree.join tb link,
      fun hm => (mem_union.mp hm).elim no (disjoint_left.mp b.disj hx),
      mem_union_left _ hy, ?_⟩
    intro u hu out v hv e
    have huA := (mem_union.mp hu).resolve_right (fun h => out (mem_union_right _ h))
    rcases mem_union.mp hv with ht | hb
    · exact only u huA (fun h => out (mem_union_left _ h)) v ht e
    have eq := (b.only u huA v hb e).1
    exact (out (mem_union_left _ (eq.symm ▸ hp))).elim
  refine ⟨T, sub.trans subset_union_left, tree, no, hy, ?_⟩
  intro u hu out v hv e
  rcases mem_union.mp hu with ha | hb
  · exact only u ha out v hv e
  exact (hp ((b.only v (sub hv) u hb e.symm).1 ▸ hv)).elim

def Rooted (G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  ∃ Q ⊆ A, G.IsNClique 4 Q ∧ x ∈ Q ∧
    ∀ y ∈ A, y ∉ Q → G.Adj x y → Branch G A x y

theorem Rooted.join (h : Rooted G A x) (b : Bridge G A B p q) (tb : Tree G B) :
    Rooted G (A ∪ B) x := by
  obtain ⟨Q, sub, four, hx, branches⟩ := h
  refine ⟨Q, sub.trans subset_union_left, four, hx, ?_⟩
  intro y hy out e
  rcases mem_union.mp hy with ha | hb
  · exact (branches y ha out e).extend b tb (sub hx)
  obtain ⟨rfl, rfl⟩ := b.only x (sub hx) y hb e
  exact ⟨B, subset_union_right, tb, disjoint_left.mp b.disj (sub hx), hb,
    fun u hu no => b.only u ((mem_union.mp hu).resolve_right no)⟩

/-- Rerooting at any row proves that every incident edge outside its four
leads to a whole counted branch with no other attachment. -/
theorem Tree.root (h : Tree G A) (hx : x ∈ A) : Rooted G A x := by
  induction h with
  | node four => exact ⟨_, Subset.refl _, four, hx, fun _ hy no => (no hy).elim⟩
  | @join A B p q left right b ih jh =>
    rcases mem_union.mp hx with ha | hb
    · exact (ih ha).join b right
    rw [union_comm]
    exact (jh hb).join b.symm left

/-- Count the supports of the actual connected components, once each. -/
noncomputable def counted (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) := by
  classical
  exact S.powerset.filter fun A => Tree G A ∧ Closed G S A

@[simp] theorem mem_counted : A ∈ counted G S ↔ A ⊆ S ∧ Tree G A ∧ Closed G S A := by
  classical
  simp [counted]

theorem counted_unique (ha : A ∈ counted G S) (hb : B ∈ counted G S)
    (xa : x ∈ A) (xb : x ∈ B) : A = B := by
  obtain ⟨a, ta, ca⟩ := mem_counted.mp ha
  obtain ⟨b, tb, cb⟩ := mem_counted.mp hb
  exact Subset.antisymm (ta.in_closed a cb ⟨_, xa, xb⟩) (tb.in_closed b ca ⟨_, xb, xa⟩)

theorem Branch.lost (h : Branch G A x y) (fresh : x ∉ S) (cl : Closed G (insert x S) A)
    (sub : A ⊆ insert x S) (e : G.Adj x y) :
    ∃ T ∈ counted G S \ counted G (insert x S), y ∈ T ∧
      ∀ z ∈ T, G.Adj x z → z = y := by
  obtain ⟨T, t, tree, no, mem, only⟩ := h
  have old : T ∈ counted G S := by
    refine mem_counted.mpr ⟨?_, tree, ?_⟩
    · intro v hv
      exact (mem_insert.mp (sub (t hv))).resolve_left (fun eq => no (eq ▸ hv))
    intro v hv u hu a
    by_contra out
    have hit := cl v (t hv) u (mem_insert_of_mem hu) a
    have eq := (only u hit out v hv a.symm).1
    exact fresh (eq ▸ hu)
  have gone : T ∉ counted G (insert x S) :=
    fun hn => no ((mem_counted.mp hn).2.2 y mem x (mem_insert_self _ _) e.symm)
  exact ⟨T, mem_sdiff.mpr ⟨old, gone⟩, mem, fun z hz a =>
    (only x (cl y (t mem) x (mem_insert_self _ _) e.symm) no z hz a).2⟩

end BK9.V3.Partition
