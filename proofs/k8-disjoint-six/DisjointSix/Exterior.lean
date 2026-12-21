import DisjointSix.Transfer

/-! ## Branch.Closing -/

section
/-! Two returning triangles produce a five-clique on removable vertices or a fork. Adapted from lean-a021/Hyper/Returning. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

variable {x : V} {A B : Finset V}
/-- **Lemma N.**  A low vertex `w` of the mark of `A`, adjacent to a neighbour `y ∈ B` of the
hole, is adjacent to every other neighbour `y' ∈ B` of the hole. -/
theorem ret_cross (hC : Four E) (hl : LowSplit E x A B) {w y y' : V} (hw : w ∈ smark E x A)
    (hwl : Low E w) (hwx : w ≠ x) (hy : y ∈ B) (hyw : ({y, w} : Finset V) ∈ E)
    (hxy : ({x, y} : Finset V) ∈ E) (hy' : y' ∈ B)
    (hxy' : ({x, y'} : Finset V) ∈ E) : ({w, y'} : Finset V) ∈ E := by
  have hdis : Disjoint A B := hl.1.1.2.2.1
  have hxB : x ∉ B := hl.1.1.notMem_right
  have hwA : w ∈ A := (mem_insert.mp (smark_subset hw)).resolve_left hwx
  have hwB : w ∉ B := fun h => disjoint_left.mp hdis hwA h
  have hyA : y ∉ A := fun h => disjoint_left.mp hdis h hy
  have hyx : y ≠ x := fun h : y = x => hxB (h ▸ hy)
  have hyw' : y ≠ w := fun h : y = w => hwB (h ▸ hy)
  have hlB : LowSplit E x B A := hl.symm
  have hlw : LowSplit E w ((insert x A).erase w) B :=
    hC.of_smark hl.1 (hC.tight hl) hw hwl.2
  have hlw' : LowSplit E w B ((insert x A).erase w) := hlw.symm
  have hyTw : y ∈ smark E w B := by
    rcases hC.nbr hlw (by rwa [pair_comm]) hyw' with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hyx h'
      · exact hyA h'
    · exact h.2
  have hyT : y ∈ smark E x B := by
    rcases hC.nbr hl hxy hyx with h | h
    · exact absurd h.1 hyA
    · exact h.2
  exact (meet hC hC hlB.1 hlw'.1 (hC.tight hlB) (hC.tight hlw') rfl
    hyT hyTw hyx hyw' hy' hxy').2

theorem k5minus_of_retInput (hC : Four E) (h : RetInput E) :
    (∃ Q : Finset V, Q.card = 5 ∧ OClique E Q ∧ ∀ u ∈ Q, Rem E 4 u) ∨ ∃ l₁ l₂ l₃ p q, K5Minus E l₁ l₂ l₃ p q := by
  obtain ⟨x, A, B, z, z', y, hl, hz, hzl, hzx, hxz, hz', hz'x, hz'z, hxz', hyl, hyB, hyz, hyz'⟩ := h
  have hdis : Disjoint A B := hl.1.1.2.2.1
  have hxA : x ∉ A := hl.1.1.notMem_left
  have hxB : x ∉ B := hl.1.1.notMem_right
  have hzA : z ∈ A := (mem_insert.mp (smark_subset hz)).resolve_left hzx
  have hz'A : z' ∈ A := (mem_insert.mp (smark_subset hz')).resolve_left hz'x
  have hzB : z ∉ B := fun h => disjoint_left.mp hdis hzA h
  have hz'B : z' ∉ B := fun h => disjoint_left.mp hdis hz'A h
  have hyA : y ∉ A := fun h => disjoint_left.mp hdis h hyB
  have hyx : y ≠ x := fun h : y = x => hxB (h ▸ hyB)
  have hyz_ne : y ≠ z := fun h : y = z => hzB (h ▸ hyB)
  have hyz'_ne : y ≠ z' := fun h : y = z' => hz'B (h ▸ hyB)
  have hlB : LowSplit E x B A := hl.symm
  have hxS : x ∈ smark E x A := self_mem_smark hC hl.1
  have hxT : x ∈ smark E x B := self_mem_smark hC hlB.1
  -- Step 1: move the hole to `z`
  have hl1 : LowSplit E z ((insert x A).erase z) B :=
    hC.of_smark hl.1 (hC.tight hl) hz hzl.2
  have hl1' : LowSplit E z B ((insert x A).erase z) := hl1.symm
  have hy1 : y ∈ smark E z B := by
    rcases hC.nbr hl1 (by rwa [pair_comm]) hyz_ne with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hyx h'
      · exact hyA h'
    · exact h.2
  -- Step 2: move the hole to `y`
  have hl2 : LowSplit E y ((insert z B).erase y) ((insert x A).erase z) :=
    hC.of_smark hl1'.1 (hC.tight hl1') hy1 hyl.2
  have hl2' : LowSplit E y ((insert x A).erase z) ((insert z B).erase y) := hl2.symm
  have hz'2 : z' ∈ smark E y ((insert x A).erase z) := by
    rcases hC.nbr hl2 hyz' hyz'_ne.symm with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hz'z h'
      · exact hz'B h'
    · exact h.2
  have hxA1 : x ∈ (insert x A).erase z := mem_erase.mpr ⟨hzx.symm, mem_insert_self _ _⟩
  have hz'A1 : z' ∈ (insert x A).erase z := mem_erase.mpr ⟨hz'z, mem_insert_of_mem hz'A⟩
  have hz'x_edge : ({z', x} : Finset V) ∈ E := by
    rwa [pair_comm]
  have hzz' : ({z, z'} : Finset V) ∈ E := by
    obtain ⟨b, hbx, -, hbS, hb, -⟩ := partner hC hl.1 (hC.tight hl) hz' (a := x) hz'x_edge
      (mem_insert_self _ _)
    obtain ⟨r, -, -, -, -, hall⟩ := partner hC hl2'.1 (hC.tight hl2') hz'2 (a := y)
      (by rwa [pair_comm]) (mem_insert_self _ _)
    have hr : x = r := (hall x hz'x_edge (mem_insert_of_mem hxA1)).resolve_left hyx.symm
    by_cases hbz : b = z
    · rw [pair_comm, ← hbz]
      exact hb
    · exfalso
      have hbA : b ∈ A := (mem_insert.mp (smark_subset hbS)).resolve_left hbx
      have hbA1 : b ∈ (insert x A).erase z := mem_erase.mpr ⟨hbz, smark_subset hbS⟩
      rcases hall b hb (mem_insert_of_mem hbA1) with h | h
      · exact hyA (h ▸ hbA)
      · exact hbx (h.trans hr.symm)
  have hx2 : x ∈ smark E y ((insert x A).erase z) :=
    smark_closed hC hl2'.1 (hC.tight hl2') hz'x_edge
      (pair_sub (mem_insert_of_mem hz'A1) (mem_insert_of_mem hxA1)) (by simp) hz'2 (by simp)
  have hxy : ({x, y} : Finset V) ∈ E := by
    obtain ⟨b, hbz', -, hbT, hb, -⟩ := partner hC hl2'.1 (hC.tight hl2') hx2 (a := z') hxz'
      (mem_insert_of_mem hz'A1)
    rcases mem_insert.mp (smark_subset hbT) with h | h
    · rw [← h]
      exact hb
    · exfalso
      obtain ⟨hbz, hbxA⟩ := mem_erase.mp h
      obtain ⟨r, -, -, -, -, hall⟩ := partner hC hl.1 (hC.tight hl) hxS (a := z) hxz
        (mem_insert_of_mem hzA)
      have hr : z' = r := (hall z' hxz' (mem_insert_of_mem hz'A)).resolve_left hz'z
      rcases hall b hb hbxA with h' | h'
      · exact hbz h'
      · exact hbz' (h'.trans hr.symm)
  -- Step 3: the other neighbour `y'` of `x` on the side `B`
  obtain ⟨y', hy'y, hy'x, hy'T, hxy', -⟩ := partner hC hlB.1 (hC.tight hlB) hxT (a := y) hxy
    (mem_insert_of_mem hyB)
  have hy'B : y' ∈ B := (mem_insert.mp (smark_subset hy'T)).resolve_left hy'x
  have hy'A : y' ∉ A := fun h => disjoint_left.mp hdis h hy'B
  have hy'z : y' ≠ z := fun h : y' = z => hzB (h ▸ hy'B)
  have hy'z' : y' ≠ z' := fun h : y' = z' => hz'B (h ▸ hy'B)
  have hy'x_edge : ({y', x} : Finset V) ∈ E := by
    rw [pair_comm]
    exact hxy'
  have hzy' : ({z, y'} : Finset V) ∈ E :=
    ret_cross hC hl hz hzl hzx hyB hyz hxy hy'B hxy'
  -- Step 4: move the hole back to `x`
  have hl3 : LowSplit E x ((insert y ((insert x A).erase z)).erase x) ((insert z B).erase y) :=
    hC.of_smark hl2'.1 (hC.tight hl2') hx2 hl.2
  have hl3' : LowSplit E x ((insert z B).erase y) ((insert y ((insert x A).erase z)).erase x) :=
    hl3.symm
  have hy'3 : y' ∈ smark E x ((insert z B).erase y) := by
    rcases hC.nbr hl3 hxy' hy'x with h | h
    · exfalso
      rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
      · exact hy'y h'
      · rcases mem_insert.mp (mem_erase.mp h').2 with h'' | h''
        · exact hy'x h''
        · exact hy'A h''
    · exact h.2
  have hyy' : ({y, y'} : Finset V) ∈ E := by
    obtain ⟨w, hwx, -, hwT, hw, -⟩ := partner hC hlB.1 (hC.tight hlB) hy'T (a := x) hy'x_edge
      (mem_insert_self _ _)
    have hwB : w ∈ B := (mem_insert.mp (smark_subset hwT)).resolve_left hwx
    by_cases hwy : w = y
    · rw [pair_comm, ← hwy]
      exact hw
    · exfalso
      obtain ⟨r, -, -, -, -, hall⟩ := partner hC hl3'.1 (hC.tight hl3') hy'3 (a := x) hy'x_edge
        (mem_insert_self _ _)
      have hzB2 : z ∈ (insert z B).erase y := mem_erase.mpr ⟨hyz_ne.symm, mem_insert_self _ _⟩
      have hr : z = r :=
        (hall z (by rwa [pair_comm]) (mem_insert_of_mem hzB2)).resolve_left hzx
      have hwB2 : w ∈ (insert z B).erase y := mem_erase.mpr ⟨hwy, mem_insert_of_mem hwB⟩
      rcases hall w hw (mem_insert_of_mem hwB2) with h | h
      · exact hwx h
      · have hwz : w = z := h.trans hr.symm
        exact hzB (hwz ▸ hwB)
  -- Step 5
  have hz'rem : Rem E 4 z' := rem_of_mem_smark hC hl.1 (hC.tight hl) hz'
  have hy'rem : Rem E 4 y' := rem_of_mem_smark hC hlB.1 (hC.tight hlB) hy'T
  have hclique : ({z', y'} : Finset V) ∈ E → ∃ Q : Finset V, Q.card = 5 ∧ OClique E Q ∧ ∀ u ∈ Q, Rem E 4 u := by
    intro hz'y'
    refine ⟨{x, z, z', y, y'}, ?_, ?_, ?_⟩
    · exact card_five hzx.symm hz'x.symm hyx.symm hy'x.symm hz'z.symm hyz_ne.symm hy'z.symm
        hyz'_ne.symm hy'z'.symm hy'y.symm
    · exact oclique_five hxz hxz' hxy hxy' hzz' (by rwa [pair_comm]) hzy'
        (by rwa [pair_comm]) hz'y' hyy'
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl
      · exact hl.low.1
      · exact hzl.1
      · exact hz'rem
      · exact hyl.1
      exact hy'rem
  rcases hdeg_of_mem_smark hC hl.1 (hC.tight hl) hz' with hz4 | hz5
  · exact Or.inl (hclique (ret_cross hC hl hz' ⟨hz'rem, hz4⟩ hz'x hyB hyz' hxy hy'B hxy'))
  rcases hdeg_of_mem_smark hC hlB.1 (hC.tight hlB) hy'T with hy4 | hy5
  · refine Or.inl (hclique ?_)
    have hl4 : LowSplit E y' ((insert x B).erase y') A :=
      hC.of_smark hlB.1 (hC.tight hlB) hy'T hy4
    have hl4' : LowSplit E y' A ((insert x B).erase y') := hl4.symm
    have hz4' : z ∈ smark E y' A := by
      rcases hC.nbr hl4 (by rwa [pair_comm]) hy'z.symm with h | h
      · exfalso
        rcases mem_insert.mp (mem_erase.mp h.1).2 with h' | h'
        · exact hzx h'
        · exact hzB h'
      · exact h.2
    have hz'4 : z' ∈ smark E y' A :=
      smark_closed hC hl4'.1 (hC.tight hl4') hzz'
        (pair_sub (mem_insert_of_mem hzA) (mem_insert_of_mem hz'A)) (by simp) hz4' (by simp)
    obtain ⟨a, b, hab, -, -, ha, hb, hea, heb, -⟩ := neighbors hC hl4'.1 (hC.tight hl4') hz'4
    by_cases hay : a = y'
    · rw [← hay]
      exact hea
    by_cases hby : b = y'
    · rw [← hby]
      exact heb
    exfalso
    have haA : a ∈ A := (mem_insert.mp (smark_subset ha)).resolve_left hay
    have hbA : b ∈ A := (mem_insert.mp (smark_subset hb)).resolve_left hby
    obtain ⟨r, -, -, -, -, hall⟩ := partner hC hl.1 (hC.tight hl) hz' (a := x) hz'x_edge
      (mem_insert_self _ _)
    have h1 := (hall a hea (mem_insert_of_mem haA)).resolve_left (fun h : a = x => hxA (h ▸ haA))
    have h2 := (hall b heb (mem_insert_of_mem hbA)).resolve_left (fun h : b = x => hxA (h ▸ hbA))
    exact hab (h1.trans h2.symm)
  · exact Or.inr ⟨x, z, y, z', y', hl.low, hzl, hyl, hz'rem, hz5, hy'rem, hy5, hy'z'.symm,
      hxz, hxy, by rwa [pair_comm], hxz', hzz', hyz', hxy', hzy', hyy'⟩

end BK9.Branch

end

/-! ## Branch.Five -/

section
/-! The five-colour theorem of nested-013 for finite edge families without multiplicities. The ordinary graph case supplies exactly the input to reverse-006. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

theorem Base.Good.no_minus {D : Base E} (q : D.Good X) (nk : ¬ HasK6 E) (ih : Ind E)
    (c : K5Minus (rest E X) a b t x y) : False := by
  obtain ⟨ra,rb,rt,rx,dx,ry,dy,ne,ab,at',bt,ax,bx,tx,ay,by',ty⟩ := c
  have edge (i j : V) (m : ({i,j} : Finset V) ∈ rest E X) : OAdj E i j :=
    ⟨ne_of_pair_mem q.four.wf m,(mem_inside.mp m).1⟩
  have l := edge _ _ ab
  have r := edge _ _ at'
  have s := edge _ _ bt
  apply Fork.impossible (E := E) (x := x) (y := y) (T := {a,b,t})
  refine ⟨D.M,nk,ih,card_eq_three.mpr ⟨a,b,t,l.1,r.1,s.1,rfl⟩,?_,?_,
    (q.eligible rx dx).2.1,(q.eligible ry dy).2.1,?_,?_,ne⟩
  · intro i m j n d
    simp only [mem_insert,mem_singleton] at m n
    rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl
    · exact False.elim (d rfl)
    · exact l.2
    · exact r.2
    · exact l.symm.2
    · exact False.elim (d rfl)
    · exact s.2
    · exact r.symm.2
    · exact s.symm.2
    exact False.elim (d rfl)
  · intro i m
    apply rem_lift q.ind
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact ra.1
    · exact rb.1
    exact rt.1
  · intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact edge _ _ ax
    · exact edge _ _ bx
    exact edge _ _ tx
  · intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact edge _ _ ay
    · exact edge _ _ by'
    exact edge _ _ ty

theorem step [Fintype V] (h : Hyp E) (ih : Ind E) : HasK6 E := by
  by_contra nk
  obtain ⟨X₀,h₀⟩ := exists_cl3 h
  let D : Base E := ⟨h,X₀,h₀⟩
  obtain ⟨p⟩ := D.plan
  obtain ⟨X,x,A,B,b⟩ := p.best
  have w := walk b.good.four (p.guide X) b b.opt b.deg
  rcases k5minus_of_retInput b.good.four w with ⟨Q,s,c,r⟩|⟨_,_,_,_,_,k⟩
  · exact no_five h nk ih s (fun u m v n l => (mem_inside.mp (c u m v n l)).1)
      (fun _ i => rem_lift b.good.ind (r _ i))
  exact b.good.no_minus nk ih k

theorem five : Five := by
  intro V _ _ E
  induction E using (measure fun I : Finset (Finset V) => (verts I).card).wf.induction with
  | h E ih =>
    intro h
    exact step h (fun F lt => ih F lt)

end BK9.Branch

end

/-! ## Reverse.Final -/

section
/-! # B reverse-006

A BK9 counterexample of *globally* minimum order contains a seven-clique.
The size comparison runs over all BK9 counterexamples, with no restriction
on the number of edges or any additional clique restrictions.
-/

namespace BK9.Reverse

/-- The five-colour premise of the density argument, proved by induction. -/
theorem nested : Nested := Branch.nested_of_five Branch.five

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- B reverse-006. Every minimum-order BK9 counterexample contains a K₇. -/
theorem minimum_seven (g : Minimum G) : ∃ Q, G.IsNClique 7 Q := by
  classical
  exact minimum_seven_of_nested nested g

theorem reduction : Reduction := fun _ _ _ _ _ g => minimum_seven g

/-- Expanded version with only graph-theoretic hypotheses. -/
theorem seven_of_minimum_order
    (degree : ∀ v, G.degree v ≤ 9) (free : G.CliqueFree 9) (bad : ¬ G.Colorable 8)
    (smaller : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W < Fintype.card V →
      (∀ w, H.degree w ≤ 9) → H.CliqueFree 9 → H.Colorable 8) :
    ∃ Q, G.IsNClique 7 Q := by
  refine minimum_seven ⟨⟨degree,free,bad⟩,?_⟩
  intro W _ _ H _ h
  exact le_of_not_gt (fun lt =>
    h.not_colorable (smaller W H lt h.degree_le h.cliqueFree))

/-- If BK9 fails there is a minimum counterexample containing a seven-clique. -/
theorem obstruction (h : ¬ Statement) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      Minimum H ∧ ∃ Q, H.IsNClique 7 Q := by
  obtain ⟨W,i,_,H,d,m⟩ := exists_mule h
  exact ⟨W,i,H,d,minimum_of_mule m,minimum_seven (minimum_of_mule m)⟩

/-- The remaining cases for a global minimum are clique numbers seven and eight. -/
theorem remaining : Statement ↔ Excludes 7 ∧ Excludes 8 := by
  constructor
  · intro h
    have no (k : ℕ) : Excludes k := by
      intro W _ _ H _ m
      exact False.elim (m.not_colorable (h W H m.degree_le m.cliqueFree))
    exact ⟨no 7,no 8⟩
  · exact fun ⟨a,b⟩ => finish reduction a b

end BK9.Reverse

end

/-! ## Pins -/

section
open Finset BK9.Hyper
namespace Moon

variable {V : Type} [DecidableEq V]

/-- The vertices of Q index disjoint rows. N i lists the contacts of row i. -/
structure Rows (Q : Finset V) (N : V → Finset V) : Prop where
  size : ∀ i ∈ Q, (N i).card ≤ 2
  sep : ∀ i ∈ Q, ∀ j ∈ Q, ∀ v ∈ N i, v ∈ N j → i = j

def Sol (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v, c v < k) ∧
    (∀ e ∈ E, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) ∧
    ∃ f : Fin k ↪ V, (∀ a, f a ∈ Q) ∧ ∀ a, ∀ v ∈ N (f a), c v ≠ a.val

def Drop (N : V → Finset V) (v : V) : V → Finset V := fun i => (N i).erase v
def Can (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (k : ℕ) (v : V) :=
  Sol (del E v) Q (Drop N v) k
def deg (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (v : V) :=
  hdeg E v + if v ∈ Q.biUnion N then 1 else 0

structure Bound (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) : Prop where
  rows : Rows Q N
  wf : WF E
  fail : ¬ Sol E Q N 5
  exists_can : ∃ v, Can E Q N 5 v
  degree : ∀ v, Can E Q N 5 v → deg E Q N v ≤ 6
  matching : ∀ v a b, Can E Q N 5 v → deg E Q N v = 6 →
    Can E Q N 5 a → deg E Q N a = 6 → Can E Q N 5 b → deg E Q N b = 6 →
    OAdj E v a → OAdj E v b → a = b

def LowRows (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (S : Finset V) :=
  ∀ i ∈ S, ∀ v ∈ N i, Can E Q N 5 v → deg E Q N v ≤ 5

/-- The three uses in eight-highs §§1–2, one-exception and disjoint-six. -/
def Inner : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (E : Finset (Finset V))
    (Q : Finset V) (N : V → Finset V), Bound E Q N →
    ((Q.card = 7 ∧ (∃ i ∈ Q, (N i).card ≤ 1) ∧ LowRows E Q N Q) ∨
     (Q.card = 8 ∧ LowRows E Q N Q) ∨
     (Q.card = 8 ∧ ∃ i ∈ Q, (N i).card ≤ 1 ∧ LowRows E Q N (Q.erase i))) →
    ∃ P : Finset V, P.card = 6 ∧ OClique E P
end Moon

end

/-! ## Outer.Reference -/

section
/-! A reference argument on exterior three-sides. The relation L includes
every eligible vacancy over that exterior, irrespective of row allocation. -/
open Finset Relation BK9 BK9.Reverse BK9.K6Free
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {L : Finset V → V → Prop} {A B C M R S T : Finset V} {x y z p : V}

def Step (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V → V → Prop)
    (A B : Finset V) : Prop :=
  ∃ y p, L A y ∧ Permitted G univ (markSet G A y) p ∧ B = (insert y A).erase p

structure Law (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V → V → Prop) : Prop where
  min : Minimum G
  out : ∀ {B y}, L B y → y ∉ B
  active : ∀ {B y}, L B y → Active G (markSet G B y)
  closed : ∀ {B y}, L B y → ∀ {q w}, q ∈ markSet G B y → w ∈ B →
    G.Adj q w → w ∈ markSet G B y
  next : ∀ {B y p}, L B y → p ∈ markSet G B y → L ((insert y B).erase p) p
  small : ∀ {B y}, L B y → ∀ K, G.IsNClique 6 K → ¬ markSet G B y ⊆ K

def Terminal (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V → V → Prop)
    (A : Finset V) : Prop := ∀ B, ReflTransGen (Step G L) A B → ReflTransGen (Step G L) B A

structure Track (G : SimpleGraph V) [DecidableRel G.Adj] (B S T : Finset V) : Prop where
  label : Label G T S
  sub : T ⊆ B
  closed : ∀ {q w}, q ∈ T → w ∈ B → G.Adj q w → w ∈ T

theorem Law.start (a : Law G L) (h : L B y) (d : Permitted G univ (markSet G B y) p) :
    Track G ((insert y B).erase p) (roof G (markSet G B y)) ((markSet G B y).erase p) := by
  refine ⟨⟨_,_,a.active h,d,rfl,rfl⟩, erase_subset_erase p markSet_subset, ?_⟩
  intro q w qT wB e
  obtain ⟨ne,hw⟩ := mem_erase.mp wB
  refine mem_erase.mpr ⟨ne,?_⟩
  rcases mem_insert.mp hw with rfl|hw
  · exact self_mem_markSet
  exact a.closed h (mem_erase.mp qT).2 hw e

theorem Law.visit (a : Law G L) (h : L B y) (tr : Track G B S T)
    (hit : ∃ x ∈ T, G.Adj y x) : T ⊆ markSet G B y := by
  obtain ⟨v,hv,e⟩ := hit
  have m : v ∈ markSet G B y := mem_insert_of_mem (mem_anchors.mpr ⟨tr.sub hv,e⟩)
  intro x hx
  by_cases eq : v = x
  · exact eq ▸ m
  exact a.closed h m (tr.sub hx) (tr.label.three.isClique hv hx eq)

theorem Law.follow (a : Law G L) (tr : Track G B S T) (path : ReflTransGen (Step G L) B C) :
    ∃ U D, Track G C U D ∧ U ⊆ S := by
  induction path with
  | refl => exact ⟨_,_,tr,Subset.rfl⟩
  | tail _ e ih =>
    obtain ⟨U,D,t,us⟩ := ih
    obtain ⟨y,p,hy,per,rfl⟩ := e
    by_cases hit : ∃ x ∈ D, G.Adj y x
    · exact ⟨_,_,a.start hy per,(t.label.limits a.min (a.active hy) (a.visit hy t hit)).trans us⟩
    have pD : p ∉ D := by
      intro hp
      rcases mem_insert.mp per.1 with eq|hp'
      · exact a.out hy (eq ▸ t.sub hp)
      exact hit ⟨p,hp,(mem_anchors.mp hp').2⟩
    refine ⟨U,D,⟨t.label,fun x hx => mem_erase.mpr ⟨by grind,mem_insert_of_mem (t.sub hx)⟩,?_⟩,us⟩
    intro q w hq hw hqw
    rcases mem_insert.mp (mem_erase.mp hw).2 with rfl|wb
    · exact (hit ⟨q,hq,hqw.symm⟩).elim
    exact t.closed hq wb hqw

theorem Law.atRef (a : Law G L) (t : Terminal G L R)
    (r : ReflTransGen (Step G L) R B) (h : L B y) :
    ∃ D, Track G R (roof G (markSet G B y)) D := by
  have act := a.active h
  obtain ⟨p,_,per⟩ := act.release3 a.min (Subset.refl _) (by rw [act.four.card_eq]; decide)
  have step : Step G L B ((insert y B).erase p) := ⟨y,p,h,per,rfl⟩
  obtain ⟨U,D,w,u⟩ := a.follow (a.start h per) (t _ (r.tail step))
  obtain ⟨U',D',w',u'⟩ := a.follow w r
  have hit : ∃ x ∈ D', G.Adj y x := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D'.card by rw [w'.label.three.card_eq]; decide)
    have ne : x ≠ y := by rintro rfl; exact a.out h (w'.sub hx)
    exact ⟨x,hx,(mem_roof.mp (u (u' (w'.label.sub hx))) y self_mem_markSet ne).symm⟩
  have eq := Subset.antisymm u ((w'.label.limits a.min act (a.visit h w' hit)).trans u')
  exact ⟨D,eq ▸ w⟩

theorem Law.release (a : Law G L) (h : L B y) (l : Label G T (roof G (markSet G B y))) :
    ∃ p ∈ T, Permitted G univ (markSet G B y) p := by
  have b := a.active h
  have i := card_le_card (union_subset l.sub b.inside)
  have k := card_union_add_card_inter T (markSet G B y)
  rw [l.three.card_eq,b.four.card_eq] at k
  by_cases m : 3 ≤ (T ∩ markSet G B y).card
  · obtain ⟨v,hv,w⟩ := b.release3 a.min inter_subset_right m
    exact ⟨v,(mem_inter.mp hv).1,w⟩
  by_cases n : (roof G (markSet G B y)).card = 5
  · obtain ⟨v,hv,w⟩ := b.release2 a.min inter_subset_right
      (by omega : 2 ≤ (T ∩ markSet G B y).card) n
    exact ⟨v,(mem_inter.mp hv).1,w⟩
  rcases l.large b (by omega) with ⟨K,kc,s⟩|s
  · exact (a.small h K kc s).elim
  exact b.release3 a.min s (by rw [l.three.card_eq])

def Paired (G : SimpleGraph V) (L : V → Prop) : Prop :=
  ∀ x y z, L x → L y → L z → G.Adj x y → G.Adj x z → y = z

theorem Law.paired (a : Law G L) (t : Terminal G L R)
    (r : ReflTransGen (Step G L) R B) (all : ∀ x, L B x → x ∈ R) :
    Paired G (L B) := by
  intro x y z hx hy hz xy xz
  have b := a.active hx
  obtain ⟨D,d⟩ := a.atRef t r hx
  have dx : x ∈ D := by
    by_contra no
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < D.card by rw [d.label.three.card_eq]; decide)
    exact no (d.closed hp (all x hx) (d.label.universal hp (b.inside self_mem_markSet)
      (by grind)).symm)
  have dy := d.closed dx (all y hy) xy
  have dz := d.closed dx (all z hz) xz
  let M := markSet G B x
  have ym : y ∉ M := by
    intro e
    exact a.out hy ((mem_insert.mp (markSet_subset e)).resolve_left xy.ne')
  have zm : z ∉ M := by
    intro e
    exact a.out hz ((mem_insert.mp (markSet_subset e)).resolve_left xz.ne')
  by_contra ne
  have k := b.four.insert (a := y) (fun v hv => mem_roof.mp (d.label.sub dy) v hv (by grind))
  refine a.small hx (insert z (insert y M)) ?_ ((subset_insert ..).trans (subset_insert ..))
  refine k.insert ?_
  intro v hv
  have zv : z ≠ v := by grind
  rcases mem_insert.mp hv with rfl|vm
  · exact (d.label.three.isClique dy dz ne).symm
  exact mem_roof.mp (d.label.sub dz) _ vm zv

theorem Law.keep (a : Law G L) (h : ∃ y, L B y) (r : ReflTransGen (Step G L) B C) :
    ∃ y, L C y := by
  induction r with
  | refl => exact h
  | tail _ e _ =>
    obtain ⟨y,p,hy,per,rfl⟩ := e
    exact ⟨p,a.next hy per.1⟩

theorem Law.terminal (a : Law G L) (h : ∃ y, L B y) :
    ∃ R, Terminal G L R ∧ ∃ y, L R y := by
  obtain ⟨R,r,t⟩ := exists_terminal (Step G L) B
  exact ⟨R,t,a.keep h r⟩

theorem Law.pass (a : Law G L) (t : Terminal G L R) (h : ∃ y, L R y) :
    ∃ B, Terminal G L B ∧ (∃ y, L B y) ∧ (∀ x, L B x → x ∈ R) ∧ Paired G (L B) := by
  classical
  let K := univ.filter (ReflTransGen (Step G L) R)
  obtain ⟨B,b,best⟩ := exists_min_image K (fun s => (s ∩ R).card)
    ⟨R,mem_filter.mpr ⟨mem_univ _,ReflTransGen.refl⟩⟩
  have r := (mem_filter.mp b).2
  have all : ∀ x, L B x → x ∈ R := by
    intro x hx
    by_contra n
    obtain ⟨D,d⟩ := a.atRef t r hx
    obtain ⟨p,hp,u⟩ := a.release hx d.label
    have st : Step G L B ((insert x B).erase p) := ⟨x,p,hx,u,rfl⟩
    have pr := d.sub hp
    have pb : p ∈ B := (mem_insert.mp (markSet_subset u.1)).resolve_left (by grind)
    have inc : (insert x B).erase p ∩ R ⊆ (B ∩ R).erase p := by
      intro v hv
      simp only [mem_inter,mem_erase,mem_insert] at *
      grind
    have le := (best _ (mem_filter.mpr ⟨mem_univ _,r.tail st⟩)).trans (card_le_card inc)
    exact (not_lt.mpr le) (card_erase_lt_of_mem (mem_inter.mpr ⟨pb,pr⟩))
  exact ⟨B,fun _ e => (t _ (r.trans e)).trans r,a.keep h r,all,a.paired t r all⟩

end Moon

end

/-! ## Outer.Sparse -/

section
open Finset BK9.Hyper
namespace Moon
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {i j : V}

omit [DecidableEq V] in
theorem Rows.mono {P : Finset V} (a : Rows Q N) (s : P ⊆ Q) :
    Rows P N := ⟨fun i h => a.size i (s h), fun i h j k => a.sep i (s h) j (s k)⟩

theorem Can.mono {P : Finset V} {k} {v : V} (c : Can E P N k v) (s : P ⊆ Q) :
    Can E Q N k v := by
  obtain ⟨f,b,d,t,h,e⟩ := c
  exact ⟨f,b,d,t,fun a => s (h a),e⟩

theorem solve_two {c : V → ℕ} (rows : Rows Q N) (sz : 5 ≤ Q.card)
    (u : i ∈ Q) (v : j ∈ Q) (ne : i ≠ j)
    (p : ((N i).image c).card ≤ 1) (q : ((N j).image c).card ≤ 1)
    (d : Disjoint ((N i).image c) ((N j).image c))
    (b : ∀ x, c x < 5) (e : ∀ t ∈ E, ∃ a ∈ t, ∃ b ∈ t, c a ≠ c b) :
    Sol E Q N 5 := by
  let f := fun a : Fin 5 => Q.filter fun l => a.val ∉ (N l).image c
  have hall : ∀ s : Finset (Fin 5), s.card ≤ (s.biUnion f).card := by
    intro s
    have use (l : V) (hl : l ∈ Q) (small : ((N l).image c).card < s.card) :
        l ∈ s.biUnion f := by
      rw [← card_image_of_injective _ Fin.val_injective] at small
      obtain ⟨x,h,n⟩ := exists_mem_notMem_of_card_lt_card small
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hl,n⟩⟩
    by_cases t : 3 ≤ s.card
    · have w : Q ⊆ s.biUnion f := fun l h =>
        use l h (lt_of_le_of_lt (card_image_le.trans (rows.size l h)) t)
      exact (show s.card ≤ 5 by simpa using card_le_univ s).trans (sz.trans (card_le_card w))
    by_cases t' : 2 ≤ s.card
    · exact le_trans (show s.card ≤ 2 by omega) (one_lt_card.mpr
        ⟨i,use i u (by omega),j,use j v (by omega),ne⟩)
    by_cases w : s.card = 0
    · omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
    have : (s.biUnion f).Nonempty := by
      by_cases m : a.val ∈ (N i).image c
      · exact ⟨j,mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨v,disjoint_left.mp d m⟩⟩⟩
      exact ⟨i,mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨u,m⟩⟩⟩
    have := card_pos.mpr this
    omega
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective f).mp hall
  exact ⟨c,b,e,⟨g,inj⟩,fun a => (mem_filter.mp (ok a)).1,
    fun a x hx eq => (mem_filter.mp (ok a)).2 (mem_image.mpr ⟨x,hx,eq⟩)⟩

theorem sparse_delete (rows : Rows Q N) (sz : 5 ≤ Q.card) (col : HCol E 5)
    (hi : i ∈ Q) (sm : (N i).card ≤ 1) : ∃ v, Can E Q N 5 v := by
  obtain ⟨c,b,e⟩ := col
  obtain ⟨j,hj,ji⟩ := exists_mem_ne (show 1 < Q.card by omega) i
  have take (v : V) (p : ((Drop N v i).image c).card ≤ 1)
      (q : ((Drop N v j).image c).card ≤ 1)
      (d : Disjoint ((Drop N v i).image c) ((Drop N v j).image c)) :
      ∃ v, Can E Q N 5 v := by
    have sub (l : V) : Drop N v l ⊆ N l := erase_subset _ _
    have dr : Rows Q (Drop N v) :=
      ⟨fun l h => (card_le_card (sub l)).trans (rows.size l h),
       fun l h m k x u w => rows.sep _ h _ k x (sub _ u) (sub _ w)⟩
    exact ⟨v,solve_two dr sz hi hj ji.symm p q d b (fun t ht => e t (mem_del.mp ht).1)⟩
  have p (v : V) : ((Drop N v i).image c).card ≤ 1 :=
    card_image_le.trans ((card_le_card (erase_subset _ _)).trans sm)
  by_cases small : ((N j).image c).card ≤ 1
  · obtain ⟨v,hv⟩ : ∃ v, (N i).erase v = ∅ := by
      by_cases eq : (N i).card = 0
      · exact ⟨i,by simp [card_eq_zero.mp eq]⟩
      obtain ⟨x,k⟩ := card_eq_one.mp (show (N i).card = 1 by omega)
      exact ⟨x,by simp [k]⟩
    exact take v (p v) ((card_le_card (image_mono c (erase_subset _ _))).trans small)
      (by simp [Drop,hv])
  have two := rows.size _ hj
  have inj : Set.InjOn c ↑(N j) := injOn_of_card_image_eq (by
    have l := card_image_le (s := N j) (f := c)
    omega)
  have choose (v : V) (hv : v ∈ N j) (good : ∀ x ∈ N i, ∀ y ∈ N j, c x = c y → y = v) :
      ∃ v, Can E Q N 5 v := by
    apply take v (p v) (card_image_le.trans (by unfold Drop; rw [card_erase_of_mem hv]; omega))
    rw [disjoint_left]
    intro z a h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    exact (mem_erase.mp hy).1 (good x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 eq.symm)
  by_cases k : ∃ x ∈ N i, ∃ y ∈ N j, c x = c y
  · obtain ⟨x,hx,y,hy,eq⟩ := k
    apply choose _ hy
    intro w hw z hz ew
    have := card_le_one.mp sm _ hw _ hx
    subst w
    exact inj hz hy (ew.symm.trans eq)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N j).card by
    have l := card_image_le (s := N j) (f := c)
    omega)
  exact choose y hy (fun x a z h b => (k ⟨x,a,z,h,b⟩).elim)

end Moon

end

/-! ## Outer.Finish -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.Hyper
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {L : Finset V → V → Prop} {B C Q E S : Finset V} {x y z p : V}

def ext (Q B : Finset V) := (Q ∪ B)ᶜ

def Full (G : SimpleGraph V) [DecidableRel G.Adj] (Q E : Finset V) :=
  Q.filter (fun i => degIn G E i = 2)

omit [Fintype V] in
theorem deg_sub {N : V → Finset V} {W : Finset (Finset V)} (s : S ⊆ Q) (v : V) :
    deg W S N v ≤ deg W Q N v := by
  unfold deg
  split_ifs with a b
  · exact le_rfl
  · obtain ⟨i,hi,h⟩ := mem_biUnion.mp a
    exact (b (mem_biUnion.mpr ⟨i,s hi,h⟩)).elim
  all_goals omega

structure Projection (G : SimpleGraph V) [DecidableRel G.Adj] (Q B : Finset V)
    (live : V → Prop) : Prop where
  rows : Rows Q (anchors G (ext Q B))
  col : ColOn G (ext Q B) 5
  many : 7 ≤ (Full G Q (ext Q B)).card
  fail : ¬ Sol (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) 5
  can : ∃ v, Can (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) 5 v
  bound : ∀ v, Can (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) 5 v →
    deg (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) v ≤ 6
  high : ∀ v, Can (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) 5 v →
    deg (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) v = 6 → live v

variable {l : V → Prop}

theorem Projection.restrict (a : Projection G Q B l) (m : Paired G l) (s : S ⊆ Q)
    (c : ∃ v, Can (edgeFam G (ext Q B)) S (anchors G (ext Q B)) 5 v) :
    Bound (edgeFam G (ext Q B)) S (anchors G (ext Q B)) := by
  have hi (v : V) (u : Can (edgeFam G (ext Q B)) S (anchors G (ext Q B)) 5 v)
      (d : deg (edgeFam G (ext Q B)) S (anchors G (ext Q B)) v = 6) : l v :=
    a.high v (u.mono s) (le_antisymm (a.bound v (u.mono s)) (d ▸ deg_sub s v))
  refine ⟨a.rows.mono s,wf_edgeFam _,?_,c,fun v u => (deg_sub s v).trans (a.bound v (u.mono s)),?_⟩
  · rintro ⟨f,b,h,g,u,k⟩
    exact a.fail ⟨f,b,h,g,fun x => s (u x),k⟩
  intro v x y hv dv hx dx hy dy vx vy
  exact m _ _ _ (hi _ hv dv) (hi _ hx dx) (hi _ hy dy)
    (oadj_edgeFam_iff.mp vx).2.2 (oadj_edgeFam_iff.mp vy).2.2

structure Setting (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Prop where
  min : Minimum G
  eight : G.IsNClique 8 Q
  no : ∀ K, G.IsNClique 6 K → Disjoint Q K → False

theorem Setting.contacts (a : Setting G Q) (hi : x ∈ Q) :
    degIn G Qᶜ x ≤ 2 := by
  have e := clique_deg a.eight hi
  have d := degIn_union (G := G) (v := x) (disjoint_compl_right (a := Q))
  have u := (degIn_le_degree (G := G) (Q ∪ Qᶜ) x).trans (a.min.degree_le x)
  omega

theorem Projection.protect (a : Projection G Q B l) (g : Setting G Q)
    (r : ∀ x, l x → x ∈ C) (s : S ⊆ Q) {D : Finset V}
    (d : D ⊆ Full G Q (ext Q C)) :
    LowRows (edgeFam G (ext Q B)) S (anchors G (ext Q B)) D := by
  intro i hi v hv cv
  apply Nat.le_of_lt_succ
  have u := cv.mono s
  by_contra! h
  have vc := r _ (a.high _ u (le_antisymm (a.bound _ u) (h.trans (deg_sub s v))))
  obtain ⟨q,n⟩ := mem_filter.mp (d hi)
  have le : ext Q C ⊆ Qᶜ := by simp [ext]
  have eq : anchors G (ext Q C) i = anchors G Qᶜ i :=
    eq_of_subset_of_card_le (filter_subset_filter _ le) ((g.contacts q).trans (ge_of_eq n))
  obtain ⟨mem,adj⟩ := mem_anchors.mp hv
  have hq : v ∈ Qᶜ := by simp [ext] at mem; simp [mem.1]
  have : v ∈ ext Q C := (mem_anchors.mp (eq.symm ▸ (show v ∈ anchors G Qᶜ i from
    mem_anchors.mpr ⟨hq,adj⟩))).1
  simp [ext,vc] at this

theorem Setting.ban (g : Setting G Q) (i : Inner)
    (h : Bound (edgeFam G (ext Q B)) S (anchors G (ext Q B)))
    (o : (S.card = 7 ∧ (∃ x ∈ S, (anchors G (ext Q B) x).card ≤ 1) ∧
            LowRows (edgeFam G (ext Q B)) S (anchors G (ext Q B)) S) ∨
         (S.card = 8 ∧ LowRows (edgeFam G (ext Q B)) S (anchors G (ext Q B)) S) ∨
         (S.card = 8 ∧ ∃ x ∈ S, (anchors G (ext Q B) x).card ≤ 1 ∧
            LowRows (edgeFam G (ext Q B)) S (anchors G (ext Q B)) (S.erase x))) : False := by
  obtain ⟨K,n,c⟩ := i _ _ _ _ h o
  obtain ⟨sub,k⟩ := isNClique_of_oclique_edgeFam n c
  refine g.no _ k (disjoint_left.mpr ?_)
  intro v vq vk
  have := sub vk
  simp [ext,vq] at this

theorem Setting.allFull (g : Setting G Q) (i : Inner)
    (a : Projection G Q B l) (m : Paired G l) (r : ∀ x, l x → x ∈ C)
    (sz : 7 ≤ (Full G Q (ext Q C)).card) : Q ⊆ Full G Q (ext Q B) := by
  let S := Full G Q (ext Q C)
  have sub : S ⊆ Q := filter_subset _ _
  have n := g.eight.card_eq
  have b := a.restrict m (Subset.refl _) a.can
  by_cases eq : Q ⊆ S
  · exact (g.ban i b (.inr (.inl ⟨n,a.protect g r (Subset.refl _) eq⟩))).elim
  obtain ⟨u,uq,us⟩ := not_subset.mp eq
  have ss : S ⊆ Q.erase u := fun v h => mem_erase.mpr ⟨by grind,sub h⟩
  have card : (Q.erase u).card = 7 := by rw [card_erase_of_mem uq,n]
  have e := eq_of_subset_of_card_le ss (by rw [card]; exact sz)
  have sc : S.card = 7 := e ▸ card
  intro x hx
  apply mem_filter.mpr
  refine ⟨hx,?_⟩
  have two : degIn G (ext Q B) x ≤ 2 := a.rows.size x hx
  by_contra h
  have sm : (anchors G (ext Q B) x).card ≤ 1 := by change degIn G (ext Q B) x ≤ 1; omega
  by_cases xs : x ∈ S
  · have del := sparse_delete (a.rows.mono sub) (by omega) (hcol_edgeFam_of_colOn (by decide) a.col) xs sm
    exact g.ban i (a.restrict m sub del) (.inl ⟨sc,⟨x,xs,sm⟩,a.protect g r sub (Subset.refl _)⟩)
  have xu : x = u := by grind
  subst x
  exact g.ban i b (.inr (.inr ⟨n,u,uq,sm,a.protect g r (Subset.refl _) (by rw [← e])⟩))

def Exterior : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset V), Setting G Q → ∃ L : Finset V → V → Prop, Law G L ∧
    (∃ B y, L B y) ∧ ∀ B, (∃ y, L B y) → Paired G (L B) → Projection G Q B (L B)

theorem disjoint_of_parts (outer : Exterior) (inner : Inner)
    (g : Minimum G) (h : G.IsNClique 8 Q) : ∃ K, G.IsNClique 6 K ∧ Disjoint Q K := by
  by_contra! no
  have a : Setting G Q := ⟨g,h,no⟩
  obtain ⟨L,w,⟨_,y,k⟩,proj⟩ := outer V G Q a
  obtain ⟨R,t,e⟩ := w.terminal ⟨y,k⟩
  obtain ⟨A,ta,ea,_,ma⟩ := w.pass t e
  obtain ⟨B,tb,eb,ab,mb⟩ := w.pass ta ea
  have full := a.allFull inner (proj _ eb mb) mb ab (proj _ ea ma).many
  obtain ⟨C,_,ec,bc,mc⟩ := w.pass tb eb
  have p := proj _ ec mc
  exact a.ban inner (p.restrict mc (Subset.refl _) p.can)
    (.inr (.inl ⟨h.card_eq,p.protect a bc (Subset.refl _) full⟩))
end Moon

end

/-! ## Outer.Core -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem crit_conn_off (u : Crit G k H) (c : CliqueOn G Q) : ConnOn G (H \ Q) := by
  classical
  intro x hx y hy
  by_contra no
  let A := (H \ Q).filter (Reach G (H \ Q) x)
  have xa : x ∈ A := mem_filter.mpr ⟨hx,.refl⟩
  have ya : y ∉ A := fun m => no (mem_filter.mp m).2
  let D := H ∩ Q
  have yh : y ∉ D := fun n => (mem_sdiff.mp hy).2 (mem_inter.mp n).2
  have ad : A ⊆ H \ Q := filter_subset _ _
  have dh : D ⊆ H := inter_subset_left
  have dq : D ⊆ Q := inter_subset_right
  have ax : x ∉ D := fun e => (mem_sdiff.mp hx).2 (dq e)
  have e : A ∪ D ⊆ H.erase y := by
    intro a ha
    rcases mem_union.mp ha with s|s
    · exact mem_erase.mpr ⟨by grind,(mem_sdiff.mp (ad s)).1⟩
    exact mem_erase.mpr ⟨by grind,dh s⟩
  obtain ⟨f,b,r⟩ := (u.2 y (mem_sdiff.mp hy).1).mono e
  obtain ⟨g,b',r'⟩ := u.2 x (mem_sdiff.mp hx).1
  have de : D ⊆ H.erase x := fun _ ha => mem_erase.mpr ⟨by grind,dh ha⟩
  let F : D → Fin k := fun i => ⟨f i,b i (mem_union_right _ i.property)⟩
  let P : D → Fin k := fun i => ⟨g i,b' i (de i.property)⟩
  have fi : Function.Injective F := by
    intro i j eq
    exact Subtype.ext (by
      by_contra ne
      exact r _ (mem_union_right _ i.property) _ (mem_union_right _ j.property)
        (c _ (dq i.property) _ (dq j.property) ne) (congrArg Fin.val eq))
  have pi' : Function.Injective P := by
    intro i j eq
    exact Subtype.ext (by
      by_contra ne
      exact r' _ (de i.property) _ (de j.property)
        (c _ (dq i.property) _ (dq j.property) ne) (congrArg Fin.val eq))
  obtain ⟨σ,agree⟩ := Equiv.Perm.exists_extending_pair F P fi pi'
  let d := fun v => if hv : v ∈ A then (σ ⟨f v,b v (mem_union_left _ hv)⟩).val else g v
  have same (v) (hv : v ∈ A ∪ D) : d v = (σ ⟨f v,b v hv⟩).val := by
    unfold d
    split
    · rfl
    next hn =>
      exact congrArg Fin.val (agree ⟨v,(mem_union.mp hv).resolve_left hn⟩).symm
  have off (v) (hv : v ∈ H) (n : v ∉ A) : v ∈ H.erase x := mem_erase.mpr ⟨by grind,hv⟩
  have inside (v w) (hv : v ∈ A) (hw : w ∈ H) (adj : G.Adj v w) : d v ≠ d w := by
    have m : w ∈ A ∪ D := by
      by_cases q : w ∈ Q
      · exact mem_union_right _ (mem_inter.mpr ⟨hw,q⟩)
      have m := mem_sdiff.mpr ⟨hw,q⟩
      exact mem_union_left _ (mem_filter.mpr ⟨m,((mem_filter.mp hv).2).tail ⟨adj,m⟩⟩)
    rw [same v (mem_union_left _ hv),same w m]
    exact fun eq => r v (mem_union_left _ hv) w m adj
      (congrArg Fin.val (σ.injective (Fin.ext eq)))
  refine u.1 ⟨d,fun v hv => ?_,fun v hv w hw a => ?_⟩
  · unfold d
    split
    · exact Fin.isLt _
    next hn => exact b' _ (off _ hv hn)
  by_cases va : v ∈ A
  · exact inside _ _ va hw a
  by_cases wa : w ∈ A
  · exact (inside _ _ wa hv a.symm).symm
  simpa [d,va,wa] using r' _ (off _ hv va) _ (off _ hw wa) a

omit [DecidableEq V] [Fintype V] in
theorem restrict_deg (s : B ⊆ A) (h : degIn G A v ≤ degIn G B v)
    (wA : w ∈ A) (a : G.Adj v w) : w ∈ B := by
  have eq : anchors G B v = anchors G A v :=
    eq_of_subset_of_card_le (filter_subset_filter _ s) h
  have u : w ∈ anchors G B v := by rw [eq]; exact mem_anchors.mpr ⟨wA,a⟩
  exact (mem_anchors.mp u).1

omit [Fintype V] in
theorem propagation (u : Crit G k H) (s : H ⊆ J) (c : CliqueOn G Q)
    (e : h ∈ H \ Q) (hc : ColOn G (J.erase h) k)
    (b : ∀ x ∈ J, x ∉ Q → ColOn G (J.erase x) k → degIn G J x ≤ k) :
    ∀ v ∈ H \ Q, ColOn G (J.erase v) k ∧ degIn G H v = k ∧ degIn G J v = k := by
  have no : ¬ ColOn G J k := fun a => u.1 (a.mono s)
  have reach (v : V) (r : Reach G (H \ Q) h v) : ColOn G (J.erase v) k := by
    induction r with
    | refl => exact hc
    | tail h1 h2 ih =>
      have m := mem_sdiff.mp (Reach.mem h1 e)
      exact colOn_erase_of_adj no ih (b _ (s m.1) m.2 ih) (s (mem_sdiff.mp h2.2).1) h2.1
  intro v hv
  have t := reach v (crit_conn_off u c _ e _ hv)
  obtain ⟨m,n⟩ := mem_sdiff.mp hv
  have h1 := b _ (s m) n t
  have h2 := u.le_degIn m
  have h3 := degIn_mono (G := G) s v
  exact ⟨t,by omega,by omega⟩

omit [DecidableEq V] in
theorem Setting.clique (g : Setting G Q) : CliqueOn G Q :=
  fun _ a _ b => g.eight.isClique a b

theorem Setting.separate (g : Setting G Q) (hv : v ∉ Q)
    (hx : x ∈ Q) (hy : y ∈ Q) (a : G.Adj v x) (b : G.Adj v y) : x = y :=
  card_le_one.mp (g.min.childMinimal.degIn_eight_le_one Q g.eight v hv)
    _ (mem_anchors.mpr ⟨hx,a⟩) _ (mem_anchors.mpr ⟨hy,b⟩)

theorem Setting.split_core (g : Setting G Q) (k3 : 3 ≤ k) (u : Crit G k H)
    (low : ∀ v ∈ H \ Q, degIn G H v = k) (vH : v ∈ H \ Q) (q : (H ∩ Q).card ≤ k) :
    (Disjoint H Q ∧ G.IsNClique (k+1) H) ∨
    ((H ∩ Q).card = k ∧ ∀ x ∈ H ∩ Q, 1 ≤ degIn G (H \ Q) x) := by
  have e : (H ∩ Q) ∪ (H \ Q) = H := by ext; simp
  have dec (x : V) : degIn G H x = degIn G (H ∩ Q) x + degIn G (H \ Q) x :=
    by simpa only [e] using degIn_union (G := G) (show Disjoint (H ∩ Q) (H \ Q) by simp [disjoint_left]; grind) x
  have t : CliqueOn G (H ∩ Q) := fun _ hx _ hy => g.clique _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2
  by_cases n : (H ∩ Q).card = k
  · refine .inr ⟨n,fun x hx => ?_⟩
    have := t.degIn_add_one hx
    have := dec x
    have := u.le_degIn (mem_inter.mp hx).1
    omega
  have c : G.IsNClique (k+1) H := u.clique_of_degIn_le k3 (by
    intro x hx
    by_cases hq : x ∈ Q
    · have := t.degIn_add_one (mem_inter.mpr ⟨hx,hq⟩)
      have := dec x
      have st : H \ Q ⊆ Qᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
      have := (degIn_mono st x).trans (g.contacts hq)
      omega
    exact (low _ (mem_sdiff.mpr ⟨hx,hq⟩)).le)
  refine .inl ⟨disjoint_left.mpr ?_,c⟩
  intro x hx xq
  have cs : H.erase x ⊆ Qᶜ := by
    intro y hy
    apply mem_compl.mpr
    intro yq
    obtain ⟨m,n⟩ := mem_sdiff.mp vH
    exact (mem_erase.mp hy).1 (g.separate n yq xq
      (c.isClique m (mem_erase.mp hy).2 (by grind)) (c.isClique m hx (by grind)))
  have le := (le_degIn_of_subset (G := G) cs (fun y hy =>
    c.isClique hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)).trans (g.contacts xq)
  rw [card_erase_of_mem hx,c.card_eq] at le
  omega

end Moon

end

/-! ## Outer.Ends -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

/-- Every end block, even one selected to avoid a particular contact, uses
two contacts of a single row. This also forces the small palette. -/
theorem Setting.endpoint (g : Setting G Q) (k3 : 3 ≤ k) (u : Crit G k H)
    (low : ∀ v ∈ H \ Q, degIn G H v = k)
    (size : (H ∩ Q).card = k) (r : x ∈ H \ Q) :
    k = 3 ∧ ∃ a ∈ H ∩ Q, degIn G (H \ Q) a = 2 ∧ ¬ G.Adj x a := by
  have conn := crit_conn_off u g.clique
  have split (v : V) :
      degIn G H v = degIn G (H \ Q) v + degIn G (H ∩ Q) v := by
    have e : (H \ Q) ∪ (H ∩ Q) = H := by ext; simp
    simpa only [e] using degIn_union (G := G)
      (show Disjoint (H \ Q) (H ∩ Q) by simp [disjoint_left]; grind) v
  have lb (v : V) (hv : v ∈ H \ Q) : k ≤ degIn G (H \ Q) v + 1 := by
    have one := (degIn_mono (inter_subset_right (s₁ := H)) v).trans
      (g.min.childMinimal.degIn_eight_le_one Q g.eight v (mem_sdiff.mp hv).2)
    have := split v
    have := low v hv
    omega
  have le : degIn G (H \ Q) x ≤ (H \ Q).card := card_le_card (filter_subset _ _)
  obtain ⟨B,b,t,out⟩ := exists_endBlock conn (by have := lb x r; omega) r
  have bh : B ⊆ H := t.subset.trans sdiff_subset
  have bq (z) (hz : z ∈ B) : z ∉ Q := (mem_sdiff.mp (t.subset hz)).2
  obtain ⟨f,bnd,proper⟩ := (u.2 b (bh t.mem)).mono (show H \ B ⊆ H.erase b by
    intro v hv
    exact mem_erase.mpr ⟨by have := t.mem; grind,(mem_sdiff.mp hv).1⟩)
  let P := fun _ : V => range k
  have fail : ¬ ListCol G B (left G H B P f) := by
    intro h
    obtain ⟨c,sz,pr⟩ := glue (L := P) (fun z hz => mem_range.mpr (bnd z hz)) proper h
    exact u.1 ⟨c,fun z hz => mem_range.mp (sz z hz),pr⟩
  obtain ⟨F,uniform⟩ := lists_equal t.twoConn ⟨b,t.mem⟩
    (L := left G H B P f) (fun z hz => card_left bh f (by
      rw [low z (t.subset hz)]; simp [P])) fail
  obtain ⟨v,hv,ne⟩ := exists_mem_ne (show 1 < B.card from t.two_le) b
  have lo := lb v (t.subset hv)
  rw [t.degIn_eq hv ne,(uniform v hv).2] at lo
  have ga := lowGallai G k H u
  have sub : B ⊆ lowPart G k H := fun a ha => mem_filter.mpr ⟨bh ha,low _ (t.subset ha)⟩
  have bc : k ≤ B.card ∧ F.card < k := by
    rcases ga B sub t.twoConn with cl|cy
    · have n := cl.degIn_add_one hv
      rw [(uniform v hv).2] at n
      have hi := degIn_mono (G := G) bh v
      rw [low _ (t.subset hv),(uniform v hv).2] at hi
      refine ⟨by omega,?_⟩
      by_contra! bad
      have kb : G.IsNClique (k+1) B := ⟨fun _ h _ j => cl _ h _ j, by omega⟩
      have be : (H ∩ Q).Nonempty := card_pos.mp (by omega)
      obtain ⟨q,hq⟩ := be
      have co := (u.2 q (mem_inter.mp hq).1).mono (show B ⊆ H.erase q by
        intro z hz
        exact mem_erase.mpr ⟨fun eq => bq _ hz (eq.symm ▸ (mem_inter.mp hq).2),bh hz⟩)
      obtain ⟨c,bnd,pr⟩ := co
      have inje : Set.InjOn c ↑B := fun z hz w hw e => by
        by_contra ne
        exact pr _ hz _ hw (cl _ hz _ hw ne) e
      have le := card_le_card (show B.image c ⊆ range k from image_subset_iff.mpr
        (fun z hz => mem_range.mpr (bnd _ hz)))
      rw [card_image_of_injOn inje,card_range] at le
      omega
    · have := cy.2.2.2 v hv
      rw [(uniform _ hv).2] at this
      have := cy.2.1
      omega
  obtain ⟨i,ik,iF⟩ := exists_mem_notMem_of_card_lt_card
    (show F.card < (range k).card by rw [card_range]; exact bc.2)
  have contact (z : V) (hz : z ∈ B.erase b) :
      ∃ a ∈ H ∩ Q, G.Adj z a ∧ f a = i := by
    obtain ⟨n,hz⟩ := mem_erase.mp hz
    have ni : i ∉ left G H B P f z := by rw [(uniform z hz).1]; exact iF
    have m : i ∈ (anchors G (H \ B) z).image f := by
      by_contra e
      exact ni (mem_sdiff.mpr ⟨ik,e⟩)
    obtain ⟨a,ha,e⟩ := mem_image.mp m
    obtain ⟨aa,adj⟩ := mem_anchors.mp ha
    obtain ⟨ah,ab⟩ := mem_sdiff.mp aa
    exact ⟨a,mem_inter.mpr ⟨ah,by
      by_contra aq
      exact ab (t.closed z hz n a (mem_sdiff.mpr ⟨ah,aq⟩) adj)⟩,adj,e⟩
  obtain ⟨a,ha,_,ea⟩ := contact v (mem_erase.mpr ⟨ne,hv⟩)
  have away (q : V) (hq : q ∈ H ∩ Q) : q ∈ H \ B := mem_sdiff.mpr
    ⟨(mem_inter.mp hq).1,fun h => bq _ h (mem_inter.mp hq).2⟩
  have inc : B.erase b ⊆ anchors G (H \ Q) a := by
    intro z hz
    obtain ⟨q,hq,adj,eq⟩ := contact z hz
    have same : q = a := by
      by_contra dif
      exact proper q (away _ hq) a (away _ ha)
        (g.clique _ (mem_inter.mp hq).2 _ (mem_inter.mp ha).2 dif) (eq.trans ea.symm)
    exact mem_anchors.mpr ⟨t.subset (mem_erase.mp hz).2, same ▸ adj.symm⟩
  have l : (B.erase b).card ≤ degIn G (H \ Q) a := card_le_card inc
  have le := (degIn_mono (show H \ Q ⊆ Qᶜ from fun _ hz => mem_compl.mpr (mem_sdiff.mp hz).2) a).trans
    (g.contacts (mem_inter.mp ha).2)
  have k' := card_erase_of_mem t.mem
  refine ⟨by omega,a,ha,by omega,fun e => ?_⟩
  have eq := eq_of_subset_of_card_le inc (show degIn G (H \ Q) a ≤ (B.erase b).card by omega)
  have m : x ∈ B.erase b := by rw [eq]; exact mem_anchors.mpr ⟨r,e.symm⟩
  exact (mem_erase.mp m).1 (out (mem_erase.mp m).2)

theorem Setting.ends (g : Setting G Q) (k3 : 3 ≤ k) (u : Crit G k H)
    (low : ∀ v ∈ H \ Q, degIn G H v = k)
    (size : (H ∩ Q).card = k) (r : x ∈ H \ Q) :
    k = 3 ∧ ∃ a ∈ H ∩ Q, ∃ b ∈ H ∩ Q, a ≠ b ∧
      degIn G (H \ Q) a = 2 ∧ degIn G (H \ Q) b = 2 := by
  obtain ⟨three,a,ha,da,_⟩ := g.endpoint k3 u low size r
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (anchors G (H \ Q) a).card by
    change 0 < degIn G (H \ Q) a; omega)
  obtain ⟨_,b,hb,db,nb⟩ := g.endpoint k3 u low size (mem_anchors.mp hy).1
  exact ⟨three,a,ha,b,hb,fun e => nb (e ▸ (mem_anchors.mp hy).2.symm),da,db⟩
end Moon

end

/-! ## Outer.State -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

structure Opt (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    (h : V) (A R : Finset V) : Prop where
  f : Feasible G univ h A R
  off : h ∉ Q
  best : ∀ h' A' R', Feasible G univ h' A' R' → h' ∉ Q → cost G A R ≤ cost G A' R'

theorem Setting.initial (g : Setting G Q) : ∃ h A R, Opt G Q h A R := by
  classical
  have ne : ¬ univ ⊆ Q := by
    intro s
    exact g.min.crit.1 (colOn_of_card_le ((card_le_card s).trans g.eight.card_eq.le))
  obtain ⟨h,m,n⟩ := not_subset.mp ne
  obtain ⟨A,R,f⟩ := colOn_split (a := 5) (r := 3) (g.min.crit.2 h m)
  let U := univ.filter (fun p : V × Finset V × Finset V =>
    Feasible G univ p.1 p.2.1 p.2.2 ∧ p.1 ∉ Q)
  have h0 : (h,A,R) ∈ U := mem_filter.mpr ⟨mem_univ _,⟨m,f⟩,n⟩
  obtain ⟨p,hp,mn⟩ := exists_min_image U (fun p => cost G p.2.1 p.2.2) ⟨_,h0⟩
  exact ⟨_,_,_,((mem_filter.mp hp).2).1,((mem_filter.mp hp).2).2,
    fun z a r f nh => mn (z,a,r) (mem_filter.mpr ⟨mem_univ _,f,nh⟩)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem clique_bound (q : CliqueOn G Q) (c : ColOn G A k) : (A ∩ Q).card ≤ k := by
  obtain ⟨f,a,b⟩ := c
  have sub : (A ∩ Q).image f ⊆ range k := image_subset_iff.mpr
    (fun v hv => mem_range.mpr (a _ (mem_inter.mp hv).1))
  have inj : Set.InjOn f ↑(A ∩ Q) := by
    intro x hx y hy e
    obtain ⟨p,r⟩ := mem_inter.mp hx
    obtain ⟨s,t⟩ := mem_inter.mp hy
    exact by_contra fun ne => b _ p _ s (q _ r _ t ne) e
  simpa only [card_range,card_image_of_injOn inj] using card_le_card sub

theorem Opt.sizes (o : Opt G Q h A R) (g : Setting G Q) :
    (A ∩ Q).card = 5 ∧ (R ∩ Q).card = 3 := by
  have i := clique_bound g.clique o.f.2.2.2.1
  have j := clique_bound g.clique o.f.2.2.2.2
  have s : Q ⊆ (A ∩ Q) ∪ (R ∩ Q) := by
    intro x hx
    have ne : x ≠ h := by rintro rfl; exact o.off hx
    have m : x ∈ A ∪ R := by rw [o.f.2.1]; simp [ne]
    simp at m ⊢
    grind
  have l := (card_le_card s).trans (card_union_le _ _)
  rw [g.eight.card_eq] at l
  omega

theorem Opt.left (o : Opt G Q h A R) (hv : v ∈ insert h A) (vn : v ∉ Q)
    (c : ColOn G ((insert h A).erase v) 5) :
    degIn G (insert h A) v ≤ degIn G A h := by
  have := o.best _ _ _ (o.f.move_left hv c) vn
  rw [cost_move_left o.f hv] at this
  omega

theorem Opt.right (o : Opt G Q h A R) (hv : v ∈ insert h R) (vn : v ∉ Q)
    (c : ColOn G ((insert h R).erase v) 3) :
    degIn G (insert h R) v ≤ degIn G R h := by
  have := o.best _ _ _ (o.f.move_right hv c) vn
  rw [cost_move_right o.f hv] at this
  omega

theorem Opt.moveR (o : Opt G Q h A R) (hv : v ∈ insert h R) (vn : v ∉ Q)
    (c : ColOn G ((insert h R).erase v) 3) (eq : degIn G (insert h R) v = degIn G R h) :
    Opt G Q v A ((insert h R).erase v) := by
  refine ⟨o.f.move_right hv c,vn,fun z X Y f n => ?_⟩
  rw [cost_move_right o.f hv,eq,add_sub_cancel_right]
  exact o.best z X Y f n

theorem Opt.left_six (o : Opt G Q h A R) (g : Setting G Q) : degIn G A h = 6 := by
  have l := o.f.five_le g.min.crit
  have r := o.f.three_le g.min.crit
  have sum := o.f.degIn_add_le.trans (g.min.degree_le h)
  by_contra ne
  have a : degIn G A h = 5 := by omega
  obtain ⟨H,s,u⟩ := exists_crit _ (o.f.not_colOn_left g.min.crit)
  have m : h ∈ H := by
    by_contra no
    exact u.1 (o.f.2.2.2.1.mono fun z hz => (mem_insert.mp (s hz)).resolve_left (by grind))
  have e := mem_sdiff.mpr ⟨m,o.off⟩
  have p := propagation u s g.clique e
    (by rw [erase_insert o.f.notMem_left]; exact o.f.2.2.2.1)
    (fun v hv vn c => (o.left hv vn c).trans a.le)
  have lo := fun v hv => (p v hv).2.1
  have le : H ∩ Q ⊆ A ∩ Q := by
    intro v hv
    obtain ⟨vh,vq⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(mem_insert.mp (s vh)).resolve_left (by have := o.off; grind),vq⟩
  rcases g.split_core (by decide) u lo e ((card_le_card le).trans (o.sizes g).1.le) with
    ⟨d,k⟩ | ⟨sz,_⟩
  · exact g.no H k d.symm
  have := (g.ends (by decide) u lo sz e).1
  contradiction

theorem Opt.right_three (o : Opt G Q h A R) (g : Setting G Q) : degIn G R h = 3 := by
  have := o.left_six g
  have := o.f.three_le g.min.crit
  have := o.f.degIn_add_le.trans (g.min.degree_le h)
  omega

omit [Fintype V] in
theorem add_vertex (c : ColOn G A k) (lt : degIn G A x < k) : ColOn G (insert x A) k :=
  colOn_of_degIn_lt (v := x) (c.mono (by intro v h; simp at h; grind)) (by rw [degIn_insert_self]; exact lt)

omit [Fintype V] in
theorem deg_union_le (X Y : Finset V) (x : V) :
    degIn G (X ∪ Y) x ≤ degIn G X x + Y.card := by
  have s : anchors G (X ∪ Y) x ⊆ anchors G X x ∪ Y := by
    intro v hv
    simp only [mem_anchors,mem_union] at *
    grind
  exact (card_le_card s).trans (card_union_le _ _)

omit [Fintype V] in
theorem degree_step (X : Finset V) (x y : V) :
    degIn G (insert y X) x ≤ degIn G X x + 1 := by
  simpa [union_comm] using (deg_union_le (G := G) X {y} x)

omit [Fintype V] in
theorem degree_parts (X Q : Finset V) (x : V) :
    degIn G X x = degIn G (X ∩ Q) x + degIn G (X \ Q) x := by
  have h : Disjoint (X ∩ Q) (X \ Q) := by simp [disjoint_left]; grind
  simpa using degIn_union (G := G) h x

theorem Setting.row_deg (g : Setting G Q) (xh : x ∈ A ∩ Q) :
    degIn G A x + 1 = (A ∩ Q).card + degIn G (A \ Q) x := by
  have c : CliqueOn G (A ∩ Q) := fun _ h _ j => g.clique _ (mem_inter.mp h).2 _ (mem_inter.mp j).2
  rw [degree_parts A Q]
  have := c.degIn_add_one xh
  omega

theorem Setting.row_enter (g : Setting G Q) (xq : x ∈ Q) (xn : x ∉ A) :
    degIn G A x = (A ∩ Q).card + degIn G (A \ Q) x := by
  have e : anchors G (A ∩ Q) x = A ∩ Q := by
    ext y
    simp only [mem_anchors]
    exact and_iff_left_of_imp (fun h => g.clique x xq _ (mem_inter.mp h).2 (by grind))
  rw [degree_parts A Q,degIn,e]
end Moon

end

/-! ## Outer.Swap -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

omit [Fintype V] in
theorem recolor {c : V → ℕ} (b : ∀ x ∈ A, c x < k)
    (d : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → c x ≠ c y)
    (m : x ∈ A) (free : ∀ v ∈ A, G.Adj y v → c v = c x → v = x) :
    ColOn G (insert y (A.erase x)) k := by
  have s : (insert y (A.erase x)).erase y ⊆ A.erase x := by intro w hw; simp at hw; grind
  refine colOn_of_free (v := y) (c := c) (fun z hz => b z (mem_erase.mp (s hz)).2)
    (fun z hz t ht => d _ (mem_erase.mp (s hz)).2 _ (mem_erase.mp (s ht)).2) (b x m) ?_
  intro v hv e
  obtain ⟨vm,a⟩ := mem_anchors.mp hv
  have he := mem_erase.mp ((mem_insert.mp vm).resolve_left a.ne')
  exact he.1 (free _ he.2 a e)

theorem Setting.edgeChange (g : Setting G Q) (m : x ∈ A ∩ Q) (q : y ∈ Q) (n : y ∉ A) :
    e2 G (insert y (A.erase x)) + 2 * degIn G (A \ Q) x =
      e2 G A + 2 * degIn G (A \ Q) y := by
  obtain ⟨xa,xq⟩ := mem_inter.mp m
  rw [e2_insert (show y ∉ A.erase x by simp [n]), g.row_enter q (by simp [n])]
  have m1 : A.erase x ∩ Q = (A ∩ Q).erase x := by ext; simp
  have m2 : A.erase x \ Q = A \ Q := by ext; simp; grind
  rw [m1,m2,card_erase_of_mem m]
  have := g.row_deg m
  have := e2_erase (G := G) xa
  have := card_pos.mpr ⟨x,m⟩
  omega

theorem Setting.trade (g : Setting G Q) {n : ℕ} (d : Disjoint A R)
    (ca : ColOn G A k) (cr : ColOn G R n) (yq : y ∈ R ∩ Q)
    (b : degIn G (A \ Q) y ≤ 1)
    (p : x ∈ A ∩ Q) (q : z ∈ A ∩ Q) (ne : x ≠ z)
    (ok : ∀ w, w = x ∨ w = z → degIn G (A \ Q) w = 2 ∧ degIn G (R \ Q) w = 0) :
    ∃ A' R', A' ∪ R' = A ∪ R ∧ Disjoint A' R' ∧ ColOn G A' k ∧ ColOn G R' n ∧
      A'.card = A.card ∧ R'.card = R.card ∧ e2 G A' + e2 G R' < e2 G A + e2 G R := by
  obtain ⟨f,hf,cf⟩ := ca
  obtain ⟨yr,ys⟩ := mem_inter.mp yq
  have good : ∃ w, (w = x ∨ w = z) ∧ ∀ v ∈ A \ Q, G.Adj y v → f v ≠ f w := by
    by_contra! no
    obtain ⟨v,hv,e,i⟩ := no x (.inl rfl)
    obtain ⟨u,hu,t,j⟩ := no z (.inr rfl)
    have eq := card_le_one.mp b v (mem_anchors.mpr ⟨hv,e⟩) u (mem_anchors.mpr ⟨hu,t⟩)
    have a := mem_inter.mp p
    have l := mem_inter.mp q
    exact cf x a.1 z l.1 (g.clique x a.2 z l.2 ne) (by grind)
  obtain ⟨w,hw,free⟩ := good
  obtain ⟨da,dr⟩ := ok _ hw
  have m : w ∈ A ∩ Q := by grind
  obtain ⟨wa,wq⟩ := mem_inter.mp m
  have ya := disjoint_left.mp d.symm yr
  have wr := disjoint_left.mp d wa
  have a1 := g.edgeChange m ys ya
  have a2 := g.edgeChange yq wq wr
  refine ⟨insert y (A.erase w),insert w (R.erase y),?_,?_,recolor hf cf wa ?_,?_,?_,?_,by omega⟩
  · ext; simp; grind
  · simp only [disjoint_left,mem_insert,mem_erase]
    have dis := disjoint_left.mp d
    grind
  · intro v hv a e
    by_cases vq : v ∈ Q
    · by_contra n
      exact cf _ hv _ wa (g.clique _ vq _ wq n) e
    exact (free v (mem_sdiff.mpr ⟨hv,vq⟩) a e).elim
  · obtain ⟨b,hb,cb⟩ := cr
    refine recolor hb cb yr ?_
    intro v hv a e
    by_cases vq : v ∈ Q
    · by_contra n
      exact cb _ hv _ yr (g.clique _ vq _ ys n) e
    have : 0 < degIn G (R \ Q) w :=
      card_pos.mpr ⟨v,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hv,vq⟩,a⟩⟩
    omega
  · rw [card_insert_of_notMem (by simp [ya]),card_erase_of_mem wa]
    have := card_pos.mpr ⟨_,wa⟩
    omega
  · rw [card_insert_of_notMem (by simp [wr]),card_erase_of_mem yr]
    have := card_pos.mpr ⟨_,yr⟩
    omega

theorem Setting.full_zero (g : Setting G Q) (yq : y ∈ Q)
    (s : L ⊆ Qᶜ) (d : degIn G L y = 2) (t : Disjoint L A) : degIn G (A \ Q) y = 0 := by
  have e {w : V} := restrict_deg (w := w) (G := G) (v := y) s ((g.contacts yq).trans d.ge)
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨w,hw⟩ := card_pos.mp h
  obtain ⟨m,a⟩ := mem_anchors.mp hw
  exact disjoint_left.mp t (e (mem_compl.mpr (mem_sdiff.mp m).2) a) (mem_sdiff.mp m).1

theorem Setting.hit_bound (g : Setting G Q) (s : L ⊆ Qᶜ) (d : Disjoint L A)
    (yq : y ∈ Q) (m : v ∈ L) (ad : G.Adj v y) : degIn G (A \ Q) y ≤ 1 := by
  have le := (degIn_mono (G := G) (show A \ Q ⊆ Qᶜ from fun _ h =>
    mem_compl.mpr (mem_sdiff.mp h).2) y).trans (g.contacts yq)
  by_contra! n
  have := g.full_zero yq (show A \ Q ⊆ Qᶜ from fun _ h =>
    mem_compl.mpr (mem_sdiff.mp h).2) (by omega) (A := L)
    (disjoint_left.mpr fun _ h => disjoint_left.mp d.symm (mem_sdiff.mp h).1)
  have p : 0 < degIn G (L \ Q) y :=
    card_pos.mpr ⟨v,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨m,mem_compl.mp (s m)⟩,ad.symm⟩⟩
  omega

end Moon

end
