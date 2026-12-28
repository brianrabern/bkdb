import TriMaskRoom

/-! Relate the checked masks to the forbidden colors at an actual low edge. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

open Masks

def mask4 (S : Finset ℕ) :=
  (if 0 ∈ S then unitMask 0 else 0) ||| (if 1 ∈ S then unitMask 1 else 0) |||
  (if 2 ∈ S then unitMask 2 else 0) ||| (if 3 ∈ S then unitMask 3 else 0)

theorem bitUnit (m n : ℕ) : (unitMask m).testBit n = true ↔ m = n := by
  rw [unitMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]

theorem bitIf (m n : ℕ) (p : Prop) [Decidable p] :
    (if p then unitMask m else 0).testBit n = true ↔ p ∧ m = n := by
  split <;> simp_all [bitUnit]

theorem bitMask {S : Finset ℕ} (sub : S ⊆ range 4) (i : ℕ) :
    (mask4 S).testBit i = true ↔ i ∈ S := by
  simp only [mask4,Nat.testBit_or,Bool.or_eq_true,bitIf]
  constructor
  · rintro (((⟨h,rfl⟩|⟨h,rfl⟩)|⟨h,rfl⟩)|⟨h,rfl⟩) <;> exact h
  intro h
  have := mem_range.mp (sub h)
  interval_cases i <;> simp [h]

theorem maskSmall (S : Finset ℕ) : mask4 S < 16 := by
  unfold mask4
  split_ifs <;> decide

structure Board (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    (a b c : V) (f : V → ℕ) : Prop where
  tri : Triple G Q
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  eq : Q = {a,b,c}
  old : Paint G f

noncomputable def line4 (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    (a b c : V) (f : V → ℕ) (x : V) : Line :=
  ⟨decide (G.Adj x a),decide (G.Adj x b),decide (G.Adj x c),
    mask4 ((anchors G (highs G \ Q) x).image f)⟩

def turn4 (Q : Finset V) (a b : V) (f : V → ℕ) (p : Paint3) :=
  switch Q f (fun x => if x = a then p.1 else if x = b then p.2.1 else p.2.2)

variable (M : Board G Q a b c f) {p : Paint3}
include M

theorem Board.paint (t : shape4 p) : Paint G (turn4 Q a b f p) := by
  obtain ⟨l,m,n,r,s,u⟩ := t
  have inside (x) (i : x ∈ Q) :
      turn4 Q a b f p x = if x = a then p.1 else if x = b then p.2.1 else p.2.2 :=
    ite_eq_left i
  have off (x) (i : x ∉ Q) : turn4 Q a b f p x = f x := ite_eq_right i
  constructor
  · intro x i
    by_cases q : x ∈ Q
    · rw [inside x q]; split_ifs <;> assumption
    rw [off x q]; exact M.old.1 _ i
  intro x i y j e
  have iff : x ∈ Q ↔ y ∈ Q :=
    ⟨fun k => M.tri.closed _ k _ (mem_filter.mp j).2 e,
     fun k => M.tri.closed _ k _ (mem_filter.mp i).2 e.symm⟩
  by_cases q : x ∈ Q
  · have h := iff.mp q
    rw [inside x q,inside y h]
    have := e.ne
    simp only [M.eq,mem_insert,mem_singleton] at q h
    split_ifs <;> grind
  rw [off x q,off y (mt iff.mpr q)]
  exact M.old.2 _ i _ j e

theorem Board.encode (t : shape4 p) (x : V)
    (inj : Set.InjOn (turn4 Q a b f p) ↑(anchors G (highs G) x)) :
    row (line4 G Q a b c f x) p =
      mask4 ((anchors G (highs G) x).image (turn4 Q a b f p)) := by
  let L := line4 G Q a b c f x
  let s := (if L.l then unitMask p.1 else 0) ||| (if L.m then unitMask p.2.1 else 0) |||
    (if L.r then unitMask p.2.2 else 0)
  let g := turn4 Q a b f p
  have u (i) : s.testBit i = true ↔ ∃ z ∈ Q, G.Adj x z ∧ g z = i := by
    simp only [s,L,line4,Nat.testBit_or,Bool.or_eq_true,bitIf,decide_eq_true_eq]
    simp [M.eq,g,turn4,switch,M.ab.symm,M.ac.symm,M.bc.symm,or_assoc]
  have v (i) : L.rest.testBit i = true ↔ ∃ z ∈ highs G, z ∉ Q ∧ G.Adj x z ∧ g z = i := by
    have sub : (anchors G (highs G \ Q) x).image f ⊆ range 4 := image_subset_iff.mpr
      fun z h => mem_range.mpr (M.old.1 _ (mem_sdiff.mp (mem_anchors.mp h).1).1)
    dsimp only [L,line4]
    rw [bitMask sub,mem_image]
    exact ⟨fun ⟨z,h,e⟩ => ⟨z,(mem_sdiff.mp (mem_anchors.mp h).1).1,
      (mem_sdiff.mp (mem_anchors.mp h).1).2,(mem_anchors.mp h).2,
      (ite_eq_right (mem_sdiff.mp (mem_anchors.mp h).1).2).trans e⟩,
      fun ⟨z,l,h,k,e⟩ => ⟨z,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨l,h⟩,k⟩,
        by simpa [g,turn4,switch,h] using e⟩⟩
  have sep : L.rest &&& s = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff]
    by_contra! h
    obtain ⟨z,l,d,k,e⟩ := (v i).mp (by simpa using h.1)
    obtain ⟨w,j,r,b⟩ := (u i).mp (by simpa using h.2)
    have eq := inj (mem_anchors.mpr ⟨l,k⟩) (mem_anchors.mpr ⟨highSub M.tri j,r⟩) (e.trans b.symm)
    exact d (eq.symm ▸ j)
  change (if L.rest &&& s == 0 then L.rest ||| s else 0) = _
  rw [sep,ite_eq_left (by decide)]
  have sub : (anchors G (highs G) x).image g ⊆ range 4 :=
    image_subset_iff.mpr fun z h => mem_range.mpr ((M.paint t).1 _ (mem_anchors.mp h).1)
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or,Bool.or_eq_true,u,v,bitMask sub,mem_image]
  constructor
  · rintro (⟨z,l,_,k,e⟩|⟨z,l,k,e⟩)
    · exact ⟨z,mem_anchors.mpr ⟨l,k⟩,e⟩
    exact ⟨z,mem_anchors.mpr ⟨highSub M.tri l,k⟩,e⟩
  rintro ⟨z,l,e⟩
  by_cases d : z ∈ Q
  · exact .inr ⟨z,d,(mem_anchors.mp l).2,e⟩
  exact .inl ⟨z,(mem_anchors.mp l).1,d,(mem_anchors.mp l).2,e⟩

end Reopen.Door.Clear.Tri.Signed
