import TriMasks
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

namespace Masks

theorem packOr (f g : Paint3 → Bool) (l : List Paint3) :
    pack (fun p => f p || g p) l = pack f l ||| pack g l := by
  induction l with
  | nil => simp [pack]
  | cons p l ih =>
    have b : (f p || g p).toNat = (f p).toNat ||| (g p).toNat := by
      cases f p <;> cases g p <;> rfl
    rw [pack,pack,pack,ih,Nat.shiftLeft_or_distrib,b]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or]
    simp [Bool.or_assoc,Bool.or_left_comm]

theorem room {f : Paint3 → Bool} (h : pack f turns < 16777215) :
    ∃ p ∈ turns, f p = false := by
  by_contra! n
  have all (l : List Paint3) (t : ∀ p ∈ l, f p = true) :
      pack f l = pack (fun _ => true) l := by
    induction l with
    | nil => rfl
    | cons p ps ih =>
      rw [pack,pack,t p (by simp),ih (fun q m => t _ (by simp [m]))]
  rw [all turns (fun p m => by simpa using n p m)] at h
  exact (by decide : ¬pack (fun _ => true) turns < 16777215) h

structure Ticket (a b : Line) : Prop where
  left : a.rest < 16
  right : b.rest < 16
  pos : 0 < load3 a + load3 b
  small : load3 a + load3 b < 146

theorem listed (a : Line) (h : a.rest < 16) : a ∈ lines := by
  refine List.mem_flatMap.mpr ⟨a.l,by cases a.l <;> decide,List.mem_flatMap.mpr
    ⟨a.m,by cases a.m <;> decide,List.mem_flatMap.mpr ⟨a.r,by cases a.r <;> decide,
    List.mem_map.mpr ⟨a.rest,List.mem_range.mpr h,rfl⟩⟩⟩⟩

variable {a b c d e f : Line}

theorem Ticket.lookup (t : Ticket a b) : load3 a + load3 b ∈ keys ∧
    ∃ m ∈ masks (load3 a + load3 b), pack (barred a b) turns ||| m = m := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp cover a (listed _ t.left)) b (listed _ t.right)
  simpa only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,t.pos.ne',t.small.ne,
    false_or,List.contains_iff_mem,List.any_eq_true] using h

theorem Ticket.one (t : Ticket a b) : ∃ p ∈ turns, barred a b p = false := by
  obtain ⟨i,x,h,r⟩ := t.lookup
  have n : (keys.all fun k => (masks k).all fun u => u < 16777215) = true := by decide +kernel
  have u := List.all_eq_true.mp (List.all_eq_true.mp n _ i) x h
  apply room
  rw [← r] at u
  exact Nat.left_le_or.trans_lt (of_decide_eq_true u)

theorem Ticket.two (t : Ticket a b) (s : Ticket c d)
    (k : fits2 (load3 a + load3 b + (load3 c + load3 d)) = true) :
    ∃ p ∈ turns, barred a b p = false ∧ barred c d p = false := by
  obtain ⟨i,x,h,r⟩ := t.lookup
  obtain ⟨j,y,m,w⟩ := s.lookup
  have u := List.all_eq_true.mp (List.all_eq_true.mp room2 _ i) _ j
  rw [k,Bool.not_true,Bool.false_or] at u
  have lt : x ||| y < 16777215 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp u _ h) _ m)
  have l : pack (fun p => barred a b p || barred c d p) turns < 16777215 := by
    rw [packOr]
    rw [← r,← w] at lt
    apply lt_of_le_of_lt _ lt
    apply Nat.le_of_testBit
    intro i
    simp only [Nat.testBit_or,Bool.or_eq_true]
    tauto
  simpa only [Bool.or_eq_false_iff] using room l

theorem Ticket.three (t : Ticket a b) (s : Ticket c d) (v : Ticket e f)
    (k : load3 a + load3 b + (load3 c + load3 d) + (load3 e + load3 f) = 219) :
    ∃ p ∈ turns, barred a b p = false ∧ barred c d p = false ∧ barred e f p = false := by
  obtain ⟨i,x,h,r⟩ := t.lookup
  obtain ⟨j,y,m,w⟩ := s.lookup
  obtain ⟨z,l,n,o⟩ := v.lookup
  have u := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp room3 _ i) _ j) _ z
  simp only [k,bne_self_eq_false,Bool.false_or] at u
  have lt : x ||| y ||| l < 16777215 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp u _ h) _ m) _ n)
  have a : pack (fun p => (barred a b p || barred c d p) || barred e f p) turns < 16777215 := by
    rw [packOr,packOr]
    rw [← r,← w,← o] at lt
    apply lt_of_le_of_lt _ lt
    apply Nat.le_of_testBit
    intro i
    simp only [Nat.testBit_or,Bool.or_eq_true]
    tauto
  simpa only [Bool.or_eq_false_iff,and_assoc] using room a

end Masks

end Reopen.Door.Clear.Tri.Signed
