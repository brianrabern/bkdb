import TriSpan

/-! Local extension on a triangle, checked by kernel reduction. Three
base-eight digits record contact multiplicities. A bit records one
of the 24 injections from the ports to four colors. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

namespace Masks

abbrev Paint3 := ℕ × ℕ × ℕ

def turns : List Paint3 :=
  [(0,1,2),
   (0,1,3),
   (0,2,1),
   (0,2,3),
   (0,3,1),
   (0,3,2),
   (1,0,2),
   (1,0,3),
   (1,2,0),
   (1,2,3),
   (1,3,0),
   (1,3,2),
   (2,0,1),
   (2,0,3),
   (2,1,0),
   (2,1,3),
   (2,3,0),
   (2,3,1),
   (3,0,1),
   (3,0,2),
   (3,1,0),
   (3,1,2),
   (3,2,0),
   (3,2,1)]

def shape4 (p : Paint3) := p.1 < 4 ∧ p.2.1 < 4 ∧ p.2.2 < 4 ∧
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

theorem turnShape : ∀ p ∈ turns, shape4 p := by
  simp [turns,shape4]

structure Line where
  l : Bool
  m : Bool
  r : Bool
  rest : ℕ

def load3 (p : Line) := p.l.toNat + 8 * p.m.toNat + 64 * p.r.toNat

def unitMask (i : ℕ) : ℕ := 1 <<< i

def row (a : Line) (p : Paint3) : ℕ :=
  let t := (if a.l then unitMask p.1 else 0) ||| (if a.m then unitMask p.2.1 else 0) |||
    (if a.r then unitMask p.2.2 else 0)
  if a.rest &&& t == 0 then a.rest ||| t else 0

def barred (a b : Line) (p : Paint3) : Bool :=
  let u := row a p
  u == row b p && (u == 7 || u == 11 || u == 13 || u == 14)

def pack (f : Paint3 → Bool) : List Paint3 → ℕ
  | [] => 0
  | p :: ps => (f p).toNat ||| (pack f ps <<< 1)

def lines : List Line := [false,true].flatMap fun l => [false,true].flatMap fun m =>
  [false,true].flatMap fun r => (List.range 16).map fun n => ⟨l,m,r,n⟩

def keys : List ℕ := [1,2,8,9,10,16,17,18,64,65,66,72,73,74,80,81,82,128,129,130,136,137,138,144,145]

def masks : ℕ → List ℕ
  | 1 => [63, 4032, 258048, 16515072]
  | 2 => [4095, 258111, 262080, 16515135, 16519104, 16773120]
  | 8 => [199728, 798912, 3194883, 12583692]
  | 9 => [195, 12300, 49920, 786480, 3148800, 12779520]
  | 10 => [780, 3120, 12480, 49155, 196656, 199680, 786624, 798720, 3145731, 3194880, 12582924, 12583680]
  | 16 => [998640, 3394611, 3993795, 12783420, 13382604, 15778575]
  | 17 => [15, 51, 60, 960, 3264, 3840, 61440, 208896, 245760, 3932160, 13369344, 15728640]
  | 18 => [62415, 3935475, 13578300, 15978240]
  | 64 => [41610, 2623585, 5326080, 8785940]
  | 65 => [1300, 81953, 137280, 2662400, 5242890, 8651392]
  | 66 => [650, 2145, 40970, 41600, 83200, 135188, 2621473, 2623552, 5244160, 5324800, 8650772, 8785920]
  | 72 => [2600, 74880, 163858, 1331200, 4718912, 10485765]
  | 73 => [20805, 1311890, 4792360, 10652160]
  | 74 => [2600, 74880, 163858, 1331200, 4718912, 10485765]
  | 80 => [8840, 33290, 41090, 397328, 526432, 1131520, 2099233, 2621505, 4261120, 5259520, 8519700, 8654852]
  | 81 => [1300, 81953, 137280, 2662400, 5242890, 8651392]
  | 82 => [41610, 2623585, 5326080, 8785940]
  | 128 => [2665195, 5367690, 7949665, 8827550, 11409525, 14112020]
  | 129 => [30, 43, 53, 1920, 2752, 3392, 122880, 176128, 217088, 7864320, 11272192, 13893632]
  | 130 => [220533, 7987243, 11451072, 13895582]
  | 136 => [68640, 133168, 197648, 274560, 532672, 790592, 1097730, 2129923, 3162113, 4195080, 8389132, 12583172]
  | 137 => [195, 12300, 49920, 786480, 3148800, 12779520]
  | 138 => [199728, 798912, 3194883, 12583692]
  | 144 => [1569938, 4796392, 10652223, 16535877]
  | 145 => [63, 4032, 258048, 16515072]
  | _ => []

def fits2 (k : ℕ) : Bool := k % 8 ≤ 3 && k / 8 % 8 ≤ 3 && k / 64 ≤ 3

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem cover : (lines.all fun a => lines.all fun b =>
    let k := load3 a + load3 b
    k == 0 || k == 146 || (keys.contains k &&
    (masks k).any fun n => pack (barred a b) turns ||| n == n)) = true := by
  decide +kernel

theorem room2 : (keys.all fun i => keys.all fun j => !fits2 (i+j) ||
    (masks i).all fun x => (masks j).all fun y => x ||| y < 16777215) = true := by
  decide +kernel

theorem room3 : (keys.all fun i => keys.all fun j => keys.all fun k =>
    i+j+k != 219 || (masks i).all fun x => (masks j).all fun y =>
      (masks k).all fun z => x ||| y ||| z < 16777215) = true := by
  decide +kernel

end Masks

end Reopen.Door.Clear.Tri.Signed
