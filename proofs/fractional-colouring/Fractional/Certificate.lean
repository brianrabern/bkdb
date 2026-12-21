import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact certificate for the degree-nine fractional bound

Write s = 1 − u for the survival probability in the rank calculation. The binomial
tail and the integrals are defined over the reals. The computation is checked by
polynomial identities and the power integral, without numerical approximation.
-/

namespace FractionalNine

def eps : ℚ := 22630 / 112121
def y : ℚ := 222870 / 112121
def link : ℚ := 2263 / 22287
def cap : ℚ := 1 / 9

/-- At most three of seven independent events, each with probability 1 − s². -/
def tailProb (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 4, (Nat.choose 7 j : ℝ) * (1 - s^2)^j * (s^2)^(7-j)

theorem tail_expand (s : ℝ) :
    tailProb s = 35*s^8 - 84*s^10 + 70*s^12 - 20*s^14 := by
  norm_num [tailProb, Finset.sum_range_succ, Nat.choose]
  ring

/-- The lower bound on the outside selection probability, in survival coordinates. -/
noncomputable def rankIntegral (d : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, s^(9-d) * tailProb s ^ d

private def poly : List ℤ → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | c :: cs, m, s => (c : ℝ) * s^m + poly cs (m+2) s

private def value : List ℤ → ℕ → ℚ
  | [], _ => 0
  | c :: cs, m => (c : ℚ) / (m+1 : ℚ) + value cs (m+2)

private theorem poly_cont (cs : List ℤ) (m : ℕ) : Continuous (poly cs m) := by
  induction cs generalizing m with
  | nil => exact continuous_const
  | cons c cs ih =>
    exact (continuous_const.mul (continuous_id.pow m)).add (ih (m+2))

private theorem integrate (cs : List ℤ) (m : ℕ) :
    (∫ s in (0 : ℝ)..1, poly cs m s) = (value cs m : ℝ) := by
  induction cs generalizing m with
  | nil => simp [poly, value]
  | cons c cs ih =>
    have hc : Continuous (fun s : ℝ => (c : ℝ) * s^m) := by fun_prop
    simp only [poly, value]
    rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      ((poly_cont cs (m+2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, ih]
    push_cast
    simp
    ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem evaluate (d m : ℕ) (cs : List ℤ) (a : ℚ)
    (hexp : ∀ s : ℝ, s^(9-d) * tailProb s ^ d = poly cs m s)
    (heval : value cs m = a) : rankIntegral d = (a : ℝ) := by
  simp only [rankIntegral, hexp, integrate, heval]

def a : ℕ → ℚ
  | 0 => 1/10
  | 1 => 2263/22287
  | 2 => 415/3978
  | 3 => 215433369637/1997868779907
  | 4 => 1697049397/15168440430
  | 5 => 5774264933630352769/49610001549321687045
  | 6 => 328660722539/2708646238441
  | 7 => 350182977392514014420466770797/2763804167209264399961903668935
  | 8 => 411677756097319/3107181803005566
  | 9 => 143156918030262031074008485292468641/1032018983919714736438415744734133793
  | _ => 0

set_option maxHeartbeats 2000000 in
private theorem a0 : rankIntegral 0 = (a 0 : ℝ) := by
  apply evaluate 0 9 [1]
  · intro s
    simp only [tail_expand, poly]
    ring
  · decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a1 : rankIntegral 1 = (a 1 : ℝ) := by
  apply evaluate 1 16 [35, -84, 70, -20]
  · intro s
    simp only [tail_expand, poly]
    ring
  · decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a2 : rankIntegral 2 = (a 2 : ℝ) := by
  apply evaluate 2 23 [1225, -5880, 11956, -13160, 8260, -2800, 400]
  · intro s
    simp only [tail_expand, poly]
    ring
  · decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a3 : rankIntegral 3 = (a 3 : ℝ) := by
  apply evaluate 3 30 [42875, -308700, 998130, -1901004, 2349060, -1952160, 1090600, -394800, 84000, -8000]
  · intro s
    simp only [tail_expand, poly]
    ring
  · decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a4 : rankIntegral 4 = (a 4 : ℝ) := by
  apply evaluate 4 37 [1500625, -14406000, 63866600, -172844560, 317944536, -418679520, 404606720, -289060800, 151488400, -56784000, 14448000, -2240000, 160000]
  · intro s
    simp only [tail_expand, poly]
    ring
  · decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a5 : rankIntegral 5 = (a 5 : ℝ) := by
  apply evaluate 5 44 [52521875, -630262500, 3550478750, -12452786500, 30405783800, -54737575424, 75043323600, -79770549600, 66279262000, -43038856000, 21660940000, -8296680000, 2340800000, -459200000, 56000000, -3200000]
  · intro s
    simp only [tail_expand, poly]
    ring
  · decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a6 : rankIntegral 6 = (a 6 : ℝ) := by
  apply evaluate 6 51 [1838265625, -26471025000, 180885337500, -779256555000, 2371375261500, -5412605609040, 9601933257616, -13535354374080, 15368284496880, -14158622912000, 10608356136000, -6448207920000, 3155892040000, -1226685600000, 370322400000, -83776000000, 13372800000, -1344000000, 64000000]
  · intro s
    simp only [tail_expand, poly]
    ring
  · decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a7 : rankIntegral 7 = (a 7 : ℝ) := by
  apply evaluate 7 58 [64339296875, -1080900187500, 8683231506250, -44358084837500, 161647078897500, -446802383882400, 972307934580920, -1706609694595344, 2455247165027440, -2926001170995840, 2907103791631200, -2415258486401600, 1677863074440000, -971570604480000, 465879475600000, -183025074400000, 57961512000000, -14441123200000, 2726752000000, -366912000000, 31360000000, -1280000000]
  · intro s
    simp only [tail_expand, poly]
    ring
  · decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a8 : rankIntegral 8 = (a 8 : ℝ) := by
  apply evaluate 8 65 [2251875390625, -43236007500000, 399212469250000, -2358874214900000, 10013171096950000, -32495168632024000, 83764635176028800, -175914314265352320, 306286468220281696, -447559640160451840, 553532226514570240, -582655790791334400, 523624209297235200, -402155639290496000, 263673297361152000, -147106957356800000, 69445734551200000, -27503551040000000, 9026297996800000, -2411997952000000, 511613312000000, -82897920000000, 9640960000000, -716800000000, 25600000000]
  · intro s
    simp only [tail_expand, poly]
    ring
  · decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a9 : rankIntegral 9 = (a 9 : ℝ) := by
  apply evaluate 9 72 [78815638671875, -1702417795312500, 17761892331093750, -119166002971312500, 577416015442350000, -2151542718692640000, 6409455857335524000, -15668155580254430400, 32010256620961950240, -55381945438214715264, 81926976762214678080, -104344563880557866880, 114968382411104275200, -109916430841819929600, 91316449574675136000, -65920679422104192000, 41287828728353760000, -22367018950899840000, 10429559282968000000, -4156792223875200000, 1402426174464000000, -395242761984000000, 91353749760000000, -16870049280000000, 2393932800000000, -245145600000000, 16128000000000, -512000000000]
  · intro s
    simp only [tail_expand, poly]
    ring
  · decide +kernel

theorem integral_table (d : ℕ) (hd : d ≤ 9) : rankIntegral d = (a d : ℝ) := by
  interval_cases d
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9

def tau (d : ℕ) : ℚ := min (a d) cap

theorem tau_lower (d : ℕ) (hd : d ≤ 9) :
    1/10 ≤ tau d ∧ (1 ≤ d → link ≤ tau d) := by
  interval_cases d <;> decide +kernel

theorem certificate :
    a 0 = 1/10 ∧ a 1 = link ∧ link ≤ (1-cap)/8 ∧ eps = y*link ∧
    eps ≤ 1/2 ∧ y < 4 ∧ y*cap ≤ 1 ∧ 3 ≤ 8-y ∧ 3 ≤ 8-y-2*eps ∧
    1308/10000 < eps ∧ 1/5 ≤ eps ∧ 9-eps < 87982/10000 := by
  decide +kernel

theorem clique_certificate (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 7) :
    (k : ℚ) - k*y*(1/10) ≤ 8-y-2*eps := by
  interval_cases k <;> decide +kernel

/-- Simpler thinning rule: all outside vertices with a block neighbour
receive the same minimum rate. -/
def rate (d : ℕ) : ℚ := if d = 0 then 1/10 else link

theorem rate_le_integral (d : ℕ) (hd : d ≤ 9) :
    (rate d : ℝ) ≤ rankIntegral d := by
  rw [integral_table d hd]
  apply Rat.cast_le.mpr
  have ht := tau_lower d hd
  apply le_trans _ (min_le_left (a d) cap)
  unfold rate
  split
  · exact ht.1
  · exact ht.2 (by omega)

end FractionalNine
