import BlankFour

/-! # A minimum of the cycle rank and small cuts of the coloured side

At a fixed edge count, counting oriented zero cuts minimizes cycle rank.
The deletion comparison below uses only the side being changed. -/
namespace ThreeEdges.OneBlank
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static GallaiForest
open ThreeEdges.Support.Policy
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {X Y U D S W A B Q T : Finset V} {x y u v z : V}
open ThreeEdges.SmallCuts

section
omit [Fintype V]

def score (G : SimpleGraph V) [DecidableRel G.Adj] (X D : Finset V) :=
  (shores G X 0).card + (shores G X 1).card + (shores G (X \ D) 0).card

variable {k : ℕ}

theorem drop (i : x ∈ U) (big : 2*k < degIn G U x) :
    (shores G U k).card ≤ (shores G (U.erase x) k).card := by
  have a := count (G := G) (notMem_erase x U) (k := k)
  have h : degIn G (U.erase x) x = degIn G U x := by
    simp [degIn,anchors,filter_erase,erase_eq_of_notMem]
  rw [insert_erase i,h] at a
  exact (a big).ge.trans (card_le_card (SmallCuts.restrict (notMem_erase x U)))

theorem drop_eq (i : x ∈ U) (big : 2*k < degIn G U x)
    (h : Together G (U.erase x) x k) :
    (shores G U k).card = (shores G (U.erase x) k).card := by
  have a := count (G := G) (notMem_erase x U) (k := k)
  have t : degIn G (U.erase x) x = degIn G U x := by
    simp [degIn,anchors,filter_erase,erase_eq_of_notMem]
  rw [insert_erase i,t,unchanged (notMem_erase x U) h le_rfl] at a
  exact (a big).symm

theorem read (out : x ∉ X) (big : 2*k < degIn G X x)
    (back : (shores G X k).card ≤ (shores G (insert x X) k).card)
    (A : Finset V) (sub : A ⊆ X) (exactly : crossing G A (X \ A) = k) :
    min (degIn G A x) (degIn G (X \ A) x) = 0 := by
  rw [← count out big] at back
  have eq := eq_of_subset_of_card_le (SmallCuts.restrict out) back
  have h := ((options out).mp (eq.ge (SmallCuts.mem.mpr ⟨sub,exactly.le⟩))).2
  omega

end

def Guard (G : SimpleGraph V) [DecidableRel G.Adj] (U D : Finset V) :=
  D = ∅ ∨ LightFour G U D

omit [Fintype V] [DecidableEq V] in
theorem Guard.mono (f : Guard G U D) (sub : X ⊆ U) (inside : D ⊆ X) : Guard G X D := by
  rcases f with e | h
  · exact .inl e
  exact .inr ⟨inside,h.four,h.cl,fun v k => (degIn_mono sub _).trans (h.light v k)⟩

theorem Pivot.score_eq (p : Pivot G U x) (free : Free G U)
    (cap : ∀ v ∈ U, degIn G U v ≤ 5) (f : Guard G U D) :
    D ⊆ U.erase x ∧ score G (U.erase x) D = score G U D := by
  have i := (mem_filter.mp p.here).1
  have zero : Together G (U.erase x) x 0 :=
    fun A a h => p.bridges A a (by omega)
  have a := drop_eq i (by rw [p.five]; decide) zero
  have b := drop_eq i (by rw [p.five]; decide) p.bridges
  unfold score
  rw [a,b]
  rcases f with e | h
  · subst D; simp [a]
  have ox := h.off p
  have sub : D ⊆ U.erase x := fun _ k =>
    mem_erase.mpr ⟨fun e => ox (e ▸ k),h.sub k⟩
  have big : 2*0 < degIn G (U \ D) x := by
    have s := degIn_union (G := G) (disjoint_sdiff (s := D) (t := U)) x
    rw [union_sdiff_of_subset h.sub,p.five] at s
    have t : degIn G D x ≤ 4 := (card_le_card (filter_subset ..)).trans h.four.le
    omega
  have r := drop_eq (mem_sdiff.mpr ⟨i,ox⟩) big (p.off_four h free cap)
  rw [show U.erase x \ D = (U \ D).erase x by ext; simp; tauto,r]
  exact ⟨sub,rfl⟩

/-- At fixed total edge count and total order this is an increasing
function of the sum of the two cycle ranks. -/
def factor (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :=
  (shores G X 0).card * (shores G Y 0).card

structure LeastRank (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (x : V)
    : Prop extends Best G X Y x where
  rank : ∀ A B v, Best G A B v → factor G X Y ≤ factor G A B

structure Ranked (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (x : V)
    (D : Finset V) : Prop extends LeastRank G X Y x where
  other : degIn G Y x = 4
  guard : Guard G X D
  minimum : ∀ A B v, LeastRank G A B v → degIn G B v = 4 → Guard G A D → score G X D ≤ score G A D

theorem least_rank (m : Reverse.Minimum G) : ∃ X Y x, LeastRank G X Y x := by
  obtain ⟨X,Y,x,p⟩ := exists_best m
  let R := fun n => ∃ A B v, Best G A B v ∧ factor G A B = n
  have ne : ∃ n, R n := ⟨_,_,_,_,p,rfl⟩
  obtain ⟨A,B,v,h,k⟩ := Nat.find_spec ne
  exact ⟨A,B,v,h,fun D E z q => k.le.trans (Nat.find_min' ne ⟨D,E,z,q,rfl⟩)⟩

theorem choose_ranked (p : LeastRank G X Y x) (four : degIn G Y x = 4) (f : Guard G X D) :
    ∃ A B v, Ranked G A B v D := by
  let R := fun n => ∃ A B v, LeastRank G A B v ∧ degIn G B v = 4 ∧ Guard G A D ∧ score G A D = n
  have ne : ∃ n, R n := ⟨_,_,_,_,p,four,f,rfl⟩
  obtain ⟨A,B,v,h,d,g,k⟩ := Nat.find_spec ne
  exact ⟨A,B,v,h,d,g,fun D E z q a l => k.le.trans (Nat.find_min' ne ⟨D,E,z,q,a,l,rfl⟩)⟩

theorem ranked (m : Reverse.Minimum G) : ∃ X Y x, Ranked G X Y x ∅ := by
  obtain ⟨A,B,v,p⟩ := least_rank m
  have orient : ∃ X Y x, LeastRank G X Y x ∧ degIn G Y x = 4 := by
    by_cases h : degIn G B v = 4
    · exact ⟨A,B,v,p,h⟩
    have cap := p.bound m v
    have e : degIn G (insert v A) v = degIn G A v := by simp [degIn,anchors,filter_insert]
    have := p.toPair.four m
    have := p.toPair.flip.four m
    refine ⟨B,A,v,⟨p.toBest.flip,?_⟩,by omega⟩
    intro S T z r
    simpa only [factor,mul_comm] using p.rank _ _ _ r.flip
  obtain ⟨X,Y,x,r,f⟩ := orient
  exact choose_ranked r f (.inl rfl)

end ThreeEdges.OneBlank
