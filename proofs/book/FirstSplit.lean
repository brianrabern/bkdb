import BitAccount

/-! # Split six contacts and split the high cliques -/
namespace ThreeEdges.Forest
open Finset
open scoped Classical
variable {V T : Type} [DecidableEq V] {A : Finset T} {P : Finset (Finset V)}
  {U : T → Bag V} {b : V → Bool} {Q : Finset V}

def Split (Q : Finset V) (b : V → Bool) := ∃ x ∈ Q, ∃ y ∈ Q, b x ≠ b y
def group (Q : Finset V) (b : V → Bool) (i : Bool) := Q.filter fun x => b x = i

structure Data (U : T → Bag V) (A : Finset T) (P : Finset (Finset V)) : Prop where
  six : ∀ t ∈ A, (U t).mass (U t).s = 6
  dis : (↑P : Set (Finset V)).PairwiseDisjoint id
  cap : ∀ x, load U A x ≤ 5
  four : ∀ Q ∈ P, Q.card ≤ 4
  edge : ∀ Q ∈ P, Q.card = 2 → ∀ x ∈ Q, load U A x ≤ 4
  three : ∀ Q ∈ P, 3 ≤ Q.card → ∀ x ∈ Q, load U A x ≤ 3
  two : ∀ Q ∈ P, Q.card = 4 → ∀ x ∈ Q, load U A x ≤ 2

structure Start (U : T → Bag V) (A : Finset T) (P : Finset (Finset V)) (b : V → Bool) : Prop where
  small : ∀ Q ∈ P, ∀ i, (group Q b i).card ≤ 2
  split : ∀ t ∈ A, Split (U t).s b

theorem refine_disjoint {f : Finset V → Finset (Finset V)}
    (dis : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (sub : ∀ Q ∈ P, ∀ B ∈ f Q, B ⊆ Q)
    (inside : ∀ Q ∈ P, (↑(f Q) : Set (Finset V)).PairwiseDisjoint id) :
    (↑(P.biUnion f) : Set (Finset V)).PairwiseDisjoint id := by
  intro C c D d n
  obtain ⟨Q,a,i⟩ := mem_biUnion.mp c
  obtain ⟨W,h,k⟩ := mem_biUnion.mp d
  by_cases e : Q = W
  · subst W
    exact inside Q a i k n
  exact (dis a h e).mono (sub Q a C i) (sub W h D k)

omit [DecidableEq V] in
theorem group_lt (s : Split Q b) (i) : (group Q b i).card < Q.card := by
  apply card_lt_card
  refine ⟨filter_subset ..,fun h => ?_⟩
  obtain ⟨x,a,y,r,n⟩ := s
  exact n (((mem_filter.mp (h a)).2).trans (mem_filter.mp (h r)).2.symm)

theorem local_split (size : Q.card ≤ 4) :
    ∃ B : Finset (Finset V), (↑B : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ R ∈ B, R ⊆ Q ∧ (R.card = 3 ∨ (R.card = 2 ∧ Q.card = 4))) ∧
      ∀ b : V → Bool, (∀ R ∈ B, Split R b) → ∀ i, (group Q b i).card ≤ 2 := by
  by_cases k : Q.card = 4
  · obtain ⟨R,_,h,m⟩ := exists_subsuperset_card_eq (empty_subset Q) (by simp : (∅ : Finset V).card ≤ 2) (by omega : 2 ≤ Q.card)
    let D := Q \ R
    have l : D.card = 2 := by unfold D;rw [card_sdiff_of_subset h,k,m]
    have dis : Disjoint R D := disjoint_sdiff
    have eq : R ∪ D = Q := union_sdiff_of_subset h
    refine ⟨{R,D},?_,?_,fun b f i => ?_⟩
    · intro X a Y c n
      simp only [mem_coe,mem_insert,mem_singleton] at a c
      rcases a with rfl|rfl <;> rcases c with rfl|rfl <;>
        first | contradiction | exact dis | exact dis.symm
    · intro X a
      rcases mem_insert.mp a with rfl|a
      · exact ⟨h,.inr ⟨m,k⟩⟩
      rw [mem_singleton.mp a]
      exact ⟨sdiff_subset,.inr ⟨l,k⟩⟩
    have u := group_lt (f R (mem_insert_self ..)) i
    have v := group_lt (f D (mem_insert_of_mem (mem_singleton_self _))) i
    have w : group Q b i = group R b i ∪ group D b i := by
      unfold group
      rw [← filter_union,eq]
    rw [w]
    exact (card_union_le ..).trans (by omega)
  by_cases a : Q.card = 3
  · refine ⟨{Q},by simp,by simp [a],fun b f i => ?_⟩
    have := group_lt (f Q (mem_singleton_self _)) i
    omega
  exact ⟨∅,by simp,by simp,fun b _ i => (card_filter_le ..).trans (by omega)⟩

variable [Fintype V] [Nonempty V]

theorem Data.start (h : Data U A P) : ∃ b, Start U A P b := by
  classical
  choose! f dis sub good using fun Q q => local_split (h.four Q q)
  let B := P.biUnion f
  have fit : Budget U A B (fun _ => false) := by
    refine ⟨h.six,refine_disjoint h.dis (fun Q q R a => (sub Q q R a).1) dis,?_,?_⟩
    · intro R a
      obtain ⟨Q,q,i⟩ := mem_biUnion.mp a
      rcases (sub Q q R i).2 with k|⟨k,_⟩ <;> omega
    refine ⟨6,.inl rfl,?_,?_⟩
    · intro t l x _
      simp [slice,h.six t l]
    intro t l x hx
    have pos := card_pos.mpr (show (U t).s.Nonempty from ⟨x,hx⟩)
    refine ⟨fun _ => 1,by simp [slice];omega,fun y => Nat.succ_le_succ (h.cap y),?_⟩
    intro R a
    dsimp only
    obtain ⟨Q,q,i⟩ := mem_biUnion.mp a
    obtain ⟨s,k|⟨k,r⟩⟩ := sub Q q R i
    · have big := card_le_card s
      have b := sum_le_sum (s := R) (fun y p => Nat.succ_le_succ (h.three Q q (by omega) y (s p)))
      simp only [sum_const,smul_eq_mul,Nat.succ_eq_add_one] at b
      omega
    have b := sum_le_sum (s := R) (fun y p => Nat.succ_le_succ (h.two Q q r y (s p)))
    simp only [sum_const,smul_eq_mul,Nat.succ_eq_add_one] at b
    omega
  obtain ⟨b,s,k⟩ := fit.colour
  refine ⟨b,fun Q q => good Q q b (fun R a => s R (mem_biUnion.mpr ⟨Q,q,a⟩)),fun t l => ?_⟩
  obtain ⟨x,i,y,j,_,n⟩ := k t l
  exact ⟨x,i,y,j,n⟩

end ThreeEdges.Forest
