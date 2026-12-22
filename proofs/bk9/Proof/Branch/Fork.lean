import Branch.Triple

/-! A triangle with two high common neighbours. Reduction to a path through a high member of the triangle. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

theorem no_pair (hM : Hyp E) (nk : ¬ HasK6 E) (ih : Ind E) (sz : T.card = 3)
    (cl : OClique E T) (r : ∀ u ∈ T, Rem E 5 u)
    (rx : Rem E 5 x) (ry : Rem E 5 y)
    (ex : ∀ u ∈ T, OAdj E u x) (ey : ∀ u ∈ T, OAdj E u y) (xy : OAdj E x y) : False := by
  have nx : x ∉ T := fun m => (ex _ m).1 rfl
  have ny : y ∉ T := fun m => (ey _ m).1 rfl
  apply no_five hM nk ih (Q := insert x (insert y T))
  · rw [card_insert_of_notMem (by simp [nx,xy.1]),card_insert_of_notMem ny,sz]
  · intro u hu v hv ne
    simp only [mem_insert] at hu hv
    rcases hu with rfl|rfl|hu <;> rcases hv with rfl|rfl|hv
    · exact False.elim (ne rfl)
    · exact xy.2
    · exact (ex _ hv).symm.2
    · exact xy.symm.2
    · exact False.elim (ne rfl)
    · exact (ey _ hv).symm.2
    · exact (ex _ hu).2
    · exact (ey _ hu).2
    · exact cl u hu v hv ne
  · intro u hu
    simp only [mem_insert] at hu
    rcases hu with rfl|rfl|hu
    · exact rx
    · exact ry
    · exact r _ hu

structure Fork (E : Finset (Finset V)) (T : Finset V) (x y : V) : Prop where
  M : Hyp E
  nk : ¬ HasK6 E
  ih : Ind E
  sz : T.card = 3
  cl : OClique E T
  rem : ∀ u ∈ T, Rem E 5 u
  hx : High E x
  hy : High E y
  ex : ∀ u ∈ T, OAdj E u x
  ey : ∀ u ∈ T, OAdj E u y
  ne : x ≠ y

namespace Fork
variable (f : Fork E T x y)
include f

theorem nx : x ∉ T := fun m => (f.ex _ m).1 rfl
theorem ny : y ∉ T := fun m => (f.ey _ m).1 rfl
theorem miss : ({x,y} : Finset V) ∉ E := fun ed =>
  no_pair f.M f.nk f.ih f.sz f.cl f.rem f.hx.1 f.hy.1 f.ex f.ey ⟨f.ne,ed⟩

theorem low : ∃ u ∈ T, hdeg E u = 5 := by
  by_contra h
  obtain ⟨a,b,c,ma,mb,mc,ab,ac,bc⟩ := two_lt_card_iff.mp (show 2 < T.card by rw [f.sz]; decide)
  have hh (u) (m : u ∈ T) : High E u := ⟨f.rem _ m,(rem_deg f.M (f.rem _ m)).resolve_left
    (fun d => h ⟨u,m,d⟩)⟩
  exact f.M.chain.two f.hx (hh _ ma) (hh _ mb) (hh _ mc) (f.ex _ ma).symm
    (f.ex _ mb).symm (f.ex _ mc).symm ab ac bc

theorem high : ∃ h ∈ T, High E h := by
  by_contra none
  have lo (u) (m : u ∈ T) : hdeg E u = 5 :=
    (rem_deg f.M (f.rem _ m)).resolve_right fun l => none ⟨u,m,f.rem _ m,l⟩
  let Q := insert x (insert y T)
  have sz : Q.card = 5 := by
    unfold Q
    rw [card_insert_of_notMem (by simp [f.nx,f.ne]),card_insert_of_notMem f.ny,f.sz]
  have rt (u) (m : u ∈ T) : u ∈ Q := mem_insert_of_mem (mem_insert_of_mem m)
  have rem (u) (m : u ∈ Q) : Rem E 5 u := by
    simp only [Q,mem_insert] at m
    rcases m with rfl|rfl|m
    · exact f.hx.1
    · exact f.hy.1
    · exact f.rem _ m
  have p : Patch E Q := by
    constructor
    · refine (card_le_card (t := {x,y}) ?_).trans card_le_two
      intro u m
      simp only [mem_filter,Q,mem_insert] at m
      rcases m with ⟨rfl|rfl|m,d⟩
      · simp
      · simp
      · have := lo _ m
        omega
    · intro u m l v n ne
      have t : u ∈ T := by
        simp only [Q,mem_insert] at m
        rcases m with rfl|rfl|m
        · have := f.hx.2
          omega
        · have := f.hy.2
          omega
        exact m
      simp only [Q,mem_insert] at n
      rcases n with rfl|rfl|n
      · exact (f.ex _ t).2
      · exact (f.ey _ t).2
      exact f.cl _ t _ n ne
  obtain ⟨w,e⟩ := Branch.singleton f.M f.nk f.ih sz p rem
  have wt : w ∈ tails E Q := by rw [e]; simp
  have wn := tails_notMem wt
  have wr := tails_rem f.M rem wt
  have we (u) (m : u ∈ T) : OAdj E u w :=
    ⟨fun eq => wn (eq ▸ rt u m),(b2_low f.M sz p rem e (rt u m) (lo u m)).1⟩
  let P := insert w ({x,y} : Finset V)
  have wn' : w ∉ ({x,y} : Finset V) := by
    simp only [Q,mem_insert,not_or] at wn
    simp [wn.1,wn.2.1]
  have info (v) (n : v ∈ P) : Rem E 5 v ∧ ∀ u ∈ T, OAdj E u v := by
    simp only [P,mem_insert,mem_singleton] at n
    rcases n with rfl|rfl|rfl
    · exact ⟨wr,we⟩
    · exact ⟨f.hx.1,f.ex⟩
    exact ⟨f.hy.1,f.ey⟩
  apply triple f.M f.sz (P := P) (by unfold P; rw [card_insert_of_notMem wn',card_pair f.ne])
    _ _ (fun u m => ⟨f.rem _ m,lo _ m⟩) (fun v n => (info _ n).1)
  · intro u m v n uv ed
    exact no_pair f.M f.nk f.ih f.sz f.cl f.rem (info _ m).1 (info _ n).1
      (info _ m).2 (info _ n).2 ⟨uv,ed⟩
  · exact disjoint_left.mpr fun u m n => ((info _ n).2 u m).1 rfl
  · intro u m v n uv
    rcases mem_union.mp n with a|a
    · exact f.cl _ m _ a uv
    exact ((info _ a).2 _ m).2

end Fork
end BK9.Branch
