import AgreementObstruction

/-! Join two degree-list obstructions, keeping just one named color
and using disjoint palettes for all the others. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Reopen.Door.Clear.Tri Reopen.Door.Clear.Tri.Signed Function
namespace Column
variable {B : Finset V} {w : V → ℤ} {F : ℕ → V → Finset ℕ}

variable {L M : V → Finset ℕ} {k : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem Stuck.rename (p : Stuck G D L) {f : ℕ → ℕ} (inj : Injective f) :
    Stuck G D (fun i => (L i).image f) := by
  constructor
  · intro i m
    rw [card_image_of_injective _ inj]
    exact p.room i m
  rintro ⟨c,a,g⟩
  apply p.no
  refine ⟨invFun f ∘ c,fun i m => ?_,?_⟩
  · obtain ⟨j,r,e⟩ := mem_image.mp (a i m)
    rw [comp_apply,← e,leftInverse_invFun inj _]
    exact r
  intro i m j n edge eq
  obtain ⟨u,_,eu⟩ := mem_image.mp (a i m)
  obtain ⟨v,_,ev⟩ := mem_image.mp (a j n)
  rw [comp_apply,comp_apply,← eu,← ev,leftInverse_invFun inj _,leftInverse_invFun inj _] at eq
  exact g i m j n edge (eu.symm.trans ((congrArg f eq).trans ev))

omit [Fintype V] in
theorem combine (p : SplitAt G D A B z) (a : Stuck G A L) (b : Stuck G B M)
    (sep : Disjoint (L z) (M z)) (k : ℕ) :
    ∃ N, Stuck G D N ∧ uses D N k = uses A L k ∪ uses B M k := by
  let N (i) := if i = z then L z ∪ M z else if i ∈ A then L i else M i
  have right {i} (m : i ∈ B) (d : i ≠ z) : i ∉ A := by
    intro n
    have l := mem_inter.mpr ⟨n,m⟩
    rw [p.meet,mem_singleton] at l
    exact d l
  have atz : N z = L z ∪ M z := by simp [N]
  have atA {i} (m : i ∈ A) (d : i ≠ z) : N i = L i := by simp [N,m,d]
  have atB {i} (m : i ∈ B) (d : i ≠ z) : N i = M i := by simp [N,right m d,d]
  refine ⟨N,⟨?_,?_⟩,?_⟩
  · intro i m
    by_cases d : i = z
    · subst i
      rw [atz,card_union_of_disjoint sep]
      have := a.room _ p.mem
      have := b.room _ p.rev.mem
      have := p.deg
      omega
    rw [← p.join] at m
    rcases mem_union.mp m with l|r
    · rw [atA l d,← away p l d]; exact a.room i l
    rw [atB r d,← away p.rev r d]; exact b.room i r
  · rintro ⟨c,m,g⟩
    have u := m z (p.sub p.mem)
    rw [atz] at u
    rcases mem_union.mp u with l|r
    · apply a.no
      refine ⟨c,fun i n => ?_,fun _ t _ s => g _ (p.sub t) _ (p.sub s)⟩
      by_cases d : i = z
      · subst i; exact l
      rw [← atA n d]; exact m _ (p.sub n)
    apply b.no
    refine ⟨c,fun i n => ?_,fun _ t _ s => g _ (p.rev.sub t) _ (p.rev.sub s)⟩
    by_cases d : i = z
    · subst i; exact r
    rw [← atB n d]; exact m _ (p.rev.sub n)
  ext i
  simp only [uses,mem_filter,mem_union]
  by_cases d : i = z
  · subst i; simp [atz,p.mem,p.rev.mem,p.sub p.mem]
  rw [← p.join,mem_union]
  by_cases m : i ∈ B
  · simp [m,right m d,atB m d]
  by_cases n : i ∈ A
  · simp [m,n,atA n d]
  simp [m,n]

omit [Fintype V] [DecidableEq V] in
theorem sameUses {f : ℕ → ℕ} (inj : Injective f) (fix : f k = k) :
    uses D (fun i => (L i).image f) k = uses D L k := by
  ext i
  simp only [uses,mem_filter,mem_image]
  exact and_congr_right fun _ => ⟨fun ⟨_,m,e⟩ => inj (e.trans fix.symm) ▸ m,
    fun m => ⟨_,m,fix⟩⟩

omit [Fintype V] in
theorem splice (p : SplitAt G D A B z) (a : Stuck G A L) (b : Stuck G B M)
    (sep : Disjoint (uses A L k) (uses B M k)) :
    ∃ N, Stuck G D N ∧ uses D N k = uses A L k ∪ uses B M k := by
  let f (n : ℕ) := if n = k then k else k + 2*n + 1
  let g (n : ℕ) := if n = k then k else k + 2*n + 2
  have fi : Injective f := by intro i j e; unfold f at e; split_ifs at e <;> omega
  have gi : Injective g := by intro i j e; unfold g at e; split_ifs at e <;> omega
  have separate : Disjoint ((L z).image f) ((M z).image g) := by
    apply Finset.disjoint_left.mpr
    intro i m n
    obtain ⟨u,t,rfl⟩ := mem_image.mp m
    obtain ⟨v,r,e⟩ := mem_image.mp n
    have both : u = k ∧ v = k := by unfold f g at e; split_ifs at e <;> omega
    rw [both.1] at t
    rw [both.2] at r
    exact Finset.disjoint_left.mp sep (mem_filter.mpr ⟨p.mem,t⟩) (mem_filter.mpr ⟨p.rev.mem,r⟩)
  obtain ⟨N,s,e⟩ := combine p (a.rename fi) (b.rename gi) separate k
  rw [sameUses fi (by simp [f] : f k = k),sameUses gi (by simp [g] : g k = k)] at e
  exact ⟨N,s,e⟩
end Column
end BK9.V3.Agreement
