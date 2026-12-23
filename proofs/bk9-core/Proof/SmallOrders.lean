import BlockedSlots

/-! # The five and the nine under the reservation conclusions, XV §4 -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G K : SimpleGraph V}
    [dec : DecidableRel G.Adj] {S R Z : Finset V} {t : V → Finset V} {m : V → V}
    {E : V → Prop}

theorem LowSplitOn.all_of_reserved (l : LowSplitOn G S) (c : HighClusters G S)
    (slots : ReservedOn G S E) : AllTerminal G S := by
  classical
  revert dec
  cases l with
  | five size cl =>
    intro _ _ _
    refine ⟨∅,fun _ => ∅,id,⟨by simp,by simp⟩,?_⟩
    intro u hu
    have := cl.degIn_add_one hu.1
    have := hu.2
    omega
  | @split G S T x y inst d h cap child =>
    intro de cl res
    have same : de = inst := Subsingleton.elim _ _
    subst de
    rcases child.all_or_blocked (d.cluster_reduce h cap cl) with ⟨Z,t,m,f,cover⟩ | ⟨_,blocked⟩
    · by_cases avoid : ∀ z ∈ Z, x ∉ t z
      · exact d.add_terminal h cap f cover avoid
      push Not at avoid
      obtain ⟨z,hz,xt⟩ := avoid
      exact (d.no_old_split h cap (f.terminal _ hz) xt cl res).elim
    · have low := (d.degrees h (cap _ d.hx) (cap _ d.hy)).2.2.2.2.1
      exact (blocked _ (mem_filter.mpr ⟨mem_insert_self ..,low⟩) (d.split_closed h cap cl)).elim

theorem LowSplitOn.small_orders (l : LowSplitOn G S) (h : CriticalOn G S)
    (cap : ∀ v ∈ S, degIn G S v ≤ 5) (c : HighClusters G S)
    (slots : ReservedOn G S E) : S.card = 5 ∨ S.card = 9 := by
  obtain ⟨Z,t,m,K,inst,R,p,size,cl,bound,cov⟩ := (l.all_of_reserved c slots).base l h cap c
  have := p.size
  by_cases two : 2 ≤ Z.card
  · have paired := fun {x a} (hx : x ∈ Z) (xa : markRep Z m x a) =>
      p.all_paired cov cl two slots c hx xa
    by_cases three : Z.card = 3
    · exact (p.paired_three_impossible cl slots cov paired size three).elim
    obtain ⟨x,y,xy,eq⟩ := card_eq_two.mp (show Z.card = 2 by omega)
    obtain ⟨g,f,e⟩ := p.lift_ends cl
    have hx : x ∈ Z := by rw [eq]; simp
    obtain ⟨b,xb,d⟩ := p.other_tip hx (f _ hx y)
    exfalso
    apply p.rule_out_unused cov f e cl two slots c hx xb
    intro u hu xu
    rw [eq,mem_insert,mem_singleton] at hu
    rw [hu.resolve_left xu.symm]
    exact d.ne
  · omega

theorem ProtectedReduction.small_orders [DecidableRel K.Adj] {P : Finset (Finset V)}
    (p : ProtectedReduction G S P t m K R) (slots : ReservedOn K R E) :
    R.card = 5 ∨ R.card = 9 :=
  p.split.small_orders p.critical p.cap (fun _ _ _ => p.high_cliques) slots

end BK9.V3
