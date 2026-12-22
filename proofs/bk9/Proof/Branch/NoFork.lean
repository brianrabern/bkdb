import Branch.Cycle

/-! Preservation of the path and triangle conditions, followed by the induction step. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y


theorem chain : Chain J := by
  refine ⟨fun i j k l => f.two i j k l,?_,?_⟩
  · intro a b c w ra rb rc ab ac bc wa wb wc
    have n : x ∉ ({a,b,c} : Finset V) := by
      apply f.outside
      · intro v m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl <;> assumption
      intro v m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact ⟨b,by simp,c,by simp,bc.1,ab,ac⟩
      · exact ⟨a,by simp,c,by simp,ac.1,ab.symm,bc⟩
      exact ⟨a,by simp,b,by simp,ab.1,ac.symm,bc.symm⟩
    simp only [mem_insert,mem_singleton,not_or,← ne_eq] at n
    obtain ⟨na,nb,nc⟩ := n
    by_cases nw : w = x
    · subst w
      rcases f.eitherSide wa wb ab.1 with h|h
      · exact f.noThird ra rb rc na.symm nb.symm nc.symm ab ac bc.1 h
      exact f.noThird rb ra rc nb.symm na.symm nc.symm ab.symm bc ac.1 h
    exact f.M.chain.fan (f.hi ra) (f.hi rb) (f.hi rc)
      (old na.symm nb.symm ab) (old na.symm nc.symm ac) (old nb.symm nc.symm bc)
      (old nw na.symm wa) (old nw nb.symm wb) (old nw nc.symm wc)
  intro S nonempty hi d
  have n := f.outside S hi d
  have out (i) (mi : i ∈ S) : i ≠ x := fun h => n (h ▸ mi)
  have up (i) (mi : i ∈ S) (j) (mj : j ∈ S) (e : OAdj J i j) := old (out _ mi) (out _ mj) e
  have hi' (i) (m : i ∈ S) := f.hi (hi i m)
  have d' (i) (m : i ∈ S) : Two E S i := by
    obtain ⟨b,mb,c,mc,bc,ib,ic⟩ := d i m
    exact ⟨b,mb,c,mc,bc,up _ m _ mb ib,up _ m _ mc ic⟩
  obtain ⟨a,ma⟩ := nonempty
  obtain ⟨b,mb,c,mc,bc,ab,ac⟩ := d _ ma
  have e := f.M.chain.force (hi' _ ma) (hi' _ mb) (hi' _ mc)
    (up _ ma _ mb ab) (up _ ma _ mc ac) bc S ma hi' d'
  refine ⟨a,ma,b,mb,c,mc,ab,ac,?_⟩
  obtain ⟨i,mi,j,mj,ij,bi,bj⟩ := d _ mb
  by_cases l : c = i
  · rwa [l]
  by_cases r : c = j
  · rwa [r]
  exact False.elim (f.M.chain.two (hi' _ mb) (hi' _ mc) (hi' _ mi) (hi' _ mj)
    e (up _ mb _ mi bi) (up _ mb _ mj bj) l r ij)

theorem impossible : False := by
  have m : Hyp J := ⟨f.bound,f.chain⟩
  obtain ⟨K,sz,cl⟩ := f.ih J f.smaller m
  have hx : x ∈ K := by
    by_contra n
    exact f.nk ⟨K,sz,oclique_of_ident cl n⟩
  have r := b1_all_rem m sz cl hx f.rx
  have cl' : OClique J (K.erase x) :=
    fun i mi j mj => cl _ (mem_erase.mp mi).2 _ (mem_erase.mp mj).2
  apply no_five f.M f.nk f.ih (Q := K.erase x) (by rw [card_erase_of_mem hx,sz])
    (oclique_of_ident cl' (notMem_erase x K))
  intro i mi
  obtain ⟨n,l⟩ := mem_erase.mp mi
  exact (f.back (r _ l) n).1

end Fork
end BK9.Branch
