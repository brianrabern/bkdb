import Partition.Moves

/-! # A353 v2 V §4. Forward traces of label supports -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {B R P : Finset V} {i j x w : V}
  {F L N : Book V} {p q r : Position V}

/-- Index i, if present, persists with a possibly smaller union of
occupants and their ambient completions. -/
def Carries (G : SimpleGraph V) (F L : Book V) (i : V) : Prop :=
  ∀ Q z, F i = some (Q,z) → ∃ R u, L i = some (R,u) ∧ support G R ⊆ support G Q

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Carries.of_keep (keep : ∀ Q z, F i = some (Q,z) → L i = some (Q,z)) :
    Carries G F L i := fun Q z mem => ⟨Q,z,keep Q z mem,Set.Subset.rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Carries.same (G : SimpleGraph V) (F : Book V) (i : V) : Carries G F F i :=
  .of_keep fun _ _ mem => mem

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Carries.trans (a : Carries G F L i) (b : Carries G L N i) : Carries G F N i := by
  intro Q z mem
  obtain ⟨R,u,hit,sub⟩ := a _ _ mem
  obtain ⟨P,v,hv,sub'⟩ := b _ _ hit
  exact ⟨P,v,hv,sub'.trans sub⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Well.same (well : Well G B F) {z u : V} (a : F i = some (R,z))
    (b : F j = some (P,u)) (xr : x ∈ R) (xp : x ∈ P) : i = j ∧ R = P := by
  have eq : i = j := by
    by_contra diff
    exact disjoint_left.mp (well.apart _ _ _ _ _ _ a b diff) xr xp
  subst j
  rw [a] at b
  cases b
  exact ⟨rfl,rfl⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem carries_revise (four : G.IsNClique 4 R) (wr : Completes G R w)
    (ok : Permitted G (insert w R) x)
    (only : ∀ Q z, F i = some (Q,z) → x ∈ Q → Q = R) :
    Carries G F (revise F w x) i := by
  intro Q z mem
  by_cases hit : x ∈ Q
  · have eq := only Q z mem hit
    subst Q
    refine ⟨(insert w R).erase x,x, by simp [revise,mem,hit],?_⟩
    intro v hv
    have sub := ok.shrink (x := w) (four.insert wr) hv
    rw [erase_insert wr.outside] at sub
    exact sub
  exact ⟨Q,z,by simp [revise,mem,hit],Set.Subset.rfl⟩

theorem Protected.carries (a : Protected G p j x R) (m : Reverse.Minimum G)
    (h : Good G p) (wr : Completes G R w) (i : V) :
    Carries G p.left (p.exchange x w).left i ∧ Carries G p.right (p.exchange x w).right i := by
  have swapped := a.swap m h wr
  have both := a.paired m h wr
  constructor
  · apply carries_revise both.left wr swapped.permit
    intro Q z mem hit
    obtain ⟨u,lab⟩ := a.labelled
    exact (h.left.same mem lab hit a.xr).2
  apply carries_revise both.right both.xp swapped.reverse
  intro Q z mem hit
  have label := h.right.label _ _ _ mem
  exact h.primary.opp_coincide m.degree_le a.high.mem (a.high.saves m h.primary)
    label.sub label.four hit (wr _ a.xr).symm

theorem Local.carries (a : Local G p q) (m : Reverse.Minimum G) (h : Good G p) (i : V) :
    Carries G p.left q.left i ∧ Carries G p.right q.right i := by
  cases a with
  | release _ _ hole _ no free same perm =>
    exact ⟨(h.primary.revise m h.left hole no free same perm).2 i,Carries.same _ _ _⟩
  | _ => exact ⟨Carries.same _ _ _,Carries.same _ _ _⟩

theorem Preliminary.carries (a : Preliminary G p q) (m : Reverse.Minimum G) (h : Good G p)
    (i : V) : Carries G p.left q.left i ∧ Carries G p.right q.right i := by
  obtain ⟨r,step,_,_,_,left,right,_⟩ := a
  have old : Carries G p.left r.left i ∧ Carries G p.right r.right i := by
    rcases step with f | f
    · exact f.carries m h i
    exact (f.carries m h.flip i).symm
  exact ⟨old.1.trans (.of_keep (left.keep i)),old.2.trans (.of_keep (right.keep i))⟩

end BK9.V3.Partition
