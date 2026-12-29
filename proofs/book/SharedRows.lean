import HallCore

/-! # Several components can use the very same agreement

Only the distinct requests inside a deficient family have to be
repaired. Outside we still allow rows of size two.
-/
namespace ThreeEdges.Borrow
open Finset SimpleGraph BK9 BK9.V3 ThreeEdges.Fours ThreeEdges.Cut ThreeEdges.Arrows
open scoped Classical
variable {T V : Type} [DecidableEq V] {G : SimpleGraph V} {R : T → Finset V}

theorem exact_cover [Finite T]
    (hall : ∀ A : Finset T, 2 * A.card ≤ (A.biUnion R).card) : Cover G R := by
  classical
  have p : Peak R ∅ := by
    refine ⟨fun A => ?_,fun _ _ => by simp⟩
    simp [deficit]
    have := hall A
    omega
  obtain ⟨P,w,k⟩ := p.reserve
  exact ⟨P,∅,w,by simp,fun i => .inr ⟨(k _ (notMem_empty i)).1,by simp⟩⟩

variable [Fintype V] [DecidableRel G.Adj] {S : Finset V}

variable {B : Finset (Row G (lo G S))} {M : Row G (lo G S) → Finset V}

theorem patch (m : Core G S) (two : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2)
    (rows : Rows G S M) (peak : Peak M B)
    (inside : ∀ t, R t ⊆ B.biUnion M)
    (ind : ∀ t, ∀ x ∈ R t, ∀ y ∈ R t, ¬G.Adj x y)
    (use : ∀ d ∈ B, ∃ i ∈ d.val, ∃ t, R t ⊆ anchors G (hi G S) i)
    (cov : Cover G R) : False := by
  classical
  obtain ⟨P,pack,out⟩ := peak.reserve
  let J := {d // d ∉ B}
  let Q : T ⊕ J → Finset V := Sum.elim R (fun j => P j.val)
  have sub (d) : M d ⊆ hi G S := by
    obtain ⟨i,_,h⟩ := rows.1 d
    exact h.trans (filter_subset ..)
  apply m.crit.bad
  apply colour_shared (R := Q) (L := lo G S) Subset.rfl two
    (fun x a y b z c => m.cluster x y z (high m a) (high m b) (high m c))
  · rintro (t|j)
    · exact (inside t).trans (biUnion_subset.mpr fun d _ => sub d)
    exact (pack.sub _).trans (sub _)
  · rintro (t|j)
    · exact ind t
    exact fun x a y b => rows.2 j.val x (pack.sub _ a) y (pack.sub _ b)
  · intro d
    by_cases h : d ∈ B
    · obtain ⟨i,a,t,k⟩ := use d h
      exact ⟨i,a,.inl t,k⟩
    obtain ⟨i,a,k⟩ := rows.1 d
    exact ⟨i,a,.inr ⟨d,h⟩,(pack.sub _).trans k⟩
  obtain ⟨F,U,f,good,hit⟩ := cov
  let W := U ∩ B.biUnion M
  let K : T ⊕ J → Finset V := Sum.elim F (fun j => P j.val)
  have sep (t) (j : J) {x} (a : x ∈ F t) (b : x ∈ P j.val) :=
    Finset.disjoint_left.mp (out _ j.property).2 b (inside t (f.sub _ a))
  refine ⟨K,W,⟨?_,?_⟩,fun x a y b => good _ (mem_inter.mp a).1 _ (mem_inter.mp b).1,?_⟩
  · rintro (t|j)
    · exact f.sub t
    exact Subset.rfl
  · rintro (t|i) (s|j) x a b
    · exact congrArg Sum.inl (f.unique a b)
    · exact (sep t j a b).elim
    · exact (sep s i b a).elim
    exact congrArg Sum.inr (Subtype.ext (pack.unique a b))
  rintro (t|j)
  · rcases hit t with ⟨x,a,y,b,n,k,l⟩|⟨c,d⟩
    · exact .inl ⟨x,a,y,b,n,mem_inter.mpr ⟨k,inside t a⟩,mem_inter.mpr ⟨l,inside t b⟩⟩
    exact .inr ⟨c,Disjoint.mono_right inter_subset_left d⟩
  exact .inr ⟨(out _ j.property).1,Disjoint.mono_right inter_subset_right (out _ j.property).2⟩


/-- Even after merging components into common requests, Hall must fail
inside. If the requests have size at least three, it fails by at least
two. No size requirement on the original rows outside. -/
theorem shared_shortage [Finite T]
    (m : Core G S) (two : ∀ x ∈ hi G S, degIn G (hi G S) x ≤ 2)
    (rows : Rows G S M) (peak : Peak M B)
    (inside : ∀ t, R t ⊆ B.biUnion M)
    (ind : ∀ t, ∀ x ∈ R t, ∀ y ∈ R t, ¬G.Adj x y)
    (use : ∀ d ∈ B, ∃ i ∈ d.val, ∃ t, R t ⊆ anchors G (hi G S) i)
    (e : ℕ) (cost : e = 0 ∨ (e = 1 ∧ ∀ t, 3 ≤ (R t).card)) :
    ∃ A : Finset T, (A.biUnion R).card + e < 2 * A.card := by
  classical
  by_contra! hall
  apply patch m two rows peak inside ind use
  rcases cost with rfl|⟨rfl,large⟩
  · exact exact_cover (by simpa using hall)
  have sub (t) : R t ⊆ hi G S := by
    apply (inside t).trans
    apply biUnion_subset.mpr
    intro d _
    obtain ⟨i,_,h⟩ := rows.1 d
    exact h.trans (filter_subset ..)
  exact almost sub two (fun x a y b z c => m.cluster x y z (high m a) (high m b) (high m c))
    ind large hall

end ThreeEdges.Borrow
