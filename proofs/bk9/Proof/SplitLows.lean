import LowSplit

/-! # The low vertices induce a disjoint union of cliques -/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [dec : DecidableRel G.Adj]
    {S T : Finset V} {x y u v : V}

namespace LowTriangle
variable (d : LowTriangle G S T x y) (h : CriticalOn G S) (cap : ∀ a ∈ S, degIn G S a ≤ 5)
include d

theorem high_cases (hv : HighAt G S v) :
    v = x ∨ v = y ∨ v ∈ rest S T x y := by
  by_cases a : v = x
  · exact .inl a
  by_cases b : v = y
  · exact .inr (.inl b)
  have out : v ∉ T := by
    intro m
    have := (mem_filter.mp (d.low m)).2
    have := hv.2
    omega
  exact .inr (.inr (mem_sdiff.mpr ⟨hv.1,by simp [a,b,out]⟩))

theorem no_cross (hu : u ∈ T) (hv : v ∈ rest S T x y) : ¬ G.Adj u v := by
  intro e
  have mem : v ∈ anchors G S u := mem_anchors.mpr ⟨(mem_sdiff.mp hv).1,e⟩
  rw [d.neighbors hu] at mem
  exact (mem_sdiff.mp hv).2 (mem_erase.mp mem).2

include h cap in
theorem low_cases (hv : v ∈ lowPart G 4 S) : v ∈ T ∨ v ∈ rest S T x y := by
  classical
  obtain ⟨dx,dy,_⟩ := d.degrees h (cap _ d.hx) (cap _ d.hy)
  obtain ⟨hs,dv⟩ := mem_filter.mp hv
  by_cases mem : v ∈ T
  · exact .inl mem
  refine .inr (mem_sdiff.mpr ⟨hs,?_⟩)
  simp only [mem_insert]
  rintro (rfl | rfl | a) <;> first | omega | exact mem a

end LowTriangle

theorem LowSplitOn.low_cliques (l : LowSplitOn G S) :
    ∀ a ∈ lowPart G 4 S, ∀ b ∈ lowPart G 4 S, ∀ c ∈ lowPart G 4 S,
    a ≠ c → G.Adj a b → G.Adj b c → G.Adj a c := by
  classical
  revert dec
  induction l with
  | five size cl =>
    intro _ a ha _ _ c hc n _ _
    exact cl _ (mem_filter.mp ha).1 _ (mem_filter.mp hc).1 n
  | @split G S T x y inst d h cap _ ih =>
    intro de a ha b hb c hc n ab bc
    have same : de = inst := Subsingleton.elim _ _
    subst de
    rcases d.low_cases h cap hb with bt | br
    · rcases d.low_cases h cap ha with at' | ar
      · rcases d.low_cases h cap hc with ct | cr
        · exact d.clique _ at' _ ct n
        · exact (d.no_cross bt cr bc).elim
      · exact (d.no_cross bt ar ab.symm).elim
    · rcases d.low_cases h cap ha with at' | ar
      · exact (d.no_cross at' br ab).elim
      rcases d.low_cases h cap hc with ct | cr
      · exact (d.no_cross ct br bc.symm).elim
      have j := d.reverse_join h
      have low {v} (vr : v ∈ LowTriangle.rest S T x y) (vl : v ∈ lowPart G 4 S) :
          v ∈ lowPart (LowTriangle.reduced G S T x y) 4 (insert x (LowTriangle.rest S T x y)) :=
        mem_filter.mpr ⟨mem_insert_of_mem vr,
          (j.deg_split_interior vr).symm.trans (mem_filter.mp vl).2⟩
      exact (j.interior _ ar _ cr).mp
        (ih _ (low ar ha) _ (low br hb) _ (low cr hc) n
          ((j.interior _ ar _ br).mpr ab) ((j.interior _ br _ cr).mpr bc))

end BK9.V3
