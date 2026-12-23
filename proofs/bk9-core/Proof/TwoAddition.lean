import SinglePair

/-! # IX §4. Two genuinely new edges from a least frequent contact -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G H : SimpleGraph V}
variable [DecidableRel G.Adj] {S C A B X : Finset V} {P : Finset (Finset V)}
variable {x y u v : V}

structure DoubleData (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (C A B : Finset V) (x : V) : Prop where
  cycle : CycleData G S P C
  a : A ∈ pairs G S C
  b : B ∈ pairs G S C
  ne : A ≠ B
  xa : x ∈ A
  least : ∀ v ∈ touching G (S \ C) C, degIn G C x ≤ degIn G C v

structure TwoProjection (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (C A B : Finset V) (x : V) (H : SimpleGraph V)
    (X : Finset V) : Prop extends DoubleData G S P C A B x, Projection G S H X where
  off : X ⊆ S \ C
  star : NewStar G H X x B

omit [Finite V] in
theorem CycleData.choose_pair (p : CycleData G S P C)
    (different : ¬ ∃ A ∈ pairs G S C, ∀ B ∈ pairs G S C, B = A) :
    ∃ A B x, DoubleData G S P C A B x := by
  obtain ⟨Q,q⟩ := p.pairs_ne
  have some := card_pos.mp (show 0 < Q.card by rw [p.pair_size q];decide)
  obtain ⟨x,hx,least⟩ := exists_min_image _ (degIn G C) (some.mono (pair_touches q))
  obtain ⟨A,a,xa⟩ := touching_pair hx
  have other : ¬ ∀ B ∈ pairs G S C, B = A := fun h => different ⟨A,a,h⟩
  push Not at other
  obtain ⟨B,b,ne⟩ := other
  exact ⟨A,B,x,p,a,b,ne.symm,xa,least⟩

namespace DoubleData
variable (p : DoubleData G S P C A B x)
include p

omit [Finite V] in
theorem tx : x ∈ touching G (S \ C) C := pair_touches p.a p.xa

theorem out : x ∉ B := disjoint_left.mp (p.cycle.disjoint_pairs p.a p.b p.ne) p.xa

theorem absent (hy : y ∈ B) : ¬ G.Adj x y := p.cycle.apart p.a p.b p.ne p.xa hy

/-- Criticality of the extracted witness forces both prescribed edges.
Keeping just one would contradict pair separation. -/
theorem project : ∃ H X, TwoProjection G S P C A B x H X := by
  classical
  let K : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∨ (u = x ∧ v ∈ B) ∨ (v = x ∧ u ∈ B)
    symm := by
      constructor
      rintro u v (e | e | e)
      · exact .inl e.symm
      · exact .inr (.inr e)
      · exact .inr (.inl e)
    loopless := by
      constructor
      rintro u (e | k | k)
      · exact e.ne rfl
      all_goals exact p.out (k.1 ▸ k.2)
  }
  have bad : ¬ ColOn K (S \ C) 4 := by
    rintro ⟨c,hc,ok⟩
    have col : FourOn G (S \ C) c := ⟨hc,fun _ i _ j e => ok _ i _ j (.inl e)⟩
    obtain ⟨v,hv,eq⟩ := mem_image.mp ((p.cycle.pair_colours p.b col).2 x p.tx)
    exact ok x (mem_touching.mp p.tx).1 v (mem_touching.mp (pair_touches p.b hv)).1
      (.inr (.inl ⟨rfl,hv⟩)) eq.symm
  obtain ⟨X,off,H,le,cr,support⟩ := exists_criticalOn bad
  have all (v) (hv : v ∈ B) : H.Adj x v := by
    by_contra no
    have one : (B.erase v).card = 1 := by rw [card_erase_of_mem hv,p.cycle.pair_size p.b]
    obtain ⟨w,eq⟩ := card_eq_one.mp one
    have wb := (mem_erase.mp (show w ∈ B.erase v by rw [eq];simp)).2
    obtain ⟨c,col,diff⟩ := p.cycle.separate p.tx (pair_touches p.b wb)
      (by rintro rfl;exact p.out wb)
    have forced (u) (hu : u ∈ B) (e : H.Adj x u) : c x ≠ c u := by
      have ne : u ≠ v := fun a => no (a ▸ e)
      have k := mem_erase.mpr ⟨ne,hu⟩
      rw [eq,mem_singleton] at k
      exact k.symm ▸ diff
    apply cr.bad
    refine ⟨c,fun _ h => col.bound _ (off h),?_⟩
    intro i hi j hj e
    rcases le e with old | ⟨rfl,hit⟩ | ⟨rfl,hit⟩
    · exact col.valid _ (off hi) _ (off hj) old
    · exact forced _ hit e
    · exact (forced _ hit e.symm).symm
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < B.card by rw [p.cycle.pair_size p.b];decide)
  have star : NewStar G H X x B := by
    refine ⟨(support (all v hv)).1,fun _ h => (support (all _ h)).2,p.out,?_⟩
    intro i _ j _
    constructor
    · exact fun h => (le h.1).resolve_left h.2
    · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩)
      · exact ⟨all _ h,p.absent h⟩
      · exact ⟨(all _ h).symm,fun e => p.absent h e.symm⟩
  have sub := Finset.ssubset_of_subset_of_ssubset off
    (sdiff_ssubset p.cycle.sub p.cycle.comp.nonempty)
  exact ⟨H,X,p,⟨sub,cr,star.high_ends (p.cycle.high p.tx)
    (fun _ h => p.cycle.high (pair_touches p.b h))⟩,off,star⟩

end DoubleData
end BK9.V3.Static
