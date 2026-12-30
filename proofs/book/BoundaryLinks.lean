import BoundaryCover

/-! # The two-component alternative, independent of the direction of the contacts -/
namespace ThreeEdges.Boundary
open Function Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Fours ThreeEdges.Bits
open scoped Classical
variable {V T : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D H S L : Finset V} {x y : V} {w : V → ℤ} {a : ℕ} {c d : V → ℕ} {P R : Finset V} {z r : V}


def FreeAt (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (x : V) :=
  x ∈ R ∧ degIn G R x ≤ 2

namespace Cover

variable (k : Cover G R D P)
include k

theorem start_left (j : FreeAt G R y) (m : Responsive G P y) :
    ∃ c, FourOn G R c ∧ Level G R D c := by
  obtain ⟨c,p⟩ := k.start
  rcases k.either c p with v|v
  · exact ⟨c,p,v⟩
  obtain ⟨a,n,q⟩ := spare p y j.2
  exact ⟨_,q,(k.either _ q).resolve_right (v.breaks m p j.1 n)⟩

/-- Change x, then y. Only the second change can restore the first
equation. The two changes either agree or exchange colours. -/
theorem twice (p : FourOn G R c) (v : Level G R D c)
    (i : FreeAt G R x) (j : FreeAt G R y) (ne : x ≠ y)
    (b : Balanced G w D) (nx : weight G D w x ≠ 0) (m : Responsive G P y)
    (n : c x ≠ a) (q : FourOn G R (update c x a)) :
    (c x = c y ∧ weight G D w x = -weight G D w y) ∨
    (a = c y ∧ weight G D w x = weight G D w y) := by
  have z := (k.either _ q).resolve_left (v.breaks ⟨_,b,nx⟩ p i.1 n)
  obtain ⟨l,g,t⟩ := spare q y j.2
  have h := (k.either _ t).resolve_right (z.breaks m q j.1 g)
  have ha := q.bound _ i.1
  rw [update_self] at ha
  apply two_changes (F := l) nx (p.bound _ i.1) ha n
  intro u hu
  have e := v.local_sum h b (insert_subset i.1 (singleton_subset_iff.mpr j.1))
    (fun z a => by
      simp only [mem_insert,mem_singleton,not_or] at a
      rw [update_of_ne a.2,update_of_ne a.1]) hu
  simpa only [sum_insert (show x ∉ ({y} : Finset V) by simp [ne]),sum_singleton,
    update_of_ne ne,update_self] using e

theorem transfer (i : FreeAt G R x) (j : FreeAt G R y)
    (nx : Responsive G D x) (m : Responsive G P y) :
    Responsive G D y ∧ ¬G.Adj x y := by
  by_cases ne : x = y
  · subst y; exact ⟨nx,by simp⟩
  obtain ⟨c,p,v⟩ := k.start_left j m
  obtain ⟨a,n,q⟩ := spare p x i.2
  obtain ⟨w,b,l⟩ := nx
  have e := k.twice p v i j ne b l m n q
  refine ⟨⟨w,b,by rcases e with e|e <;> omega⟩,fun edge => ?_⟩
  have z := (e.resolve_left fun t => p.valid _ i.1 _ j.1 edge t.1).1
  have u := q.valid _ i.1 _ j.1 edge
  rw [update_self,update_of_ne (Ne.symm ne)] at u
  exact u z

theorem no_three (i : FreeAt G R x) (j : FreeAt G R y) (l : FreeAt G R z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (nx : Responsive G D x) (ny : Responsive G P y) (nz : Responsive G P z) : False := by
  obtain ⟨c,p,v⟩ := k.start_left j ny
  obtain ⟨a,n,q⟩ := spare p x i.2
  obtain ⟨t,m,r⟩ := spare p y j.2
  obtain ⟨w,b,h⟩ := nx
  have A := k.twice p v i j xy b h ny n q
  have B := k.twice p v i l xz b h nz n q
  have hy : weight G D w y ≠ 0 := by rcases A with A|A <;> omega
  exact incompatible h n m A B (k.twice p v j l yz b hy nz m r)

end Cover

noncomputable def responsiveEnds (G : SimpleGraph V) [DecidableRel G.Adj] (R D : Finset V) :=
  R.filter fun x => degIn G R x ≤ 2 ∧ Responsive G D x

theorem mem_ends : x ∈ responsiveEnds G R D ↔ FreeAt G R x ∧ Responsive G D x := by
  simp only [responsiveEnds,mem_filter,FreeAt,and_assoc]

theorem Cover.dichotomy (k : Cover G R D P) :
    responsiveEnds G R D = ∅ ∨ responsiveEnds G R P = ∅ ∨
    (responsiveEnds G R D = responsiveEnds G R P ∧
      (responsiveEnds G R D).card ≤ 2 ∧
      ∀ x ∈ responsiveEnds G R D, ∀ y ∈ responsiveEnds G R D, ¬G.Adj x y) := by
  rcases (responsiveEnds G R D).eq_empty_or_nonempty with e|⟨x,h⟩
  · exact .inl e
  rcases (responsiveEnds G R P).eq_empty_or_nonempty with e|⟨y,m⟩
  · exact .inr (.inl e)
  obtain ⟨i,n⟩ := mem_ends.mp h
  obtain ⟨j,v⟩ := mem_ends.mp m
  have same : responsiveEnds G R D = responsiveEnds G R P := by
    ext z
    rw [mem_ends,mem_ends]
    exact ⟨fun t => ⟨t.1,(k.rev.transfer j t.1 v t.2).1⟩,
      fun t => ⟨t.1,(k.transfer i t.1 n t.2).1⟩⟩
  refine .inr (.inr ⟨same,?_,fun a u b r => ?_⟩)
  · rw [same]
    have t : ((responsiveEnds G R P).erase x).card ≤ 1 := by
      apply card_le_one.mpr
      intro a f b g
      obtain ⟨ax,p⟩ := mem_erase.mp f
      obtain ⟨bx,q⟩ := mem_erase.mp g
      exact by_contra fun ne => k.no_three i (mem_ends.mp p).1 (mem_ends.mp q).1 ax.symm
        bx.symm ne n (mem_ends.mp p).2 (mem_ends.mp q).2
    rw [card_erase_of_mem (same ▸ h : x ∈ responsiveEnds G R P)] at t
    omega
  rw [same] at r
  exact (k.transfer (mem_ends.mp u).1 (mem_ends.mp r).1 (mem_ends.mp u).2 (mem_ends.mp r).2).2

end ThreeEdges.Boundary
