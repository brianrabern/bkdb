import TwoExits
import TreePaint

/-! # Two exits force four colours on the exterior

Choose either target z. If w has three neighbours in B, use them and z.
If w has two, use both targets. These statements concern all colourings of B.
-/

namespace ThreeEdges.TwoExits
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type} [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
    {S B T D : Finset V} {w u z v t : V}

structure Boundary (K : SimpleGraph V) [DecidableRel K.Adj]
    (T S B : Finset V) (w u z v t : V) : Prop where
  crit : CriticalOn K T
  cap : ∀ a ∈ T, degIn K T a ≤ 5
  wt : w ∈ T
  cov : T.erase w = S ∪ B
  dis : Disjoint S B
  cut : crossing K S B = 2
  uz : (u,z) ∈ cutEdges K S B
  vt : (v,t) ∈ cutEdges K S B
  ne : z ≠ t

/-- Each of these four degree-at-most-three vertices must receive a
different colour in every colouring. -/
structure FourForced (K : SimpleGraph V) [DecidableRel K.Adj] (B D : Finset V) : Prop where
  sub : D ⊆ B
  size : D.card = 4
  small : ∀ y ∈ D, degIn K B y ≤ 3
  full : ∀ c, FourOn K B c → range 4 ⊆ D.image c

namespace Boundary
variable (h : Boundary K T S B w u z v t)
include h

theorem left : S.Nonempty := ⟨u,(mem_cutEdges.mp h.uz).1⟩
theorem right : B.Nonempty := ⟨z,(mem_cutEdges.mp h.uz).2.1⟩
theorem out : w ∉ S ∪ B := h.cov ▸ notMem_erase w T
theorem wb : w ∉ B := fun i => h.out (mem_union_right _ i)
theorem ws : w ∉ S := fun i => h.out (mem_union_left _ i)
theorem all : T = insert w S ∪ B := by rw [insert_union,← h.cov,insert_erase h.wt]
theorem sub : B ⊆ T := h.all.symm ▸ subset_union_right
theorem high : degIn K T w = 5 :=
  (rigid h.crit h.cov h.wt h.dis h.left h.right h.cut (h.cap _ h.wt)).1

theorem reverse : Boundary K T S B w v t u z :=
  ⟨h.crit,h.cap,h.wt,h.cov,h.dis,h.cut,h.vt,h.uz,h.ne.symm⟩

theorem miss : ¬ K.Adj w z := by
  obtain ⟨us,zb,e⟩ := mem_cutEdges.mp h.uz
  exact (avoids h.crit h.cov h.wt h.dis h.left h.right h.cut (h.cap _ h.wt) us zb e).2

theorem edges : ({(u,z),(v,t)} : Finset (V × V)) = cutEdges K S B := by
  apply eq_of_subset_of_card_le (insert_subset h.uz (singleton_subset_iff.mpr h.vt))
  rw [card_cutEdges,h.cut,card_pair (show (u,z) ≠ (v,t) from fun p => h.ne (Prod.mk.inj p).2)]

theorem contact {a} (ab : a ∈ B) :
    (∃ i ∈ insert w S, K.Adj i a) ↔ a ∈ anchors K B w ∨ a = z ∨ a = t := by
  obtain ⟨us,_,uz⟩ := mem_cutEdges.mp h.uz
  obtain ⟨vs,_,vt⟩ := mem_cutEdges.mp h.vt
  constructor
  · rintro ⟨i,hi,e⟩
    rcases mem_insert.mp hi with rfl | is
    · exact .inl (mem_anchors.mpr ⟨ab,e⟩)
    have hit := h.edges.ge (show (i,a) ∈ cutEdges K S B from mem_cutEdges.mpr ⟨is,ab,e⟩)
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hit
    exact .inr (hit.imp And.right And.right)
  rintro (k | rfl | rfl)
  · exact ⟨w,mem_insert_self ..,(mem_anchors.mp k).2⟩
  · exact ⟨u,mem_insert_of_mem us,uz⟩
  exact ⟨v,mem_insert_of_mem vs,vt⟩

theorem force_colours (low : ∀ y ∈ B, (∃ i ∈ insert w S, K.Adj i y) → degIn K T y = 4) :
    ∃ D, FourForced K B D ∧ z ∈ D ∧ anchors K B w ⊆ D ∧
      (∀ y ∈ D, ∃ i ∈ insert w S, K.Adj i y) ∧
      (degIn K B w = 3 → t ∉ D) := by
  have zb : z ∈ B := (mem_cutEdges.mp h.uz).2.1
  have tb : t ∈ B := (mem_cutEdges.mp h.vt).2.1
  have small (y) (yb : y ∈ B) (hit : ∃ i ∈ insert w S, K.Adj i y) : degIn K B y ≤ 3 := by
    obtain ⟨i,hi,e⟩ := hit
    have strict : anchors K B y ⊂ anchors K T y :=
      (ssubset_iff_of_subset (filter_subset_filter _ h.sub)).mpr
        ⟨i,mem_anchors.mpr ⟨h.all.ge (mem_union_left _ hi),e.symm⟩,fun k =>
          disjoint_left.mp (disjoint_insert_left.mpr ⟨h.wb,h.dis⟩) hi (mem_anchors.mp k).1⟩
    have lt : degIn K B y < degIn K T y := card_lt_card strict
    rw [low y yb ⟨i,hi,e⟩] at lt
    omega
  have nz : z ∉ anchors K B w := fun a => h.miss (mem_anchors.mp a).2
  have nt : t ∉ anchors K B w := fun a => h.reverse.miss (mem_anchors.mp a).2
  rcases (rigid h.crit h.cov h.wt h.dis h.left h.right h.cut (h.cap _ h.wt)).2 with s | s
  · let D := insert z (insert t (anchors K B w))
    have sub : D ⊆ B := insert_subset zb (insert_subset tb (filter_subset ..))
    have size : D.card = 4 := by
      have two : (anchors K B w).card = 2 := s.two
      simp [D,h.ne,nz,nt,two]
    have hit (y) (hy : y ∈ D) : ∃ i ∈ insert w S, K.Adj i y := by
      rw [h.contact (sub hy)]
      simp only [D,mem_insert] at hy
      tauto
    refine ⟨D,⟨sub,size,fun y hy => small _ (sub hy) (hit _ hy),?_⟩,mem_insert_self ..,
      (subset_insert ..).trans (subset_insert ..),hit,fun eq => by have := s.two; omega⟩
    intro c hc
    apply (eq_of_subset_of_card_le (show D.image c ⊆ range 4 from image_subset_iff.mpr
      (fun y hy => mem_range.mpr (hc.bound _ (sub hy)))) ?_).ge
    have inj : Set.InjOn c ↑D := by
      intro a ha b hb same
      obtain ⟨i,hi,e⟩ := hit a ha
      obtain ⟨j,hj,f⟩ := hit b hb
      have eq : (a,i) = (b,j) := s.rain c hc
        (mem_cutEdges.mpr ⟨sub ha,hi,e.symm⟩) (mem_cutEdges.mpr ⟨sub hb,hj,f.symm⟩) same
      exact (Prod.mk.inj eq).1
    rw [card_image_of_injOn inj,size,card_range]
  let D := insert z (anchors K B w)
  have sub : D ⊆ B := insert_subset zb (filter_subset ..)
  have size : D.card = 4 := by
    unfold D
    rw [card_insert_of_notMem nz]
    exact congrArg Nat.succ s.three
  have hit (y) (hy : y ∈ D) : ∃ i ∈ insert w S, K.Adj i y := by
    rw [h.contact (sub hy)]
    exact (mem_insert.mp hy).elim (fun eq => .inr (.inl eq)) Or.inl
  refine ⟨D,⟨sub,size,fun y hy => small _ (sub hy) (hit _ hy),?_⟩,mem_insert_self ..,
    subset_insert ..,hit,fun _ => by simp [D,h.ne.symm,nt]⟩
  intro c hc i hi
  by_contra no
  have miss (y) (hy : y ∈ D) : c y ≠ i := fun e => no (mem_image.mpr ⟨_,hy,e⟩)
  have col := Support.Policy.Paint.extend hc h.wb (mem_range.mp hi)
    (fun y hy e => miss y (mem_insert_of_mem (mem_anchors.mpr ⟨hy,e⟩)))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (anchors K S w).card by
    change 0 < degIn K S w; rw [s.two]; decide)
  have eq := s.mono _ col (w,a) (mem_cutEdges.mpr ⟨mem_insert_self ..,mem_anchors.mp ha⟩)
    (z,u) (mem_cutEdges.mpr ⟨mem_insert_of_mem zb,(mem_cutEdges.mp h.uz).1,
      (mem_cutEdges.mp h.uz).2.2.symm⟩)
  exact miss z (mem_insert_self ..) (by simpa [show z ≠ w from fun e => h.wb (e ▸ zb)] using eq.symm)

end Boundary
end ThreeEdges.TwoExits
