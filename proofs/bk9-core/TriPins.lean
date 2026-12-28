import TriCredit

/-! A rainbow on a triple fixes the color of the unique port on its
smaller side. Two distinct bad permutations have only one such port. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

variable {Y : Finset V}

noncomputable def ask (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) : Request V :=
  ⟨fun f => ∃ x ∈ Y, ¬Set.InjOn f ↑(anchors G (highs G) x),
   fun Q => ∃ x ∈ Y, 0 < degIn G Q x⟩

theorem threeValues (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (F : Fits G six f) (m : x ∈ highs G) : f x < 3 := by
  obtain ⟨Q,i,T⟩ := cov _ (mem_filter.mp m).2
  obtain ⟨g,l,h⟩ := F _ T
  rw [h _ i]
  exact (shape T.size l).1 _ i

structure Choice (G : SimpleGraph V) [DecidableRel G.Adj] (Y Q : Finset V)
    (f : V → ℕ) : Prop where
  cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q
  fit : Fits G six f
  tri : Triple G Q
  three : ∀ x ∈ Y, degIn G (highs G) x = 3
  use : (ask G Y).usesQ Q

variable (C : Choice G Y Q f)
include C

theorem Choice.bad (l : g ∈ (ask G Y).loss Q f) :
    g ∈ six Q ∧ ∀ x ∈ Y, Set.InjOn (switch Q f g) ↑(anchors G (highs G) x) := by
  rw [Request.loss,ite_eq_left C.use] at l
  exact ⟨(mem_filter.mp l).1,fun x m => by_contra fun n => (mem_filter.mp l).2 ⟨x,m,n⟩⟩

theorem Choice.sameSide (l : g ∈ (ask G Y).loss Q f) (k : h ∈ (ask G Y).loss Q f)
    (m : x ∈ Y) (i : a ∈ Q) (j : b ∈ Q) (e : g a = h b)
    (ax : G.Adj x a) : G.Adj x b := by
  let W := anchors G (highs G) x
  have A := C.bad l
  have B := C.bad k
  have eq : W.image (switch Q f h) = range 3 := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun y s => mem_range.mpr
        (threeValues C.cov (C.fit.change C.tri B.1) (mem_anchors.mp s).1)
    rw [card_range,card_image_iff.mpr (B.2 x m)]
    exact (C.three x m).ge
  obtain ⟨y,p,d⟩ := mem_image.mp (show g a ∈ W.image (switch Q f h) by
    rw [eq]; exact mem_range.mpr ((shape C.tri.size A.1).1 _ i))
  by_cases u : y ∈ Q
  · rw [switch,ite_eq_left u,e] at d
    have r := (shape C.tri.size B.1).2.1 u j d
    exact r ▸ (mem_anchors.mp p).2
  have r := A.2 _ m p (mem_anchors.mpr ⟨highSub C.tri i,ax⟩)
    (by simpa [switch,u,i] using d)
  exact (u (r.symm ▸ i)).elim

theorem Choice.mark (m : x ∈ Y) (pos : 0 < degIn G Q x) (lt : degIn G Q x < 3) :
    ∃ a ∈ Q, (∀ b ∈ Q, G.Adj x b ↔ (if degIn G Q x = 1 then b = a else b ≠ a)) ∧
    ∀ g ∈ (ask G Y).loss Q f, ∀ h ∈ (ask G Y).loss Q f, g a = h a := by
  have pick : ∃ a ∈ Q, ∀ b ∈ Q, G.Adj x b ↔
      (if degIn G Q x = 1 then b = a else b ≠ a) := by
    by_cases one : degIn G Q x = 1
    · obtain ⟨a,e⟩ := card_eq_one.mp one
      have i := (mem_anchors.mp (show a ∈ anchors G Q x by simp [e])).1
      exact ⟨a,i,fun b j => by simpa [mem_anchors,j,one] using
        (show b ∈ anchors G Q x ↔ b = a by rw [e,mem_singleton])⟩
    have c : #(Q \ anchors G Q x) = 1 := by
      rw [card_sdiff_of_subset (show anchors G Q x ⊆ Q from filter_subset ..),C.tri.size]
      unfold degIn at *
      omega
    obtain ⟨a,e⟩ := card_eq_one.mp c
    have i := (mem_sdiff.mp (show a ∈ Q \ anchors G Q x by simp [e])).1
    refine ⟨a,i,fun b j => ?_⟩
    have t : b ∈ Q \ anchors G Q x ↔ b = a := by rw [e,mem_singleton]
    simp only [mem_sdiff,mem_anchors,j,true_and] at t
    rw [ite_eq_right one]; exact not_iff_not.mp (by simpa using t)
  obtain ⟨a,i,w⟩ := pick
  refine ⟨a,i,w,fun g l h k => ?_⟩
  obtain ⟨b,j,e⟩ := reads C.tri.size (C.bad k).1 _ ((shape C.tri.size (C.bad l).1).1 _ i)
  have iff : G.Adj x a ↔ G.Adj x b :=
    ⟨C.sameSide l k m i j e.symm,C.sameSide k l m j i e⟩
  rw [w _ i,w _ j] at iff
  have u : b = a := by split at iff <;> tauto
  exact e.symm.trans (congrArg h u)

theorem Choice.lossTwo (m : x ∈ Y) (pos : 0 < degIn G Q x) (lt : degIn G Q x < 3) :
    #((ask G Y).loss Q f) ≤ 2 := by
  obtain ⟨a,i,_,fix⟩ := C.mark m pos lt
  rcases ((ask G Y).loss Q f).eq_empty_or_nonempty with t|⟨g,l⟩
  · simp [t]
  obtain ⟨b,j,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a} : Finset V) < #Q by rw [card_singleton,C.tri.size]; decide)
  have d : a ≠ b := Ne.symm (mem_singleton.not.mp n)
  have inj : Set.InjOn (fun p : V → ℕ => p b) ↑((ask G Y).loss Q f) :=
    fun _ r _ s e => determine C.tri.size (C.bad r).1 (C.bad s).1 i j d (fix _ r _ s) e
  have sub : ((ask G Y).loss Q f).image (fun p => p b) ⊆ (range 3).erase (g a) := by
    intro c v
    obtain ⟨p,r,rfl⟩ := mem_image.mp v
    have sh := shape C.tri.size (C.bad r).1
    exact mem_erase.mpr ⟨fun e => d (sh.2.1 i j ((fix _ r _ l).trans e.symm)),
      mem_range.mpr (sh.1 _ j)⟩
  have t := card_le_card sub
  rw [card_image_iff.mpr inj,card_erase_of_mem
    (mem_range.mpr ((shape C.tri.size (C.bad l).1).1 _ i)),card_range] at t
  exact t

theorem Choice.coincide (m : x ∈ Y) (n : y ∈ Y) (pos : 0 < degIn G Q x)
    (lt : degIn G Q x < 3) (eq : degIn G Q x = degIn G Q y)
    (two : 2 ≤ #((ask G Y).loss Q f)) : anchors G Q x = anchors G Q y := by
  obtain ⟨a,i,u,p⟩ := C.mark m pos lt
  obtain ⟨b,j,v,q⟩ := C.mark n (eq ▸ pos) (eq ▸ lt)
  have same : a = b := by
    by_contra d
    have t : #((ask G Y).loss Q f) ≤ 1 :=
      card_le_one.mpr fun _ l _ k => determine C.tri.size (C.bad l).1 (C.bad k).1
        i j d (p _ l _ k) (q _ l _ k)
    omega
  subst b
  ext z
  simp only [mem_anchors]
  exact and_congr_right fun r => by rw [u _ r,v _ r,eq]

end Reopen.Door.Clear.Tri.Signed
