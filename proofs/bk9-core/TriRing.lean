import TriClusters

/-! What two bad permutations force on a two-triangle component. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

/-- Connectivity after deleting any set of at most two vertices. -/
def Robust (G : SimpleGraph V) := ∀ S : Finset V, #S ≤ 2 → ConnOn G (univ \ S)

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  cap : Cap G
  free : G.CliqueFree 5
  cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q
  robust : Robust G

def meets (G : SimpleGraph V) (U Q : Finset V) :=
  ∃ x ∈ U, ∃ a ∈ Q, G.Adj x a

noncomputable def near (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  univ.filter fun Q => Triple G Q ∧ meets G U Q

structure Span (G : SimpleGraph V) [DecidableRel G.Adj] (U Q R : Finset V) : Prop where
  frame : Frame G
  mem : U ∈ pieces G
  left : Triple G Q
  right : Triple G R
  ne : Q ≠ R
  sub : ∀ x ∈ U, anchors G (highs G) x ⊆ Q ∪ R
  single : ∀ x ∈ U, Single G Q x
  other : ∀ x ∈ U, Single G R x

noncomputable def rejects (G : SimpleGraph V) [DecidableRel G.Adj]
    (U Q : Finset V) (f : V → ℕ) :=
  (six Q).filter fun g => ¬ListCol G U (lists G (switch Q f g))

omit [DecidableRel G.Adj] in
theorem Robust.three (H : Robust G) (n : D.Nonempty) (o : ∃ y ∉ D, y ∉ S)
    (small : #S ≤ 2) (dis : Disjoint D S)
    (stop : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ D ∨ y ∈ S) : False := by
  obtain ⟨y,k,t⟩ := o
  have s : D ⊆ univ \ S := fun z l => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp dis l⟩
  obtain ⟨x,l,z,m,i,e⟩ := exists_crossing (H _ small) s n (mem_sdiff.mpr ⟨mem_univ y,t⟩) k
  exact (mem_sdiff.mp m).2 ((stop _ l _ e).resolve_left i)

theorem pieceLow (m : U ∈ pieces G) (l : x ∈ U) : x ∉ highs G :=
  (mem_sdiff.mp (splitDegree m l).2).2

theorem pieceClosed (m : U ∈ pieces G) (l : x ∈ U) (e : G.Adj x y) :
    y ∈ U ∨ y ∈ highs G := by
  by_cases t : y ∈ highs G
  · exact .inr t
  obtain ⟨r,_,rfl⟩ := mem_image.mp m
  exact .inl (inRegion.mpr ((inRegion.mp l).tail ⟨e,mem_sdiff.mpr ⟨mem_univ _,t⟩⟩))

omit [DecidableEq V] in
theorem highSub (T : Triple G Q) : Q ⊆ highs G :=
  fun _ m => mem_filter.mpr ⟨mem_univ _,T.high _ m⟩

theorem Span.off (P : Span G U Q R) (m : b ∈ R) : b ∉ Q :=
  fun i => P.ne (P.left.same P.right i m)

theorem Span.rev (P : Span G U Q R) : Span G U R Q :=
  ⟨P.frame,P.mem,P.right,P.left,P.ne.symm,fun x m => union_comm Q R ▸ P.sub x m,P.other,P.single⟩

theorem Span.small (P : Span G U Q R) (m : x ∈ U) :
    degIn G (highs G) x ≤ 2 := by
  let A := anchors G (highs G) x
  have l : #(A ∩ Q) ≤ 1 := card_le_one.mpr fun _ h _ k =>
    P.single x m _ (mem_inter.mp h).2 _ (mem_inter.mp k).2
      (mem_anchors.mp (mem_inter.mp h).1).2.symm (mem_anchors.mp (mem_inter.mp k).1).2.symm
  have r : #(A ∩ R) ≤ 1 := card_le_one.mpr fun _ h _ k =>
    P.other x m _ (mem_inter.mp h).2 _ (mem_inter.mp k).2
      (mem_anchors.mp (mem_inter.mp h).1).2.symm (mem_anchors.mp (mem_inter.mp k).1).2.symm
  have sub : A ⊆ A ∩ Q ∪ A ∩ R := fun _ h =>
    mem_union.mpr ((mem_union.mp (P.sub _ m h)).imp
      (fun i => mem_inter.mpr ⟨h,i⟩) (fun i => mem_inter.mpr ⟨h,i⟩))
  exact (card_le_card sub).trans (card_union_le .. |>.trans (by omega))

omit [DecidableEq V] in
theorem extColors (p : Paint G f) (e : lists G f x = lists G f y)
    (a : z ∈ anchors G (highs G) x) : ∃ b ∈ anchors G (highs G) y, f b = f z := by
  apply mem_image.mp
  by_contra n
  have h : f z ∈ lists G f y :=
    mem_sdiff.mpr ⟨mem_range.mpr (p.1 _ (mem_anchors.mp a).1),n⟩
  rw [← e] at h
  exact (mem_sdiff.mp h).2 (mem_image_of_mem _ a)


structure Trial (G : SimpleGraph V) [DecidableRel G.Adj] (U Q R : Finset V)
    (f : V → ℕ) : Prop extends Span G U Q R where
  fits : Fits G six f
  many : 2 ≤ #(rejects G U Q f)

variable (P : Trial G U Q R f)
include P

theorem Trial.ink (l : g ∈ rejects G U Q f) : Paint G (switch Q f g) :=
  (fullMenu P.frame.cov).paint (P.fits.change P.left (mem_filter.mp l).1)

theorem Trial.pin (i : a ∈ Q) (j : c ∈ Q)
    (one : ∀ g ∈ rejects G U Q f, ∀ h ∈ rejects G U Q f, g a = h a)
    (two : ∀ g ∈ rejects G U Q f, ∀ h ∈ rejects G U Q f, g c = h c) : a = c := by
  by_contra ne
  have u : #(rejects G U Q f) ≤ 1 := card_le_one.mpr fun g l h m =>
    determine P.left.size (mem_filter.mp l).1 (mem_filter.mp m).1 i j ne
      (one g l h m) (two g l h m)
  have := P.many
  omega

theorem Trial.fiber (i : a ∈ Q) (b : ℕ) (fixed : ∀ g ∈ rejects G U Q f, g a = b) :
    #(rejects G U Q f) ≤ 2 := by
  obtain ⟨c,j,d⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a} : Finset V) < #Q by rw [card_singleton,P.left.size]; decide)
  have ne : a ≠ c := fun e => d (mem_singleton.mpr e.symm)
  have inj : Set.InjOn (fun g : V → ℕ => g c) ↑(rejects G U Q f) :=
    fun _ l _ m e => determine P.left.size (mem_filter.mp l).1 (mem_filter.mp m).1
      i j ne ((fixed _ l).trans (fixed _ m).symm) e
  have sub : (rejects G U Q f).image (fun g => g c) ⊆ (range 3).erase b := by
    intro t mt
    obtain ⟨g,l,rfl⟩ := mem_image.mp mt
    have k := shape P.left.size (mem_filter.mp l).1
    exact mem_erase.mpr ⟨fun e => ne (k.2.1 i j ((fixed _ l).trans e.symm)),mem_range.mpr (k.1 _ j)⟩
  obtain ⟨g,l⟩ := card_pos.mp (show 0 < #(rejects G U Q f) from by have := P.many; omega)
  have u := card_le_card sub
  rw [card_image_iff.mpr inj,card_erase_of_mem (mem_range.mpr (show b < 3 from
    (fixed _ l) ▸ (shape P.left.size (mem_filter.mp l).1).1 _ i)),card_range] at u
  exact u

theorem Trial.reach (i : a ∈ Q) (j : b ∈ R)
    (e : ∀ g ∈ rejects G U Q f, g a = f b) (k : c ∈ Q) (s : d ∈ R)
    (r : ∀ g ∈ rejects G U Q f, g c = f d) : a = c ∧ b = d := by
  have eq := P.pin i k (fun g l h m => (e _ l).trans (e _ m).symm)
    (fun g l h m => (r _ l).trans (r _ m).symm)
  obtain ⟨g,l⟩ := card_pos.mp (show 0 < #(rejects G U Q f) from by have := P.many; omega)
  refine ⟨eq,by_contra fun t => ?_⟩
  exact ((fullMenu P.frame.cov).paint P.fits).2 _ (highSub P.right j) _ (highSub P.right s)
    (P.right.clique j s t) ((e _ l).symm.trans ((congrArg g eq).trans (r _ l)))

def Uniform (G : SimpleGraph V) [DecidableRel G.Adj] (U Q D : Finset V) (f : V → ℕ) :=
  ∀ g ∈ rejects G U Q f, ∀ x ∈ D, ∀ y ∈ D, lists G (switch Q f g) x = lists G (switch Q f g) y

theorem Trial.forced (e : Uniform G U Q D f) (mx : x ∈ D) (my : y ∈ D) (yU : y ∈ U)
    (i : a ∈ Q) (k : c ∈ Q) (ax : G.Adj x a) (cy : G.Adj y c) (ne : a ≠ c) :
    ∀ g ∈ rejects G U Q f, ∀ h ∈ rejects G U Q f, g a = h a := by
  have step (g) (l : g ∈ rejects G U Q f) : ∃ b ∈ R, G.Adj y b ∧ g a = f b := by
    obtain ⟨b,m,t⟩ := extColors (P.ink l) (e g l x mx y my) (mem_anchors.mpr ⟨highSub P.left i,ax⟩)
    have adj := (mem_anchors.mp m).2
    rcases mem_union.mp (P.sub _ yU m) with q|r
    · simp only [switch,ite_eq_left i,ite_eq_left q] at t
      exact (ne (((shape P.left.size (mem_filter.mp l).1).2.1 i q t.symm).trans
        (P.single _ yU _ q _ k adj.symm cy.symm))).elim
    exact ⟨b,r,adj,by simpa [switch,i,P.toSpan.off r] using t.symm⟩
  intro g l h m
  obtain ⟨b,j,r,p⟩ := step g l
  obtain ⟨d,s,t,q⟩ := step h m
  rw [p,q,P.other _ yU _ j _ s r.symm t.symm]

theorem Trial.oneLeft (e : Uniform G U Q D f) (sub : D ⊆ U)
    (mx : x ∈ D) (my : y ∈ D) (i : a ∈ Q) (k : c ∈ Q)
    (ax : G.Adj x a) (cy : G.Adj y c) : a = c := by
  by_contra d
  exact d (P.pin i k (P.forced e mx my (sub my) i k ax cy d)
    (P.forced e my mx (sub mx) k i cy ax (Ne.symm d)))

theorem Trial.oneRight (e : Uniform G U Q D f) (sub : D ⊆ U)
    (mx : x ∈ D) (my : y ∈ D) (i : b ∈ R) (k : d ∈ R)
    (bx : G.Adj x b) (dy : G.Adj y d) : b = d := by
  by_contra n
  obtain ⟨g,l⟩ := card_pos.mp (show 0 < #(rejects G U Q f) from by have := P.many; omega)
  have step {x y b d} (mx : x ∈ D) (my : y ∈ D) (i : b ∈ R) (k : d ∈ R)
      (bx : G.Adj x b) (dy : G.Adj y d) (ne : b ≠ d) : ∃ a ∈ Q, G.Adj y a ∧ g a = f b := by
    obtain ⟨a,m,t⟩ := extColors (P.ink l) (e g l x mx y my) (mem_anchors.mpr ⟨highSub P.right i,bx⟩)
    have adj := (mem_anchors.mp m).2
    rcases mem_union.mp (P.sub _ (sub my) m) with q|r
    · exact ⟨_,q,adj,by simpa [switch,q,P.toSpan.off i] using t⟩
    have v := P.other _ (sub my) _ r _ k adj.symm dy.symm
    exact ((P.ink l).2 _ (highSub P.right r) _ (highSub P.right i)
      (P.right.clique r i (v ▸ ne.symm)) t).elim
  obtain ⟨a,u,s,p⟩ := step mx my i k bx dy n
  obtain ⟨c,v,t,q⟩ := step my mx k i dy bx (Ne.symm n)
  rw [P.oneLeft e sub my mx u v s t,q] at p
  exact ((fullMenu P.frame.cov).paint P.fits).2 _ (highSub P.right k) _ (highSub P.right i)
    (P.right.clique k i (Ne.symm n)) p


theorem Trial.spare : (rejects G U Q f).Nonempty := by
  obtain ⟨g,l⟩ := card_pos.mp (show 0 < #(rejects G U Q f) from by have := P.many; omega)
  exact ⟨g,l⟩

theorem Trial.twoPorts (e : Uniform G U Q D f) (sub : D ⊆ U) :
    ∃ a ∈ Q, ∃ b ∈ R, ∀ x ∈ D, anchors G (highs G) x ⊆ {a,b} := by
  have first : ∃ a ∈ Q, ∀ x ∈ D, ∀ c ∈ Q, G.Adj x c → c = a := by
    by_cases m : meets G D Q
    · obtain ⟨y,l,a,i,t⟩ := m
      exact ⟨a,i,fun x k c j s => P.oneLeft e sub k l j i s t⟩
    obtain ⟨a,i⟩ := P.left.ne
    exact ⟨a,i,fun x k c j s => (m ⟨x,k,c,j,s⟩).elim⟩
  have last : ∃ b ∈ R, ∀ x ∈ D, ∀ c ∈ R, G.Adj x c → c = b := by
    by_cases m : meets G D R
    · obtain ⟨y,l,a,i,t⟩ := m
      exact ⟨a,i,fun x k c j s => P.oneRight e sub k l j i s t⟩
    obtain ⟨a,i⟩ := P.right.ne
    exact ⟨a,i,fun x k c j s => (m ⟨x,k,c,j,s⟩).elim⟩
  obtain ⟨a,i,t⟩ := first
  obtain ⟨b,j,u⟩ := last
  refine ⟨a,i,b,j,fun x m y k => ?_⟩
  have adj := (mem_anchors.mp k).2
  simpa using (mem_union.mp (P.sub _ (sub m) k)).imp
    (fun l => t _ m _ l adj) (fun l => u _ m _ l adj)

theorem Trial.outside (s : #S ≤ 2) : ∃ z ∉ U, z ∉ S := by
  obtain ⟨z,l,n⟩ := exists_mem_notMem_of_card_lt_card (show #S < #Q by rw [P.left.size]; omega)
  exact ⟨z,fun h => pieceLow P.mem h (highSub P.left l),n⟩

theorem Trial.noPair (i : a ∈ Q) (j : b ∈ R)
    (all : ∀ x ∈ U, anchors G (highs G) x ⊆ {a,b}) : False := by
  obtain ⟨r,m,k⟩ := mem_image.mp P.mem
  have ne : U.Nonempty := k ▸ (show (region G (bottom G) r).Nonempty from ⟨r,inRegion.mpr .refl⟩)
  have sm : #({a,b} : Finset V) ≤ 2 := by simpa using card_insert_le a ({b} : Finset V)
  apply P.frame.robust.three ne (P.outside sm) sm
  · exact disjoint_left.mpr fun _ l h => pieceLow P.mem l
      ((insert_subset (highSub P.left i) (singleton_subset_iff.mpr (highSub P.right j))) h)
  exact fun _ l y t => (pieceClosed P.mem l t).imp_right fun h => all _ l (mem_anchors.mpr ⟨h,t⟩)

theorem Trial.notBlock : ¬TwoConnOn G U := by
  intro c
  obtain ⟨r,_,k⟩ := mem_image.mp P.mem
  have ne : U.Nonempty := k ▸ (show (region G (bottom G) r).Nonempty from ⟨r,inRegion.mpr .refl⟩)
  have e : Uniform G U Q U f := by
    intro g l x m y h
    obtain ⟨_,z⟩ := lists_equal c ne (fun _ j => (available P.frame.cap P.mem j).1)
      (mem_filter.mp l).2
    exact (z _ m).1.trans (z _ h).1.symm
  obtain ⟨a,i,b,j,u⟩ := P.twoPorts e (Subset.refl _)
  exact P.noPair i j u

end Reopen.Door.Clear.Tri.Signed
