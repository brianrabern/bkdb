import AgreementCommonColour

/-! With only two low components, the common color is the only
possible certificate in either. All other colors can be reassigned. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

open Function Reopen.Door.Clear.Tri.Signed
variable {T : Finset V} {k : ℕ}

omit [Fintype V] in
theorem badColumn (no : ¬ Opens G R T D c k) :
    ∃ f, (∀ i, c i = k ↔ f i = k) ∧ ¬ListCol G D (residual G R T f) := by
  unfold Opens at no
  push Not at no
  obtain ⟨d,e,b⟩ := no
  let f := fun j => if ∃ i ∈ D, j ∈ anchors G (R \ T) i then d j else c j
  refine ⟨f,?_,?_⟩
  · intro i
    unfold f
    split
    · obtain ⟨j,m,n⟩ := ‹∃ j ∈ D, i ∈ anchors G (R \ T) j›
      exact e j m _ n
    exact Iff.rfl
  rintro ⟨g,l,r⟩
  apply b
  refine ⟨g,fun i m => ?_,r⟩
  have eq : (anchors G (R \ T) i).image f = (anchors G (R \ T) i).image d :=
    image_congr fun j n => ite_eq_left (show ∃ i ∈ D, j ∈ anchors G (R \ T) i from ⟨i,m,n⟩)
  simpa only [residual,left,eq] using l i m

structure TwoPieces (G : SimpleGraph V) [DecidableRel G.Adj] (S R : Finset V)
    (x y z : V) : Prop where
  sub : R ⊆ S
  hx : HighAt G S x
  hy : HighAt G S y
  hz : HighAt G S z
  a : ForcedPair G R x y
  b : ForcedPair G R x z
  diff : y ≠ z
  two : (components G (R ∩ lowPart G 4 S)).card ≤ 2

namespace TwoPieces
variable (p : TwoPieces G S R x y z) (h : Least G S)
include p h

theorem only (hc : FourOn G R c) (m : D ∈ components G (R ∩ lowPart G 4 S))
    (bd : k < 4) (o : Opens G R (R ∩ lowPart G 4 S) D c k) : k = c x := by
  obtain ⟨q,r,e⟩ := exists_mem_notMem_of_card_lt_card
    (show #({c x,k} : Finset ℕ) < #(range 4) by
      have := card_insert_le (c x) ({k} : Finset ℕ)
      simp only [card_singleton,card_range] at *; omega)
  simp only [mem_insert,mem_singleton,not_or] at e
  obtain ⟨A,l,B,n,d,i,j⟩ := h.twoLimited p.sub p.hx p.hy p.hz p.a p.b p.diff hc
    (mem_range.mp r) e.1
  have eq : ({A,B} : Finset (Finset V)) = components G (R ∩ lowPart G 4 S) :=
    eq_of_subset_of_card_le (insert_subset l (singleton_subset_iff.mpr n))
      (p.two.trans (card_pair d).ge)
  rw [← eq,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact (i _ bd o).resolve_right (Ne.symm e.2)
  exact (j _ bd o).resolve_right (Ne.symm e.2)

theorem free (hc : FourOn G R c) {d : V → ℕ}
    (hd : FourOn G (R \ (R ∩ lowPart G 4 S)) d)
    (keep : ∀ i ∈ R \ (R ∩ lowPart G 4 S), c i = c x ↔ d i = c x) :
    ∃ g, FourOn G R g ∧ ∀ i ∈ R \ (R ∩ lowPart G 4 S), g i = d i := by
  have lo (i) (m : i ∈ R ∩ lowPart G 4 S) : degIn G R i ≤ 4 :=
    (degIn_mono p.sub i).trans (mem_filter.mp (mem_inter.mp m).2).2.le
  obtain ⟨f,t⟩ := certificates inter_subset_left lo hc
  apply restore hd
  apply byRegion
  intro A a
  obtain ⟨bd,g⟩ := t A a
  have eq := p.only h hc a bd g
  rw [eq] at g
  exact g d (fun _ _ _ n => keep _ (mem_anchors.mp n).1)


/-- A high off the common color and used once by either component
cannot change to any other color off the common color. -/
theorem fixed (hc : FourOn G R c) (m : D ∈ components G (R ∩ lowPart G 4 S))
    (um : u ∈ R \ (R ∩ lowPart G 4 S)) (off : c u ≠ c x) (once : degIn G D u = 1)
    (avail : k ∈ Grid.free G (R \ (R ∩ lowPart G 4 S)) c u)
    (away : k ≠ c x) : k = c u := by
  by_contra change
  let T := R ∩ lowPart G 4 S
  have xm : x ∈ R \ T := mem_sdiff.mpr ⟨p.a.1,fun l =>
    Finset.disjoint_left.mp h.parts.1 (mem_inter.mp l).2 (mem_filter.mpr p.hx)⟩
  have base : FourOn G (R \ T) c := hc.restrict sdiff_subset (fun _ _ _ _ g => g)
  have ux : u ≠ x := fun d => off (congrArg c d)
  obtain ⟨d,hd,keep⟩ := p.free h hc (Bundle.turn base um avail) (by
    intro i _
    by_cases t : i = u
    · subst i
      simp only [update_self,off,away,iff_self]
    rw [update_of_ne t])
  have dx : d x = c x := (keep x xm).trans (update_of_ne ux.symm ..)
  have du : d u = k := (keep u um).trans (update_self ..)
  have no {f : V → ℕ} (hf : FourOn G R f) (eq : f x = c x) :
      ¬Opens G R T D f (c u) :=
    fun o => off ((p.only h hf m (base.bound _ um) o).trans eq)
  obtain ⟨f,l,a⟩ := badColumn (no hc rfl)
  obtain ⟨g,r,b⟩ := badColumn (no hd dx)
  have lo (i) (n : i ∈ T) : degIn G R i ≤ 4 :=
    (degIn_mono p.sub i).trans (mem_filter.mp (mem_inter.mp n).2).2.le
  apply (district inter_subset_left lo m).2.single um once _ (base.bound _ um)
    ((l u).mp rfl) (fun t => change (du.symm.trans ((r u).mpr t))) _ a b
  intro i n o
  rw [← l,← r,keep i n,update_of_ne o]

end TwoPieces
end BK9.V3.Agreement
