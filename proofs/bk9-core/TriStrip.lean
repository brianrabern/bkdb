import TriMenu

/-! Charge each still unsatisfied low component only at a triangle
where it can be removed. No claim disjointness is required. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

variable {M : Menu V} {W : Weights V} {f : V → ℕ} {S D : Finset (Finset V)}

def Clears (G : SimpleGraph V) [DecidableRel G.Adj] (M : Menu V) (W : Weights V)
    (S : Finset (Finset V)) :=
  ∃ f, Fits G M f ∧ ∀ U ∈ S, ¬flat G W U f

theorem removeAt (T : Triple G Q)
    (cheap : (∑ U ∈ affected G M W Q S, price G M W Q U) < #(M Q))
    (prev : Clears G M W (S \ affected G M W Q S)) : Clears G M W S := by
  obtain ⟨f,F,h⟩ := prev
  let A := affected G M W Q S
  let X := fun U => (M Q).filter fun g => flat G W U (switch Q f g)
  have lt : #(A.biUnion X) < #(M Q) :=
    (card_biUnion_le.trans (sum_le_sum fun U _ => expense T M W f U)).trans_lt cheap
  obtain ⟨g,m,n⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨_,F.change T m,fun U l => ?_⟩
  by_cases a : U ∈ A
  · exact fun b => n (mem_biUnion.mpr ⟨U,a,mem_filter.mpr ⟨m,b⟩⟩)
  obtain ⟨p,q,eq⟩ := current F T W U
  apply sameSignal T _ (h U (mem_sdiff.mpr ⟨l,a⟩))
  exact (by_contra fun d => a (mem_filter.mpr ⟨l,g,m,p,q,d⟩)).trans eq

def Light (G : SimpleGraph V) [DecidableRel G.Adj] (M : Menu V) (W : Weights V)
    (Q : Finset V) (S : Finset (Finset V)) :=
  (affected G M W Q S).Nonempty ∧
  (∑ U ∈ affected G M W Q S, price G M W Q U) < #(M Q)

theorem strip (P : Menus G M) (W : Weights V)
    (peel : ∀ S ⊆ D, S.Nonempty → ∃ Q, Triple G Q ∧ Light G M W Q S) :
    Clears G M W D := by
  induction D using Finset.strongInduction with
  | H D ih =>
    rcases D.eq_empty_or_nonempty with e|ne
    · obtain ⟨f,h⟩ := P.start
      exact ⟨f,h,by simp [e]⟩
    obtain ⟨Q,T,⟨U,m⟩,cheap⟩ := peel D (Subset.refl D) ne
    apply removeAt T cheap
    exact ih _ ⟨sdiff_subset,fun l => (mem_sdiff.mp (l (mem_filter.mp m).1)).2 m⟩
      (fun S sub => peel S (sub.trans sdiff_subset))

theorem menuColor (cap : Cap G) (P : Menus G M) (W : Weights V)
    (bal : ∀ U ∈ pieces G, Balanced G (W U) U)
    (safe : ∀ U ∈ pieces G, U ∉ D → ∀ f, Fits G M f → ¬flat G W U f)
    (peel : ∀ S ⊆ D, S.Nonempty → ∃ Q, Triple G Q ∧ Light G M W Q S) :
    G.Colorable 4 := by
  obtain ⟨f,F,s⟩ := strip P W peel
  apply signedColor cap (P.paint F)
  intro U m
  refine ⟨W U,bal U m,?_⟩
  by_cases d : U ∈ D
  · exact s _ d
  exact safe U m d f F

/-- If no high may take the fourth color, every piece with
nonzero total weight extends for free, regardless of repeated contacts. -/
theorem spareColor (cap : Cap G) (P : Menus G M) (W : Weights V)
    (three : ∀ Q, Triple G Q → ∀ f ∈ M Q, ∀ x ∈ Q, f x < 3)
    (bal : ∀ U ∈ pieces G, Balanced G (W U) U)
    (peel : ∀ S ⊆ (pieces G).filter (fun U => (∑ x ∈ U, W U x) = 0),
      S.Nonempty → ∃ Q, Triple G Q ∧ Light G M W Q S) :
    G.Colorable 4 := by
  refine menuColor cap P W bal ?_ peel
  intro U m d g F b
  apply d
  refine mem_filter.mpr ⟨m,?_⟩
  rw [← b 3 (by decide)]
  apply sum_eq_zero
  intro y l
  obtain ⟨Q,my,T⟩ := P.cover y (mem_filter.mp l).2
  obtain ⟨f,h,e⟩ := F Q T
  rw [e _ my,ite_eq_right (three Q T f h y my).ne]

end Reopen.Door.Clear.Tri.Signed
