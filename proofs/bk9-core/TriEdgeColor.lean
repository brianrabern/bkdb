import TriEdgeTurn

/-! The low matching case uses all four colors on the high triangles. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

variable {J : Finset (Finset V)}

def Danger (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  ∃ f, Paint G f ∧ ¬ListCol G U (lists G f)

theorem edgeMass (cap : Cap G) (m : U ∈ pieces G) (e : lowPair G U)
    (h : Danger G U) : boundaryCount G U = 6 := by
  obtain ⟨x,y,l,rfl⟩ := e
  obtain ⟨_,_,n⟩ := h
  obtain ⟨_,_,k⟩ := tightPair cap m l n
  rw [boundaryCount,sum_pair l.ne,(k x (by simp)).2.2,(k y (by simp)).2.2]

theorem edgeFamily (cap : Cap G) (free : G.CliqueFree 5)
    (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (sub : J ⊆ pieces G)
    (all : ∀ U ∈ J, Danger G U ∧ lowPair G U ∧ #(near G U) ≤ 2) :
    ∃ f, Paint G f ∧ ∀ U ∈ J, ListCol G U (lists G f) := by
  induction J using Finset.strongInduction with
  | H J ih =>
    rcases J.eq_empty_or_nonempty with e|ne
    · obtain ⟨f,F⟩ := (fullMenu cov).start
      exact ⟨f,(fullMenu cov).paint F,by simp [e]⟩
    obtain ⟨Q,T,j,h⟩ := heavyTriangle cov ne
      (fun _ i => (edgeMass cap (sub i) (all _ i).2.1 (all _ i).1).ge) (fun _ i => (all _ i).2.2)
    have s : J \ touches G Q J ⊂ J := by
      obtain ⟨U,i⟩ := j
      exact ⟨sdiff_subset,fun k => (mem_sdiff.mp (k (mem_filter.mp i).1)).2 i⟩
    obtain ⟨f,F,b⟩ := ih _ s (s.1.trans sub) (fun _ l => all _ (s.1 l))
    obtain ⟨g,L,e,r⟩ := localFour cap free
      ((show touches G Q J ⊆ J from filter_subset ..).trans sub) T j h
      (fun _ l => ⟨(all _ (mem_filter.mp l).1).2.1,(mem_filter.mp l).2⟩) F
    refine ⟨g,L,fun U i => ?_⟩
    by_cases a : U ∈ touches G Q J
    · exact r U a
    obtain ⟨p,t,z⟩ := b U (mem_sdiff.mpr ⟨i,a⟩)
    refine ⟨p,fun x m => ?_,z⟩
    have d : (anchors G (highs G) x).image g = (anchors G (highs G) x).image f :=
      image_congr fun y l => e y fun k => a (mem_filter.mpr ⟨i,mem_filter.mpr
        ⟨mem_univ _,T,x,m,y,k,(mem_anchors.mp l).2⟩⟩)
    unfold lists
    rw [d]
    exact t _ m

/-- No connectivity assumption, no restriction on how many ports of
one triangle a low can see, and no density input. -/
theorem edgeColor (cap : Cap G) (free : G.CliqueFree 5)
    (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (edges : ∀ U ∈ pieces G, Danger G U → lowPair G U ∧ #(near G U) ≤ 2) :
    G.Colorable 4 := by
  obtain ⟨f,F,k⟩ := edgeFamily cap free cov (filter_subset (Danger G) (pieces G))
    fun U l => ⟨(mem_filter.mp l).2,edges U (mem_filter.mp l).1 (mem_filter.mp l).2⟩
  apply finish F
  intro U i
  by_contra h
  exact h (k U (mem_filter.mpr ⟨i,f,F,h⟩))

theorem lowMatching (cap : Cap G) (free : G.CliqueFree 5)
    (cov : ∀ x, G.degree x = 5 → ∃ Q, x ∈ Q ∧ Triple G Q)
    (edges : ∀ U ∈ pieces G, lowPair G U ∧ #(near G U) ≤ 2) :
    G.Colorable 4 :=
  edgeColor cap free cov fun U m _ => edges U m

/-- Mix the repeated leaf choices, long two-triangle pieces and
any further pieces meeting the local budget. -/
theorem jointColor (H : Frame G) (ky : DensityFour G)
    (all : ∀ U ∈ pieces G, Tiled G U →
      (∃ Y, Matched G U Y) ∨ LongSpan G U ∨ Mixed G U) :
    G.Colorable 4 := by
  apply mixedColor H.cov ky
  intro U m p
  rcases all U m (possibleInfo H m p).1 with ⟨_,w⟩|l|o
  · exact matchedMixed H.cap H.cov m w
  · exact longMixed H m p l
  exact o

end Reopen.Door.Clear.Tri.Signed
