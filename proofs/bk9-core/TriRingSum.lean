import TriRingCost

/-! In a minimal obstructing family each incident triangle loses all six permutations. -/
namespace Reopen.Door.Clear.Tri.Signed
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U A B : Finset V} {x y z u v i j k r : V} {L : V → Finset ℕ} {w : V → ℤ}

open LowEdge
variable {D E S : Finset V} {f g h : V → ℕ} {a b c d w : V}

variable {L₀ : Finset (Finset V)}

noncomputable def boundaryCount (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  ∑ x ∈ U, degIn G (highs G) x

noncomputable def demand (G : SimpleGraph V) [DecidableRel G.Adj] (U Q : Finset V)
    (f : V → ℕ) : ℕ := if Q ∈ near G U then #(rejects G U Q f) else 0

def Possible (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  ∃ f, Fits G six f ∧ ¬ListCol G U (lists G f)

def Resolve (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset (Finset V)) :=
  ∃ f, Fits G six f ∧ ∀ U ∈ L, ListCol G U (lists G f)

theorem coverNear (H : Frame G) (l : x ∈ U) (m : a ∈ anchors G (highs G) x) :
    a ∈ (near G U).biUnion id := by
  obtain ⟨h,e⟩ := mem_anchors.mp m
  obtain ⟨Q,i,T⟩ := H.cov a (mem_filter.mp h).2
  exact mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨mem_univ _,T,x,l,a,i,e⟩,i⟩

theorem piecesDisjoint (sub : L₀ ⊆ pieces G) : (↑L₀ : Set (Finset V)).PairwiseDisjoint id := by
  intro A m B l d
  obtain ⟨x,i,rfl⟩ := mem_image.mp (sub m)
  obtain ⟨y,j,rfl⟩ := mem_image.mp (sub l)
  apply disjointRegions j
  intro t
  apply d
  ext z
  simp only [inRegion]
  exact ⟨fun p => (Reach.symm t i).trans p,fun p => t.trans p⟩

theorem ninePerTriangle (sub : L₀ ⊆ pieces G) (T : Triple G Q) :
    (∑ x ∈ L₀.biUnion id, degIn G Q x) ≤ 9 := by
  have low (x) (m : x ∈ L₀.biUnion id) : x ∉ Q := by
    obtain ⟨U,l,h⟩ := mem_biUnion.mp m
    exact fun k => pieceLow (sub l) h (highSub T k)
  have e (x) (y) : (if G.Adj x y then 1 else 0 : ℕ) = if G.Adj y x then 1 else 0 := by
    simp only [adj_comm]
  have p (y) (m : y ∈ Q) : degIn G (L₀.biUnion id) y ≤ 3 := by
    rw [← T.outside m]
    exact card_le_card fun _ h => mem_sdiff.mpr
      ⟨(mem_neighborFinset ..).mpr (mem_anchors.mp h).2,low _ (mem_anchors.mp h).1⟩
  have k := sum_le_sum p
  rw [sum_const,smul_eq_mul,T.size] at k
  simp only [degIn,anchors,card_filter] at k ⊢
  rw [sum_comm]
  simpa only [e] using k

theorem budgetNine (H : Frame G) (sub : L₀ ⊆ pieces G) :
    (∑ U ∈ L₀, boundaryCount G U) ≤ #(L₀.biUnion (near G)) * 9 := by
  let Z := L₀.biUnion (near G)
  have t (Q) (m : Q ∈ Z) : Triple G Q := by
    obtain ⟨_,_,l⟩ := mem_biUnion.mp m
    exact (mem_filter.mp l).2.1
  have k := sum_le_sum fun Q m => ninePerTriangle sub (t Q m)
  rw [sum_const,smul_eq_mul,sum_comm] at k
  change (∑ U ∈ L₀, ∑ x ∈ id U, degIn G (highs G) x) ≤ _
  rw [← sum_biUnion (piecesDisjoint sub)]
  refine le_trans (sum_le_sum ?_) k
  intro x m
  obtain ⟨U,l,h⟩ := mem_biUnion.mp m
  have s : anchors G (highs G) x ⊆ Z.biUnion (fun Q => anchors G Q x) := by
    intro a r
    obtain ⟨Q,i,k⟩ := mem_biUnion.mp (coverNear H h r)
    exact mem_biUnion.mpr ⟨Q,mem_biUnion.mpr ⟨U,l,i⟩,mem_anchors.mpr ⟨k,(mem_anchors.mp r).2⟩⟩
  exact (card_le_card s).trans card_biUnion_le

theorem lostSix (T : Triple G Q) (no : ¬Resolve G L₀)
    (F : Fits G six f) (ok : ∀ U ∈ L₀, Q ∉ near G U → ListCol G U (lists G f)) :
    6 ≤ ∑ U ∈ L₀, demand G U Q f := by
  let J := fun U => if Q ∈ near G U then rejects G U Q f else ∅
  have s : six Q ⊆ L₀.biUnion J := by
    intro g m
    by_contra n
    apply no
    refine ⟨_,F.change T m,fun U l => ?_⟩
    by_cases a : Q ∈ near G U
    · exact by_contra fun b => n (mem_biUnion.mpr ⟨U,l,by
        rw [show J U = rejects G U Q f from ite_eq_left a]
        exact mem_filter.mpr ⟨m,b⟩⟩)
    obtain ⟨h,u,v⟩ := ok U l a
    refine ⟨h,fun x i => ?_,v⟩
    have e : (anchors G (highs G) x).image (switch Q f g) =
        (anchors G (highs G) x).image f := image_congr fun y k => ite_eq_right fun j =>
      a (mem_filter.mpr ⟨mem_univ _,T,x,i,y,j,(mem_anchors.mp k).2⟩)
    unfold lists
    rw [e]
    exact u _ i
  rw [← sixSize T.size]
  exact (card_le_card s).trans (card_biUnion_le.trans (sum_le_sum fun U _ => by
    by_cases i : Q ∈ near G U <;> simp [J,demand,i]))


def Cheap (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  ∀ F : Finset V → V → ℕ, (∀ Q, Fits G six (F Q)) →
    3 * (∑ Q ∈ near G U, #(rejects G U Q (F Q))) < 2 * boundaryCount G U

theorem chargeColor (H : Frame G) (pay : ∀ U ∈ pieces G, Possible G U → Cheap G U) :
    G.Colorable 4 := by
  by_contra bad
  let B := (pieces G).powerset.filter fun L => ¬Resolve G L
  have no : ¬Resolve G (pieces G) := by
    rintro ⟨f,F,k⟩
    exact bad (finish ((fullMenu H.cov).paint F) k)
  obtain ⟨L,m,minimal⟩ := exists_min_image B Finset.card
    ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),no⟩⟩
  obtain ⟨s,n⟩ := mem_filter.mp m
  have sub := mem_powerset.mp s
  obtain ⟨p,P⟩ := (fullMenu H.cov).start
  have ne : L.Nonempty := by
    by_contra! empty
    exact n ⟨p,P,by simp [empty]⟩
  have drop (U) (h : U ∈ L) : Resolve G (L.erase U) := by
    by_contra d
    exact (card_erase_lt_of_mem h).not_ge (minimal _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans sub),d⟩))
  have pos (U) (h : U ∈ L) : Possible G U := by
    obtain ⟨g,F,t⟩ := drop U h
    refine ⟨g,F,fun k => n ⟨g,F,fun D l => ?_⟩⟩
    by_cases d : D = U
    · exact d.symm ▸ k
    exact t _ (mem_erase.mpr ⟨d,l⟩)
  let Z := L.biUnion (near G)
  have pick (Q) : ∃ g, Fits G six g ∧ (Q ∈ Z → 6 ≤ ∑ U ∈ L, demand G U Q g) := by
    by_cases q : Q ∈ Z
    · obtain ⟨U,l,j⟩ := mem_biUnion.mp q
      obtain ⟨g,F,t⟩ := drop U l
      exact ⟨g,F,fun _ => lostSix (mem_filter.mp j).2.1 n F
        fun D i a => t _ (mem_erase.mpr ⟨fun e => a (e.symm ▸ j),i⟩)⟩
    exact ⟨p,P,fun t => (q t).elim⟩
  choose F h using pick
  have lo := sum_le_sum fun Q k => (h Q).2 k
  rw [sum_const,smul_eq_mul,sum_comm] at lo
  have hi (U) (l : U ∈ L) :
      3 * (∑ Q ∈ Z, demand G U Q (F Q)) < 2 * boundaryCount G U := by
    have z : Z.filter (fun Q => Q ∈ near G U) = near G U :=
      Finset.ext fun _ => mem_filter.trans
        ⟨And.right,fun a => ⟨mem_biUnion.mpr ⟨U,l,a⟩,a⟩⟩
    unfold demand
    rw [← sum_filter,z]
    exact pay _ (sub l) (pos _ l) F (fun _ => (h _).1)
  have lt := sum_lt_sum_of_nonempty ne hi
  rw [← mul_sum,← mul_sum] at lt
  have k := budgetNine H sub
  change _ ≤ #Z * 9 at k
  omega

theorem possibleInfo (H : Frame G) (m : U ∈ pieces G) (p : Possible G U) :
    Tiled G U ∧ Tree G U ∧ 4 ≤ boundaryCount G U := by
  obtain ⟨f,F,n⟩ := p
  obtain ⟨K,d⟩ := blockedTree H m n
  have t := survivesOfFailure H.cap m (empty_subset (highs G)) (f := f)
    (fun x l => by
      obtain ⟨Q,i,T⟩ := H.cov _ (mem_filter.mp l).2
      obtain ⟨g,j,e⟩ := F _ T
      simp [e x i,((shape T.size j).1 _ i).ne]) n
  refine ⟨by simpa [degIn,anchors] using t.2,K,?_⟩
  apply K.lower.1.trans
  exact sum_le_sum fun x l => by have := d x l; omega

end Reopen.Door.Clear.Tri.Signed
