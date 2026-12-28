import TriPrice

/-! Two disjoint claims supply eight units against seven. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}


noncomputable def region (G : SimpleGraph V) (U : Finset V) (x : V) :=
  univ.filter (Reach G U x)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem inRegion : y ∈ region G U x ↔ Reach G U x y := by simp [region]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem regionSub (m : x ∈ U) : region G U x ⊆ U :=
  fun _ t => Reach.mem (inRegion.mp t) m

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem linked (_m : x ∈ U) : ConnOn G (region G U x) := by
  apply connOn_of_root (show x ∈ region G U x from inRegion.mpr .refl)
  intro y h
  have p := inRegion.mp h
  clear h
  induction p with
  | refl => exact .refl
  | tail path l ih => exact ih.tail ⟨l.1,inRegion.mpr (path.tail l)⟩

theorem regionCost (K : Crit G 4 univ) (free : G.CliqueFree 5)
    (m : x ∈ U) (lo : ∀ a ∈ U, G.degree a ≤ 4) :
    4 ≤ ∑ z ∈ region G U x, (4 - degIn G U z) := by
  have sub := regionSub (G := G) m
  have k : U ⊆ lowPart G 4 univ := by
    intro a l
    have := K.le_degIn (mem_univ a)
    exact mem_filter.mpr ⟨mem_univ _,le_antisymm ((degIn_le_degree _ _).trans (lo a l)) this⟩
  have tree : LowEdge.Tree G (region G U x) := by
    refine ⟨⟨x,inRegion.mpr .refl⟩,linked m,(lowGallai G 4 _ K).mono (sub.trans k),
      fun v t => (degIn_le_degree _ _).trans (lo v (sub t)),?_⟩
    intro S _ cl
    by_contra! big
    obtain ⟨A,s,n⟩ := exists_subset_card_eq (show 5 ≤ #S from big)
    exact free A ⟨fun _ a _ b d => cl _ (s a) _ (s b) d,n⟩
  apply tree.lower.1.trans
  apply sum_le_sum
  intro z l
  have eq : anchors G (region G U x) z = anchors G U z := by
    ext a
    rw [mem_anchors,mem_anchors]
    exact ⟨fun h => ⟨sub h.1,h.2⟩,fun h =>
      ⟨inRegion.mpr ((inRegion.mp l).tail ⟨h.2,h.1⟩),h.2⟩⟩
  rw [degIn,degIn,eq]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem disjointRegions (m : y ∈ U) (p : ¬Reach G U x y) :
    Disjoint (region G U x) (region G U y) :=
  Finset.disjoint_left.mpr fun _ l t => p ((inRegion.mp l).trans (Reach.symm (inRegion.mp t) m))

theorem Entry.member (A : Entry G f r Q) (H : Search G f r)
    (m : x ∈ A.own) : x ∈ field G f r := by
  obtain ⟨_,_,d⟩ := mem_biUnion.mp m
  exact A.reached H d

noncomputable def Entry.land (A : Entry G f r Q) :=
  A.own.biUnion (region G (field G f r))

theorem Entry.eight (A : Entry G f r Q) (H : Search G f r) (quiet : Quiet G f r Q)
    (K : Crit G 4 univ) (free : G.CliqueFree 5) :
    8 ≤ ∑ z ∈ A.land, (4 - degIn G (field G f r) z) := by
  have dis : (↑A.own : Set V).PairwiseDisjoint (region G (field G f r)) :=
    fun _ m _ l d => disjointRegions (A.member H l) (A.apart H quiet m l d)
  rw [land,sum_biUnion dis]
  apply le_trans _ (sum_le_sum (fun _ l => regionCost K free (A.member H l) (fun _ => fieldLow)))
  rw [sum_const,smul_eq_mul,A.size H quiet]

theorem Entry.disjoint (A : Entry G f r Q) (D : Entry G f r R) (H : Search G f r) (quiet : Quiet G f r R)
    (ne : Q ≠ R) (le : A.n ≤ D.n) : Disjoint A.land D.land := by
  apply Finset.disjoint_left.mpr
  intro z l t
  obtain ⟨x,m,a⟩ := mem_biUnion.mp l
  obtain ⟨y,k,b⟩ := mem_biUnion.mp t
  exact Finset.disjoint_left.mp (disjointRegions (D.member H k) (A.before D H quiet ne le m k)) a b

/-- The same counting argument works with arbitrary unguarded
triangles and a reserve disjoint from all the guarded claims. -/
theorem Search.claims (H : Search G f r) (K : Crit G 4 univ) (free : G.CliqueFree 5)
    (L : Finset (Finset V)) (active : L ⊆ liveQ G f r) (quiet : ∀ Q ∈ L, Quiet G f r Q)
    (subU : U ⊆ field G f r)
    (sep : ∀ Q, ∀ m : Q ∈ L, Disjoint U (entry (active m)).land) :
    #L * 8 + (∑ z ∈ U, (4 - degIn G (field G f r) z)) ≤ LowEdge.cost G (field G f r) := by
  let S := field G f r
  let Y := fun Q => if m : Q ∈ L then (entry (active m)).land else ∅
  have dis : (↑L : Set (Finset V)).PairwiseDisjoint Y := by
    intro Q m R l d
    change Disjoint (Y Q) (Y R)
    change Q ∈ L at m
    change R ∈ L at l
    simp only [Y,dite_eq_left m,dite_eq_left l]
    rcases le_total (entry (active m)).n (entry (active l)).n with b|b
    · exact (entry (active m)).disjoint (entry (active l)) H (quiet _ l) d b
    exact ((entry (active l)).disjoint (entry (active m)) H (quiet _ m) d.symm b).symm
  have sub : L.biUnion Y ⊆ S := by
    intro x h
    obtain ⟨Q,m,k⟩ := mem_biUnion.mp h
    simp only [Y,dite_eq_left m] at k
    obtain ⟨_,l,t⟩ := mem_biUnion.mp k
    exact regionSub ((entry (active m)).member H l) t
  have p (Q) (m : Q ∈ L) : 8 ≤ ∑ z ∈ Y Q, (4 - degIn G S z) := by
    simp only [Y,dite_eq_left m]
    exact (entry (active m)).eight H (quiet _ m) K free
  have min := sum_le_sum p
  rw [sum_const,smul_eq_mul,← sum_biUnion dis] at min
  have apart : Disjoint (L.biUnion Y) U := by
    apply Finset.disjoint_left.mpr
    intro z l t
    obtain ⟨Q,m,k⟩ := mem_biUnion.mp l
    simp only [Y,dite_eq_left m] at k
    exact Finset.disjoint_left.mp (sep Q m) t k
  have le := sum_le_sum_of_subset (f := fun z => 4 - degIn G S z) (union_subset sub subU)
  rw [sum_union apart] at le
  exact (Nat.add_le_add_right min _).trans le

theorem Search.impossible (H : Search G f r) (K : Crit G 4 univ) (free : G.CliqueFree 5)
    (all : ∀ Q, Triple G Q → Quiet G f r Q) : False := by
  let L := liveQ G f r
  let S := field G f r
  have a : #L * 8 ≤ LowEdge.cost G S := by
    simpa using H.claims K free L (Subset.refl _) (fun _ m => all _ (entry m).T)
      (empty_subset _) (by simp)
  have b : LowEdge.cost G S ≤ #L * 7 := upper H all
  have mr : r ∈ S := mem_filter.mpr ⟨mem_univ _,H.low,_,_,Trace.start⟩
  have c : 4 ≤ LowEdge.cost G S :=
    (regionCost K free mr (fun _ => fieldLow)).trans (sum_le_sum_of_subset (regionSub mr))
  omega

end Reopen.Door.Clear.Tri
