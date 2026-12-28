import TriBill

/-! Cutting at a single forbidden low, keeping the cost of the cut exact. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}

structure SplitAt (G : SimpleGraph V) (U A B : Finset V) (v : V) : Prop where
  join : A ∪ B = U
  meet : A ∩ B = {v}
  left : ∀ x ∈ A, x ≠ v → ∀ y ∈ U, G.Adj x y → y ∈ A
  right : ∀ x ∈ B, x ≠ v → ∀ y ∈ U, G.Adj x y → y ∈ B

variable {A B : Finset V}

omit [DecidableRel G.Adj] [Fintype V] in
theorem SplitAt.rev (P : SplitAt G U A B v) : SplitAt G U B A v :=
  ⟨(union_comm ..).trans P.join,(inter_comm ..).trans P.meet,P.right,P.left⟩

omit [DecidableRel G.Adj] [Fintype V] in
theorem SplitAt.sub (P : SplitAt G U A B v) : A ⊆ U :=
  fun _ m => P.join ▸ mem_union_left _ m

omit [DecidableRel G.Adj] [Fintype V] in
theorem SplitAt.mem (P : SplitAt G U A B v) : v ∈ A :=
  (mem_inter.mp (show v ∈ A ∩ B by rw [P.meet]; simp)).1

omit [DecidableRel G.Adj] [Fintype V] in
theorem SplitAt.conn (P : SplitAt G U A B v) (conn : ConnOn G U) : ConnOn G A := by
  apply connOn_of_root P.mem
  intro x m
  have p := conn v (P.sub P.mem) x (P.sub m)
  induction p with
  | refl => exact .refl
  | @tail s t p e ih =>
    by_cases d : t = v
    · subst t; exact .refl
    exact (ih (P.left _ m d _ (Reach.mem p (P.sub P.mem)) e.1.symm)).tail ⟨e.1,m⟩

omit [Fintype V] in
theorem SplitAt.deg (P : SplitAt G U A B v) :
    degIn G A v + degIn G B v = degIn G U v := by
  have d : Disjoint (anchors G A v) (anchors G B v) := by
    apply Finset.disjoint_left.mpr
    intro t a b
    have m := mem_inter.mpr ⟨(mem_anchors.mp a).1,(mem_anchors.mp b).1⟩
    rw [P.meet] at m
    exact (mem_anchors.mp a).2.ne (mem_singleton.mp m).symm
  unfold degIn
  rw [← card_union_of_disjoint d,anchors,anchors,← filter_union,P.join]
  rfl

omit [Fintype V] in
theorem SplitAt.change (P : SplitAt G U A B v) :
    LowEdge.cost G A + (4 - degIn G U v) =
    (∑ x ∈ A, (4 - degIn G U x)) + (4 - degIn G A v) := by
  have e : ∑ x ∈ A.erase v, (4 - degIn G A x) = ∑ x ∈ A.erase v, (4 - degIn G U x) := by
    apply sum_congr rfl
    intro x l
    obtain ⟨n,m⟩ := mem_erase.mp l
    have eq : anchors G A x = anchors G U x := by
      ext y
      rw [mem_anchors,mem_anchors]
      exact ⟨fun h => ⟨P.sub h.1,h.2⟩,fun h => ⟨P.left x m n _ h.1 h.2,h.2⟩⟩
    rw [degIn,degIn,eq]
  unfold LowEdge.cost
  rw [← add_sum_erase _ _ P.mem,← add_sum_erase A (fun x => 4 - degIn G U x) P.mem,e]
  omega

omit [Fintype V] in
theorem SplitAt.bill (P : SplitAt G U A B v) (lo : degIn G U v ≤ 4) :
    LowEdge.cost G A + LowEdge.cost G B = LowEdge.cost G U + 4 := by
  have a := P.change
  have b := P.rev.change
  have c := sum_union_inter (s₁ := A) (s₂ := B) (f := fun x => 4 - degIn G U x)
  rw [P.join,P.meet,sum_singleton] at c
  have := P.deg
  unfold LowEdge.cost at *
  omega


omit [DecidableRel G.Adj] in
theorem cutAt (mv : v ∈ U) (mx : x ∈ U.erase v) :
    SplitAt G U (insert v (region G (U.erase v) x)) (U \ region G (U.erase v) x) v := by
  let D := region G (U.erase v) x
  have sub : D ⊆ U := (regionSub mx).trans (erase_subset ..)
  have nv : v ∉ D := fun t => (mem_erase.mp (regionSub mx t)).1 rfl
  have close (a) (m : a ∈ D) (b) (l : b ∈ U) (e : G.Adj a b) (n : b ≠ v) : b ∈ D :=
    inRegion.mpr ((inRegion.mp m).tail ⟨e,mem_erase.mpr ⟨n,l⟩⟩)
  constructor
  · apply Subset.antisymm (union_subset (insert_subset mv sub) sdiff_subset)
    intro t mt
    by_cases n : t ∈ D
    · exact mem_union_left _ (mem_insert_of_mem n)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mt,n⟩)
  · ext t
    simp only [mem_inter,mem_insert,mem_sdiff,mem_singleton]
    grind
  · intro a m d b l e
    exact mem_insert.mpr (or_iff_not_imp_left.mpr (close a ((mem_insert.mp m).resolve_left d) b l e))
  exact fun a m d b l e => mem_sdiff.mpr ⟨l,fun t => (mem_sdiff.mp m).2
    (close _ t _ (mem_sdiff.mp m).1 e.symm d)⟩

/-- Splitting off two adjacent exits costs exactly four. -/
theorem splitTen (H : TourData G Q f i) (lo : ∀ a ∈ U, G.degree a ≤ 4)
    (conn : ConnOn G U) (P : SplitAt G U A B v)
    (mx : x ∈ A) (mz : z ∈ A) (my : y ∈ B) (mr : r ∈ B)
    (a : Exit G Q f i x) (b : Exit G Q f i z) (c : Exit G Q f i y) (d : Exit G Q f i r)
    (xz : x ≠ z) (yr : y ≠ r) (vy : v ≠ y) (vr : v ≠ r) (ex : G.Adj v x) (ez : G.Adj v z)
    (no : ¬(G.Adj v y ∧ G.Adj v r)) : 10 ≤ LowEdge.cost G U := by
  have lv := (degIn_le_degree (G := G) U v).trans (lo _ (P.sub P.mem))
  have two : 2 ≤ degIn G A v := by
    have sub : ({x,z} : Finset V) ⊆ anchors G A v := insert_subset
      (mem_anchors.mpr ⟨mx,ex⟩) (singleton_subset_iff.mpr (mem_anchors.mpr ⟨mz,ez⟩))
    rw [← card_pair xz]
    exact card_le_card sub
  have := P.deg
  have l := H.six (fun _ m => lo _ (P.sub m)) (P.conn conn) mx mz a b xz
  have t := H.eight (fun _ m => lo _ (P.rev.sub m)) (P.rev.conn conn) my mr c d yr
    P.rev.mem vy vr (by omega) no
  have := P.bill lv
  omega

end Reopen.Door.Clear.Tri
