import BlockBudget

/-! # A low block separating a vertex deletion -/
namespace ThreeEdges.LowShore
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B D H S T : Finset V} {x y u v z : V} {c : V → ℕ}

omit [DecidableRel G.Adj] in
private theorem meets_block (crit : CriticalOn G S) (hx : x ∈ S \ D)
    (asub : A ⊆ (S \ D).erase x) (a : A.Nonempty)
    (b : (((S \ D).erase x) \ A).Nonempty)
    (sep : ∀ u ∈ A, ∀ v ∈ (S \ D).erase x, G.Adj u v → v ∈ A) :
    ∃ u ∈ D, ∃ y ∈ A, G.Adj u y := by
  obtain ⟨v,k⟩ := b
  have sub : (S \ D).erase x ⊆ S.erase x := erase_subset_erase _ sdiff_subset
  obtain ⟨y,l,z,m,n,e⟩ := exists_crossing (crit.two_connected.2 _ (mem_sdiff.mp hx).1)
    (asub.trans sub) a (sub (mem_sdiff.mp k).1) (mem_sdiff.mp k).2
  refine ⟨z,?_,y,l,e.symm⟩
  exact by_contra fun o => n (sep _ l _ (mem_erase.mpr
    ⟨(mem_erase.mp m).1,mem_sdiff.mpr ⟨mem_of_mem_erase m,o⟩⟩) e)

theorem find_side (crit : CriticalOn G S) (low : D ⊆ lowPart G 4 S)
    (cn : TwoConnOn G D) (hx : x ∈ S \ D) (cap : degIn G S x ≤ 5)
    (no : ¬ConnOn G ((S \ D).erase x)) :
    ∃ A, BlockSide G S D A x ∧ ∃ v ∈ D, ∃ z ∈ S \ D, z ∉ A ∧ z ≠ x ∧ G.Adj v z := by
  let R := (S \ D).erase x
  have chooseSide (A : Finset V) (sub : A ⊆ R) (a : A.Nonempty) (b : (R \ A).Nonempty)
      (sep : ∀ u ∈ A, ∀ v ∈ R, G.Adj u v → v ∈ A) (few : degIn G A x ≤ 2) :
      BlockSide G S D A x ∧ ∃ v ∈ D, ∃ z ∈ S \ D, z ∉ A ∧ z ≠ x ∧ G.Adj v z := by
    have t := meets_block crit hx sub a b sep
    have rev (u) (k : u ∈ R \ A) (v) (l : v ∈ R) (e : G.Adj u v) : v ∈ R \ A :=
      mem_sdiff.mpr ⟨l,fun i => (mem_sdiff.mp k).2 (sep _ i _ (mem_sdiff.mp k).1 e.symm)⟩
    obtain ⟨v,i,z,j,e⟩ := meets_block crit hx sdiff_subset b
      (a.mono (subset_sdiff.mpr ⟨sub,disjoint_sdiff⟩)) rev
    obtain ⟨r,o⟩ := mem_sdiff.mp j
    exact ⟨⟨crit,low,cn,sub.trans (erase_subset ..),hx,fun h => notMem_erase _ _ (sub h),
      fun _ l _ k n e => by_contra fun q => n (sep _ l _ (mem_erase.mpr ⟨q,k⟩) e),few,t⟩,
      v,i,z,mem_of_mem_erase r,o,(mem_erase.mp r).1,e⟩
  unfold ConnOn at no
  push Not at no
  obtain ⟨u,h,v,k,n⟩ := no
  obtain ⟨A,t,i⟩ := component_exists G h
  have b : (R \ A).Nonempty := ⟨v,mem_sdiff.mpr ⟨k,fun l => n (Reach.mono (t.conn _ i _ l) t.sub)⟩⟩
  by_cases few : degIn G A x ≤ 2
  · exact ⟨A,chooseSide A t.sub t.nonempty b t.closed few⟩
  have eq := degIn_union (G := G) (disjoint_sdiff (s := A) (t := R)) x
  rw [union_sdiff_of_subset t.sub] at eq
  have := (degIn_mono (G := G) (show R ⊆ S from (erase_subset ..).trans sdiff_subset) x).trans cap
  unfold R at *
  exact ⟨_,chooseSide _ sdiff_subset b (t.nonempty.mono
    (subset_sdiff.mpr ⟨t.sub,disjoint_sdiff⟩)) (fun _ l _ j e => mem_sdiff.mpr
      ⟨j,fun z => (mem_sdiff.mp l).2 (t.closed _ z _ (mem_sdiff.mp l).1 e.symm)⟩) (by omega)⟩

/-- Two costs at a separating vertex. There must be at least two
external places at each block vertex. Each place after the first
costs the pivot another neighbour beyond its first three. -/
theorem split_cost (crit : CriticalOn G S) (low : D ⊆ lowPart G 4 S)
    (cn : TwoConnOn G D) (hx : x ∈ S \ D) (cap : degIn G S x ≤ 5)
    (no : ¬ConnOn G ((S \ D).erase x)) (i : u ∈ D) :
    2 ≤ degIn G (S \ D) u ∧
      degIn G D x + 2 + degIn G (S \ D) u ≤ degIn G S x := by
  obtain ⟨A,p,h⟩ := find_side crit low cn hx cap no
  have sum (z) := degIn_union (G := G) (disjoint_sdiff (s := A) (t := S \ D)) z
  have a := sum x
  have b := sum u
  rw [union_sdiff_of_subset p.sub] at a b
  obtain ⟨l,r⟩ := p.pattern h i
  have := p.places h i
  have m := (p.heavy h).trans (degIn_mono (erase_subset ..) x)
  have e := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) x
  rw [union_sdiff_of_subset (low.trans (filter_subset ..))] at e
  omega

omit [DecidableRel G.Adj] in
theorem two_connected_clique (cl : CliqueOn G D) : TwoConnOn G D := by
  have cn : ∀ U ⊆ D, ConnOn G U := by
    intro U sub a i b j
    by_cases eq : a = b
    · subst b; exact .refl
    exact .single ⟨cl _ (sub i) _ (sub j) eq,j⟩
  exact ⟨cn _ Subset.rfl,fun _ _ => cn _ (erase_subset ..)⟩

/-- Removing a low four-clique preserves two-connectivity. -/
theorem four_complement (crit : CriticalOn G S) (low : D ⊆ lowPart G 4 S)
    (cl : CliqueOn G D) (four : D.card = 4) (cap : ∀ v ∈ S, degIn G S v ≤ 5) :
    TwoConnOn G (S \ D) := by
  have t := two_connected_clique cl
  refine ⟨complement_connected crit.crit low t.1,fun x k => ?_⟩
  by_contra n
  obtain ⟨u,i⟩ := card_pos.mp (show 0 < D.card by omega)
  have big := (split_cost crit low t k (cap _ (mem_sdiff.mp k).1) n i).1
  have e := degIn_union (G := G) (disjoint_sdiff (s := D) (t := S)) u
  rw [union_sdiff_of_subset (low.trans (filter_subset ..)),(mem_filter.mp (low i)).2] at e
  have := cl.degIn_add_one i
  omega

#print axioms split_cost
#print axioms four_complement
end ThreeEdges.LowShore
