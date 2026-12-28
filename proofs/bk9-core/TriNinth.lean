import TriTour

/-! Equality in the internal turn count. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v : V}

variable {f g : V → C} {i j k : V}

/-- The two colors not carried by the colored highs. -/
def sparePair (Q : Finset V) (f : V → C) (i : V) :=
  univ \ (Q.erase i).image f

def Thin (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (f : V → C) (i : V) :=
  ∀ u ∈ Q, (Rest G Q u).image f = sparePair Q f i

omit [DecidableRel G.Adj] [Fintype V] in
theorem spare_iff {a : C} : a ∈ sparePair Q f i ↔ ∀ j ∈ Q, j ≠ i → f j ≠ a := by
  simp only [sparePair,mem_sdiff,mem_univ,true_and,mem_image,mem_erase,not_exists,not_and]
  exact ⟨fun p j m d => p j ⟨d,m⟩,fun p j m => p j m.2 m.1⟩

theorem spare_size (T : Triple G Q) (m : i ∈ Q) (h : Hole G f i) :
    #(sparePair Q f i) = 2 := by
  have inj : Set.InjOn f ↑(Q.erase i) := by
    intro a l b r eq
    obtain ⟨d,k⟩ := mem_erase.mp l
    obtain ⟨e,t⟩ := mem_erase.mp r
    exact by_contra fun n => h _ d _ e (T.clique k t n) eq
  rw [sparePair,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_image_iff.mpr inj,card_erase_of_mem m,T.size]

omit [DecidableRel G.Adj] in
theorem exits (p : y ∈ donors G Q f i u) : G.Adj u y := by
  obtain ⟨_,_,_,b⟩ := donor_iff.mp p
  exact b.1

theorem sharp (bad : ¬G.Colorable 4) (T : Triple G Q) (m : i ∈ Q) (h : Hole G f i)
    (few : ways G Q f i ≤ 3) :
    Thin G Q f i ∧ ports G Q f i = Q ∧
    (∀ u ∈ Q, #(donors G Q f i u) = 1) ∧ ways G Q f i = 3 := by
  obtain ⟨full,one⟩ := (forkCount bad T m h).resolve_left (by omega)
  refine ⟨?_,full,one,?_⟩
  · intro u mu
    have k : u ∈ ports G Q f i := full.symm ▸ mu
    obtain ⟨g,p⟩ := (mem_filter.mp k).2
    obtain ⟨_,o,eq,same⟩ := p.good m h
    have free := (budget bad T m h k).2 (one u mu).le g p
    have pair : sparePair Q g u = sparePair Q f i := by simp only [sparePair,same]
    rw [← pair]
    ext a
    constructor
    · intro l
      obtain ⟨y,r,rfl⟩ := mem_image.mp l
      obtain ⟨e,n⟩ := mem_sdiff.mp r
      rw [mem_neighborFinset] at e
      apply spare_iff.mpr
      intro j mj d v
      exact n ((free j mj d).2 y e ((eq y n).trans v.symm) ▸ mj)
    intro l
    obtain ⟨y,e,s⟩ := allSeen bad o a
    have n : y ∉ Q := fun my => spare_iff.mp l y my e.ne.symm s
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr e,n⟩,(eq y n).symm.trans s⟩
  rw [ways,full,sum_congr rfl one,sum_const,nsmul_eq_mul,T.size]
  decide

theorem Thin.outside (thin : Thin G Q f i) (l : u ∈ Q) (n : y ∉ Q) (e : G.Adj u y) :
    f y ∈ sparePair Q f i := by
  rw [← thin u l]
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr e,n⟩)

theorem Thin.few (thin : Thin G Q f i) (T : Triple G Q) (m : i ∈ Q) (h : Hole G f i) :
    ways G Q f i ≤ 3 := by
  have one (u) (l : u ∈ ports G Q f i) : #(donors G Q f i u) ≤ 1 := by
    have mu := (mem_filter.mp l).1
    let R := Rest G Q u
    have sz : #R = 3 := T.outside mu
    obtain ⟨y,a,z,b,d,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (show #(R.image f) < #R by unfold R; rw [thin u mu,spare_size T m h,show #(Rest G Q u) = 3 from sz]; decide)
      (f := f) (fun _ k => mem_image_of_mem _ k)
    have sub : donors G Q f i u ⊆ R \ {y,z} := by
      intro w k
      obtain ⟨n,g,p,s⟩ := donor_iff.mp k
      have same := (p.good m h).2.2.1
      have agree := (same y (mem_sdiff.mp a).2).trans (eq.trans (same z (mem_sdiff.mp b).2).symm)
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr s.1,n⟩,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact d.symm (s.2 z ((mem_neighborFinset ..).mp (mem_sdiff.mp b).1) agree.symm)
      exact d (s.2 y ((mem_neighborFinset ..).mp (mem_sdiff.mp a).1) agree)
    have both : ({y,z} : Finset V) ⊆ R := insert_subset a (singleton_subset_iff.mpr b)
    exact (card_le_card sub).trans (by rw [card_sdiff_of_subset both,sz,card_pair d])
  apply (sum_le_sum one).trans
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,← T.size]
  exact card_le_card (filter_subset ..)

theorem ninth (bad : ¬G.Colorable 4) (T : Triple G Q) (m : i ∈ Q) (h : Hole G f i) :
    4 ≤ ways G Q f i ↔ ¬Thin G Q f i :=
  ⟨fun big thin => Nat.not_succ_le_self 3 (big.trans (thin.few T m h)),
    fun no => by_contra fun r => no (sharp bad T m h (by omega)).1⟩

omit [DecidableRel G.Adj] in
/-- Each departure is an actual new low blank. -/
theorem depart (m : i ∈ Q) (h : Hole G f i) (d : y ∈ donors G Q f i u) :
    ∃ g, Hole G g y ∧ ∀ z ∉ Q, g z = f z := by
  obtain ⟨_,g,p,s⟩ := donor_iff.mp d
  obtain ⟨k,o,eq,_⟩ := p.good m h
  refine ⟨_,s.slide o,fun z n => ?_⟩
  rw [update_of_ne (show z ≠ u by rintro rfl; contradiction),eq z n]

/-- Starting at a low blank, count distinct alternatives to returning
when the contacts are all different. -/
theorem thirdExit (bad : ¬G.Colorable 4) (T : Triple G Q) (cap : Cap G)
    (m : i ∈ Q) (h : Hole G f x) (out : x ∉ Q) (e : G.Adj x i)
    (single : ∀ v, Touch G Q v → Single G Q v)
    (rich : ¬Thin G Q (update f x (f i)) i) :
    ∃ S : Finset V, 3 ≤ #S ∧ x ∉ S ∧ ∀ y ∈ S, Touch G Q y ∧
      ∃ g, Hole G g y ∧ g x = f i ∧ ∀ z ∉ Q, z ≠ x → g z = f z := by
  let w := update f x (f i)
  have a : Hole G w i := (lowSlide bad h (T.low cap ⟨out,i,m,e.symm⟩) e).slide h
  let P := ports G Q w i
  let D := donors G Q w i
  have dis : (↑P : Set V).PairwiseDisjoint D := by
    intro u l v r d
    exact disjoint_left.mpr fun y s t =>
      d (single _ ⟨(donor_iff.mp s).1,_,(mem_filter.mp l).1,exits s⟩ _ (mem_filter.mp l).1
        _ (mem_filter.mp r).1 (exits s) (exits t))
  refine ⟨(P.biUnion D).erase x,?_,by simp,?_⟩
  · have big : 4 ≤ #(P.biUnion D) := by rw [card_biUnion dis]; exact (ninth bad T m a).mpr rich
    have := card_le_card (show P.biUnion D ⊆ insert x ((P.biUnion D).erase x) by
      intro v mv
      by_cases n : v = x
      · exact mem_insert.mpr (.inl n)
      exact mem_insert_of_mem (mem_erase.mpr ⟨n,mv⟩))
    have := card_insert_le x ((P.biUnion D).erase x)
    omega
  intro y k
  obtain ⟨u,l,d⟩ := mem_biUnion.mp (mem_erase.mp k).2
  obtain ⟨g,o,eq⟩ := depart m a d
  refine ⟨⟨(donor_iff.mp d).1,u,(mem_filter.mp l).1,exits d⟩,g,o,?_,fun z nz dx => ?_⟩
  · rw [eq _ out]; exact update_self ..
  rw [eq _ nz]; exact update_of_ne dx ..

end Reopen.Door.Clear.Tri
