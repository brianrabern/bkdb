import Branch.Fill

/-! Three independent terminals. Charge each external edge to one outside colour, even when it meets two terminals. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

theorem triple (hM : Hyp E) (sz : T.card = 3) (ps : P.card = 3) (dj : Disjoint T P)
    (adj : ∀ u ∈ T, ∀ v ∈ T ∪ P, u ≠ v → ({u,v} : Finset V) ∈ E)
    (rem : ∀ u ∈ T, Rem E 5 u ∧ hdeg E u = 5) (rp : ∀ u ∈ P, Rem E 5 u)
    (ind : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ({u,v} : Finset V) ∉ E) : False := by
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨c,hc,ok⟩ := (rem _ ht).1
  let f (e : Finset V) := if h : (e \ P).Nonempty then h.choose else t
  let A (u) := E.filter fun e => u ∈ e ∧ Disjoint e T
  let L (u) := range 5 \ (A u).image fun e => c (f e)
  have size (u) (hu : u ∈ P) : 2 ≤ (L u).card := by
    have h := card_avoid_add_le (disjoint_right.mp dj hu) (E := E) (by
      intro l hl
      rw [pair_comm]
      exact adj l hl u (mem_union_right _ hu) (fun eq => disjoint_right.mp dj hu (eq ▸ hl)))
    have a : (A u).card ≤ 3 := by
      have := hM.deg6 _ (rp _ hu)
      unfold A
      omega
    have b := card_sdiff_add_card_inter (range 5) ((A u).image fun e => c (f e))
    rw [card_range] at b
    have d : (range 5 ∩ ((A u).image fun e => c (f e))).card ≤ (A u).card :=
      (card_le_card inter_subset_right).trans card_image_le
    unfold L
    omega
  have share : ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ∃ z ∈ L a, z ∈ L b := by
    by_contra no
    have d : (P : Set V).PairwiseDisjoint L := by
      intro a ha b hb ab
      exact disjoint_left.mpr fun z hz hz' => no ⟨a,ha,b,hb,ab,z,hz,hz'⟩
    have s : P.biUnion L ⊆ range 5 := by
      intro z hz
      obtain ⟨u,_,m⟩ := mem_biUnion.mp hz
      exact (mem_sdiff.mp m).1
    have l := card_le_card s
    rw [card_biUnion d,card_range] at l
    have k := sum_le_sum size
    simp [ps] at k
    omega
  obtain ⟨a,ha,b,hb,ab,z,za,zb⟩ := share
  obtain ⟨r,hr,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < P.card by rw [card_pair ab,ps]; decide)
  obtain ⟨d,dr,dz⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z} : Finset ℕ).card < (L r).card by rw [card_singleton]; exact size _ hr)
  have peq : P = {r,a,b} := by
    refine (eq_of_subset_of_card_le (insert_subset hr (insert_subset ha (singleton_subset_iff.mpr hb))) ?_).symm
    rw [card_insert_of_notMem ne, card_pair ab,ps]
  let g (i : V) := if i = r then d else if i ∈ P then z else c i
  have gr : g r = d := by simp [g]
  have ga : g a = z := by simp [g,ha,show a ≠ r from fun e => ne (by rw [← e]; simp)]
  have gb : g b = z := by simp [g,hb,show b ≠ r from fun e => ne (by rw [← e]; simp)]
  have out (u) (hu : u ∉ P) : g u = c u := by
    simp [g,hu,show u ≠ r from fun e => hu (e ▸ hr)]
  have inside (u) (hu : u ∈ P) : g u ∈ L u := by
    rw [peq,mem_insert,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · rwa [gr]
    · rwa [ga]
    · rwa [gb]
  apply hM.ncol
  refine fill hM Subset.rfl sz dj adj (fun u m => (rem u m).1) ⟨t,ht,(rem t ht).2⟩
    (c := g) ?_ ?_ ?_
  · intro u
    by_cases m : u ∈ P
    · exact mem_range.mp (mem_sdiff.mp (inside u m)).1
    rw [out u m]
    exact hc u
  · have s : P.image g ⊆ {d,z} := by
      intro i hi
      obtain ⟨u,m,rfl⟩ := mem_image.mp hi
      rw [peq,mem_insert,mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl <;> simp [gr,ga,gb]
    exact lt_of_le_of_lt ((card_le_card s).trans card_le_two) (by omega)
  intro e he hd
  by_cases n : Disjoint e P
  · obtain ⟨i,im,j,jm,ij⟩ := ok e (mem_del.mpr ⟨he,fun m => disjoint_left.mp hd m ht⟩)
    exact ⟨i,im,j,jm,by rwa [out i (disjoint_left.mp n im),out j (disjoint_left.mp n jm)]⟩
  obtain ⟨u,ue,up⟩ := not_disjoint_iff.mp n
  by_cases n : (e \ P).Nonempty
  · have m : f e ∈ e \ P := by simp only [f,dite_eq_left n]; exact n.choose_spec
    refine ⟨u,ue,f e,(mem_sdiff.mp m).1,?_⟩
    rw [out _ (mem_sdiff.mp m).2]
    exact fun eq => (mem_sdiff.mp (inside u up)).2
      (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,ue,hd⟩,eq.symm⟩)
  have s : e ⊆ P := fun i m => by
    by_contra l
    exact n ⟨i,mem_sdiff.mpr ⟨m,l⟩⟩
  have k := hM.wf _ he
  by_cases v : e.card = 2
  · obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp v
    exact False.elim <| ind i (s (by simp)) j (s (by simp)) ij he
  have eq := eq_of_subset_of_card_le s (by omega)
  subst e
  exact ⟨r,hr,a,ha,by rw [gr,ga]; exact fun e => dz (mem_singleton.mpr e)⟩

end BK9.Branch
