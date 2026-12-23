import DirectSeparate

/-! # XIV §4. Contract exactly two displays. -/
namespace BK9.V3.Direct
open Finset HighLabels LowTriangle
variable {V : Type} [DecidableEq V] [Fintype V] {G J K : SimpleGraph V}
    [DecidableRel J.Adj] [DecidableRel K.Adj]
    {A B S R Z : Finset V} {P : Finset (Finset V)} {q y p z a b u v : V}
    {t : V → Finset V} {m : V → V}

/-- A low adjacent to either mark is adjacent to both. Only the indicated
two triangles have been contracted. -/
structure Joint (J : SimpleGraph V) [DecidableRel J.Adj] (S Z : Finset V)
    (t : V → Finset V) (m : V → V) (L : Finset V) : Prop where
  family : TerminalFamily J S Z t m
  clique : CliqueOn J L
  low : L ⊆ lowPart J 4 S
  rest : ∀ x ∈ Z, L ⊆ LowTriangle.rest S (t x) x (m x)
  hits : ∀ x ∈ Z, ∀ u ∈ L, J.Adj x u ∨ J.Adj (m x) u
  includes : ∀ x ∈ Z, ∀ u ∈ LowTriangle.rest S (t x) x (m x),
    J.Adj x u → u ∈ lowPart J 4 S → u ∈ L
  one : ∀ x ∈ Z, ∀ u ∈ L, J.Adj x u → ¬ J.Adj (m x) u
  last : S.card = 13 → Z.card = 2 → L.card = 3

variable {L : Finset V}

omit [Fintype V] [DecidableRel K.Adj] in
theorem Joint.other (h : Joint J S Z t m L)
    (i : q ∈ Z) (j : p ∈ Z) (ne : q ≠ p) (k : u ∈ L) :
    2 ≤ degIn J (tips4 q (m q) p (m p)) u := by
  have pick (x) (i : x ∈ Z) : ∃ a ∈ ({x,m x} : Finset V), J.Adj u a := by
    rcases h.hits x i u k with e|e
    · exact ⟨_,mem_insert_self ..,e.symm⟩
    exact ⟨m x,by simp,e.symm⟩
  obtain ⟨a,ai,au⟩ := pick _ i
  obtain ⟨b,bj,bu⟩ := pick _ j
  have sub (x) : ({x,m x} : Finset V) ⊆ display (t x) x (m x) :=
    insert_subset (mem_insert_self ..) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self ..)))
  have ab := disjoint_iff_ne.mp (h.family.disjoint _ i _ j ne) _ (sub _ ai) _ (sub _ bj)
  exact (card_pair ab).ge.trans (le_degIn_of_subset
    (insert_subset (mem_union_left _ ai) (singleton_subset_iff.mpr (mem_union_right _ bj)))
    (by simp [au,bu]))

omit [Fintype V] in
theorem joint_of_pair (red : MarkReduction J S Z t m K R)
    (all : CliqueOn K Z) : ∃ L, Joint J S Z t m L := by
  classical
  let L := (lowPart K 4 R \ Z).filter fun x => ∃ v ∈ Z, K.Adj v x
  have data (x) (i : x ∈ L) : x ∈ lowPart K 4 R ∧ x ∉ Z ∧ ∃ v ∈ Z, K.Adj v x :=
    ⟨(mem_sdiff.mp (mem_filter.mp i).1).1,(mem_sdiff.mp (mem_filter.mp i).1).2,
      (mem_filter.mp i).2⟩
  have low (x) (i : x ∈ Z) : x ∈ lowPart K 4 R := mem_filter.mpr ⟨red.marks i,red.low x i⟩
  have r (x) (i : x ∈ L) := (mem_filter.mp (data x i).1).1
  have out (x) (i : x ∈ L) := (data x i).2.1
  have adj (x) (i : x ∈ Z) (u) (k : u ∈ L) : K.Adj x u := by
    obtain ⟨l,n,v,h,e⟩ := data u k
    by_cases eq : x = v
    · exact eq.symm ▸ e
    exact red.split.low_cliques _ (low _ i) _ (low _ h) _ l (fun e => n (e ▸ i))
      (all _ i _ h eq) e
  have contact (x) (i : x ∈ Z) (u) (k : u ∈ L) : J.Adj x u ∨ J.Adj (m x) u := by
    obtain ⟨a,b,h,j,e⟩ := (red.lifts.edge _ (red.marks i) _ (r u k)).mp (adj x i u k)
    have eq := j.resolve_right fun l => out _ k l.1
    subst b
    rcases h with rfl|⟨_,rfl⟩
    · exact .inl e
    · exact .inr e
  refine ⟨L,red.family,?_,?_,?_,contact,?_,?_,?_⟩
  · intro u i v j ne
    obtain ⟨_,_,x,h,e⟩ := data u i
    exact (red.unmarked (r _ i) (r _ j) (out _ i) (out _ j)).mp
      (red.split.low_cliques _ (data _ i).1 _ (low _ h) _ (data _ j).1 ne e.symm (adj _ h _ j))
  · intro x i
    exact mem_filter.mpr ⟨red.sub (r _ i),
      (red.unchanged _ (r _ i) (out _ i)).symm.trans (mem_filter.mp (data x i).1).2⟩
  · intro x i u k
    exact red.external i (r _ k) (fun e => out _ k (e.symm ▸ i)) (.inl rfl)
  · intro x i u rest e ul
    obtain ⟨us,du⟩ := mem_filter.mp ul
    have nz : u ∉ Z := by
      intro h
      have := ((red.family.terminal _ h).tip_high red.original red.bound).1.2
      omega
    have stay : survives Z t m u := by
      intro v j
      have d := red.family.terminal v j
      constructor
      · intro k
        have := (d.tip_high red.original red.bound).2.2
        rw [← k] at this
        omega
      · intro k
        by_cases xv : x = v
        · subst v
          exact (mem_sdiff.mp rest).2 (mem_insert_of_mem (mem_insert_of_mem k))
        exact d.no_cross k (red.family.apart j i xv (mem_insert_self ..)) e.symm
    have ur := (red.support _).mpr ⟨us,stay⟩
    have h := (red.unchanged _ ur nz).trans du
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨ur,h⟩,nz⟩,x,i,
      (red.lifts.edge _ (red.marks i) _ ur).mpr ⟨_,_,.inl rfl,.inl rfl,e⟩⟩
  · intro x i u k e h
    exact (red.family.terminal _ i).ne
      (red.lifts.unique _ (red.marks i) _ (r _ k) _ _ _ _ (.inl rfl) (.inl rfl)
        e (.inr ⟨i,rfl⟩) (.inl rfl) h).1
  · intro n two
    have size := red.size
    have five : R.card = 5 := by omega
    have eq : L = R \ Z := by
      refine Subset.antisymm (fun x i => mem_sdiff.mpr ⟨r _ i,out _ i⟩) ?_
      intro x i
      obtain ⟨k,h⟩ := mem_sdiff.mp i
      have := red.critical.min_degree k
      have := degIn_card (G := K) k
      obtain ⟨v,j⟩ := card_pos.mp (show 0 < Z.card by omega)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨k,by omega⟩,h⟩,
        v,j,red.critical.five_clique five _ (red.marks j) _ k (fun e => h (e ▸ j))⟩
    rw [eq,card_sdiff_of_subset red.marks,five,two]

theorem pair_reduction (red : ProtectedReduction J S P t m K R) (ore : FiveOreOn J S)
    (i : q ∈ protectedSet J S P) (j : p ∈ protectedSet J S P) (ne : q ≠ p)
    (a' : a = q ∨ a = m q) (b' : b = p ∨ b = m p) (e : J.Adj a b) :
    ∃ L, Joint J S {q,p} t m L := by
  have sub : ({q,p} : Finset V) ⊆ protectedSet J S P := insert_subset i (singleton_subset_iff.mpr j)
  have f : TerminalFamily J S {q,p} t m :=
    ⟨fun _ h => red.family.terminal _ (sub h),fun _ h _ k => red.family.disjoint _ (sub h) _ (sub k)⟩
  obtain ⟨H,_,D,r⟩ := f.contract red.original ore red.bound red.labels.covered
  have hq : q ∈ ({q,p} : Finset V) := mem_insert_self ..
  have hp : p ∈ ({q,p} : Finset V) := by simp
  have k := (r.lifts.edge _ (r.marks hq) _ (r.marks hp)).mpr
    ⟨a,b,a'.imp_right (fun h => ⟨hq,h⟩),b'.imp_right (fun h => ⟨hp,h⟩),e⟩
  apply joint_of_pair r
  intro x h y l n
  simp only [mem_insert,mem_singleton] at h l
  rcases h with rfl|rfl <;> rcases l with rfl|rfl <;> first | contradiction | exact k | exact k.symm

end BK9.V3.Direct
