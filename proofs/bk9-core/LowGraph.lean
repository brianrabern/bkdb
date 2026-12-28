import LowShape

/-! Conjecture 12.1 when each nonempty high component is a four-clique. -/
namespace Reopen.Door.Clear.LowEdge
open Finset SimpleGraph BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Keep just those low edges needed to color the critical set.
The other rows still fill their slots at the high cliques. -/
def trim (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : SimpleGraph (Rows G) where
  Adj x y := G.Adj x.val y.val ∧ x.val ∈ A ∧ y.val ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {A : Finset V}

theorem liftConn {D : Finset (Rows G)} (C : ConnOn (trim G A) D) :
    ConnOn G (D.image Subtype.val) := by
  intro x hx y hy
  obtain ⟨a,m,rfl⟩ := mem_image.mp hx
  obtain ⟨b,n,rfl⟩ := mem_image.mp hy
  have p := C a m b n
  clear hy n
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨e.1.1,mem_image_of_mem _ e.2⟩

theorem lowForest (K : Crit G 4 A) : GallaiOn (trim G A) univ := by
  intro D _ two
  let T := D.image Subtype.val
  by_cases small : #D ≤ 1
  · exact .inl fun u m v n d => (d (card_le_one.mp small _ m _ n)).elim
  have active (x) (m : x ∈ D) : x.val ∈ A := by
    obtain ⟨y,n,e⟩ := exists_mem_notMem_of_card_lt_card (show #({x} : Finset (Rows G)) < #D by simp; omega)
    obtain ⟨z,h,_,_,_,adj⟩ := exists_crossing two.1 (singleton_subset_iff.mpr m) (singleton_nonempty _) n e
    obtain rfl := mem_singleton.mp h
    exact adj.2.1
  have sub : T ⊆ lowPart G 4 A := by
    intro v m
    obtain ⟨x,mx,rfl⟩ := mem_image.mp m
    have le := K.le_degIn (active x mx)
    exact mem_filter.mpr ⟨active x mx,le_antisymm ((degIn_le_degree A _).trans x.property) le⟩
  have lifted : TwoConnOn G T := by
    refine ⟨liftConn two.1,?_⟩
    intro x h
    obtain ⟨a,m,rfl⟩ := mem_image.mp h
    have eq : T.erase a.val = (D.erase a).image Subtype.val := by
      ext y
      simp only [T,mem_erase,mem_image]
      constructor
      · rintro ⟨ne,b,n,rfl⟩
        exact ⟨b,⟨by rintro rfl; contradiction,n⟩,rfl⟩
      rintro ⟨b,⟨d,n⟩,rfl⟩
      exact ⟨fun e => d (Subtype.ext e),b,n,rfl⟩
    rw [eq]
    exact liftConn (two.2 a m)
  rcases lowGallai G 4 _ K _ sub lifted with c|cy
  · exact .inl fun a m b n ne => ⟨c _ (mem_image_of_mem _ m) _ (mem_image_of_mem _ n)
      (fun h => ne (Subtype.ext h)),active _ m,active _ n⟩
  have eq : #T = #D := card_image_of_injective _ Subtype.val_injective
  refine .inr ⟨eq ▸ cy.1,eq ▸ cy.2.1,two.1,?_⟩
  intro v h
  have a : anchors G T v.val = (anchors (trim G A) D v).image Subtype.val := by
    ext w
    rw [mem_anchors]
    conv_rhs => rw [mem_image]
    constructor
    · rintro ⟨m,e⟩
      obtain ⟨z,n,rfl⟩ := mem_image.mp m
      exact ⟨z,mem_anchors.mpr ⟨n,e,active v h,active z n⟩,rfl⟩
    rintro ⟨z,m,rfl⟩
    exact ⟨mem_image_of_mem _ (mem_anchors.mp m).1,(mem_anchors.mp m).2.1⟩
  have d := cy.2.2.2 _ (mem_image_of_mem _ h)
  unfold degIn at d
  rw [a,card_image_of_injective _ Subtype.val_injective] at d
  exact d

/-- Five low vertices in a clique exhaust a critical graph. -/
theorem lowK5 (K : Crit G 4 univ) {S : Finset (Rows G)} (cl : CliqueOn (lows G) S)
    (big : 5 ≤ #S) : Fintype.card V = 5 ∧ CliqueOn G univ := by
  let T := S.image Subtype.val
  have eq : #T = #S := card_image_of_injective _ Subtype.val_injective
  have C : CliqueOn G T := by
    intro x m y n ne
    obtain ⟨a,l,rfl⟩ := mem_image.mp m
    obtain ⟨b,r,rfl⟩ := mem_image.mp n
    exact cl _ l _ r (fun e => ne (congrArg Subtype.val e))
  have le (v) (m : v ∈ T) : G.degree v ≤ 4 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact x.property
  have ne : T.Nonempty := card_pos.mp (by omega)
  have whole : T = univ := by
    apply eq_univ_of_forall
    intro v
    by_contra out
    obtain ⟨a,m,b,_,o,h⟩ := exists_crossing K.connOn (subset_univ _) ne (mem_univ v) out
    have less : degIn G T a < degIn G univ a :=
      card_lt_card ⟨filter_subset_filter _ (subset_univ _),fun d =>
        o (mem_anchors.mp (d (mem_anchors.mpr ⟨mem_univ b,h⟩))).1⟩
    rw [degIn_univ] at less
    have := C.degIn_add_one m
    have := le a m
    omega
  refine ⟨?_,whole ▸ C⟩
  obtain ⟨a,m⟩ := ne
  have := C.degIn_add_one m
  have := (degIn_le_degree T a).trans (le a m)
  rw [← card_univ,← whole]
  omega


theorem colorCriticalSet (K : Crit G 4 A) (cap : ∀ v, G.degree v ≤ 5)
    (blocks : ∀ v, G.degree v = 5 → ∃ U, Block G U ∧ v ∈ U)
    (cl : ∀ T, CliqueOn (lows G) T → #T ≤ 4) : ColOn G A 4 := by
  classical
  let L := trim G A
  have small (T) (m : CliqueOn L T) : #T ≤ 4 :=
    cl T (fun x hx y hy d => (m x hx y hy d).1)
  have le (x) : L.degree x ≤ (lows G).degree x := by
    rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply card_le_card
    intro y m
    rw [mem_neighborFinset] at m ⊢
    exact m.1
  have solve (Q : Type) [Fintype Q] (B : Net (Rows G) Q) (S : Simple B)
      (d : ∀ x, deg B x + (lows G).degree x ≤ 4) :
      ∃ c p, Good B c p ∧ ∀ x y : Rows G, x.val ∈ A → y.val ∈ A → (lows G).Adj x y → c x ≠ c y := by
    have bound (x) : deg B x + L.degree x ≤ 4 := (Nat.add_le_add_left (le x) _).trans (d x)
    have sh := shape (lowForest K) (fun v => (Nat.le_add_left ..).trans (bound v)) small
    obtain ⟨c,p,h,j,_⟩ := colorable B S bound sh
    exact ⟨c,p,h,fun x y m n adj => j x y ⟨adj,m,n⟩⟩
  obtain ⟨paint,h⟩ := paintOn G cap blocks A solve
  exact ⟨fun x => (paint x).val,fun x _ => (paint x).isLt,
    fun u m v n e eq => h _ m _ n e (Fin.ext eq)⟩

/-- No independence assumption on the lows. The sole critical graph
is the starting graph for Ore composition. -/
theorem fourCliqueCase (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Crit G 4 univ) (cap : ∀ v, G.degree v ≤ 5)
    (blocks : ∀ v, G.degree v = 5 → ∃ U, Block G U ∧ v ∈ U) :
    Fintype.card V = 5 ∧ CliqueOn G univ := by
  by_contra no
  exact K.1 (colorCriticalSet K cap blocks fun _ c =>
    Classical.byContradiction fun h => no (lowK5 K c (by omega)))

omit [DecidableEq V] in
/-- In fact a five-clique of lows is the only obstruction, whether or
not the graph is critical. -/
theorem fourColor (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : ∀ v, G.degree v ≤ 5)
    (blocks : ∀ v, G.degree v = 5 → ∃ U, Block G U ∧ v ∈ U)
    (no : G.CliqueFree 5) : G.Colorable 4 := by
  classical
  by_contra bad
  have fail : ∃ n, ∃ D : Finset V, ¬ColOn G D 4 ∧ #D = n :=
    ⟨_,univ,fun h => bad ((colOn_univ_iff G _).mp h),rfl⟩
  obtain ⟨D,h,e⟩ := Nat.find_spec fail
  have K : Crit G 4 D := by
    refine ⟨h,fun x m => Classical.byContradiction fun v => ?_⟩
    have l := Nat.find_min' fail ⟨_,v,rfl⟩
    have := card_erase_lt_of_mem m
    omega
  apply h
  apply colorCriticalSet K cap blocks
  intro T c
  by_contra! big
  obtain ⟨U,m,n⟩ := exists_subset_card_eq (show 5 ≤ #T from big)
  apply no (U.image Subtype.val)
  refine ⟨?_,(card_image_of_injective _ Subtype.val_injective).trans n⟩
  intro x hx y hy ne
  obtain ⟨a,l,rfl⟩ := mem_image.mp hx
  obtain ⟨b,r,rfl⟩ := mem_image.mp hy
  exact c _ (m l) _ (m r) (fun e => ne (congrArg Subtype.val e))

end Reopen.Door.Clear.LowEdge
