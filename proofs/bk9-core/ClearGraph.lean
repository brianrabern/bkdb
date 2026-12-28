import ClearRepair
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The independent-low, four-clique case of Conjecture 12.1.
The hypotheses below do not require criticality. -/
namespace Reopen.Door.Clear
open Finset Function SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A four-clique component of the degree-five subgraph with
single contact from every outside vertex. -/
structure Block (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop where
  size : #U = 4
  high : ∀ u ∈ U, G.degree u = 5
  clique : G.IsClique ↑U
  closed : ∀ u ∈ U, ∀ v, G.degree v = 5 → G.Adj u v → v ∈ U
  single : ∀ x ∉ U, ∀ u ∈ U, ∀ v ∈ U, G.Adj x u → G.Adj x v → u = v

theorem Block.unique {U T : Finset V} (A : Block G U) (D : Block G T)
    {x} (u : x ∈ U) (t : x ∈ T) : U = T := by
  refine eq_of_subset_of_card_le ?_ (by rw [A.size,D.size])
  intro y hy
  by_cases e : x = y
  · exact e ▸ t
  exact D.closed _ t y (A.high y hy) (A.clique u hy e)

theorem Block.outside {U : Finset V} (A : Block G U) {x} (hx : x ∈ U) :
    #(G.neighborFinset x \ U) = 2 := by
  have eq : G.neighborFinset x ∩ U = U.erase x := by
    ext v
    simp only [mem_inter,mem_neighborFinset,mem_erase]
    exact ⟨fun h => ⟨h.1.ne.symm,h.2⟩,fun h => ⟨A.clique hx h.2 h.1.symm,h.2⟩⟩
  have h := card_sdiff_add_card_inter (G.neighborFinset x) U
  rw [eq,card_neighborFinset_eq_degree,A.high x hx,card_erase_of_mem hx,A.size] at h
  omega

/-- The graph on the low vertices. -/
abbrev Rows (G : SimpleGraph V) [DecidableRel G.Adj] := {x : V // G.degree x ≤ 4}

abbrev lows (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph (Rows G) :=
  G.induce {x | G.degree x ≤ 4}

/-- Realize any suitable network coloring on the original graph. -/
theorem paintOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : ∀ v, G.degree v ≤ 5)
    (blocks : ∀ v, G.degree v = 5 → ∃ U, Block G U ∧ v ∈ U)
    (D : Finset V)
    (solve : ∀ (Q : Type) [Fintype Q] (B : Net (Rows G) Q), Simple B →
      (∀ x, deg B x + (lows G).degree x ≤ 4) →
      ∃ c p, Good B c p ∧ ∀ x y : Rows G, x.val ∈ D → y.val ∈ D → (lows G).Adj x y → c x ≠ c y) :
    ∃ paint : V → C, ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → paint x ≠ paint y := by
  classical
  let Q := {U : Finset V // Block G U}
  let W := {x : V // G.degree x ≤ 4}
  let port (q : Q) : C ≃ q.val := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,q.property.size,Fintype.card_fin])
  let v (q : Q) (i : C) : V := (port q i).val
  have mem (q i) : v q i ∈ q.val := (port q i).property
  let out (q : Q) (i : C) := G.neighborFinset (v q i) \ q.val
  let pair (q : Q) (i : C) : Bool ≃ out q i := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_bool]; exact (q.property.outside (mem q i)).symm)
  have edge (q i b) : G.Adj (v q i) (pair q i b).val :=
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (pair q i b).property).1
  have ext (q i b) : (pair q i b).val ∉ q.val :=
    (mem_sdiff.mp (pair q i b).property).2
  have low (q i b) : G.degree (pair q i b).val ≤ 4 := by
    by_contra! no
    have := cap (pair q i b).val
    exact ext q i b (q.property.closed _ (mem q i) _ (by omega) (edge q i b))
  let B : Net W Q := fun q s => ⟨(pair q s.1 s.2).val, low q s.1 s.2⟩
  have S : Simple B := by
    rintro q ⟨i,b⟩ ⟨j,d⟩ eq
    have e : (pair q i b).val = (pair q j d).val := congrArg Subtype.val eq
    have same : v q i = v q j := q.property.single _ (ext q i b) _ (mem q i) _ (mem q j)
      (edge q i b).symm (e.symm ▸ (edge q j d).symm)
    have ij := (port q).injective (Subtype.ext same)
    subst j
    exact Prod.ext rfl ((pair q i).injective (Subtype.ext e))
  have degree (x : W) : deg B x + (lows G).degree x ≤ 4 := by
    let high (q : Q) := if h : Meets B q x then v q h.choose.1 else v q 0
    have inside (q) : high q ∈ q.val := by unfold high; split <;> apply mem
    apply le_trans _ x.property
    rw [← card_neighborFinset_eq_degree]
    let F := (univ.filter fun q => Meets B q x).image high
    let T := ((lows G).neighborFinset x).image Subtype.val
    have dis : Disjoint F T := by
      refine disjoint_left.mpr ?_
      intro u m t
      obtain ⟨q,_,rfl⟩ := mem_image.mp m
      obtain ⟨y,_,e⟩ := mem_image.mp t
      have h := q.property.high _ (inside q)
      rw [← e] at h
      have := y.property
      omega
    have sub : F ∪ T ⊆ G.neighborFinset x.val := by
      intro u m
      rw [mem_neighborFinset]
      rcases mem_union.mp m with h|h
      · obtain ⟨q,t,rfl⟩ := mem_image.mp h
        have a := (mem_filter.mp t).2
        unfold high; rw [dite_eq_left a]
        have eq : (pair q a.choose.1 a.choose.2).val = x.val := congrArg Subtype.val a.choose_spec
        exact eq ▸ (edge q a.choose.1 a.choose.2).symm
      obtain ⟨y,t,rfl⟩ := mem_image.mp h
      exact ((lows G).mem_neighborFinset _ _).mp t
    have inj : Injective high := fun q r eq =>
      Subtype.ext (q.property.unique r.property (inside q) (eq.symm ▸ inside r))
    have le := card_le_card sub
    rw [card_union_of_disjoint dis] at le
    unfold F T at le
    rw [card_image_of_injective _ inj,card_image_of_injective _ Subtype.val_injective,
      card_neighborFinset_eq_degree] at le
    exact le
  obtain ⟨c,p,good,proper⟩ := solve Q B S degree
  have label (x) (h : G.degree x = 5) : ∃ q i, v q i = x := by
    obtain ⟨U,d,m⟩ := blocks x h
    let q : Q := ⟨U,d⟩
    exact ⟨q,(port q).symm ⟨x,m⟩,congrArg Subtype.val ((port q).apply_symm_apply _)⟩
  let paint : V → C := fun x => if h : G.degree x = 5 then
    p (label x h).choose (label x h).choose_spec.choose
    else c ⟨x,by have := cap x; omega⟩
  have hi (q i) : paint (v q i) = p q i := by
    have h := q.property.high _ (mem q i)
    unfold paint; rw [dite_eq_left h]
    have e := (label _ h).choose_spec.choose_spec
    have same : (label _ h).choose = q :=
      Subtype.ext ((label _ h).choose.property.unique q.property
        (mem _ (label _ h).choose_spec.choose) (e.symm ▸ mem q i))
    exact (show ∀ r j, v r j = v q i → r = q → p r j = p q i from by
      rintro r j d rfl
      rw [(port r).injective (Subtype.ext d)]) _ _ e same
  have cross (q i) (y : V) (lo : G.degree y ≤ 4) (adj : G.Adj (v q i) y) :
      paint (v q i) ≠ paint y := by
    have off : y ∉ q.val := fun m => by have := q.property.high y m; omega
    have m : y ∈ out q i := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,off⟩
    obtain ⟨b,e⟩ := (pair q i).surjective ⟨y,m⟩
    have eq : B q (i,b) = ⟨y,lo⟩ := Subtype.ext (show (pair q i b).val = y from congrArg Subtype.val e)
    rw [hi,show paint y = c ⟨y,lo⟩ by simp [paint,show G.degree y ≠ 5 by omega],← eq]
    exact (good.2 q (i,b)).symm
  refine ⟨paint,?_⟩
  intro x mx y my adj
  by_cases hx : G.degree x = 5
  · obtain ⟨q,i,rfl⟩ := label x hx
    by_cases hy : G.degree y = 5
    · have m := q.property.closed _ (mem q i) y hy adj
      obtain ⟨j,e⟩ := (port q).surjective ⟨y,m⟩
      have eq : v q j = y := congrArg Subtype.val e
      rw [← eq,hi,hi]
      exact (good.1 q).ne (fun h => adj.ne ((congrArg (v q) h).trans eq))
    exact cross q i y (by have := cap y; omega) adj
  have lo : G.degree x ≤ 4 := by have := cap x; omega
  by_cases hy : G.degree y = 5
  · obtain ⟨q,i,rfl⟩ := label y hy
    exact (cross q i x lo adj.symm).symm
  have ly : G.degree y ≤ 4 := by have := cap y; omega
  change paint x ≠ paint y
  simp only [paint,dite_eq_right hx,dite_eq_right hy]
  exact proper ⟨x,lo⟩ ⟨y,ly⟩ mx my adj

theorem viaNetwork (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : ∀ v, G.degree v ≤ 5)
    (blocks : ∀ v, G.degree v = 5 → ∃ U, Block G U ∧ v ∈ U)
    (solve : ∀ (Q : Type) [Fintype Q] (B : Net (Rows G) Q), Simple B →
      (∀ x, deg B x + (lows G).degree x ≤ 4) →
      ∃ c p, Good B c p ∧ ∀ x y, (lows G).Adj x y → c x ≠ c y) :
    G.Colorable 4 := by
  obtain ⟨p,h⟩ := paintOn G cap blocks univ (fun Q _ B S d => by
    obtain ⟨c,p,k,m⟩ := solve Q B S d
    exact ⟨c,p,k,fun x y _ _ => m x y⟩)
  exact ⟨Coloring.mk p (fun {x y} => h x (mem_univ _) y (mem_univ _))⟩

/-- No graph satisfying these three hypotheses is five-critical. -/
theorem independentLowFour (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : ∀ v, G.degree v ≤ 5)
    (indep : ∀ v w, G.degree v ≤ 4 → G.degree w ≤ 4 → ¬G.Adj v w)
    (blocks : ∀ v, G.degree v = 5 → ∃ U, Block G U ∧ v ∈ U) :
    G.Colorable 4 := by
  apply viaNetwork G cap blocks
  intro Q _ B S d
  obtain ⟨c,p,h,_⟩ := colorable B S (fun x => (Nat.le_add_right ..).trans (d x))
  exact ⟨c,p,h,fun x y e => (indep x y x.property y.property e).elim⟩

end Reopen.Door.Clear
