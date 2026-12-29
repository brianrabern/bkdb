import NineFan

/-! # Colour the forced eleven vertices and finish the three-edge proof -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {F : SimpleGraph V} [DecidableRel F.Adj]

open Relation LowTriangle

variable {t h : Sides V}

open Avoid MuleLists

namespace Fan
variable {L : V → Finset ℕ}

omit [Fintype V] in
theorem triangle (size : T.card = 3) (pal : Palette D R (anchors G D) L)
    (large : ∀ v ∈ T, 5 ≤ (L v).card) :
    ∃ f g, Paint D L f ∧ Paint T L g ∧
      ∀ x ∈ R, ¬ left L (anchors G D) f x ⊆ T.image g := by
  obtain ⟨u,v,w,uv,uw,vw,rfl⟩ := card_eq_three.mp size
  obtain ⟨f,hf,a,ha,b,hb,c,hc,ab,ac,bc,good⟩ :=
    pal.choose (large u (by simp)) (large v (by simp)) (large w (by simp))
  let g (z : V) := if z = u then a else if z = v then b else c
  have gu : g u = a := by simp [g]
  have gv : g v = b := by simp [g,uv.symm]
  have gw : g w = c := by simp [g,uw.symm,vw.symm]
  refine ⟨f,g,hf,⟨?_,?_⟩,?_⟩
  · simp [gu,gv,gw,ha,hb,hc]
  · intro z hz t ht e
    simp only [mem_coe,mem_insert,mem_singleton] at hz ht
    rcases hz with rfl | rfl | rfl <;> rcases ht with h | h | h <;>
      subst t <;> simp_all
  intro x hx
  simpa only [image_insert,image_singleton,gu,gv,gw] using
    (show ¬ left L (anchors G D) f x ⊆ {a,b,c} from good _ (mem_image_of_mem _ hx))

variable (p : Fan G T D R)
include p

omit [Fintype V] in
theorem assign (pal : Palette D R (anchors G D) L) (large : ∀ v ∈ T, 5 ≤ (L v).card) :
    ∃ d : V → ℕ, (∀ v ∈ T ∪ D ∪ R, d v ∈ L v) ∧
      ∀ u ∈ T ∪ D ∪ R, ∀ v ∈ T ∪ D ∪ R, G.Adj u v → d u ≠ d v := by
  classical
  obtain ⟨f,g,hf,hg,ok⟩ := triangle p.tri.card_eq pal large
  have choice (x) (hx : x ∈ R) : ∃ a ∈ L x, a ∉ (anchors G D x).image f ∧ a ∉ T.image g := by
    obtain ⟨a,h,out⟩ := not_subset.mp (ok x hx)
    exact ⟨a,(mem_sdiff.mp h).1,(mem_sdiff.mp h).2,out⟩
  choose! c hc using choice
  let d v := if v ∈ R then c v else if v ∈ T then g v else f v
  have tr (v) (h : v ∈ T) : d v = g v := by simp [d,h,Finset.disjoint_right.mp p.side h]
  have bd (v) (h : v ∈ D) : d v = f v := by
    simp [d,Finset.disjoint_right.mp p.off h,Finset.disjoint_right.mp p.away h]
  have rp (v) (h : v ∈ R) : d v = c v := by simp [d,h]
  have across (x) (hx : x ∈ R) (v) (hv : v ∈ T ∪ D) (e : G.Adj x v) : d x ≠ d v := by
    rw [rp x hx]
    rcases mem_union.mp hv with i | i
    · rw [tr v i]
      exact fun eq => (hc x hx).2.2 (eq.symm ▸ mem_image_of_mem g i)
    rw [bd v i]
    exact fun eq => (hc x hx).2.1 (eq.symm ▸ mem_image_of_mem f (mem_anchors.mpr ⟨i,e⟩))
  refine ⟨d,?_,?_⟩
  · intro v h
    simp only [mem_union] at h
    rcases h with (i | i) | i
    · rw [tr v i]; exact hg.1 v i
    · rw [bd v i]; exact hf.1 v i
    rw [rp v i]; exact (hc v i).1
  intro u hu v hv e
  rcases mem_union.mp hu with i | i <;> rcases mem_union.mp hv with j | j
  · rcases mem_union.mp i with a | a <;> rcases mem_union.mp j with b | b
    · rw [tr u a,tr v b]
      exact fun eq => e.ne (hg.2 a b eq)
    · exact (p.apart _ a _ b e).elim
    · exact (p.apart _ b _ a e.symm).elim
    rw [bd u a,bd v b]
    exact fun eq => e.ne (hf.2 a b eq)
  · exact (across v j u i e.symm).symm
  · exact across u i v j e
  exact (p.independent _ i _ j e).elim

theorem impossible (m : Reverse.Minimum G) : False := by
  classical
  let S := T ∪ D ∪ R
  let X := univ \ S
  have ne : X ≠ univ := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < R.card by rw [p.reps]; decide)
    exact fun eq => (mem_sdiff.mp (show v ∈ X from eq.ge (mem_univ _))).2 (mem_union_right _ hv)
  obtain ⟨c,hc⟩ := m.childMinimal.colOn ne
  change Good G c X at hc
  let L v := range 8 \ seen G c X v
  obtain ⟨pal,big⟩ := p.lists (L := L) (list_size m S c)
  obtain ⟨d,legal,proper⟩ := p.assign pal big
  have cross (v) (i : v ∈ S) (u) (j : u ∉ S) (e : G.Adj v u) : d v ≠ c u :=
    fun eq => (mem_sdiff.mp (legal v i)).2 (mem_seen.mpr
      ⟨u,mem_sdiff.mpr ⟨mem_univ _,j⟩,e,eq.symm⟩)
  apply MuleLemmas.no_good m.childMinimal (c := fun v => if v ∈ S then d v else c v)
  constructor
  · intro v _
    dsimp only
    split
    next i => exact mem_range.mp (mem_sdiff.mp (legal v i)).1
    next j => exact hc.1 v (mem_sdiff.mpr ⟨mem_univ _,j⟩)
  intro u _ v _ e
  dsimp only
  split_ifs with i j j
  · exact proper u i v j e
  · exact cross u i v j e
  · exact (cross v j u i e.symm).symm
  exact hc.2 _ (mem_sdiff.mpr ⟨mem_univ _,i⟩) _ (mem_sdiff.mpr ⟨mem_univ _,j⟩) e

end Fan

/-- Minimizing the number of Ore supports is enough to eliminate them. -/
theorem no_ore_minimum (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (few : P.Fewest G r K b s) : ores G (s b) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro W mem
  obtain ⟨J,dec,q,_⟩ := pool_quiet m sel few mem
  obtain ⟨T,x,y,d,_⟩ := q.2.2.1
  obtain ⟨B,D,R,p⟩ := forced_fan m sel (show P.Appears G r K b s J W T x y from ⟨few,mem,q,d⟩)
  exact p.impossible m

theorem no_rotation : RotationInput := by
  intro V ft eq G adj m P r K sel b A rot
  obtain ⟨s,hs⟩ := rot.1
  obtain ⟨few,pos,_⟩ := rot.2 s hs
  exact pos.ne_empty (no_ore_minimum m sel few)

end ThreeEdges.Support.Policy

namespace ThreeEdges
open SimpleGraph BK9

/-- Independent of the general critical density theorem. -/
theorem book_of_core (bound : CoreBalance) (k : ℕ) (hk : 9 ≤ k) : Bridge.BKat k :=
  Support.Policy.from_rotation bound Support.Policy.no_rotation k hk

/-- The single remaining invocation of critical density on the book route. -/
theorem core_balance : CoreBalance := by
  intro V ft eq G adj S crit big cap _ _ p
  have bound := crit.non_ore_bound (p.nonOre big)
  rw [crit.potential_low_high cap] at bound
  omega

/-- Borodin–Kostochka via the three-edge count and the moving nine. -/
theorem book (k : ℕ) (hk : 9 ≤ k)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (degree : ∀ v, G.degree v ≤ k) (free : G.CliqueFree k) : G.Colorable (k - 1) :=
  book_of_core core_balance k hk V G degree free

#print axioms Support.Policy.Fan.impossible
#print axioms Support.Policy.no_ore_minimum
#print axioms Support.Policy.no_rotation
#print axioms book
#check @book
end ThreeEdges
