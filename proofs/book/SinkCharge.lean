import SinkLoss

/-! # One bound counts both departures and blanks -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {D A B Q R Z W F : Finset V} {v w x y z i : V} {c : V → ℕ}

/-- Z need only miss witnesses that avoid the other old blanks. -/
structure Drops (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (B Z : Finset V)
    (x i : V) : Prop where
  dep : ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (W : Finset V),
    P.Departure G r K s b x i J W
  next : (P.chosen G r).current K (exchange s b x i)
  sub : Z ⊆ B
  miss : ∀ J W, Witness G (exchange s b x i b) J W → Disjoint W (B \ Z) → Disjoint W Z

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s) (opt : P.FewBlanks G r K s b B c)
    (h : P.Drops G r K s b B Z x i)

include h in
theorem Drops.step : P.Move G r K b s (exchange s b x i) := by
  obtain ⟨J,k,T,d⟩ := h.dep
  exact ⟨J,k,T,x,i,d,rfl,h.next⟩

include h m opt in
theorem Drops.info : Release G (s b) x ∧ x ∈ anchors G (s b \ B) i ∧ i ∉ s b ∧
    degIn G (s b) i ≤ 6 := by
  obtain ⟨J,k,T,d⟩ := h.dep
  have a := d.source m
  have g := (d.enters m h.next).1
  have five := ((h.next.1.1.1 b).1.opposite (m.degree_le _) g.1 g.2).1
  have le := degIn_mono (G := G) (show (s b).erase x ⊆ exchange s b x i b by
    simp only [exchange,↓reduceIte]; exact subset_insert ..) i
  have n := K6Free.degIn_insert_of_notMem (G := G) (x := i) (notMem_erase x (s b))
  rw [insert_erase a.1] at n
  exact ⟨a,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨a.1,fun j => (mem_filter.mp (opt.sub j)).2 a⟩,
    (mem_anchors.mp d.hit).2.symm⟩,d.outside,by split_ifs at n <;> omega⟩

include m sel sink opt
include h in
theorem Drops.restore (sub : A ⊆ fixed G s b)
    (col : ColOn G (insert i (((s b \ B).erase x) \ A)) 4) :
    let t := exchange s b x i
    Z.card ≤ A.card ∧ ColOn G (t b \ ((B \ Z) ∪ A)) 4 := by
  intro t
  have path := ReflTransGen.single h.step
  have g : ColOn G (t b \ ((B \ Z) ∪ A)) 4 := by
    by_contra bad
    obtain ⟨W,k,J,l,q,_⟩ := exists_criticalOn bad
    have j : Witness G (t b) J W := ⟨k.trans sdiff_subset,l,q⟩
    have miss := h.miss _ _ j (Finset.disjoint_left.mpr fun v a g =>
      (mem_sdiff.mp (k a)).2 (mem_union_left _ g))
    refine j.critical.bad (colOn_of_subgraph col ?_ (fun _ _ _ _ e => j.edges e))
    intro v a
    obtain ⟨u,n⟩ := mem_sdiff.mp (k a)
    simp only [t,exchange,↓reduceIte,mem_insert] at u
    rcases u with rfl|l
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp l).1,
      mem_sdiff.mpr ⟨mem_of_mem_erase l,fun vb => n (mem_union_left _
        (mem_sdiff.mpr ⟨vb,Finset.disjoint_left.mp miss a⟩))⟩⟩,fun p => n (mem_union_right _ p)⟩)
  have le := opt.least t path _ ((union_subset (sdiff_subset.trans opt.sub) sub).trans
    (fixed_eq m sel sink path).ge) g
  have size := card_union_le (B \ Z) A
  have := card_sdiff_add_card_eq_card h.sub
  exact ⟨by omega,g⟩

include h in
/-- Give i the colour of x. Only fixed neighbours need be erased. -/
theorem Drops.pay :
    let M := (anchors G (s b \ B) i).filter fun v => c v = c x
    Z.card + 1 ≤ M.card ∧
      ColOn G (exchange s b x i b \ ((B \ Z) ∪ M.erase x)) 4 := by
  intro M
  obtain ⟨J,k,T,d⟩ := h.dep
  obtain ⟨_,xk,out,_⟩ := h.info m opt
  have xm : x ∈ M := mem_filter.mpr ⟨xk,rfl⟩
  have sub : M.erase x ⊆ fixed G s b := by
    intro v l
    obtain ⟨ne,j⟩ := mem_erase.mp l
    obtain ⟨u,e⟩ := mem_filter.mp j
    obtain ⟨g,f⟩ := mem_anchors.mp u
    exact mem_filter.mpr ⟨(mem_sdiff.mp g).1,fun r => opt.paint.valid _ g _
      (mem_anchors.mp xk).1 ((d.meets m sel r ne).mpr f).symm e⟩
  let U := ((s b \ B).erase x) \ M.erase x
  have inc : U ⊆ s b \ B := sdiff_subset.trans (erase_subset ..)
  have p : FourOn G U c := ⟨fun _ j => opt.paint.bound _ (inc j),
    fun _ j _ l => opt.paint.valid _ (inc j) _ (inc l)⟩
  have f := Paint.extend p (show i ∉ U from fun j => out (mem_sdiff.mp (inc j)).1)
    (opt.paint.bound _ (mem_anchors.mp xk).1) (fun v j e eq => (mem_sdiff.mp j).2
      (mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp j).1).1,mem_filter.mpr
        ⟨mem_anchors.mpr ⟨inc j,e⟩,eq⟩⟩))
  obtain ⟨le,hc⟩ := h.restore m sel sink opt sub ⟨_,f.bound,f.valid⟩
  have := card_erase_add_one xm
  exact ⟨by omega,hc⟩

/-- The entire spare pays for at most two lost blanks, summed over
all alternative departures, with multiplicity. -/
theorem FewBlanks.charge {L : V → Finset V}
    (moves : ∀ x ∈ Q, P.Drops G r K s b B (L x) x i) :
    ∑ x ∈ Q, (L x).card ≤ 2 := by
  by_cases zero : ∀ x ∈ Q, (L x).card = 0
  · rw [sum_eq_zero zero]; decide
  push Not at zero
  obtain ⟨u,l,g⟩ := zero
  let N := anchors G (s b \ B) i
  have xu (x) (k : x ∈ Q) : x ∈ N := ((moves x k).info m opt).2.1
  have inj : Set.InjOn c ↑Q := by
    intro v k x j e
    by_contra n
    obtain ⟨J,dec,T,d⟩ := (moves v k).dep
    exact opt.paint.valid _ (mem_anchors.mp (xu v k)).1 _ (mem_anchors.mp (xu x j)).1
      ((d.meets m sel ((moves x j).info m opt).1 (Ne.symm n)).mpr (mem_anchors.mp (xu x j)).2) e
  obtain ⟨_,_,out,cap⟩ := (moves u l).info m opt
  have bad : ¬ ColOn G (insert i ((s b \ B).erase u)) 4 := by
    intro p
    have h := ((moves u l).restore m sel sink opt (empty_subset _) (by simpa using p)).1
    exact g (by simpa using h)
  have full : range 4 ⊆ N.image c :=
    (erase_cover (fun h => out (mem_sdiff.mp h).1) bad opt.paint).trans
      (image_mono c (filter_subset_filter _ (erase_subset ..)))
  let cost := fun a => (N.filter fun v => c v = a).card
  have pos (a) (k : a ∈ range 4) : 1 ≤ cost a := by
    obtain ⟨v,j,e⟩ := mem_image.mp (full k)
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨j,e⟩⟩
  have inc : Q.image c ⊆ range 4 := image_subset_iff.mpr fun v k =>
    mem_range.mpr (opt.paint.bound _ (mem_anchors.mp (xu v k)).1)
  have bound : ∑ x ∈ Q, (L x).card ≤ ∑ a ∈ range 4, (cost a - 1) := by
    apply le_trans _ (sum_le_sum_of_subset inc)
    rw [sum_image inj]
    exact sum_le_sum fun x k => Nat.le_sub_one_of_lt ((moves x k).pay m sel sink opt).1
  have eq : ∑ a ∈ range 4, cost a = (∑ a ∈ range 4, (cost a - 1)) + 4 := by
    calc
      _ = ∑ a ∈ range 4, (cost a - 1 + 1) := sum_congr rfl fun a k => (Nat.sub_add_cancel (pos a k)).symm
      _ = _ := by rw [sum_add_distrib]; simp
  have le : ∑ a ∈ range 4, cost a ≤ 6 := by
    unfold cost
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le ..).trans ((degIn_mono sdiff_subset i).trans cap)
  omega

#print axioms FewBlanks.charge
end ThreeEdges.Support.Policy
