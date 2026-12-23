import OreWitness

/-! # A triangle outside the six prevents a split of the available partners -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]


theorem outside_center (m : Reverse.Minimum G) (xd : x ∈ D)
    (cl : G.IsNClique 3 T) (dis : Disjoint T D) (see : ∀ t ∈ T, G.Adj x t) :
    x ∉ center G D := by
  classical
  unfold center
  split
  · next h =>
    intro xc
    let R := h.choose
    have tri : Triangle G R D := h.choose_spec
    obtain ⟨_,row,_⟩ := Tips.triangle_wings m tri.five tri.six tri.three tri.small
    have small : (R \ D).card = 2 := by
      have := card_sdiff_add_card_inter R D
      rw [tri.five.card_eq,tri.three] at this
      omega
    obtain ⟨z,hz,no⟩ := exists_mem_notMem_of_card_lt_card (show (R \ D).card < T.card by
      rw [small,cl.card_eq]; decide)
    have nd (u) (hu : u ∈ T) : u ∉ D := Finset.disjoint_left.mp dis hu
    have zr : z ∉ R := fun k => no (mem_sdiff.mpr ⟨k,nd z hz⟩)
    have mem : z ∈ Tips.off R D := mem_sdiff.mpr ⟨mem_univ _,by simp [zr,nd z hz]⟩
    have eq := (row x xc).2 z (mem_anchors.mpr ⟨mem,see _ hz⟩)
    have sub : T ⊆ anchors G (Tips.off R D) x := by
      intro u hu
      refine mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,see _ hu⟩
      intro k
      have zu := cl.isClique hz hu (fun e => zr (e.symm ▸ (mem_union.mp k).resolve_right (nd u hu)))
      have i := mem_singleton.mp (eq.le (mem_anchors.mpr ⟨k,zu⟩))
      exact nd u hu (i.symm ▸ xd)
    have bound : T.card ≤ degIn G (Tips.off R D) x := card_le_card sub
    rw [cl.card_eq,(row x xc).1] at bound
    omega
  simp

omit [DecidableRel G.Adj] in
theorem center_size : center G D = ∅ ∨ ((center G D).card = 3 ∧ center G D ⊆ D) := by
  classical
  unfold center
  split
  next h => exact .inr ⟨h.choose_spec.three,inter_subset_right⟩
  exact .inl rfl

omit [DecidableRel G.Adj] in
/-- The tip, the blocked mate and its twin each see a triangle off D.
The bit on the other three vertices is consequently constant. -/
theorem spare_bit (six : D.card = 6) (sub : ({x,a,w} : Finset V) ⊆ D)
    (xa : x ≠ a) (xw : x ≠ w) (aw : a ≠ w)
    (nx : x ∉ center G D) (na : a ∉ center G D) (nw : w ∉ center G D)
    (avoid : U ⊆ D \ {x,a,w}) :
    ∀ u ∈ U, ∀ v ∈ U, (u ∈ center G D ↔ v ∈ center G D) := by
  rcases center_size (G := G) (D := D) with empty | ⟨three,le⟩
  · simp [empty]
  have eq : center G D = D \ {x,a,w} := by
    apply eq_of_subset_of_card_le
    · intro u hu
      exact mem_sdiff.mpr ⟨le hu,by
        simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl|rfl) <;> contradiction⟩
    rw [card_sdiff_of_subset sub,three,six]
    simp [xa,xw,aw]
  rw [eq]
  exact fun _ hu _ hv => iff_of_true (avoid hu) (avoid hv)

theorem one_tag (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (rx : Release G (s b) x)
    (mob : P.mobile G s b x) (size : (carrier G (anchors G (s (!b)) x)).card = 6)
    (uniform : let D := carrier G (anchors G (s (!b)) x)
      let R := (P.rows G r (P.splitSix G r)).inside s (b,D)
      ∀ u ∈ R, ∀ v ∈ R, (u ∈ center G D ↔ v ∈ center G D)) :
    ∃ D U w, P.Domain G r K b D U s ∧ x ∈ U ∧ w ∈ U ∧ w ∈ s (!b) := by
  classical
  let D := carrier G (anchors G (s (!b)) x)
  let i : Id V := (b,D)
  let d := P.splitSix G r
  let A := P.rows G r d
  let R := A.inside s i
  have cs : P.optimal G r d s := cur.1
  have num : (A.outside s i).card + 1 ≤ R.card := small_supply m sel.best sel.backed cs rx mob size.le
  have src : x ∈ A.outside s i := source d m sel.best cs.1 mob rx
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < R.card by omega)
  have pl (v) (hv : v ∈ R) : v ∈ s (!b) ∧ P.Player G r v ∧ P.name G r v = some i :=
    (mem_pool d _).mp hv
  let Z : Finset (Code V) := {A.index u}
  have zone : ∀ v ∈ R, A.index v ∈ Z := by
    intro v hv
    apply mem_singleton.mpr
    have bit := uniform v hv u hu
    change P.tag G r v = P.tag G r u
    simp [tag,index,(pl _ hv).2.1,(pl _ hu).2.1,(pl _ hv).2.2,(pl _ hu).2.2,i,
      splitSix,show D.card = 6 from size]
    exact bit
  let S := ({x} : Finset V) ∩ ((s b).filter fun v => A.index v ∈ Z)
  have count := supply (index := A.index) (b := b) (s := s) (S := S)
    zone inter_subset_right (fun v k => ⟨cur.2 v b k,fun h =>
      System.unheld sel.rules m.degree_le cur sel.separated.realized.1 rx
        ((mem_singleton.mp (mem_inter.mp h).1) ▸ k)⟩) sel.separated.balanced
  let Y := (s b).filter fun v => A.index v ∈ Z
  have sub : Y \ S ⊆ (A.outside s i).erase x := by
    intro v hv
    obtain ⟨vy,no⟩ := mem_sdiff.mp hv
    have eq := mem_singleton.mp (mem_filter.mp vy).2
    exact mem_erase.mpr ⟨fun e => no (mem_inter.mpr ⟨mem_singleton.mpr e,vy⟩),
      mem_filter.mpr ⟨(mem_filter.mp vy).1,eq.symm ▸ (mem_filter.mp hu).2⟩⟩
  have bound := card_le_card sub
  rw [card_sdiff_of_subset (show S ⊆ Y from inter_subset_right),card_erase_of_mem src] at bound
  have pos := card_pos.mpr (show (A.outside s i).Nonempty from ⟨x,src⟩)
  change R.card + S.card ≤ (R.filter fun w => (w,!b) ∉ K).card + Y.card + Z.card at count
  rw [show Z.card = 1 from card_singleton _] at count
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (R.filter fun w => (w,!b) ∉ K).card by omega)
  obtain ⟨wr,free⟩ := mem_filter.mp hw
  obtain ⟨ws,pw,nw⟩ := pl _ wr
  have px := player_of_mobile m sel.best cs.1 mob rx
  have nx := read_name m sel.best cs.1 mob rx
  have far := Finset.disjoint_left.mp (cs.1.1 b).1.disj rx.1
  refine ⟨D,{x,w},w,⟨cur,.inl ⟨?_,?_⟩,?_,?_⟩,by simp,by simp,ws⟩
  · simpa using And.intro px pw
  · simp only [mem_insert,mem_singleton]
    rintro v (rfl|rfl)
    · exact nx
    exact nw
  · simp only [mem_insert,mem_singleton]
    rintro v (rfl|rfl)
    · exact fun h => far (cur.2 _ _ h)
    exact free
  · simp only [mem_insert,mem_singleton]
    rintro v (rfl|rfl) vs
    · exact rx
    exact (Finset.disjoint_left.mp (cs.1.1 b).1.disj vs ws).elim

end ThreeEdges.Support.Policy
