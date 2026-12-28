import TriCut

/-! Four departure edges pay for the whole triangle locally. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}

variable {w : V}

theorem onlyGate (H : TourData G Q f i) (lo : ∀ a ∈ U, G.degree a ≤ 4)
    (conn : ConnOn G U) (mx : x ∈ U) (mz : z ∈ U)
    (a : Exit G Q f i x) (b : Exit G Q f i z) (e : G.Adj x z)
    (L : Gate G U y x v) (R : Gate G U y z v)
    (M : Gate G U r x w) (N : Gate G U r z w) : v = w := by
  by_contra d
  have l := L.adj
  have t := R.adj
  have m := M.adj
  have n := N.adj
  have h := (H.tree lo ⟨x,mx⟩ conn).gallai.no_diamond mx mz L.mem M.mem e l t m n d
  let D : Finset V := {x,z,v,w}
  have sub : D ⊆ U := insert_subset mx (insert_subset mz (insert_subset L.mem
    (singleton_subset_iff.mpr M.mem)))
  have sz : #D = 4 := by simp [D,e.ne,l.ne,t.ne,m.ne,n.ne,d]
  have cl : CliqueOn G D := by
    intro s ms u mu ne
    simp only [D,mem_insert,mem_singleton] at ms mu
    have := e.symm
    have := l.symm
    have := t.symm
    have := m.symm
    have := n.symm
    have := h.symm
    grind
  exact e.ne (H.one (fun _ q => lo _ (sub q)) ⟨cl,.inr sz⟩ (by simp [D]) (by simp [D]) a b)

/-- The common gate cannot itself touch the other two exits. -/
theorem notFour (H : TourData G Q f i) (lo : ∀ a ∈ U, G.degree a ≤ 4)
    (mx : x ∈ U) (mv : v ∈ U) (a : x ∈ donors G Q f i u)
    (b : z ∈ donors G Q f i u) (c : y ∈ donors G Q f i j) (d : r ∈ donors G Q f i k)
    (xz : x ≠ z) (xy : x ≠ y) (xr : x ≠ r) (zy : z ≠ y) (zr : z ≠ r) (yr : y ≠ r)
    (ex : G.Adj v x) (ez : G.Adj v z) : ¬(G.Adj v y ∧ G.Adj v r) := by
  rintro ⟨ey,er⟩
  obtain ⟨g,A⟩ := land H.triple H.mem H.hole a
  have o := (lowSlide H.bad A.hole (lo _ mx) ex.symm).slide A.hole
  have diff {p q} (xp : x ≠ p) (xq : x ≠ q) (ne : p ≠ q)
      (ep : G.Adj v p) (eq : G.Adj v q) (np : p ∉ Q) (nq : q ∉ Q) : f p ≠ f q := by
    intro r
    apply ne
    apply (lowSlide H.bad o (lo _ mv) eq).2 p ep
    rw [update_of_ne xp.symm,update_of_ne xq.symm,A.off _ np,A.off _ nq,r]
  have nz := (donor_iff.mp b).1
  have ny := (donor_iff.mp c).1
  have nr := (donor_iff.mp d).1
  have sub : ({f z,f y,f r} : Finset C) ⊆ sparePair Q f i :=
    insert_subset (land H.triple H.mem H.hole b).choose_spec.spare
      (insert_subset (land H.triple H.mem H.hole c).choose_spec.spare
        (singleton_subset_iff.mpr (land H.triple H.mem H.hole d).choose_spec.spare))
  have sz : #({f z,f y,f r} : Finset C) = 3 := card_eq_three.mpr
    ⟨_,_,_,diff xz xy zy ez ey nz ny,diff xz xr zr ez er nz nr,diff xy xr yr ey er ny nr,rfl⟩
  have := card_le_card sub
  rw [sz,spare_size H.triple H.mem H.hole] at this
  omega


/-- Even an arbitrary induced set of lows containing these four
departures has at least ten edges leaving it. -/
theorem fourBill (H : TourData G Q f i) (lo : ∀ a ∈ U, G.degree a ≤ 4)
    (mx : x ∈ U) (mz : z ∈ U) (my : y ∈ U) (mr : r ∈ U)
    (a : x ∈ donors G Q f i u) (b : z ∈ donors G Q f i u)
    (c : y ∈ donors G Q f i j) (d : r ∈ donors G Q f i k)
    (xz : x ≠ z) (yr : y ≠ r) (uj : u ≠ j) (uk : u ≠ k) :
    10 ≤ LowEdge.cost G U := by
  by_contra! sm
  have other {s t p} (l : s ∈ donors G Q f i u) (q : t ∈ donors G Q f i p)
      (ne : u ≠ p) : s ≠ t := by
    rintro rfl
    exact ne (H.single _ (donor_iff.mp l).1 _ (land H.triple H.mem H.hole l).choose_spec.port
      _ (land H.triple H.mem H.hole q).choose_spec.port (exits l) (exits q))
  have xy := other a c uj
  have zy := other b c uj
  have conn := H.connected lo sm mx mz my ⟨_,a⟩ ⟨_,b⟩ ⟨_,c⟩ xz xy zy
  have sx := H.single _ (donor_iff.mp a).1
  have sz := H.single _ (donor_iff.mp b).1
  obtain ⟨e,v,L,R,old⟩ := funnel H.bad H.triple H.mem H.hole lo a b c xz uj sx sz my
    (conn y my x mx) (conn y my z mz)
  obtain ⟨_,w,M,N,_⟩ := funnel H.bad H.triple H.mem H.hole lo a b d xz uk sx sz mr
    (conn r mr x mx) (conn r mr z mz)
  have eq := onlyGate H lo conn mx mz ⟨_,a⟩ ⟨_,b⟩ e L R M N
  subst w
  have vy : v ≠ y := by rintro rfl; exact old (land H.triple H.mem H.hole c).choose_spec.spare
  have vr : v ≠ r := by rintro rfl; exact old (land H.triple H.mem H.hole d).choose_spec.spare
  have xx := mem_erase.mpr ⟨L.adj.ne,mx⟩
  have zz := mem_erase.mpr ⟨R.adj.ne,mz⟩
  have P := cutAt (G := G) L.mem xx
  have n := notFour H lo mx L.mem a b c d xz xy (other a d uk) zy (other b d uk)
    yr L.adj.symm R.adj.symm
  exact sm.not_ge (splitTen H lo conn P (mem_insert_of_mem (inRegion.mpr .refl))
    (mem_insert_of_mem (inRegion.mpr (.tail .refl ⟨e,zz⟩)))
    (mem_sdiff.mpr ⟨my,fun t => L.cuts vy.symm (Reach.symm (inRegion.mp t) xx)⟩)
    (mem_sdiff.mpr ⟨mr,fun t => M.cuts vr.symm (Reach.symm (inRegion.mp t) xx)⟩)
    ⟨_,a⟩ ⟨_,b⟩ ⟨_,c⟩ ⟨_,d⟩ xz yr vy vr L.adj.symm R.adj.symm n)


noncomputable def exitsAt (G : SimpleGraph V) (Q : Finset V) (f : V → C) (i : V) :=
  (ports G Q f i).biUnion (donors G Q f i)

theorem ten (H : TourData G Q f i) (lo : ∀ a ∈ U, G.degree a ≤ 4)
    (big : 4 ≤ ways G Q f i) (inside : exitsAt G Q f i ⊆ U) : 10 ≤ LowEdge.cost G U := by
  let P := ports G Q f i
  let D := donors G Q f i
  have dis : (↑P : Set V).PairwiseDisjoint D := by
    intro u a v b d
    exact Finset.disjoint_left.mpr fun y s t =>
      d (H.single y (donor_iff.mp s).1 _ (mem_filter.mp a).1
        _ (mem_filter.mp b).1 (exits s) (exits t))
  have total : 4 ≤ #(P.biUnion D) := by rw [card_biUnion dis]; exact big
  have ex : ∃ u ∈ P, 1 < #(D u) := by
    by_contra! small
    have s := sum_le_sum small
    rw [sum_const,smul_eq_mul,mul_one] at s
    have sub : P ⊆ Q := filter_subset ..
    have := card_le_card sub
    rw [H.triple.size] at this
    rw [card_biUnion dis] at total
    omega
  obtain ⟨u,mu,large⟩ := ex
  have small : #(D u) ≤ 2 := by
    have inj : Set.InjOn f ↑(D u) := fun _ a _ b eq =>
      by_contra fun ne => distinctColor H.mem H.hole a b ne eq
    have sub : (D u).image f ⊆ sparePair Q f i := by
      intro t mt
      obtain ⟨y,my,rfl⟩ := mem_image.mp mt
      exact (land H.triple H.mem H.hole my).choose_spec.spare
    rw [← card_image_iff.mpr inj,← spare_size H.triple H.mem H.hole]
    exact card_le_card sub
  have sub : D u ⊆ P.biUnion D := fun _ l => mem_biUnion.mpr ⟨u,mu,l⟩
  obtain ⟨x,a,z,b,xz⟩ := one_lt_card.mp large
  obtain ⟨y,c,r,d,yr⟩ := one_lt_card.mp (show 1 < #(P.biUnion D \ D u) by
    rw [card_sdiff_of_subset sub]; omega)
  obtain ⟨j,_,s⟩ := mem_biUnion.mp (mem_sdiff.mp c).1
  obtain ⟨k,_,t⟩ := mem_biUnion.mp (mem_sdiff.mp d).1
  exact fourBill H lo (inside (sub a)) (inside (sub b)) (inside (mem_sdiff.mp c).1)
    (inside (mem_sdiff.mp d).1) a b s t xz yr (by rintro rfl; exact (mem_sdiff.mp c).2 s)
      (by rintro rfl; exact (mem_sdiff.mp d).2 t)

end Reopen.Door.Clear.Tri
