import TriEscape

/-! Which neighbor must a low slide change? -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}

/-- A low walk avoiding a set preserves all the colors on that set. -/
theorem carry (bad : ¬G.Colorable 4) (h : Hole G f x)
    (lo : ∀ a ∈ U, G.degree a ≤ 4) (mx : x ∈ U) (p : Reach G U x y) :
    ∃ g, Hole G g y ∧ ∀ a ∉ U, g a = f a := by
  induction p with
  | refl => exact ⟨_,h,fun _ _ => rfl⟩
  | @tail u v path e ih =>
    obtain ⟨g,o,eq⟩ := ih
    have mu := Reach.mem path mx
    refine ⟨_,(lowSlide bad o (lo _ mu) e.1).slide o,fun a na => ?_⟩
    rw [update_of_ne (show a ≠ u by rintro rfl; contradiction),eq a na]

/-- At any neighbor of a low blank, a duplicate color outside the walk
prevents the blank from arriving. -/
theorem locked (bad : ¬G.Colorable 4) (h : Hole G f y)
    (lo : ∀ a ∈ U, G.degree a ≤ 4) (my : y ∈ U)
    (hi : 4 < G.degree i) (a : G.Adj x i) (b : G.Adj x v)
    (d : i ≠ v) (eq : f i = f v) (p : Reach G U y x) :
    v ∈ U ∧ (y ≠ v → ¬Reach G (U.erase v) y x) := by
  have stop {R : Finset V} (sub : R ⊆ U) (n : v ∉ R) (l : y ∈ R) (q : Reach G R y x) : False := by
    obtain ⟨g,o,keep⟩ := carry bad h (fun z m => lo z (sub m)) l q
    exact d ((lowSlide bad o (lo _ (Reach.mem p my)) b).2 _ a
      ((keep _ (fun m => hi.not_ge (lo _ (sub m)))).trans (eq.trans (keep _ n).symm)))
  refine ⟨by_contra fun n => stop (Subset.refl U) n my p,?_⟩
  intro e q
  exact stop (erase_subset ..) (by simp) (mem_erase.mpr ⟨e,my⟩) q


/-- A gate records the neighbor which must change before arrival. -/
structure Gate (G : SimpleGraph V) (U : Finset V) (y x v : V) : Prop where
  adj : G.Adj x v
  mem : v ∈ U
  cuts : y ≠ v → ¬Reach G (U.erase v) y x

omit [Fintype V] [DecidableRel G.Adj] in
theorem firstHit (p : Reach G U y x) (d : v ≠ u) :
    (y ≠ u ∧ Reach G (U.erase u) y v) ∨
    (y ≠ v ∧ Reach G (U.erase v) y u) ∨
    (y ≠ v ∧ Reach G (U.erase v) y x ∧ y ≠ u ∧ Reach G (U.erase u) y x) := by
  induction p with
  | refl =>
    by_cases a : y = v
    · subst y; exact .inl ⟨d,.refl⟩
    by_cases b : y = u
    · subst y; exact .inr (.inl ⟨a,.refl⟩)
    exact .inr (.inr ⟨a,.refl,b,.refl⟩)
  | @tail s t _ e ih =>
    rcases ih with l|l|⟨a,b,c,h⟩
    · exact .inl l
    · exact .inr (.inl l)
    by_cases n : t = v
    · subst t; exact .inl ⟨c,h.tail ⟨e.1,mem_erase.mpr ⟨d,e.2⟩⟩⟩
    have q := b.tail (show G.Adj s t ∧ t ∈ U.erase v from ⟨e.1,mem_erase.mpr ⟨n,e.2⟩⟩)
    by_cases m : t = u
    · subst t; exact .inr (.inl ⟨a,q⟩)
    exact .inr (.inr ⟨a,q,c,h.tail ⟨e.1,mem_erase.mpr ⟨m,e.2⟩⟩⟩)

omit [Fintype V] [DecidableRel G.Adj] in
theorem Gate.bypass (a : Gate G U y x v) (mx : x ∈ U) (p : Reach G U y x)
    (b : G.Adj x u) (d : v ≠ u) : y ≠ u ∧ Reach G (U.erase u) y x := by
  rcases firstHit p d with ⟨n,q⟩|⟨n,q⟩|⟨n,q,_⟩
  · exact ⟨n,q.tail ⟨a.adj.symm,mem_erase.mpr ⟨b.ne,mx⟩⟩⟩
  · exact (a.cuts n (q.tail ⟨b.symm,mem_erase.mpr ⟨a.adj.ne,mx⟩⟩)).elim
  exact (a.cuts n q).elim

omit [Fintype V] [DecidableRel G.Adj] in
theorem Gate.common (a : Gate G U y x v) (b : Gate G U y z u)
    (mx : x ∈ U) (mz : z ∈ U) (p : Reach G U y x)
    (zv : z ≠ v) (xu : x ≠ u) (q : Reach G (U.erase v) z x) (r : Reach G (U.erase u) x z) : v = u := by
  by_contra d
  rcases firstHit p d with ⟨n,l⟩|⟨n,l⟩|⟨n,l,_⟩
  · exact b.cuts n ((l.tail ⟨a.adj.symm,mem_erase.mpr ⟨xu,mx⟩⟩).trans r)
  · exact a.cuts n ((l.tail ⟨b.adj.symm,mem_erase.mpr ⟨zv,mz⟩⟩).trans q)
  exact a.cuts n l


/-- Record exactly the high colors after a departure. -/
structure Landing (G : SimpleGraph V) (Q : Finset V) (f : V → C) (i u x : V)
    (g : V → C) : Prop where
  port : u ∈ Q
  edge : G.Adj u x
  hole : Hole G g x
  off : ∀ w ∉ Q, g w = f w
  color : g u = f x
  spare : f x ∈ sparePair Q f i
  old : ∀ j ∈ Q, j ≠ u → g j ∉ sparePair Q f i

theorem land (T : Triple G Q) (m : i ∈ Q) (h : Hole G f i)
    (a : x ∈ donors G Q f i u) : ∃ g, Landing G Q f i u x g := by
  obtain ⟨n,g,p,s⟩ := donor_iff.mp a
  obtain ⟨mu,o,keep,eq⟩ := p.good m h
  refine ⟨_,mu,s.1,s.slide o,fun w nw => ?_,?_,?_,?_⟩
  · rw [update_of_ne (show w ≠ u by rintro rfl; contradiction),keep w nw]
  · rw [update_self,keep x n]
  · unfold sparePair
    rw [← eq]
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro t
    obtain ⟨j,mj,e⟩ := mem_image.mp t
    obtain ⟨d,k⟩ := mem_erase.mp mj
    exact n (s.2 j (T.clique mu k d.symm) (e.trans (keep x n).symm) ▸ k)
  intro j mj d
  rw [update_of_ne d]
  unfold sparePair
  rw [← eq]
  exact fun t => (mem_sdiff.mp t).2 (mem_image_of_mem _ (mem_erase.mpr ⟨d,mj⟩))

omit [DecidableRel G.Adj] in
theorem distinctColor (m : i ∈ Q) (h : Hole G f i)
    (a : x ∈ donors G Q f i u) (b : z ∈ donors G Q f i u) (d : x ≠ z) :
    f x ≠ f z := by
  obtain ⟨n,g,p,s⟩ := donor_iff.mp a
  have eq := (p.good m h).2.2.1
  exact fun e => d (s.2 _ (exits b)
    ((eq z (donor_iff.mp b).1).trans (e.symm.trans (eq x n).symm))).symm

variable {l t : V → C}

theorem Landing.gate (a : Landing G Q f i u x g) (b : Landing G Q f i j y l)
    (bad : ¬G.Colorable 4) (T : Triple G Q) (lo : ∀ w ∈ U, G.degree w ≤ 4)
    (my : y ∈ U) (s : Single G Q x) (p : Reach G U y x) (d : l u ≠ f x) :
    ∃ w, Gate G U y x w ∧ f w = l u := by
  obtain ⟨w,e,c⟩ := allSeen bad a.hole (l u)
  have n : w ∉ Q := by
    intro mw
    have eq := s u a.port w mw a.edge e.symm
    exact d (c.symm.trans (eq ▸ a.color))
  have col := (a.off w n).symm.trans c
  have hi : 4 < G.degree u := by rw [T.high u a.port]; decide
  obtain ⟨mem,cuts⟩ := locked bad b.hole lo my hi a.edge.symm e
    (fun r => n (r ▸ a.port)) (col.symm.trans (b.off w n).symm) p
  exact ⟨w,⟨e,mem,cuts⟩,col⟩


/-- A double exit and a third exit in one low component force
a low triangle. Its third vertex cuts off the other port. -/
theorem funnel (bad : ¬G.Colorable 4) (T : Triple G Q) (m : i ∈ Q)
    (h : Hole G f i) (lo : ∀ w ∈ U, G.degree w ≤ 4)
    (a : x ∈ donors G Q f i u) (b : z ∈ donors G Q f i u)
    (c : y ∈ donors G Q f i j) (d : x ≠ z) (ne : u ≠ j)
    (sx : Single G Q x) (sz : Single G Q z)
    (my : y ∈ U) (p : Reach G U y x) (q : Reach G U y z) :
    G.Adj x z ∧ ∃ w, Gate G U y x w ∧ Gate G U y z w ∧ f w ∉ sparePair Q f i := by
  obtain ⟨g,A⟩ := land T m h a
  obtain ⟨l,B⟩ := land T m h b
  obtain ⟨t,D⟩ := land T m h c
  have old := D.old _ A.port ne
  have mx := Reach.mem p my
  have mz := Reach.mem q my
  have xz := (Reach.symm p my).trans q
  have zx := (Reach.symm q my).trans p
  have diff := distinctColor m h a b d
  obtain ⟨v,L,lv⟩ := A.gate D bad T lo my sx p (fun e => old (e.symm ▸ A.spare))
  obtain ⟨w,R,rw'⟩ := B.gate D bad T lo my sz q (fun e => old (e.symm ▸ B.spare))
  obtain ⟨r,P,pr⟩ := A.gate B bad T lo mz sx zx (by rw [B.color]; exact diff.symm)
  obtain ⟨s,S,ss⟩ := B.gate A bad T lo mx sz xz (by rw [A.color]; exact diff)
  have rv : r ≠ v := by
    rintro rfl
    exact old (lv ▸ (pr.trans B.color).symm ▸ B.spare)
  have sw : s ≠ w := by
    rintro rfl
    exact old (rw' ▸ (ss.trans A.color).symm ▸ A.spare)
  obtain ⟨zv,e⟩ := P.bypass mx zx L.adj rv
  obtain ⟨xw,k⟩ := S.bypass mz xz R.adj sw
  have same := L.common R mx mz p zv xw e k
  subst w
  refine ⟨?_,v,L,R,lv.symm ▸ old⟩
  by_cases zr : z = r
  · exact zr.symm ▸ P.adj
  exact (P.cuts zr ((Relation.ReflTransGen.refl.tail
    ⟨R.adj,mem_erase.mpr ⟨rv.symm,L.mem⟩⟩).tail
    ⟨L.adj.symm,mem_erase.mpr ⟨P.adj.ne,mx⟩⟩)).elim

end Reopen.Door.Clear.Tri
