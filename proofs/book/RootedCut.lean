import FixedTrace

/-! # Watch just the part of the old witness containing a stationary mate -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool}
    {v z x y w : V} {M T W A R L D U : Finset V} {K : Holds V}
    {J F : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel F.Adj]

/-- Every nonempty piece of M contains a trial miss or has an edge
to the rest of M. Equivalently each component contains a miss. -/
def Marked (G : SimpleGraph V) (M R : Finset V) (x : V) :=
  ∀ Z ⊆ M, Z.Nonempty → ∃ z ∈ Z,
    (G.Adj x z ∧ ∃ i ∈ R, ¬ G.Adj i z) ∨ ∃ u ∈ M \ Z, G.Adj z u

/-- The possible number of edges beyond the region and the marked vertices. -/
noncomputable def room (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sides V) (b : Bool) (x : V) (A M : Finset V) (v : V) : ℕ :=
  (if v ∈ fixed G s b then 4 else 5) - (degIn G (insert x A) v + degIn G M v)

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (a : P.Domain G r K b D U s) (sink : Sink (P.Move G r K b) s)
    (j : Witness G (s b) J W) (xu : x ∈ U) (row : R ⊆ U)
    (marked : Marked G M R x) (ms : M ⊆ W ∩ fixed G s b)
include m sel a sink j xu row marked ms

theorem Domain.marked_out (path : ReflTransGen (P.Move G r K b) s t)
    (away : x ∉ t b) (here : R ⊆ t b) (f : Witness G (t b) F T) : Disjoint M T := by
  classical
  let d := a.along m sel path
  have fix (z) (h : z ∈ M) := (fixed_eq m sel sink path).ge (mem_inter.mp (ms h)).2
  by_contra no
  obtain ⟨z,h,e⟩ := marked (M ∩ T) inter_subset_left (not_disjoint_iff_nonempty_inter.mp no)
  obtain ⟨zm,zt⟩ := mem_inter.mp h
  rcases e with ⟨xz,i,ir,miss⟩ | ⟨u,uh,zu⟩
  · have tr := d.trial m sel (row ir) (here ir) xu (((d.cur.1.1.1 b).2 x).resolve_left away)
    have ne : z ≠ i := fun eq => (mem_filter.mp (fix z zm)).2 (eq.symm ▸ tr.rel)
    exact miss (tr.sees m sel f zt ne xz)
  obtain ⟨um,out⟩ := mem_sdiff.mp uh
  exact out (mem_inter.mpr ⟨um,fixed_keeps m sel a.cur d.cur path j f
    (mem_inter.mp (ms zm)).1 zt (fix z zm) (mem_filter.mp (fix u um)).1
    (.inl (mem_inter.mp (ms um)).1) zu⟩)

theorem Domain.local_bound (path : ReflTransGen (P.Move G r K b) s t)
    (away : x ∉ t b) (here : R ⊆ t b) (f : Witness G (t b) F T)
    (sub : A ⊆ W.erase x) (stay : A ⊆ t b) (dis : Disjoint M A)
    (h : v ∈ A ∩ T) :
    degIn G (A ∪ R ∪ T) v ≤ degIn G (insert x A) v + room G s b x A M v := by
  classical
  let d := a.along m sel path
  have p := (d.cur.1.1.1 b).1
  have fix := fixed_eq m sel sink path
  have mf (z) (h : z ∈ M) := fix.ge (mem_inter.mp (ms h)).2
  have mt : M ⊆ t b := fun _ k => (mem_filter.mp (mf _ k)).1
  have rel (i) (ir : i ∈ R) := d.release _ (row ir) (here ir)
  have sep : Disjoint M (A ∪ R ∪ T) := disjoint_union_right.mpr
    ⟨disjoint_union_right.mpr ⟨dis,disjoint_left.mpr fun i im ir =>
      (mem_filter.mp (mf i im)).2 (rel i ir)⟩,a.marked_out m sel sink j xu row marked ms path away here f⟩
  have inT := (mem_inter.mp h).2
  have whole : M ∪ (A ∪ R ∪ T) ⊆ t b :=
    union_subset mt (union_subset (union_subset stay here) f.sub)
  have bound : degIn G (M ∪ (A ∪ R ∪ T)) v ≤ (if v ∈ fixed G s b then 4 else 5) := by
    split
    next yes =>
      have inc : anchors G (M ∪ (A ∪ R ∪ T)) v ⊆ anchors G T v := by
        intro u hu
        obtain ⟨hU,vu⟩ := mem_anchors.mp hu
        refine mem_anchors.mpr ⟨?_,vu⟩
        by_cases ut : u ∈ T
        · exact ut
        refine fixed_keeps m sel a.cur d.cur path j f (mem_of_mem_erase (sub (mem_inter.mp h).1))
          inT (fix.ge yes) (whole hU) ?_ vu
        rcases mem_union.mp hU with um|left
        · exact .inl (mem_inter.mp (ms um)).1
        rcases mem_union.mp ((mem_union.mp left).resolve_right ut) with ua|ur
        · exact .inl (mem_of_mem_erase (sub ua))
        exact .inr (rel _ ur)
      apply le_trans (card_le_card inc)
      have gain := f.gain p (m.degree_le _) inT
      have cap := p.saving (f.sub inT)
      by_contra! hi
      exact (mem_filter.mp (fix.ge yes)).2 ⟨f.sub inT,by change 4 < degIn G T v at hi; omega⟩
    next no =>
      have rv : Release G (t b) v := by
        by_contra n
        exact no (fix.le (mem_filter.mpr ⟨f.sub inT,n⟩))
      exact (degIn_mono whole v).trans (p.opposite (m.degree_le _) rv.1 rv.2).1.le
  rw [degIn_union sep] at bound
  unfold room
  omega


variable (xw : x ∈ W) (sub : A ⊆ W.erase x) (dis : Disjoint M A)
    (yw : y ∈ A) (ry₀ : Release G (s b) y) (xy : G.Adj x y)
    (sees : ∀ v ∈ R, v ≠ y → G.Adj v y)
    (move : P.Move G r K b s t) (out : x ∉ t b) (stay : A ⊆ t b) (here : R ⊆ t b)
include xw sub dis yw ry₀ xy sees move out stay here

/-- Other witnesses may visit the rest of W before we stop. -/
theorem Domain.region_walk
    (slack : ∀ v ∈ A, room G s b x A M v ≤ if v ∈ L then 1 else 0) :
    ∃ p : ThreeEdges.Walk G A L x, ∀ v ∈ R, p.trial v x := by
  let step := P.Move G r K b
  let kept (u : Sides V) := ReflTransGen step s u ∧ x ∉ u b ∧ A ⊆ u b ∧ R ⊆ u b
  have path : ReflTransGen step s t := .single move
  have initial : kept t := ⟨path,out,stay,here⟩
  refine ⟨⟨Sides V,step,t,s,sink t path,fun u => u b,j.sub xw,fun h => notMem_erase _ _ (sub h),kept,
    initial,fun _ k => k.2.1,fun _ k => k.2.2.1,y,yw,fun v w => v ∈ R ∧ w = x,?_⟩,
    fun _ h => ⟨h,rfl⟩⟩
  intro u z k e
  obtain ⟨reach,away,inside,remain⟩ := k
  have dom := a.along m sel reach
  have ys := inside yw
  have ry : Release G (u b) y := by
    classical
    by_contra no
    exact (mem_filter.mp (fixed_sub m sel reach (mem_filter.mpr ⟨ys,no⟩))).2 ry₀
  have xs := ((dom.cur.1.1.1 b).2 x).resolve_left away
  have path' := reach.tail e
  obtain ⟨F,dec₀,T,v,w,d,rfl,next⟩ := e
  by_cases touch : y ∈ T ∨ ∃ z ∈ A, z ∈ T
  · right
    refine ⟨T,F,A ∪ R ∪ T,d.witness.critical,d.witness.edges,d.witness.sub,touch,
      subset_union_left.trans subset_union_left,subset_union_right,
      fun _ h => mem_union_left _ (mem_union_right _ h.1),
      fun _ h => d.witness.upper (dom.cur.1.1.1 b).1 (m.degree_le _) h,
      fun _ h => le_trans (a.local_bound m sel sink j xu row marked ms reach away remain d.witness sub inside dis h)
        (Nat.add_le_add_left (slack _ (mem_inter.mp h).1) _),?_⟩
    rintro l _ ⟨hl,rfl⟩ z hz ne adj
    exact (dom.trial m sel (row hl) (remain hl) xu xs).sees m sel d.witness hz ne adj
  have no : v ∉ A := fun h => touch (.inr ⟨v,h,d.mem⟩)
  have diff : y ≠ v := fun e => no (e ▸ yw)
  have miss : ¬ G.Adj v y := fun h => touch (.inl (d.all_contacts m ys h).1)
  have vr : v ∉ R := fun h => miss (sees _ h diff.symm)
  have wx : w ≠ x := fun e => miss ((d.meets m sel ry diff).mpr
    (e.symm ▸ xy))
  left
  refine ⟨path',?_,?_,?_⟩ <;> simp only [exchange,↓reduceIte]
  · simp [wx.symm,away]
  · exact fun _ h => mem_insert_of_mem (mem_erase.mpr ⟨fun e => no (e ▸ h),inside h⟩)
  exact fun _ h => mem_insert_of_mem (mem_erase.mpr ⟨fun e => vr (e ▸ h),remain h⟩)

/-- Every region containing the mate must have two ways out, counting
one spare place as one edge and ignoring contacts to marked vertices. -/
theorem Domain.rooted_cut (wr : w ∈ R) (outside : w ∉ A)
    (few : degIn G A w ≤ 3) (col : ColOn G A 4) :
    2 ≤ ∑ v ∈ A, room G s b x A M v := by
  classical
  let f := room G s b x A M
  let I := A.filter fun v => 0 < f v
  by_contra! small
  have bound (v) (h : v ∈ A) : f v ≤ if v ∈ I then 1 else 0 := by
    have le := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) h
    change ∑ v ∈ A, f v < 2 at small
    simp only [I,mem_filter,h,true_and]
    split <;> omega
  obtain ⟨p,test⟩ := a.region_walk m sel sink j xu row marked ms xw sub dis yw ry₀ xy sees
    move out stay here bound
  have lo := p.two_lows (test w wr) outside few col
  have le : I.card ≤ ∑ v ∈ A, f v := by
    unfold I
    rw [card_filter]
    apply sum_le_sum
    intro v _
    split <;> omega
  exact small.not_ge (lo.trans le)

/-- The cut in the original position. Edges from fixed vertices to
the outside of the witness do not count. -/
theorem Domain.escape_cut (wr : w ∈ R) (outside : w ∉ A)
    (few : degIn G A w ≤ 3) (col : ColOn G A 4) :
    2 ≤ crossing G A (((W.erase x) \ M) \ A) +
      crossing G (A \ fixed G s b) ((s b) \ W) := by
  classical
  have lo := a.rooted_cut m sel sink j xu row marked ms xw sub dis yw ry₀ xy sees
    move out stay here wr outside few col
  let B := ((W.erase x) \ M) \ A
  have nx : x ∉ M := by
    intro xm
    have xs := j.sub xw
    exact (mem_filter.mp (mem_inter.mp (ms xm)).2).2 (a.release _ xu xs)
  have cov : W = insert x A ∪ M ∪ B := by
    ext i
    have q : i ∈ A → i ≠ x ∧ i ∈ W := fun h => mem_erase.mp (sub h)
    have u : i ∈ M → i ∈ W := fun h => (mem_inter.mp (ms h)).1
    simp only [B,mem_union,mem_insert,mem_sdiff,mem_erase]
    by_cases e : i = x
    · subst i; simp [xw]
    tauto
  have jm : Disjoint (insert x A) M := disjoint_insert_left.mpr ⟨nx,dis.symm⟩
  have jb : Disjoint (insert x A ∪ M) B := by
    apply Finset.disjoint_left.mpr
    intro i h k
    simp only [mem_union,mem_insert] at h
    simp only [B,mem_sdiff,mem_erase] at k
    tauto
  rw [crossing_comm G A, crossing_comm G (A \ fixed G s b), crossing, crossing]
  have same : A \ fixed G s b = A.filter (fun i => i ∉ fixed G s b) := by ext; simp
  rw [same,sum_filter,← sum_add_distrib]
  refine lo.trans (sum_le_sum ?_)
  intro i ia
  have iw := (mem_erase.mp (sub ia)).2
  have localDeg : degIn G W i = degIn G (insert x A) i + degIn G M i + degIn G B i := by
    conv => lhs; rw [cov,degIn_union jb,degIn_union jm]
  have lower := j.lower iw
  change room G s b x A M i ≤ degIn G B i + _
  unfold room
  by_cases fix : i ∈ fixed G s b
  · simp only [fix,↓reduceIte,not_true_eq_false]
    omega
  have rel : Release G (s b) i := by
    by_contra no
    exact fix (mem_filter.mpr ⟨j.sub iw,no⟩)
  have full := ((a.cur.1.1.1 b).1.opposite (m.degree_le _) rel.1 rel.2).1
  have total := degIn_union (G := G) (disjoint_sdiff (s := W) (t := s b)) i
  rw [union_sdiff_of_subset j.sub,full] at total
  simp only [fix,↓reduceIte,not_false_eq_true]
  omega

#print axioms Domain.rooted_cut
#print axioms Domain.escape_cut
end ThreeEdges.Support.Policy
