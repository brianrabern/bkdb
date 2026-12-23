import Six.Packing

/-! # Comparing reciprocal twin paths at consecutive positions

In the record at p, the twin of i closes W. In the record at i,
the twin of p closes Z. The two paths live in different partitions.
-/
open Finset
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R C W Z : Finset V} {p i q t w v : V}

/-- The path in r closed by the root of b. -/
structure Reciprocal (r : Trace G J R C p) (b : Trace G J R C i) (W : Finset V) : Prop where
  edge : G.Adj p i
  promote : ∃ q, Promotion G r.A r.B r.t (C.erase p) q b.t W
  endpoints : anchors G b.D b.t \ r.S = anchors G W b.t

variable {r : Trace G J R C p} {b : Trace G J R C i}
  (d : ∀ v, G.degree v ≤ 6) (f : G.CliqueFree 3)
include d f

theorem Trace.Final.reciprocal (h : r.Final) (b : Trace G J R C i)
    (o : OddCycleOn G C) (e : G.Adj p i) : ∃ W, Reciprocal r b W := by
  obtain ⟨q,W,m,_,eq,_⟩ := h.promote d f b o e
  exact ⟨W,e,⟨q,m⟩,eq⟩

namespace Reciprocal
variable (l : Reciprocal r b W) (k : Reciprocal b r Z)
include l

theorem piece : Piece G r.B W := by
  obtain ⟨_,m⟩ := l.promote
  exact m.back d f

omit d f in
theorem cycle : SixCycle G (insert b.t W) := by
  obtain ⟨_,m⟩ := l.promote
  exact ⟨m.dst.ring.odd,m.dst.ring.large,m.dst.ring.sat⟩

theorem off_cycle (hw : w ∈ W) : w ∉ C ∧ ∀ j ∈ C, G.Adj w j → j = p := by
  obtain ⟨_,m⟩ := l.promote
  have wb := (l.piece d f).sub hw
  refine ⟨fun wc => disjoint_left.mp (m.split d f)
    (mem_erase.mpr ⟨fun h => disjoint_left.mp r.active.opt.1.1 (r.old_low d f).1
      (h ▸ wb),wc⟩) hw,?_⟩
  intro j jc g
  by_contra ne
  have u := mem_erase.mpr ⟨ne,jc⟩
  exact disjoint_left.mp (m.split d f) u
    ((l.piece d f).closed _ hw _ (r.active.piece.sub u) g)

theorem root_misses : ¬ Touch G (insert b.t W) r.t := by
  obtain ⟨_,m⟩ := l.promote
  rintro ⟨v,hv,e⟩
  rcases mem_insert.mp hv with rfl|j
  · exact (m.profile d f).2.2.1 e.symm
  exact disjoint_left.mp (m.split d f) (r.active.sees ((l.piece d f).sub j) e) j

/-- A neighbour entering the path from outside has at most three
neighbours in the unrestricted side. Inside D all three are needed. -/
theorem boundary (outside : v ∉ W) (hit : Touch G W v) :
    v ∈ r.A ∧ degIn G r.A v ≤ 3 ∧
    (v ∈ r.D → v ∈ lows G r.D ∧ anchors G r.A v = anchors G r.D v) := by
  obtain ⟨_,m⟩ := l.promote
  have va : v ∈ r.A := by
    obtain ⟨w,hw,g⟩ := hit
    have all : v ∈ r.A ∪ r.B := r.active.opt.1.2.1.symm ▸ mem_univ _
    exact (mem_union.mp all).resolve_right fun h => outside ((l.piece d f).closed _ hw _ h g.symm)
  have le : degIn G r.A v ≤ 3 := by
    have hi := max_four d r.active.opt va
    have ne : degIn G r.A v ≠ 4 := fun e => Trace.avoids_path d f m ⟨va,e⟩ hit
    omega
  refine ⟨va,le,fun h => ?_⟩
  have ge := r.crit.le_degIn h
  have sub := degIn_mono (G := G) r.sub v
  exact ⟨low_mem.mpr ⟨h,by omega⟩,
    (eq_of_subset_of_card_le (filter_subset_filter _ r.sub) (le.trans ge)).symm⟩

include k in
/-- The ends of either path lie in the opposite critical subset.
An end that touches the opposite path has no spare neighbour on
the unrestricted side. -/
theorem end_role (hw : w ∈ anchors G W b.t) :
    w ∈ b.D ∧ w ∉ Z ∧ (Touch G Z w → w ∈ lows G b.D ∧
      anchors G b.A w = anchors G b.D w) := by
  rw [← l.endpoints] at hw
  have wd := (mem_anchors.mp (mem_sdiff.mp hw).1).1
  have out : w ∉ Z := fun h => disjoint_left.mp b.active.opt.1.1 (b.sub wd) ((k.piece d f).sub h)
  exact ⟨wd,out,fun hit => (k.boundary d f out hit).2.2 wd⟩

/-- At a path vertex the entire bipartite-side neighbourhood has
size at most two. -/
theorem inside (hw : w ∈ W) : degIn G r.B w ≤ 2 := by
  have s : anchors G r.B w ⊆ anchors G (insert b.t W) w := by
    intro v hv
    obtain ⟨i,e⟩ := mem_anchors.mp hv
    exact mem_anchors.mpr ⟨mem_insert_of_mem ((l.piece d f).closed _ hw _ i e),e⟩
  exact (card_le_card s).trans ((l.cycle).1.2.2.2 w (mem_insert_of_mem hw)).le

include k in
/-- The common part avoids the whole cycle and both roots. Each
common vertex needs two distinct neighbours simultaneously on the
unrestricted sides, neither high in either partition. -/
theorem overlap (hw : w ∈ W) (hz : w ∈ Z) :
    G.degree w = 6 ∧ ¬ Touch G C w ∧ ¬ G.Adj b.t w ∧ ¬ G.Adj r.t w ∧
    2 ≤ (anchors G (r.A ∩ b.A) w).card ∧
    ∀ v ∈ anchors G (r.A ∩ b.A) w, degIn G r.A v ≤ 3 ∧ degIn G b.A v ≤ 3 := by
  have sat := (l.cycle).2.2 w (mem_insert_of_mem hw)
  refine ⟨sat,?_,fun g => k.root_misses d f ⟨w,mem_insert_of_mem hz,g⟩,
    fun g => l.root_misses d f ⟨w,mem_insert_of_mem hw,g⟩,?_,?_⟩
  · rintro ⟨j,h,e⟩
    exact l.edge.ne (((l.off_cycle d f hw).2 j h e).symm.trans ((k.off_cycle d f hz).2 j h e))
  · have sub : anchors G univ w ⊆
        (anchors G r.B w ∪ anchors G b.B w) ∪ anchors G (r.A ∩ b.A) w := by
      intro v hv
      have e := (mem_anchors.mp hv).2
      have a : v ∈ r.A ∪ r.B := r.active.opt.1.2.1.symm ▸ mem_univ _
      have c : v ∈ b.A ∪ b.B := b.active.opt.1.2.1.symm ▸ mem_univ _
      simp only [mem_union,mem_anchors,mem_inter,e,and_true] at a c ⊢
      tauto
    have bound := (card_le_card sub).trans (card_union_le ..)
    have := card_union_le (anchors G r.B w) (anchors G b.B w)
    have left : (anchors G r.B w).card ≤ 2 := l.inside d f hw
    have right : (anchors G b.B w).card ≤ 2 := k.inside d f hz
    have total : (anchors G univ w).card = 6 := (degIn_univ w).trans sat
    omega
  intro v hv
  obtain ⟨h,e⟩ := mem_anchors.mp hv
  have a : v ∉ W := fun m =>
    disjoint_left.mp r.active.opt.1.1 (mem_inter.mp h).1 ((l.piece d f).sub m)
  have c : v ∉ Z := fun m =>
    disjoint_left.mp b.active.opt.1.1 (mem_inter.mp h).2 ((k.piece d f).sub m)
  exact ⟨(l.boundary d f a ⟨_,hw,e.symm⟩).2.1,(k.boundary d f c ⟨_,hz,e.symm⟩).2.1⟩

/-- At a contact in the final obstruction we can rotate twice,
first to promote the twin and then to promote the contact. The
second promotion has a different path, already present in r.B. -/
theorem second (o : OddCycleOn G C) (vd : v ∈ r.D)
    (m : Promotion G r.A r.B r.t (C.erase p) q b.t W)
    (hw : w ∈ W) (g : G.Adj v w) (miss : ¬ G.Adj v r.t) :
    G.degree v = 6 ∧ degIn G W v = 1 ∧ ¬ Touch G C v ∧
    ∃ P, Piece G r.B P ∧ Disjoint W P ∧ Disjoint (C.erase p) P ∧
      Ends G P v ∧ SixCycle G (insert v P) ∧
      Active G (enter (enter r.A r.t q) b.t w) (turn (turn r.B r.t q) b.t w) v P := by
  have hit : Touch G W v := ⟨w,hw,g⟩
  have pu := (b.twin.2.2 p r.root).mpr l.edge
  have gone := r.gone d f pu (b.ends o)
  have out : v ∉ W := fun i => disjoint_left.mp r.active.opt.1.1 (r.sub vd) ((l.piece d f).sub i)
  obtain ⟨va,le,inside⟩ := l.boundary d f out hit
  obtain ⟨low,same⟩ := inside vd
  have needs : ∀ z ∈ r.A, G.Adj v z → z ∈ r.D := by
    intro z za e
    have h : z ∈ anchors G r.A v := mem_anchors.mpr ⟨za,e⟩
    rw [same] at h
    exact (mem_anchors.mp h).1
  have vb : ¬ G.Adj v b.t := fun g => gone (needs _ (m.profile d f).1 g)
  have vn : v ≠ b.t := fun e => gone (e ▸ vd)
  have vr : v ≠ r.t := by
    intro e
    rw [e,r.active.high.2] at le
    omega
  have mid : v ∈ enter r.A r.t q := mem_insert_of_mem (mem_erase.mpr ⟨vr,va⟩)
  have ge := (r.crit.le_degIn vd).trans (degIn_mono (G := G) r.sub v)
  have update := new_degree (t := v) r.active m.pos
  simp only [miss,↓reduceIte] at update
  have bound : 3 ≤ degIn G (enter r.A r.t q) v := by omega
  have one : degIn G W v = 1 := by
    have pos : 0 < degIn G W v := degIn_pos_iff.mpr hit
    by_contra ne
    obtain ⟨j,hj,k,hk,n⟩ := one_lt_card.mp
      (show 1 < (anchors G W v).card from (show 1 < degIn G W v by omega))
    exact no_rival d f m.dst mid bound vn vb
      ⟨j,(mem_anchors.mp hj).1,k,(mem_anchors.mp hk).1,n,
        (mem_anchors.mp hj).2,(mem_anchors.mp hk).2⟩
  have noC : ¬ Touch G C v := by
    rintro ⟨z,zc,e⟩
    by_cases zp : z = p
    · subst z
      obtain ⟨pa,small⟩ := r.old_low d f
      have pd := needs _ pa e
      have := (r.crit.le_degIn pd).trans (degIn_mono (G := G) r.sub p)
      omega
    have i := mem_erase.mpr ⟨zp,zc⟩
    have l' := new_degree (t := v) r.active i
    simp only [miss,e,↓reduceIte] at l'
    have zopt := (r.active.rotate d f i).opt
    have high : High G (enter r.A r.t z) v :=
      ⟨mem_insert_of_mem (mem_erase.mpr ⟨vr,va⟩),by omega⟩
    obtain ⟨D,h⟩ := activity d f zopt high
    have wd : w ∈ D := h.sees (mem_erase.mpr
      ⟨fun eq => disjoint_left.mp (m.split d f) i (eq ▸ hw),
        mem_insert_of_mem ((l.piece d f).sub hw)⟩) g
    have h' : Promotion G r.A r.B r.t (C.erase p) z v D :=
      ⟨r.active,i,mem_anchors.mpr ⟨mem_highs.mpr high,e.symm⟩,h⟩
    have eq := (h'.back d f).eq (l.piece d f) wd hw
    subst D
    exact no_rival d f m.dst mid bound vn vb (h.ends d)
  have vq : ¬ G.Adj v q := fun e => noC ⟨q,(mem_erase.mp m.pos).2,e⟩
  have l' := new_degree (t := v) m.dst hw
  simp only [vb,g,↓reduceIte] at l'
  have opt := (m.dst.rotate d f hw).opt
  have high : High G (enter (enter r.A r.t q) b.t w) v := by
    simp only [vq,↓reduceIte] at update
    exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨vn,mid⟩),by omega⟩
  obtain ⟨P,h⟩ := activity d f opt high
  have h' : Promotion G (enter r.A r.t q) (turn r.B r.t q) b.t W w v P :=
    ⟨m.dst,hw,mem_anchors.mpr ⟨mem_highs.mpr high,g.symm⟩,h⟩
  have back := r.active.back m.pos (h'.back d f)
    (h'.unused d f (r.active.rotate d f m.pos))
  have away : Disjoint (C.erase p) P := by
    refine disjoint_left.mpr fun _ i j => ?_
    obtain ⟨z,hit',vz⟩ := h.touches d
    exact noC ⟨z,(mem_erase.mp ((r.active.piece.eq back i j).symm ▸ hit' :
      z ∈ C.erase p)).2,vz⟩
  exact ⟨h.ring.sat _ h.ring.root,one,noC,P,back,h'.split d f,away,h.ends d,
    ⟨h.ring.odd,h.ring.large,h.ring.sat⟩,h⟩

include k in
/-- The hypotheses are symmetric. A common critical vertex touching
both paths must miss the high root in either record. -/
theorem misses_root (o : OddCycleOn G C) (vd : v ∈ b.D)
    (hit : Touch G Z v) : ¬ G.Adj v r.t := by
  have out : v ∉ Z := fun h => disjoint_left.mp b.active.opt.1.1 (b.sub vd) ((k.piece d f).sub h)
  have same := ((k.boundary d f out hit).2.2 vd).2
  intro e
  obtain ⟨_,m⟩ := k.promote
  have j : r.t ∈ anchors G b.A v := mem_anchors.mpr ⟨(m.profile d f).1,e⟩
  rw [same] at j
  exact b.gone d f ((r.twin.2.2 i b.root).mpr l.edge.symm) (r.ends o) (mem_anchors.mp j).1

include k in
theorem double_contact (o : OddCycleOn G C) (vd : v ∈ r.D ∩ b.D)
    (hw : Touch G W v) (hz : Touch G Z v) :
    G.degree v = 6 ∧ ¬ Touch G C v ∧ degIn G W v = 1 ∧ degIn G Z v = 1 ∧
      ∃ P Q, Piece G r.B P ∧ Piece G b.B Q ∧ Disjoint W P ∧ Disjoint Z Q ∧
        Ends G P v ∧ Ends G Q v ∧ SixCycle G (insert v P) ∧ SixCycle G (insert v Q) := by
  obtain ⟨a,b'⟩ := mem_inter.mp vd
  obtain ⟨_,m⟩ := l.promote
  obtain ⟨_,n⟩ := k.promote
  obtain ⟨u,uw,e⟩ := hw
  obtain ⟨t,tz,g₁⟩ := hz
  obtain ⟨sat,one,miss,P,h,wp,_,ep,cp,_⟩ :=
    l.second d f o a m uw e (l.misses_root d f k o b' ⟨t,tz,g₁⟩)
  obtain ⟨_,two,_,Q,g,zq,_,eq,cq,_⟩ :=
    k.second d f o b' n tz g₁ (k.misses_root d f l o a ⟨u,uw,e⟩)
  exact ⟨sat,miss,one,two,P,Q,h,g,wp,zq,ep,eq,cp,cq⟩

include k in
/-- Two different shared vertices cannot have a common neighbour
in the intersection of the two final critical subsets. -/
theorem distinct_contacts (o : OddCycleOn G C) (hw : w ∈ W ∩ Z) (ht : t ∈ W)
    (vd : v ∈ r.D ∩ b.D) (vw : G.Adj v w) (vt : G.Adj v t) : t = w := by
  obtain ⟨ww,wz⟩ := mem_inter.mp hw
  have one := (l.double_contact d f k o vd ⟨w,ww,vw⟩ ⟨w,wz,vw⟩).2.2.1
  by_contra ne
  have many : 1 < (anchors G W v).card :=
    one_lt_card.mpr ⟨t,mem_anchors.mpr ⟨ht,vt⟩,w,mem_anchors.mpr ⟨ww,vw⟩,ne⟩
  exact (Nat.lt_irrefl 1) (many.trans_eq one)

include k in
/-- A single pair of rotations promotes *all* neighbours of w in
the common critical subset. Their paths in the new optimum were
already components of r.B. The same construction works from b. -/
theorem simultaneous (o : OddCycleOn G C) (hw : w ∈ W ∩ Z) :
    let M := anchors G (r.D ∩ b.D) w
    ∃ K H, ∃ P : V → Finset V, Opt G K H ∧
      (∀ v ∈ M, Active G K H v (P v) ∧ Piece G r.B (P v) ∧
        Disjoint W (P v) ∧ SixCycle G (insert v (P v))) ∧
      ∀ v ∈ M, ∀ u ∈ M, v ≠ u → Apart G (insert v (P v)) (insert u (P u)) := by
  classical
  intro M
  obtain ⟨ww,wz⟩ := mem_inter.mp hw
  obtain ⟨q,m⟩ := l.promote
  let K := enter (enter r.A r.t q) b.t w
  let H := turn (turn r.B r.t q) b.t w
  have opt : Opt G K H := (m.dst.rotate d f ww).opt
  have all : ∀ v ∈ M, ∃ P, Active G K H v P ∧ Piece G r.B P ∧
      Disjoint W P ∧ SixCycle G (insert v P) := by
    intro v hv
    obtain ⟨vd,e⟩ := mem_anchors.mp hv
    obtain ⟨a,c⟩ := mem_inter.mp vd
    have vr := l.misses_root d f k o c ⟨w,wz,e.symm⟩
    obtain ⟨_,_,_,P,back,split,_,_,cycle,t⟩ := l.second d f o a m ww e.symm vr
    exact ⟨P,t,back,split,cycle⟩
  choose! P h using all
  refine ⟨K,H,P,opt,h,?_⟩
  intro v hv u hu ne
  have miss := no_common f (mem_anchors.mp hu).2 (mem_anchors.mp hv).2.symm
  exact apart d opt (h v hv).1.high (h u hu).1.high ne miss (h v hv).1.ring (h u hu).1.ring

end Reciprocal

/-- Both paths and both last cuts can be chosen together. -/
theorem consecutive (den : DensityFour G) (bad : ¬ G.Colorable 5) :
    ∃ J R C p i, ∃ r : Trace G J R C p, ∃ b : Trace G J R C i,
      OddCycleOn G C ∧ Centre G p ∧ Centre G i ∧ G.Adj p i ∧ r.Final ∧ b.Final ∧
      ∃ W Z, Reciprocal r b W ∧ Reciprocal b r Z := by
  obtain ⟨J,R,C,_,⟨a⟩⟩ := trace_family d f den bad
  obtain ⟨p,pc,i,ic,e,m,l,h,n,s,t⟩ := a.adjacent_centres d f
  obtain ⟨r,_,_,_,_,_,hr⟩ := (a.data p pc h).recut d f
  obtain ⟨b,_,_,_,_,_,hb⟩ := (a.data i ic n).recut d f
  change r.Final at hr
  change b.Final at hb
  obtain ⟨W,u⟩ := hr.reciprocal d f b a.odd e
  obtain ⟨Z,v⟩ := hb.reciprocal d f r a.odd e.symm
  exact ⟨J,R,C,p,i,r,b,a.odd,⟨a.sat _ pc,a.internal _ pc h m,s⟩,
    ⟨a.sat _ ic,a.internal _ ic n l,t⟩,e,hr,hb,W,Z,u,v⟩

end BK9.Six
