import TriGate

/-! A low four-clique can contain at most one departure. -/
namespace Reopen.Door.Clear.Tri
open SimpleGraph Finset Function BK9 BK9.GallaiForest
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q R U : Finset V} {x y z u v i j k r : V} {f g : V → C} {n : ℕ}

open LowEdge

structure TourData (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    (f : V → C) (i : V) : Prop where
  crit : Crit G 4 univ
  free : G.CliqueFree 5
  triple : Triple G Q
  mem : i ∈ Q
  hole : Hole G f i
  single : ∀ a ∉ Q, Single G Q a

variable (H : TourData G Q f i)
include H

theorem TourData.bad : ¬G.Colorable 4 := fun c => H.crit.1 ((colOn_univ_iff G 4).mpr c)

theorem TourData.tree (lo : ∀ a ∈ U, G.degree a ≤ 4) (ne : U.Nonempty)
    (conn : ConnOn G U) : Tree G U := by
  have k : U ⊆ lowPart G 4 univ := by
    intro a l
    have := H.crit.le_degIn (mem_univ a)
    exact mem_filter.mpr ⟨mem_univ _,le_antisymm ((degIn_le_degree _ _).trans (lo a l)) this⟩
  refine ⟨ne,conn,(lowGallai G 4 _ H.crit).mono k,
    fun v t => (degIn_le_degree _ _).trans (lo v t),?_⟩
  intro S _ cl
  by_contra! big
  obtain ⟨A,s,n⟩ := exists_subset_card_eq (show 5 ≤ #S from big)
  exact H.free A ⟨fun _ a _ b d => cl _ (s a) _ (s b) d,n⟩

theorem TourData.external (lo : ∀ a ∈ U, G.degree a ≤ 4) (cl : CliqueOn G U)
    (mx : x ∈ U) (mv : v ∈ U) (a : x ∈ donors G Q f i u) (avoid : ¬G.Adj u v) :
    ∃ w ∈ G.neighborFinset v \ anchors G U v, f w = f x := by
  obtain ⟨g,A⟩ := land H.triple H.mem H.hole a
  have d : v ≠ x := by rintro rfl; exact avoid A.edge
  have o := (lowSlide H.bad A.hole (lo x mx) (cl x mx v mv d.symm)).slide A.hole
  obtain ⟨w,e,c⟩ := allSeen H.bad o (f x)
  have diff (b) (l : b ∈ U) (n : b ≠ x) : g b ≠ f x := by
    have nb := H.triple.off (lo _ l)
    rw [A.off b nb]
    exact H.hole b (fun r => nb (r.symm ▸ H.mem)) x
      (fun r => (donor_iff.mp a).1 (r.symm ▸ H.mem)) (cl _ l _ mx n)
  have wx : w ≠ x := by
    rintro rfl
    rw [update_self] at c
    exact diff v mv d c
  rw [update_of_ne wx] at c
  have off : w ∉ Q := fun l => A.old _ l (by rintro rfl; exact avoid e.symm) (c.symm ▸ A.spare)
  exact ⟨w,mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr e,
    fun m => diff _ (mem_anchors.mp m).1 wx c⟩,(A.off w off).symm.trans c⟩

theorem TourData.notAdjacent (lo : ∀ a ∈ U, G.degree a ≤ 4)
    (mx : x ∈ U) (my : y ∈ U) (a : x ∈ donors G Q f i u) (b : y ∈ donors G Q f i j)
    (ne : u ≠ j) : ¬ G.Adj x y := by
  intro e
  obtain ⟨_,A⟩ := land H.triple H.mem H.hole a
  obtain ⟨_,B⟩ := land H.triple H.mem H.hole b
  have old := B.old _ A.port ne
  obtain ⟨w,L,c⟩ := A.gate B H.bad H.triple lo my (H.single _ (donor_iff.mp a).1)
    (.tail .refl ⟨e.symm,mx⟩) (fun r => old (r.symm ▸ A.spare))
  have d : y ≠ w := by rintro rfl; exact old (c ▸ B.spare)
  exact L.cuts d (.tail .refl ⟨e.symm,mem_erase.mpr ⟨L.adj.ne,mx⟩⟩)


def Exit (G : SimpleGraph V) (Q : Finset V) (f : V → C) (i x : V) :=
  ∃ u, x ∈ donors G Q f i u

theorem TourData.one (lo : ∀ a ∈ U, G.degree a ≤ 4) (endp : SimpleEnd G U)
    (mx : x ∈ U) (my : y ∈ U) (a : Exit G Q f i x) (b : Exit G Q f i y) : x = y := by
  by_contra d
  obtain ⟨cl,sz|sz⟩ := endp
  · exact d (card_le_one.mp sz.le _ mx _ my)
  obtain ⟨u,p⟩ := a
  obtain ⟨j,q⟩ := b
  have same : u = j := by_contra fun ne => H.notAdjacent lo mx my p q ne (cl _ mx _ my d)
  subst j
  obtain ⟨_,A⟩ := land H.triple H.mem H.hole p
  obtain ⟨v,mv,n⟩ := exists_mem_notMem_of_card_lt_card
    (show #(G.neighborFinset u \ Q) < #U by rw [H.triple.outside A.port,sz]; decide)
  have avoid : ¬G.Adj u v := fun e => n (mem_sdiff.mpr
    ⟨(mem_neighborFinset ..).mpr e,H.triple.off (lo _ mv)⟩)
  obtain ⟨w,l,c⟩ := H.external lo cl mx mv p avoid
  obtain ⟨z,t,r⟩ := H.external lo cl my mv q avoid
  have sub : anchors G U v ⊆ G.neighborFinset v :=
    fun _ m => (mem_neighborFinset ..).mpr (mem_anchors.mp m).2
  have small : #(G.neighborFinset v \ anchors G U v) ≤ 1 := by
    rw [card_sdiff_of_subset sub,card_neighborFinset_eq_degree]
    have := cl.degIn_add_one mv
    unfold degIn at this
    have := lo _ mv
    omega
  exact distinctColor H.mem H.hole p q d (c.symm.trans ((congrArg f
    (card_le_one.mp small w l z t)).trans r))

theorem TourData.six (lo : ∀ a ∈ U, G.degree a ≤ 4) (conn : ConnOn G U)
    (mx : x ∈ U) (my : y ∈ U) (a : Exit G Q f i x) (b : Exit G Q f i y) (d : x ≠ y) :
    6 ≤ LowEdge.cost G U := by
  by_contra! sm
  exact d (H.one lo ((H.tree lo ⟨x,mx⟩ conn).lower.2 sm) mx my a b)


/-- A low connected piece with two exits and a third vertex of
internal degree at most two must pay eight unless that vertex sees both. -/
theorem TourData.eight (lo : ∀ a ∈ U, G.degree a ≤ 4) (conn : ConnOn G U)
    (mx : x ∈ U) (my : y ∈ U) (a : Exit G Q f i x) (b : Exit G Q f i y) (d : x ≠ y)
    (mv : v ∈ U) (vx : v ≠ x) (vy : v ≠ y) (le : degIn G U v ≤ 2)
    (no : ¬(G.Adj v x ∧ G.Adj v y)) : 8 ≤ LowEdge.cost G U := by
  by_contra! sm
  have tr := H.tree lo ⟨x,mx⟩ conn
  have nc : ¬CliqueOn G U := fun c => no ⟨c _ mv _ mx vx,c _ mv _ my vy⟩
  obtain ⟨A,B,r,s,P,L,R⟩ := tr.bridge sm nc
  have miss {D E : Finset V} {r s} (p : Bridge G U D E r s)
      (l : SimpleEnd G D) (r' : SimpleEnd G E) (m : v ∈ D) : False := by
    have one : #D = 1 := l.2.resolve_right (by
      have := l.1.degIn_add_one m
      have := degIn_mono (G := G) p.sub.1 v
      omega)
    have other {w} (mw : w ∈ U) (ne : v ≠ w) : w ∈ E := by
      rw [← p.join] at mw
      exact (mem_union.mp mw).resolve_left (fun t => ne (card_le_one.mp one.le _ m _ t))
    exact d (H.one (fun _ t => lo _ (p.rev.sub.1 t)) r' (other mx vx) (other my vy) a b)
  rw [← P.join] at mv
  exact (mem_union.mp mv).elim (miss P L R) (miss P.rev R L)

omit H [DecidableEq V] in
theorem regionEq (m : x ∈ U) {v} (l : v ∈ region G U x) :
    degIn G (region G U x) v = degIn G U v := by
  have eq : anchors G (region G U x) v = anchors G U v := by
    ext a
    rw [mem_anchors,mem_anchors]
    exact ⟨fun h => ⟨regionSub m h.1,h.2⟩,fun h =>
      ⟨inRegion.mpr ((inRegion.mp l).tail ⟨h.2,h.1⟩),h.2⟩⟩
  rw [degIn,degIn,eq]

theorem TourData.connected (lo : ∀ a ∈ U, G.degree a ≤ 4)
    (sm : LowEdge.cost G U < 10) (mx : x ∈ U) (my : y ∈ U) (mz : z ∈ U)
    (a : Exit G Q f i x) (b : Exit G Q f i y) (c : Exit G Q f i z)
    (d : x ≠ y) (e : x ≠ z) (l : y ≠ z) : ConnOn G U := by
  let F := fun w => 4 - degIn G U w
  change ∑ w ∈ U, F w < 10 at sm
  by_contra no
  have outside {r} (mr : r ∈ U) : ∃ s ∈ U, ¬Reach G U r s := by
    by_contra! all
    exact no (connOn_of_root mr all)
  have apart {r s} (mr : r ∈ U) (ms : s ∈ U) (ar : Exit G Q f i r) (as' : Exit G Q f i s)
      (ne : r ≠ s) : ¬Reach G U r s := by
    intro p
    obtain ⟨w,mw,nw⟩ := outside mr
    have six := H.six (U := region G U r) (fun _ t => lo _ (regionSub mr t))
      (linked mr) (inRegion.mpr .refl) (inRegion.mpr p) ar as' ne
    have big : 6 ≤ ∑ v ∈ region G U r, F v := six.trans (sum_le_sum fun v k => by
      unfold F; rw [regionEq mr k])
    have four := regionCost H.crit H.free mw lo
    change 4 ≤ ∑ v ∈ region G U w, F v at four
    have sub := sum_le_sum_of_subset (f := F) (union_subset
      (regionSub (G := G) mr) (regionSub (G := G) mw))
    rw [sum_union (disjointRegions mw nw)] at sub
    omega
  have sub := sum_le_sum_of_subset (f := F) (union_subset (union_subset
    (regionSub (G := G) mx) (regionSub (G := G) my)) (regionSub (G := G) mz))
  rw [sum_union (disjoint_union_left.mpr ⟨disjointRegions mz (apart mx mz a c e),
    disjointRegions mz (apart my mz b c l)⟩),sum_union (disjointRegions my (apart mx my a b d))] at sub
  exact (show 12 ≤ ∑ w ∈ U, F w from (Nat.add_le_add
    (Nat.add_le_add (regionCost H.crit H.free mx lo) (regionCost H.crit H.free my lo))
      (regionCost H.crit H.free mz lo)).trans sub).not_gt (by omega)

end Reopen.Door.Clear.Tri
