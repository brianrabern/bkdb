import AgreementCriterion

/-! When can four exposed vertices be forced to see all four colors? -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel H.Adj] {S R X P : Finset V} {z a b : V}

structure Hub (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (S R X P : Finset V) (z : V) : Prop where
  least : Least G S
  sub : R ⊆ S
  small : X.card < S.card
  xr : X ⊆ insert z R
  out : z ∉ R
  zm : z ∈ X
  crit : CriticalOn H X
  old : ∀ {i j}, i ∈ R → j ∈ R → H.Adj i j → G.Adj i j
  ports : anchors H X z = P
  size : P.card = 4
  lost : ∀ i ∈ P, ∃ j ∈ S \ R, HighAt G S j ∧ G.Adj i j

namespace Hub
variable (p : Hub G H S R X P z)
include p
theorem low : degIn H X z = 4 := (congrArg Finset.card p.ports).trans p.size

theorem inside {i} (m : i ∈ X) (n : i ≠ z) : i ∈ R := (mem_insert.mp (p.xr m)).resolve_left n

theorem bound {i} (im : i ∈ X) (m : i ∈ R) : degIn H X i ≤ degIn G S i ∧
    (HighAt H X i → ∀ j ∈ R, G.Adj i j → H.Adj i j) := by
  have sub : anchors H X i ⊆ insert z (anchors G R i) := by
    intro w l
    obtain ⟨n,e⟩ := mem_anchors.mp l
    by_cases eq : w = z
    · simp [eq]
    have r := p.inside n eq
    exact mem_insert_of_mem (mem_anchors.mpr ⟨r,p.old m r e⟩)
  have old : (anchors H X i).erase z ⊆ anchors G R i := by
    intro w l
    exact (mem_insert.mp (sub (mem_erase.mp l).2)).resolve_left (mem_erase.mp l).1
  have le : degIn H X i ≤ degIn G S i ∧
      (HighAt H X i → anchors G R i ⊆ (anchors H X i).erase z) := by
    have cap := p.least.frame.cap _ (p.sub m)
    by_cases adj : z ∈ anchors H X i
    · have port : i ∈ P := by
        rw [← p.ports]
        exact mem_anchors.mpr ⟨im,
          (mem_anchors.mp adj).2.symm⟩
      obtain ⟨j,n,_,e⟩ := p.lost i port
      have k := reserve p.sub (singleton_subset_iff.mpr (mem_anchors.mpr ⟨(mem_sdiff.mp n).1,e⟩))
        (by simp [(mem_sdiff.mp n).2])
      rw [card_singleton] at k
      constructor
      · exact (card_le_card sub).trans ((card_insert_le ..).trans k)
      intro hi
      apply (eq_of_subset_of_card_le old _).ge
      rw [card_erase_of_mem adj]
      change degIn G R i ≤ degIn H X i - 1
      rw [hi.2]
      omega
    rw [erase_eq_of_notMem adj] at old ⊢
    refine ⟨(card_le_card old).trans (degIn_mono p.sub i),fun hi =>
      (eq_of_subset_of_card_le old ((degIn_mono p.sub i).trans (cap.trans hi.2.ge))).ge⟩
  exact ⟨le.1,fun hi j n e => (mem_anchors.mp (mem_erase.mp
    (le.2 hi (mem_anchors.mpr ⟨n,e⟩))).2).2⟩

theorem lift {i} (hi : HighAt H X i) : i ∈ R ∧ HighAt G S i := by
  have m := p.inside hi.1 (by rintro rfl; have := p.low; have := hi.2; omega)
  exact ⟨m,p.sub m,le_antisymm (p.least.frame.cap _ (p.sub m)) (hi.2.ge.trans (p.bound hi.1 m).1)⟩

theorem frame : Frame H X := by
  have f := p.least.frame
  constructor
  · intro i m
    by_cases n : i = z
    · subst i; exact p.low.le.trans (by decide)
    have k := p.inside m n
    exact (p.bound m k).1.trans (f.cap _ (p.sub k))
  · intro i j k u v w ne l r
    obtain ⟨im,gi⟩ := p.lift u
    obtain ⟨jm,gj⟩ := p.lift v
    obtain ⟨km,gk⟩ := p.lift w
    exact (p.bound u.1 im).2 u j jm (f.cluster gi gj gk ne (p.old im km l) (p.old jm km r))
  intro Q hi sz cl w m n i u j v l r
  have gh := fun k t => (p.lift (hi k t)).2
  have qr : Q ⊆ R := fun k t => (p.lift (hi k t)).1
  have gc : CliqueOn G Q := fun _ t _ d e => p.old (qr t) (qr d) (cl _ t _ d e)
  by_cases eq : w = z
  · subst w
    obtain ⟨y,a,b,e⟩ := p.lost i (p.ports ▸ mem_anchors.mpr ⟨(hi i u).1,l⟩)
    by_contra ne
    have no : y ∉ Q := fun t => (mem_sdiff.mp a).2 (qr t)
    exact ne (f.single gh sz gc y b.1 no i u j v e.symm
      (f.cluster b (gh j v) (gh i u) (fun g => no (g ▸ v)) e.symm (gc j v i u (Ne.symm ne))))
  have wm := p.inside m eq
  exact f.single gh sz gc w (p.sub wm) (fun t => n t) _ u _ v (p.old wm (qr u) l) (p.old wm (qr v) r)


/-- If two of the four ports are adjacent original highs, all four ports
form a clique. -/
theorem clique [Finite V] (ha : HighAt G S a) (hb : HighAt G S b)
    (am : a ∈ P) (bm : b ∈ P) (ab : G.Adj a b) : CliqueOn G P := by
  have data {i} (m : i ∈ P) : i ∈ X ∧ i ∈ R := by
    rw [← p.ports] at m
    obtain ⟨k,e⟩ := mem_anchors.mp m
    exact ⟨k,p.inside k e.ne.symm⟩
  have f := p.frame
  have h := p.least
  have ore := h.ih H X p.small p.crit f
  rcases ore.has_terminal f.cap f.covered with ⟨_,cl⟩|⟨T,u,v,d,du,dv⟩
  · exact fun i m j n e => p.old (data m).2 (data n).2 (cl _ (data m).1 _ (data n).1 e)
  have hu : HighAt H X u := ⟨d.hx,du⟩
  have hv : HighAt H X v := ⟨d.hy,dv⟩
  obtain ⟨ru,gu⟩ := p.lift hu
  obtain ⟨rv,gv⟩ := p.lift hv
  have miss : ¬ G.Adj u v := fun e => d.missing ((p.bound d.hx ru).2 hu v rv e)
  have tm {i} (m : i ∈ T) := (mem_filter.mp (d.low m)).1
  have zt : z ∈ T := by
    by_contra no
    have tr : T ⊆ R := fun i m => p.inside (tm m) (fun g => no (g ▸ m))
    exact h.non (descend h.crit h.frame h.ih (expose h.crit h.frame gu gv d.ne
      (tr.trans p.sub) d.size (fun _ m _ n e => p.old (tr m) (tr n) (d.clique _ m _ n e))
      (fun _ m => p.old ru (tr m) (d.first _ m)) (fun _ m => p.old rv (tr m) (d.second _ m))))
  have inc : P ⊆ insert u (insert v (T.erase z)) := by
    have sz : #(insert u (insert v (T.erase z))) = 4 := by
      rw [card_insert_of_notMem (by simp [d.ne,d.x_out]),
        card_insert_of_notMem (by simp [d.y_out]),card_erase_of_mem zt,d.size]
    apply (eq_of_subset_of_card_le _ (p.size.trans sz.symm).le).ge
    rw [← p.ports]
    refine insert_subset (mem_anchors.mpr ⟨d.hx,(d.first _ zt).symm⟩)
      (insert_subset (mem_anchors.mpr ⟨d.hy,(d.second _ zt).symm⟩) ?_)
    intro i m
    obtain ⟨n,l⟩ := mem_erase.mp m
    exact mem_anchors.mpr ⟨tm l,d.clique _ zt _ l n.symm⟩
  have tips {i} (m : i ∈ P) (g : HighAt G S i) : i = u ∨ i = v := by
    rcases mem_insert.mp (inc m) with e|n
    · exact .inl e
    rcases mem_insert.mp n with e|k
    · exact .inr e
    have t := (mem_erase.mp k).2
    exact (miss (h.frame.cluster gu gv g d.ne (p.old ru (data m).2 (d.first _ t))
      (p.old rv (data m).2 (d.second _ t)))).elim
  have := tips am ha
  have := tips bm hb
  have := ab.ne
  have := ab.symm
  grind
end Hub


namespace Least
variable [Finite V] (h : Least G S)
include h

/-- Four vertices that have lost high neighbors cannot be permanently
rainbow if two are adjacent highs, unless they already form a clique. -/
theorem rainbow (sub : R ⊆ S) (small : R.card + 1 < S.card)
    (ps : P ⊆ R) (few : P.card ≤ 4)
    (lost : ∀ i ∈ P, ∃ j ∈ S \ R, HighAt G S j ∧ G.Adj i j)
    (ha : HighAt G S a) (hb : HighAt G S b)
    (am : a ∈ P) (bm : b ∈ P) (ab : G.Adj a b)
    (full : ∀ c, FourOn G R c → ∀ t ∈ range 4, ∃ v ∈ P, c v = t) :
    P.card = 4 ∧ CliqueOn G P := by
  classical
  obtain ⟨z,m,_,_⟩ := lost a am
  have zo := (mem_sdiff.mp m).2
  let J : SimpleGraph V := {
    Adj := fun i j => (i ∈ R ∧ j ∈ R ∧ G.Adj i j) ∨ (i = z ∧ j ∈ P) ∨ (j = z ∧ i ∈ P)
    symm := by
      constructor
      rintro i j (⟨u,v,e⟩|l|r)
      · exact .inl ⟨v,u,e.symm⟩
      · exact .inr (.inr l)
      exact .inr (.inl r)
    loopless := by
      constructor
      rintro i (⟨_,_,e⟩|⟨rfl,n⟩|⟨rfl,n⟩)
      · exact e.ne rfl
      · exact zo (ps n)
      exact zo (ps n) }
  have bad : ¬ ColOn J (insert z R) 4 := by
    rintro ⟨c,b,v⟩
    have hc : FourOn G R c :=
      ⟨fun _ n => b _ (mem_insert_of_mem n),fun i u j w e =>
        v _ (mem_insert_of_mem u) _ (mem_insert_of_mem w) (.inl ⟨u,w,e⟩)⟩
    obtain ⟨i,n,l⟩ := full c hc (c z) (mem_range.mpr (b _ (mem_insert_self ..)))
    exact v _ (mem_insert_of_mem (ps n)) _ (mem_insert_self ..) (.inr (.inr ⟨rfl,n⟩)) l
  obtain ⟨X,xr,H,le,cr,_⟩ := exists_criticalOn bad
  have old {i j} (u : i ∈ R) (v : j ∈ R) (e : H.Adj i j) : G.Adj i j := by
    rcases le e with ⟨_,_,g⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · exact g
    · exact (zo u).elim
    exact (zo v).elim
  have zm : z ∈ X := by
    by_contra no
    have k : X ⊆ R := fun i n => (mem_insert.mp (xr n)).resolve_left (fun e => no (e ▸ n))
    exact cr.bad (colOn_of_subgraph (h.crit.colour_proper
      (ssubset_of_subset_of_ne sub (by rintro rfl; omega))) k
      (fun _ u _ v => old (k u) (k v)))
  have inc : anchors H X z ⊆ P := by
    intro i n
    obtain ⟨_,e⟩ := mem_anchors.mp n
    rcases le e with ⟨k,_⟩|⟨_,k⟩|⟨rfl,_⟩
    · exact (zo k).elim
    · exact k
    exact (e.ne rfl).elim
  have sz := le_antisymm few ((cr.min_degree zm).trans (card_le_card inc))
  have lt := (card_le_card xr).trans_lt (by rwa [card_insert_of_notMem zo] :
    #(insert z R) < S.card)
  have hub : Hub G H S R X P z :=
    ⟨h,sub,lt,xr,zo,zm,cr,old,eq_of_subset_of_card_le inc (few.trans (cr.min_degree zm)),sz,lost⟩
  exact ⟨sz,hub.clique ha hb am bm ab⟩


/-- A port in a high triangle and a port in a different nonsingleton
high clique can be made equal once each has at most two neighbors left
and the specified high neighbors are retained. -/
theorem together {x y w : V} (sub : R ⊆ S) (hx : HighAt G S x) (hy : HighAt G S y)
    (xm : x ∈ R) (ym : y ∈ R) (ne : x ≠ y) (miss : ¬ G.Adj x y)
    (dx : degIn G R x ≤ 2) (dy : degIn G R y ≤ 2)
    (ha : HighAt G S a) (hb : HighAt G S b) (hw : HighAt G S w)
    (am : a ∈ R) (bm : b ∈ R) (wm : w ∈ R) (ab : a ≠ b)
    (xa : G.Adj x a) (xb : G.Adj x b) (yw : G.Adj y w) :
    Together G R x y := by
  classical
  let U := R \ {x,y}
  let P := anchors G U x ∪ anchors G U y
  have small : U.card + 1 < S.card := by
    have k : ({x,y} : Finset V) ⊆ R := insert_subset xm (singleton_subset_iff.mpr ym)
    have e := card_sdiff_add_card_eq_card k
    rw [card_pair ne] at e
    have := card_le_card sub
    unfold U
    omega
  have ps : P ⊆ U := union_subset (filter_subset ..) (filter_subset ..)
  have few : P.card ≤ 4 := (card_union_le ..).trans
    (Nat.add_le_add ((degIn_mono sdiff_subset x).trans dx) ((degIn_mono sdiff_subset y).trans dy))
  have lost : ∀ i ∈ P, ∃ j ∈ S \ U, HighAt G S j ∧ G.Adj i j := by
    intro i n
    rcases mem_union.mp n with l|r
    · exact ⟨x,mem_sdiff.mpr ⟨hx.1,by simp [U]⟩,hx,(mem_anchors.mp l).2.symm⟩
    exact ⟨y,mem_sdiff.mpr ⟨hy.1,by simp [U]⟩,hy,(mem_anchors.mp r).2.symm⟩
  have port {i} (m : i ∈ R) (e : G.Adj x i) : i ∈ P :=
    mem_union_left _ (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨m,by
      simp [e.ne.symm,show i ≠ y from fun g => miss (g ▸ e)]⟩,e⟩)
  have wp : w ∈ P := mem_union_right _ (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨wm,by
    simp [yw.ne.symm,show w ≠ x from fun g => miss (g ▸ yw.symm)]⟩,yw⟩)
  have no : ¬ CliqueOn G P := by
    intro cl
    have aw : a ≠ w := fun e => miss (h.frame.cluster hx hy ha ne xa (e.symm ▸ yw))
    have xw := h.frame.cluster hx hw ha (fun e => miss (e.symm ▸ yw.symm)) xa
      (cl _ wp _ (port am xa) aw.symm)
    exact miss (h.frame.cluster hx hy hw ne xw yw)
  by_contra bad
  apply no
  refine (h.rainbow (sdiff_subset.trans sub) small ps few lost ha hb
    (port am xa) (port bm xb) (h.frame.cluster ha hb hx ab xa.symm xb.symm) ?_).2
  intro c hc t m
  by_contra lack
  have l : t ∈ Grid.free G U c x :=
    mem_sdiff.mpr ⟨m,fun n => by
      obtain ⟨i,u,g⟩ := mem_image.mp n
      exact lack ⟨i,mem_union_left _ u,g⟩⟩
  have r : t ∈ Grid.free G U c y :=
    mem_sdiff.mpr ⟨m,fun n => by
      obtain ⟨i,u,g⟩ := mem_image.mp n
      exact lack ⟨i,mem_union_right _ u,g⟩⟩
  obtain ⟨d,v,j,k,_⟩ := Grid.choices (G := G) (c := c) (S := R) (T := ∅) (a := t) (b := t) (by simpa [Common.off,U] using hc)
    ne miss (by simpa [Common.off,U] using l) (by simpa [Common.off,U] using r)
  exact bad ⟨d,by simpa using v,j.trans k.symm⟩

end Least
end BK9.V3.Agreement

namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {x y a b w i : V}

/-- The other contacts can be arbitrarily far from the shared one. -/
theorem Least.scattered (h : Least G S) (low : T ⊆ lowPart G 4 S) (conn : ConnOn G T)
    (px : Port G S T x) (py : Port G S T y) (ne : x ≠ y) (miss : ¬ G.Adj x y)
    (dx : 3 ≤ degIn G T x) (dy : 3 ≤ degIn G T y)
    (ha : HighAt G S a) (hb : HighAt G S b) (hw : HighAt G S w)
    (ab : a ≠ b) (xa : G.Adj x a) (xb : G.Adj x b) (yw : G.Adj y w)
    (m : i ∈ T) (l : G.Adj x i) (r : G.Adj y i) : False := by
  have sub : T ⊆ S := low.trans (filter_subset ..)
  have keep {v} (hi : HighAt G S v) : v ∈ S \ T := mem_sdiff.mpr ⟨hi.1,fun n => by
    have := (mem_filter.mp (low n)).2
    have := hi.2
    omega⟩
  have two {v} (hi : HighAt G S v) (d : 3 ≤ degIn G T v) : degIn G (S \ T) v ≤ 2 := by
    have k := degIn_union (G := G) (disjoint_sdiff (s := T) (t := S)) v
    rw [union_sdiff_of_subset sub,hi.2] at k
    omega
  obtain ⟨c,hc,eq⟩ := h.together sdiff_subset px.1 py.1 (keep px.1) (keep py.1)
    ne miss (two px.1 dx) (two py.1 dy) ha hb hw (keep ha) (keep hb) (keep hw) ab xa xb yw
  exact ne (h.crit.no_repetition low conn hc m (mem_anchors.mpr ⟨keep px.1,l.symm⟩)
    (mem_anchors.mpr ⟨keep py.1,r.symm⟩) eq)

end BK9.V3.Agreement
