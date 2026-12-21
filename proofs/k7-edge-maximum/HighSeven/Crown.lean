import HighSeven.Budget
import HighSeven.Binding

/-! ## Exchange.C.Trace -/

section
namespace V5.C.Trace

open Finset BK9 BK9.Hyper BK9.K6Free V5.B.Rings V5.B.Ladder

variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {X L S : Finset V}

theorem trim (n5 : 5 ≤ n) (wf : WF E) (bad : ¬ HCol E n)
    (cap : ∀ v, hdeg E v ≤ n + 1) : ∃ F ⊆ E, Limit n F := by
  classical
  obtain ⟨F,hf,min⟩ := (E.powerset.filter fun J => ¬ HCol J n).exists_min_image card
    ⟨E,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,bad⟩⟩
  obtain ⟨sub,fail⟩ := mem_filter.mp hf
  have sub' := mem_powerset.mp sub
  refine ⟨F,sub',n5,fun _ h => wf _ (sub' h),fail,?_,fun v _ => (hdeg_mono sub' v).trans (cap v)⟩
  have ne : F.Nonempty := by
    by_contra! h
    exact fail ⟨fun _ => 0,fun _ => Nat.lt_of_lt_of_le (by decide : 0 < 5) n5,by simp [h]⟩
  obtain ⟨e,he⟩ := ne
  obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (wf _ (sub' he)))
  have s : del F v ⊆ F := filter_subset _ _
  refine ⟨v,?_⟩
  by_contra h
  exact (card_lt_card ((ssubset_iff_of_subset s).mpr
    ⟨e,he,fun m => (mem_del.mp m).2 hv⟩)).not_ge
    (min _ (mem_filter.mpr ⟨mem_powerset.mpr (s.trans sub'),h⟩))

theorem transfer (lim : Limit n E) (size : 6 ≤ n) (no : ¬ Big n E)
    (old : ∀ x y, OAdj E x y → G.Adj x y) (hi : ∀ x, Top n E x → x ∈ S) :
    ∃ C, Cluster G S C n := by
  obtain ⟨x,y,⟨rx,A,u,p,xa,da⟩,⟨ry,B,v,q,yb,db⟩,xy⟩ := pair lim size no
  have bound {D : Finset V} {v d} (t : Has E D v d) : d ≤ degIn G D v := by
    obtain ⟨R,s,k,l⟩ := t
    exact k.trans (card_le_card (show R ⊆ anchors G D v from
      fun _ m => mem_anchors.mpr ⟨s m,old _ _ (l _ m)⟩))
  have full (t) (i : Rich n E t) : n ≤ degIn G S t + 3 := by
    obtain ⟨_,R,k,e⟩ := i
    have hit : Has E S t R.card :=
      ⟨R,fun _ m => hi _ (e _ m).1,le_rfl,fun _ m => (e _ m).2⟩
    exact k.trans (Nat.add_le_add_right (bound hit) _)
  have hs : H n E ⊆ S := fun _ h => hi _ ((mem_H lim).mp h)
  refine ⟨A ∪ B,(union_subset u v).trans hs,?_,x,mem_union_left _ xa,y,mem_union_right _ yb,
    old _ _ xy,?_,?_,full _ rx,full _ ry⟩
  · intro t i
    rcases mem_union.mp i with m|m
    · exact bound ((p _ m).mono subset_union_left)
    exact bound ((q _ m).mono subset_union_right)
  · have := bound (da.mono (subset_union_left (s₂ := B)))
    omega
  have := bound (db.mono (subset_union_right (s₁ := A)))
  omega

theorem extract (size : 6 ≤ n) (wf : WF E) (bad : ¬ HCol E n)
    (old : ∀ x y, OAdj E x y → x ∈ L ∧ G.Adj x y)
    (cap : ∀ v, hdeg E v ≤ n + 1) (hi : ∀ v, hdeg E v = n + 1 → v ∈ S) :
    (∃ K ⊆ L, G.IsNClique (n + 1) K) ∨ ∃ C, Cluster G S C n := by
  obtain ⟨F,sub,lim⟩ := trim (by omega) wf bad cap
  have orig (x y) (a : OAdj F x y) := old x y ⟨a.1,sub a.2⟩
  by_cases k : Big n F
  · obtain ⟨K,c,l⟩ := k
    refine .inl ⟨K,?_,fun _ h _ i ne => (orig _ _ ⟨ne,l _ h _ i ne⟩).2,c⟩
    intro x h
    obtain ⟨y,i,yx⟩ := exists_mem_ne (show 1 < K.card by omega) x
    exact (orig _ _ ⟨yx.symm,l _ h _ i yx.symm⟩).1
  exact .inr (transfer lim size k (fun _ _ h => (orig _ _ h).2)
    (fun x h => hi _ (le_antisymm (cap x) (h.2 ▸ hdeg_mono sub x))))

theorem tied (size : 6 ≤ n) (xs : X ⊆ L) (wide : 3 ≤ X.card)
    (force : ∀ c : V → ℕ, (∀ v ∈ L, c v < n) →
      (∀ v ∈ L, ∀ w ∈ L, G.Adj v w → c v ≠ c w) → ∀ x ∈ X, ∀ y ∈ X, c x = c y)
    (cap : ∀ v ∈ L, degIn G L v + (if v ∈ X then 1 else 0) ≤ n + 1)
    (hi : ∀ v ∈ L, degIn G L v + (if v ∈ X then 1 else 0) = n + 1 → v ∈ S) :
    (∃ K ⊆ L, G.IsNClique (n + 1) K) ∨ ∃ C, Cluster G S C n := by
  let E := insert X (edgeFam G L)
  have outside (v) (vl : v ∉ L) : hdeg E v = 0 := by
    apply card_eq_zero.mpr
    rw [eq_empty_iff_forall_notMem]
    intro e h
    obtain ⟨he,m⟩ := mem_filter.mp h
    rcases mem_insert.mp he with rfl|g
    · exact vl (xs m)
    obtain ⟨x,hx,y,hy,_,rfl⟩ := mem_edgeFam.mp g
    exact vl ((insert_subset hx (singleton_subset_iff.mpr hy)) m)
  have inside (v) (vl : v ∈ L) : hdeg E v ≤ degIn G L v + (if v ∈ X then 1 else 0) := by
    rw [← hdeg_edgeFam vl]
    unfold E hdeg
    rw [filter_insert]
    split
    · exact card_insert_le ..
    exact le_rfl
  refine extract (E := E) size ?_ ?_ ?_ ?_ ?_
  · intro e h
    rcases mem_insert.mp h with rfl|k
    · omega
    exact wf_edgeFam _ _ k
  · rintro ⟨c,b,p⟩
    have prop (v) (hv : v ∈ L) (w) (hw : w ∈ L) (a : G.Adj v w) : c v ≠ c w := by
      obtain ⟨x,hx,y,hy,ne⟩ := p _ (mem_insert_of_mem
        (pair_mem_edgeFam.mpr ⟨hv,hw,a⟩))
      simp only [mem_insert,mem_singleton] at hx hy
      grind
    obtain ⟨x,hx,y,hy,ne⟩ := p X (mem_insert_self ..)
    exact ne (force c (fun _ _ => b _) prop x hx y hy)
  · intro x y e
    have ne : ({x,y} : Finset V) ≠ X := by
      intro h
      rw [← h,card_pair e.1] at wide
      contradiction
    obtain ⟨h,_,a⟩ := pair_mem_edgeFam.mp ((mem_insert.mp e.2).resolve_left ne)
    exact ⟨h,a⟩
  · intro v
    by_cases h : v ∈ L
    · exact (inside v h).trans (cap v h)
    rw [outside v h]
    omega
  intro v h
  by_cases m : v ∈ L
  · exact hi v m (le_antisymm (cap v m) (h ▸ inside v m))
  rw [outside v m] at h
  omega

theorem blocked (size : 6 ≤ n) (bad : ¬ ColOn G L n)
    (cap : ∀ v ∈ L, degIn G L v ≤ n + 1)
    (hi : ∀ v ∈ L, degIn G L v = n + 1 → v ∈ S) :
    (∃ K ⊆ L, G.IsNClique (n + 1) K) ∨ ∃ C, Cluster G S C n := by
  obtain ⟨R,sub,cr⟩ := exists_crit _ bad
  by_cases k : ∃ K ⊆ L, G.IsNClique (n + 1) K
  · exact .inl k
  obtain ⟨v,hv⟩ := cr.nonempty
  have p : V5.B.Layers.Project G R n :=
    ⟨cr.1,⟨v,mem_removable.mpr ⟨hv,cr.2 _ hv⟩⟩,fun x h =>
      (degIn_mono sub _).trans (cap x (sub (mem_removable.mp h).1)),
      fun K s t => k ⟨K,s.trans sub,t⟩⟩
  obtain ⟨lim,no,e⟩ := projection p (by omega)
  refine .inr (transfer lim size no (fun _ _ a => (oadj_edgeFam_iff.mp a).2.2) ?_)
  intro x h
  have t := (mem_H lim).mpr h
  rw [e] at t
  obtain ⟨r,d⟩ := mem_filter.mp t
  have xl := sub (mem_removable.mp r).1
  exact hi x xl (le_antisymm (cap x xl) (d ▸ degIn_mono sub x))

end V5.C.Trace

end

/-! ## Exchange.A.Seven -/

section
namespace V5.A.Seven
open Finset BK9 BK9.Reverse BK9.F BK9.MuleLists
open V5.B.Palette V5.Questions V5.C.Spectrum

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Q T D : Finset V} {c f : V → ℕ} {P R H : Finset ℕ}
    {i j x y : V} {a b : ℕ}

def Spokes (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Prop :=
  ∀ v ∉ Q, degIn G Q v ≤ 1

def Single (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ)
    (b : ℕ) (i : V) : Prop :=
  ∃ x ∈ anchors G (univ \ Q) i, c x = b ∧
    ∀ u ∈ anchors G (univ \ Q) i, u ≠ x → c u ≠ b

theorem width (m : Minimum G) (q : G.IsNClique 7 Q) (h : i ∈ Q) :
    (anchors G (univ \ Q) i).card ≤ 3 := by
  have := outer q h
  have := m.degree_le i
  change degIn G (univ \ Q) i ≤ 3
  omega

theorem single (m : Minimum G) (q : G.IsNClique 7 Q) (h : i ∈ Q)
    (ab : a ≠ b) (ha : a ∈ seen G c (univ \ Q) i) (hb : b ∈ seen G c (univ \ Q) i) :
    Single G Q c a i ∨ Single G Q c b i := by
  obtain ⟨x,hx,cx⟩ := mem_image.mp ha
  obtain ⟨y,hy,cy⟩ := mem_image.mp hb
  by_contra! neg
  have na := neg.1
  have nb := neg.2
  unfold Single at na nb
  push Not at na nb
  obtain ⟨z,hz,zx,cz⟩ := na x hx cx
  obtain ⟨w,hw,wy,cw⟩ := nb y hy cy
  have sub : {x,y,z,w} ⊆ anchors G (univ \ Q) i := insert_subset hx (insert_subset hy
    (insert_subset hz (singleton_subset_iff.mpr hw)))
  have sz : ({x,y,z,w} : Finset V).card = 4 :=
    card_eq_four.mpr ⟨x,y,z,w,by grind,zx.symm,by grind,by grind,wy.symm,by grind,rfl⟩
  have := (card_le_card sub).trans (width m q h)
  omega

theorem choose_four (m : Minimum G) (q : G.IsNClique 7 Q)
    (ab : a ≠ b) (ha : hits G Q c a = Q) (hb : hits G Q c b = Q) :
    ∃ u v, ({u,v} : Finset ℕ) = {a,b} ∧ u ≠ v ∧ ∃ T ⊆ Q, T.card = 4 ∧
      ∀ i ∈ T, Single G Q c v i := by
  classical
  have h := card_filter_add_card_filter_not (s := Q) (Single G Q c a)
  rw [q.card_eq] at h
  by_cases e : 4 ≤ (Q.filter (Single G Q c a)).card
  · obtain ⟨T,s,n⟩ := exists_subset_card_eq e
    exact ⟨b,a,pair_comm ..,ab.symm,T,s.trans (filter_subset ..),n,
      fun _ i => (mem_filter.mp (s i)).2⟩
  obtain ⟨T,s,n⟩ := exists_subset_card_eq
    (show 4 ≤ (Q.filter (fun i => ¬ Single G Q c a i)).card by omega)
  refine ⟨a,b,rfl,ab,T,s.trans (filter_subset ..),n,?_⟩
  intro i it
  obtain ⟨iq,k⟩ := mem_filter.mp (s it)
  exact (single m q iq ab (mem_filter.mp (show i ∈ hits G Q c a by rwa [ha])).2
    (mem_filter.mp (show i ∈ hits G Q c b by rwa [hb])).2).resolve_left k

theorem exclusive (s : Spokes G Q) (iq : i ∈ Q) (jq : j ∈ Q)
    (ij : i ≠ j) (h : x ∈ anchors G (univ \ Q) i) : ¬ G.Adj j x := by
  obtain ⟨r,e⟩ := mem_anchors.mp h
  exact fun jx => ij (card_le_one.mp (s _ (mem_sdiff.mp r).2)
    _ (mem_anchors.mpr ⟨iq,e.symm⟩) _ (mem_anchors.mpr ⟨jq,jx.symm⟩))

structure Plan (G : SimpleGraph V) [DecidableRel G.Adj] (Q T : Finset V)
    (c : V → ℕ) (a b : ℕ) (j : V) : Prop where
  good : Good G c (univ \ Q)
  diff : a ≠ b
  jq : j ∈ Q
  jt : j ∉ T
  sub : T ⊆ Q
  four : T.card = 4
  carry : ∀ i ∈ T, a ∈ seen G c (univ \ Q) i ∧ Single G Q c b i
  fix : ∀ P : Finset ℕ, Cut G Q c P → a ∈ P → b ∉ P → (∃ i ∈ T, (seen G c (univ \ Q) i).erase b ⊆ P) →
    ∃ d ∈ P, ∀ f, Changes G Q c P j d f → ∃ t, t ∉ P ∧ T ⊆ hits G Q f t

theorem Plan.finish (p : Plan G Q T c a b j) (m : Minimum G) (q : G.IsNClique 7 Q)
    (s : Spokes G Q) : ForcedPair G Q := by
  let U i := (seen G c (univ \ Q) i).erase b
  let M := (range 8).erase b
  have mn : 5 ≤ M.card := by
    unfold M
    by_cases h : b ∈ range 8
    · rw [card_erase_of_mem h,card_range]; decide
    rw [erase_eq_of_notMem h,card_range]; decide
  have info (v) (h : v ∈ T) : a ∈ U v ∧ U v ⊆ M ∧ (U v).card ≤ 2 := by
    obtain ⟨av,x,hx,cx,_⟩ := p.carry v h
    refine ⟨mem_erase.mpr ⟨p.diff,av⟩,?_,?_⟩
    · intro d hd
      obtain ⟨db,dv⟩ := mem_erase.mp hd
      obtain ⟨z,hz,_,rfl⟩ := mem_seen.mp dv
      exact mem_erase.mpr ⟨db,mem_range.mpr (p.good.1 _ hz)⟩
    have hb : b ∈ seen G c (univ \ Q) v := mem_image.mpr ⟨_,hx,cx⟩
    have k : (seen G c (univ \ Q) v).card ≤ 3 := card_image_le.trans (width m q (p.sub h))
    unfold U
    rw [card_erase_of_mem hb]
    omega
  obtain ⟨i,l,r,t,il,ir,it,lr,lt,rt,eq⟩ := card_eq_four.mp p.four
  have hi : i ∈ T := by rw [eq]; simp
  have hl : l ∈ T := by rw [eq]; simp
  have hr : r ∈ T := by rw [eq]; simp
  have ht : t ∈ T := by rw [eq]; simp
  have join (D : Finset ℕ) (da : a ∈ D) (v) (h : v ∈ T) :
      (D ∪ U v).card ≤ D.card + 1 := by
    have := card_pos.mpr (show (D ∩ U v).Nonempty from ⟨a,mem_inter.mpr ⟨da,(info _ h).1⟩⟩)
    have := (info _ h).2.2
    have := card_union_add_card_inter D (U v)
    omega
  have small : (U i ∪ U l ∪ U r ∪ U t).card ≤ 5 := by
    have := (info i hi).2.2
    have := join (U i) (info i hi).1 l hl
    have := join (U i ∪ U l) (mem_union_left _ (info i hi).1) r hr
    have := join (U i ∪ U l ∪ U r) (mem_union_left _ (mem_union_left _ (info i hi).1)) t ht
    omega
  obtain ⟨H,hh,hm,h5⟩ := exists_subsuperset_card_eq
    (union_subset (union_subset (union_subset (info i hi).2.1 (info l hl).2.1) (info r hr).2.1)
      (info t ht).2.1) small mn
  have all (v) (h : v ∈ T) : U v ⊆ H := by
    rw [eq] at h
    simp only [mem_insert,mem_singleton] at h
    apply Subset.trans _ hh
    rcases h with rfl|rfl|rfl|rfl <;> intro d hd <;> simp only [mem_union] <;> tauto
  choose pick hit col un using fun v hv => (p.carry v hv).2
  have dist {v w} (hv : v ∈ T) (hw : w ∈ T) (ne : v ≠ w) : pick v hv ≠ pick w hw :=
    fun h => exclusive s (p.sub hv) (p.sub hw) ne (hit v hv)
      (h.symm ▸ (mem_anchors.mp (hit w hw)).2)
  have bond (v) (hv : v ∈ T) (iv : i ≠ v) :
      ∃ P ⊆ H, Cut G Q c P ∧ Triad.Bond G Q c P (pick i hi) (pick v hv) := by
    obtain ⟨P,k,ph,n⟩ := exists_subsuperset_card_eq (union_subset (all i hi) (all v hv))
      ((join _ (info i hi).1 v hv).trans (Nat.add_le_add_right (info i hi).2.2 1))
      (by rw [h5]; decide : 3 ≤ H.card)
    have cut : Cut G Q c P := ⟨p.good,ph.trans (hm.trans (erase_subset ..)),n⟩
    have bp : b ∉ P := fun h => (mem_erase.mp (hm (ph h))).1 rfl
    obtain ⟨d,dp,force⟩ := p.fix P cut (k (mem_union_left _ (info i hi).1)) bp ⟨i,hi,subset_union_left.trans k⟩
    have lb (z) (hz : z ∈ T) : pick z hz ∈ back Q c P :=
      mem_filter.mpr ⟨(mem_anchors.mp (hit z hz)).1,by rw [col _ hz]; exact bp⟩
    have port (z) (hz : z ∈ T) : B.Pins.Port G Q (pick z hz) :=
      ⟨z,p.sub hz,(mem_anchors.mp (hit z hz)).2⟩
    have off (z) (hz : z ∈ T) := exclusive s (p.sub hz) p.jq (fun e => p.jt (e ▸ hz)) (hit z hz)
    refine ⟨P,ph,cut,tie cut m p.jq dp (lb i hi) (lb v hv) (dist hi hv iv)
      (port i hi) (port v hv) (off i hi) (off v hv) ?_⟩
    intro f ch
    obtain ⟨u,up,us⟩ := force f ch
    have same (z) (hz : z ∈ T) (sub : U z ⊆ P) : f (pick z hz) = u := by
      obtain ⟨w,hw,ew⟩ := mem_image.mp (mem_filter.mp (us hz)).2
      by_cases e : w = pick z hz
      · rwa [← e]
      have cp := sub (mem_erase.mpr ⟨un z hz w hw e,mem_image_of_mem c hw⟩)
      exact (up (ew ▸ ((ch.fix w (mem_filter.mpr ⟨(mem_anchors.mp hw).1,cp⟩)).symm ▸ cp))).elim
    rw [same i hi (subset_union_left.trans k),same v hv (subset_union_right.trans k)]
    exact ⟨up,up,rfl⟩
  obtain ⟨P,hp,cp,bp⟩ := bond _ hl il
  obtain ⟨R,hR,cr,br⟩ := bond _ hr ir
  obtain ⟨S,hS,cs,bs⟩ := bond _ ht it
  exact Triad.triad cp cr cs bp br bs ((card_le_card (union_subset (union_subset hp hR) hS)).trans h5.le)
    (dist hl hr lr) (dist hl ht lt) (dist hr ht rt) ((col l hl).trans (col i hi).symm)
    ((col r hr).trans (col i hi).symm) ((col t ht).trans (col i hi).symm)

theorem trend (m : Minimum G) (q : G.IsNClique 7 Q)
    (gc : Good G c (univ \ Q)) :
    (∃ a b, a ≠ b ∧ hits G Q c a = Q ∧ hits G Q c b = Q) ∨
    ∃ D ⊆ Q, D.card = 6 ∧ ∃ H : Finset ℕ, H.card = 3 ∧
      ∀ i ∈ D, seen G c (univ \ Q) i = H := by
  obtain ⟨S,s,B,n,k,t⟩ := Pins.obstruction m gc q
  have l := card_le_card s
  rw [q.card_eq] at l
  by_cases h : S.card = 7
  · have eq := eq_of_subset_of_card_le s (by rw [q.card_eq,h])
    subst S
    have cover (a) (ha : a ∈ B) : hits G Q c a = Q := Subset.antisymm hit_sub
      (fun i hi => mem_filter.mpr ⟨hi,t i hi ha⟩)
    obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp (show 1 < B.card by omega)
    exact .inl ⟨a,b,ne,cover _ ha,cover _ hb⟩
  have full (i) (hi : i ∈ S) : seen G c (univ \ Q) i = B :=
    (eq_of_subset_of_card_le (t i hi) ((card_image_le.trans (width m q (s hi))).trans
      (by omega))).symm
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have a : (seen G c (univ \ Q) i).card ≤ 3 := card_image_le.trans (width m q (s hi))
  rw [full i hi] at a
  exact .inr ⟨S,s,by omega,B,by omega,full⟩

def Exact (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ) :=
  ∃ H : Finset ℕ, H.card = 3 ∧ ∀ i ∈ Q, seen G c (univ \ Q) i = H

def Shift (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) :=
  ∃ c, Good G c (univ \ Q) ∧ ¬ Exact G Q c ∧
    ∃ D ⊆ Q, D.card = 6 ∧ ∃ H : Finset ℕ, H.card = 3 ∧
      ∀ i ∈ D, seen G c (univ \ Q) i = H

theorem initial (m : Minimum G) (q : G.IsNClique 7 Q) :
    ∃ c, Good G c (univ \ Q) ∧ ¬ Exact G Q c := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by rw [q.card_eq]; decide)
  obtain ⟨c,gc⟩ := m.crit.2 x (mem_univ _)
  have g : Good G c (univ.erase x) := gc
  have sub : univ \ Q ⊆ univ.erase x := fun u hu => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp hu).2 (e.symm ▸ hx),mem_univ _⟩
  have eq (i) (h : i ∈ Q.erase x) : i ∈ univ.erase x :=
    mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩
  refine ⟨c,g.mono sub,?_⟩
  rintro ⟨H,n,all⟩
  have within : H ⊆ range 8 := by
    intro d hd
    rw [← all x hx] at hd
    obtain ⟨u,hu,_,rfl⟩ := mem_seen.mp hd
    exact mem_range.mpr (g.1 u (sub hu))
  have bound := card_le_card_of_injOn (s := Q.erase x) (t := range 8 \ H) c (by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_range.mpr (g.1 i (eq i hi)),?_⟩
    rw [← all i (mem_erase.mp hi).2]
    intro h
    obtain ⟨w,hw,e,k⟩ := mem_seen.mp h
    exact g.2 i (eq _ hi) w (sub hw) e k.symm) (by
    intro i hi j hj e
    exact by_contra fun ne => g.2 i (eq i hi) j (eq j hj)
      (q.isClique (mem_erase.mp hi).2 (mem_erase.mp hj).2 ne) e)
  rw [card_erase_of_mem hx,q.card_eq,card_sdiff_of_subset within,n,card_range] at bound
  contradiction

theorem growth (s : Spokes G Q) (h : Changes G Q c P j a f) (bp : b ∈ P) :
    (hits G Q f b).card ≤ (hits G Q c b).card + 1 := by
  let U := hits G Q f b \ hits G Q c b
  have step (i) (hi : i ∈ U) : ∃ v ∈ back Q c P, G.Adj i v ∧ f v = b := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    obtain ⟨v,hv,e,k⟩ := mem_seen.mp (mem_filter.mp m).2
    refine ⟨v,mem_filter.mpr ⟨hv,fun cp => n (mem_filter.mpr ⟨hit_sub m,
      mem_seen.mpr ⟨v,hv,e,(h.fix v (mem_filter.mpr ⟨hv,cp⟩)).symm.trans k⟩⟩)⟩,e,k⟩
  have small : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi r hr
    obtain ⟨v,hv,e,k⟩ := step _ hi
    obtain ⟨w,hw,l,z⟩ := step _ hr
    have eq := h.one v hv (k.symm ▸ bp) w hw (z.symm ▸ bp)
    subst w
    exact card_le_one.mp (s v (mem_sdiff.mp (mem_filter.mp hv).1).2)
      i (mem_anchors.mpr ⟨hit_sub (mem_sdiff.mp hi).1,e.symm⟩)
      r (mem_anchors.mpr ⟨hit_sub (mem_sdiff.mp hr).1,l.symm⟩)
  have := card_le_card_sdiff_add_card (s := hits G Q f b) (t := hits G Q c b)
  unfold U at small
  omega

theorem regular (m : Minimum G) (q : G.IsNClique 7 Q)
    (s : Spokes G Q) (neg : ¬ Shift G Q) :
    ∃ T c a b j, Plan G Q T c a b j := by
  have two (c) (gc : Good G c (univ \ Q)) :
      ∃ a b, a ≠ b ∧ hits G Q c a = Q ∧ hits G Q c b = Q := by
    rcases trend m q gc with z|z
    · exact z
    have t : Exact G Q c := by_contra fun n => neg ⟨c,gc,n,z⟩
    obtain ⟨H,n,h⟩ := t
    obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp (show 1 < H.card by omega)
    have full (u) (hu : u ∈ H) : hits G Q c u = Q := Subset.antisymm hit_sub
      (fun i hi => mem_filter.mpr ⟨hi,by rw [h i hi]; exact hu⟩)
    exact ⟨a,b,ne,full a ha,full b hb⟩
  obtain ⟨c,gc,nc⟩ := initial m q
  obtain ⟨r,t,d,ar,at'⟩ := two c gc
  obtain ⟨a,b,eq,ab,T,ts,n,sing⟩ := choose_four m q d ar at'
  have hit (i) (hi : i ∈ Q) : {a,b} ⊆ seen G c (univ \ Q) i := by
    rw [eq]
    exact insert_subset (mem_filter.mp (show i ∈ hits G Q c r by rwa [ar])).2
      (singleton_subset_iff.mpr (mem_filter.mp (show i ∈ hits G Q c t by rwa [at'])).2)
  obtain ⟨j,jq,jt⟩ := exists_mem_notMem_of_card_lt_card (show T.card < Q.card by rw [n,q.card_eq]; decide)
  refine ⟨T,c,a,b,j,gc,ab,jq,jt,ts,n,fun i h => ⟨hit i (ts h) (by simp),sing i h⟩,?_⟩
  intro P _ ap bp _
  refine ⟨a,ap,?_⟩
  intro f ch
  have only (w) (wp : w ∈ P) (wf : hits G Q f w = Q) : w = a := by
    by_contra wa
    have wb : w ≠ b := fun e => bp (e ▸ wp)
    have g := growth s ch wp
    rw [wf,q.card_eq] at g
    obtain ⟨D,ds,dn⟩ := exists_subset_card_eq (show 6 ≤ (hits G Q c w).card by omega)
    have h : ({w,a,b} : Finset ℕ).card = 3 := card_eq_three.mpr ⟨_,_,_,wa,wb,ab,rfl⟩
    apply neg
    refine ⟨c,gc,nc,D,ds.trans hit_sub,dn,_,h,?_⟩
    intro i hi
    have iq := hit_sub (ds hi)
    exact (eq_of_subset_of_card_le (insert_subset (mem_filter.mp (ds hi)).2 (hit i iq))
      ((card_image_le.trans (width m q iq)).trans h.ge)).symm
  obtain ⟨u,v,ne,hu,hv⟩ := two f ch.good
  by_cases up : u ∈ P
  · exact ⟨v,fun vp => ne ((only u up hu).trans (only v vp hv).symm),by rwa [hv]⟩
  exact ⟨u,up,by rwa [hu]⟩

theorem dense (m : Minimum G) (q : G.IsNClique 7 Q)
    (s : Pure G Q)
    (ds : D ⊆ Q) (dn : D.card = 6) (n : H.card = 3)
    (all : ∀ i ∈ D, seen G c (univ \ Q) i = H)
    (jq : j ∈ Q) (aj : a ∉ seen G c (univ \ Q) j)
    (ah : a ∈ H) (bh : b ∈ H) (ab : a ≠ b) (ap : a ∈ P) (bp : b ∉ P)
    (ch : Changes G Q c P j a f) :
    ∃ t, t ∉ P ∧ D ⊆ hits G Q f t := by
  let X := (back Q c P).filter fun u => f u ∈ P
  have one : X.card ≤ 1 := card_le_one.mpr fun v hv w hw =>
    ch.one _ (mem_filter.mp hv).1 (mem_filter.mp hv).2 _ (mem_filter.mp hw).1 (mem_filter.mp hw).2
  have small : (X.biUnion (anchors G Q)).card ≤ 3 := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 3)
      (fun v hv => s v (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hv).1).1).2)).trans ?_)
    simp only [sum_const,smul_eq_mul]
    change X.card * 3 ≤ 3
    omega
  have old (i) (hi : i ∈ D) (ix : i ∉ X.biUnion (anchors G Q)) :
      seen G f (univ \ Q) i ∩ P = H ∩ P := by
    ext v
    rw [← all i hi,mem_inter,mem_inter]
    constructor
    · rintro ⟨h,vp⟩
      obtain ⟨w,wr,e,rfl⟩ := mem_seen.mp h
      have cp : c w ∈ P := by_contra fun off => ix
        (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_filter.mpr ⟨wr,off⟩,vp⟩,
          mem_anchors.mpr ⟨ds hi,e.symm⟩⟩)
      exact ⟨mem_seen.mpr ⟨w,wr,e,(ch.fix _ (mem_filter.mpr ⟨wr,cp⟩)).symm⟩,vp⟩
    rintro ⟨h,vp⟩
    obtain ⟨w,wr,e,rfl⟩ := mem_seen.mp h
    exact ⟨mem_seen.mpr ⟨w,wr,e,ch.fix _ (mem_filter.mpr ⟨wr,vp⟩)⟩,vp⟩
  have miss : a ∉ seen G f (univ \ Q) j := by
    intro h
    obtain ⟨w,wr,e,r⟩ := mem_seen.mp h
    by_cases cp : c w ∈ P
    · exact aj (mem_seen.mpr ⟨w,wr,e,(ch.fix _ (mem_filter.mpr ⟨wr,cp⟩)).symm.trans r⟩)
    exact ch.avoid _ (mem_filter.mpr ⟨wr,cp⟩) e r
  rcases trend m q ch.good with ⟨u,v,ne,hu,hv⟩|⟨S,ss,sn,B,bn,bs⟩
  · obtain ⟨i,hi,ix⟩ := exists_mem_notMem_of_card_lt_card
      (show (X.biUnion (anchors G Q)).card < D.card by omega)
    have yes (w) (wp : w ∈ P) (h : hits G Q f w = Q) : w ∈ H.erase b ∧ w ≠ a := by
      have k := (mem_filter.mp (show i ∈ hits G Q f w by rw [h]; exact ds hi)).2
      have z := mem_inter.mpr ⟨k,wp⟩
      rw [old i hi ix] at z
      refine ⟨mem_erase.mpr ⟨fun e => bp (e ▸ wp),(mem_inter.mp z).1⟩,?_⟩
      rintro rfl
      exact miss (mem_filter.mp (show j ∈ hits G Q f w by rwa [h])).2
    by_cases up : u ∈ P
    · refine ⟨v,fun vp => ?_,by rwa [hv]⟩
      obtain ⟨u1,u2⟩ := yes u up hu
      obtain ⟨v1,v2⟩ := yes v vp hv
      have an : a ∈ H.erase b := mem_erase.mpr ⟨ab,ah⟩
      exact ne (card_le_one.mp (show ((H.erase b).erase a).card ≤ 1 by
        rw [card_erase_of_mem an,card_erase_of_mem bh,n])
          u (mem_erase.mpr ⟨u2,u1⟩) v (mem_erase.mpr ⟨v2,v1⟩))
    exact ⟨u,up,by rwa [hu]⟩
  have big := card_le_card (union_subset ds ss)
  rw [q.card_eq] at big
  have := card_union_add_card_inter D S
  obtain ⟨i,hi,ix⟩ := exists_mem_notMem_of_card_lt_card
    (show (X.biUnion (anchors G Q)).card < (D ∩ S).card by omega)
  obtain ⟨id',is'⟩ := mem_inter.mp hi
  have eq := old i id' ix
  rw [bs i is'] at eq
  have ja : j ∉ S := by
    intro js
    apply miss
    rw [bs _ js]
    exact (mem_inter.mp (show a ∈ B ∩ P by rw [eq]; exact mem_inter.mpr ⟨ah,ap⟩)).1
  have jd : j ∉ D := fun h => aj (by rw [all _ h]; exact ah)
  have inc : D ⊆ S := by
    have e : insert j S = Q := eq_of_subset_of_card_le (insert_subset jq ss)
      (by rw [card_insert_of_notMem ja,sn,q.card_eq])
    intro v hv
    exact (mem_insert.mp (show v ∈ insert j S by rw [e]; exact ds hv)).resolve_left
      (fun k => jd (k ▸ hv))
  have not : ¬ B ⊆ P := by
    intro sub
    rw [inter_eq_left.mpr sub] at eq
    have z : B = H := eq_of_subset_of_card_le (by rw [eq]; exact inter_subset_left)
      (by rw [bn,n])
    exact bp (sub (by rwa [z]))
  obtain ⟨t,bt,tp⟩ := not_subset.mp not
  exact ⟨t,tp,fun i hv => mem_filter.mpr ⟨ds hv,by rw [bs i (inc hv)]; exact bt⟩⟩

theorem shifted (m : Minimum G) (q : G.IsNClique 7 Q) (s : Pure G Q)
    (shift : Shift G Q) : ∃ T c a b j, Plan G Q T c a b j := by
  obtain ⟨c,gc,ne,D,ds,dn,H,n,all⟩ := shift
  obtain ⟨j,jq,jd⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < Q.card by rw [dn,q.card_eq]; decide)
  have cover : insert j D = Q := eq_of_subset_of_card_le (insert_subset jq ds)
    (by rw [q.card_eq,card_insert_of_notMem jd,dn])
  obtain ⟨a,ah,aj⟩ := not_subset.mp (show ¬ H ⊆ seen G c (univ \ Q) j by
    intro sub
    apply ne
    refine ⟨H,n,?_⟩
    intro i hi
    rw [← cover] at hi
    rcases mem_insert.mp hi with rfl|id'
    · exact eq_of_subset_of_card_le sub (by rw [n]; exact card_image_le.trans (width m q jq)) |>.symm
    exact all _ id')
  obtain ⟨b,bh,ba⟩ := exists_mem_ne (show 1 < H.card by omega) a
  obtain ⟨d,dh,da,db⟩ : ∃ d ∈ H, d ≠ a ∧ d ≠ b := by
    obtain ⟨d,h,ne⟩ := exists_mem_ne (show 1 < (H.erase a).card by
      rw [card_erase_of_mem ah,n]; decide) b
    exact ⟨d,(mem_erase.mp h).2,(mem_erase.mp h).1,ne⟩
  obtain ⟨T,ts,tn⟩ := exists_subset_card_eq (show 4 ≤ D.card by omega)
  refine ⟨T,c,d,b,j,gc,db,jq,fun h => jd (ts h),ts.trans ds,tn,?_,?_⟩
  · intro i hi
    have e := all i (ts hi)
    have k : Set.InjOn c (anchors G (univ \ Q) i : Set V) := by
      apply injOn_of_card_image_eq
      change (seen G c (univ \ Q) i).card = _
      exact le_antisymm card_image_le ((width m q (ds (ts hi))).trans (by rw [e,n]))
    refine ⟨by rwa [e],?_⟩
    obtain ⟨x,hx,cx⟩ := mem_image.mp (show b ∈ seen G c (univ \ Q) i by rwa [e])
    exact ⟨x,hx,cx,fun w hw wx e => wx (k hw hx (e.trans cx.symm))⟩
  intro P _ dp bp cov
  obtain ⟨i,it,k⟩ := cov
  have ap : a ∈ P := k (mem_erase.mpr ⟨ba.symm,by rwa [all _ (ts it)]⟩)
  refine ⟨a,ap,fun f ch => ?_⟩
  obtain ⟨t,tp,h⟩ := dense m q s ds dn n all jq aj ah bh ba.symm ap bp ch
  exact ⟨t,tp,ts.trans h⟩

theorem spokes (m : Minimum G) (q : G.IsNClique 7 Q)
    (s : Spokes G Q) : ForcedPair G Q := by
  have pure : Pure G Q := fun v h => (s _ h).trans (by decide)
  by_cases shift : Shift G Q
  · obtain ⟨_,_,_,_,_,p⟩ := shifted m q pure shift
    exact p.finish m q s
  obtain ⟨_,_,_,_,_,p⟩ := regular m q s shift
  exact p.finish m q s

end V5.A.Seven

end

/-! ## Exchange.A.Fork -/

section
namespace V5.A.Fork
open Finset BK9 BK9.Reverse BK9.F BK9.MuleLists BK9.MuleLemmas V5.Questions

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {K Q D : Finset V} {a b x : V} {c : V → ℕ}

theorem star (m : Minimum G) (hx : x ∉ D) (two : 2 ≤ degIn G D x)
    {v : V} (hv : v ∈ D) (miss : ¬ G.Adj v x)
    (small : degIn G (univ \ D) v ≤ 2) :
    ∃ g, Good G g (univ \ D) ∧ g x ∉ seen G g (univ \ D) v := by
  let N := anchors G (univ \ D) v
  have sz : N.card ≤ 2 := small
  have off : x ∉ N := fun h => miss (mem_anchors.mp h).2
  obtain ⟨g,gd,e⟩ := add_edges m.childMinimal (Q := D) (T := insert x N)
    (J := fun p q => p = x ∧ q ∈ N ∨ q = x ∧ p ∈ N)
    ⟨v,hv⟩ ((card_insert_le ..).trans (by omega)) (fun _ _ h => h.symm)
    (fun a h => by grind) (fun a b h => by simp only [mem_insert]; grind) (by
      intro u
      by_cases ux : u = x
      · subst u
        exact ⟨N,anchors G D x, fun w h => by grind,sz,sz.trans two,filter_subset ..,
          fun w h => (mem_anchors.mp h).2⟩
      by_cases un : u ∈ N
      · exact ⟨{x},{v},fun w h => mem_singleton.mpr (h.resolve_left (by simp [ux])).1,
          by simp,by simp,singleton_subset_iff.mpr hv,fun w h => by
            rw [mem_singleton.mp h]; exact (mem_anchors.mp un).2.symm⟩
      exact ⟨∅,∅,fun w h => by grind,by simp,le_rfl,empty_subset _,by simp⟩)
  refine ⟨g,gd,?_⟩
  intro h
  obtain ⟨w,wr,vw,eq⟩ := mem_seen.mp h
  exact e w x (mem_sdiff.mp wr).2 hx (.inr ⟨rfl,mem_anchors.mpr ⟨wr,vw⟩⟩) eq

theorem narrow (m : Minimum G) (u : Near G K a b) (hx : x ∈ F.rest K a b) :
    degIn G (insert a (insert b K)) x ≤ 1 ∨ degIn G K x = 0 := by
  let D := insert a (insert b K)
  have eq : univ \ D = F.rest K a b := by ext; simp [D,F.rest]; grind
  have xd := (mem_sdiff.mp (show x ∈ univ \ D by rwa [eq])).2
  by_cases h : 2 ≤ degIn G D x
  · right
    by_contra! ne
    obtain ⟨i,hi,xi⟩ := degIn_pos_iff.mp (show 0 < degIn G K x by omega)
    apply m.childMinimal.no_K6_join_three u.core (p := a) (q := b) (r := x)
      (fun v hv => (u.adj v hv).1.symm) (fun v hv => (u.adj v hv).2.symm) ?_ u.ne
      (by intro e; exact xd (by simp [D,e])) (by intro e; exact xd (by simp [D,e]))
    intro v hv
    by_contra miss
    have sm : degIn G (univ \ D) v ≤ 2 := by
      rw [eq]; have := u.count hv; have := m.degree_le v; omega
    obtain ⟨g,gd,off⟩ := star m xd h (show v ∈ D by simp [D,hv]) miss sm
    rw [eq] at gd off
    obtain ⟨B,_,all⟩ := u.rows m gd
    apply off
    rw [all v hv,← all i hi]
    exact mem_seen.mpr ⟨x,hx,xi.symm,rfl⟩
  exact .inl (show degIn G D x ≤ 1 by omega)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem separate {R : Finset V} (gc : Good G c R) {p q : ℕ}
    (hp : p < 8) (hq : q < 8) (ne : p ≠ q) :
    ∃ g, Good G g R ∧ (∀ v, c v = p → g v = 0) ∧ (∀ v, c v = q → g v = 7) := by
  let f := Equiv.swap p 0
  let e := Equiv.swap (f q) 7
  have a : f q ≠ 0 := by simpa [f] using (show Equiv.swap p 0 q ≠ Equiv.swap p 0 p from
    (Equiv.swap p 0).injective.ne ne.symm)
  have l (t) (h : t < 8) : f t < 8 := by simp only [f,Equiv.swap_apply_def]; split_ifs <;> omega
  refine ⟨fun v => e (f (c v)), ⟨?_,fun v hv w hw h =>
    e.injective.ne (f.injective.ne (gc.2 v hv w hw h))⟩,?_,?_⟩
  · intro v hv
    have := l q hq
    have := l (c v) (gc.1 v hv)
    change e (f (c v)) < 8
    simp only [e,Equiv.swap_apply_def]
    split_ifs <;> omega
  · intro v h
    change e (f (c v)) = 0
    rw [h,show f p = 0 by simp [f]]
    simp [e,Equiv.swap_apply_def,Ne.symm a]
  intro v h
  change e (f (c v)) = 7
  rw [h]
  simp [e]

theorem forced (m : Minimum G) (u : Near G K a b)
    (sub : K ⊆ Q) (lim : Q ⊆ insert a (insert b K)) :
    ForcedPair G Q := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < K.card by rw [u.core.card_eq]; decide)
  have proper : univ \ Q ≠ univ := fun e =>
    (mem_sdiff.mp (show i ∈ univ \ Q by rw [e]; simp)).2 (sub hi)
  have out : F.rest K a b ⊆ univ \ Q := by
    intro v hv
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
    have := lim h
    simp only [F.rest,mem_sdiff,mem_insert,mem_singleton] at hv this
    grind
  obtain ⟨c,gc⟩ := m.childMinimal.colOn proper
  have good : Good G c (univ \ Q) := gc
  obtain ⟨B,sz,all⟩ := u.rows m (good.mono out)
  obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp sz
  have pick (v) (h : v ∈ K) (j) (jm : j ∈ ({p,q} : Finset ℕ)) :
      ∃ w ∈ F.rest K a b, G.Adj v w ∧ c w = j :=
    mem_seen.mp (by rw [all _ h]; exact jm)
  have lt (j) (jm : j ∈ ({p,q} : Finset ℕ)) : j < 8 := by
    obtain ⟨w,h,_,rfl⟩ := pick i hi j jm
    exact good.1 w (out h)
  obtain ⟨g,gd,low,high⟩ := separate good (lt p (by simp)) (lt q (by simp)) ne
  choose f h e d using fun v : K => pick v v.property q (by simp)
  have inj : Function.Injective f := by
    intro v w eq
    have pos : 0 < degIn G K (f v) := degIn_pos_iff.mpr ⟨_,v.property,(e v).symm⟩
    have one := (narrow m u (h v)).resolve_right pos.ne'
    apply Subtype.ext
    exact card_le_one.mp one v.val
      (mem_anchors.mpr ⟨by simp [v.property],(e v).symm⟩) w.val
      (mem_anchors.mpr ⟨by simp [w.property],by rw [eq]; exact (e w).symm⟩)
  let T := univ.image f
  have sz : T.card = 6 := by
    unfold T
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,u.core.card_eq]
  have info (v) (hv : v ∈ T) : v ∈ univ \ Q ∧ (∃ i ∈ Q, G.Adj i v) ∧ 3 ≤ g v := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact ⟨out (h w),⟨_,sub w.property,e w⟩,by rw [high _ (d w)]; decide⟩
  apply Pins.pin m gd (T := T) (fun v hv => (info v hv).1) (by omega)
    (fun v hv => (info v hv).2.1) (fun v hv => (info v hv).2.2)
  intro r gr fixed _ _
  obtain ⟨A,s,rows⟩ := u.rows m (gr.mono out)
  have mem (w : K) : r (f w) ∈ A := by
    rw [← rows w w.property]
    exact mem_seen.mpr ⟨_,h w,e w,rfl⟩
  have nz (w : K) : r (f w) ≠ 0 := by
    obtain ⟨y,hy,ey,cy⟩ := pick w w.property p (by simp)
    have no : y ≠ f w := fun a => ne (cy.symm.trans (a ▸ d w))
    have eq : r y = 0 := (fixed y (out hy) (by rw [low _ cy]; decide)).trans (low _ cy)
    have t : Set.InjOn r (anchors G (F.rest K a b) w.val : Set V) := by
      apply injOn_of_card_image_eq
      have := u.count w.property
      have := u.high m w w.property
      change (seen G r (F.rest K a b) w.val).card = degIn G (F.rest K a b) w.val
      rw [rows w w.property]
      omega
    exact fun a => no (t (mem_anchors.mpr ⟨hy,ey⟩) (mem_anchors.mpr ⟨h w,e w⟩) (eq.trans a.symm))
  obtain ⟨y,hy,ey,cy⟩ := pick i hi p (by simp)
  have zero : 0 ∈ A := by
    rw [← rows i hi]
    exact mem_seen.mpr ⟨_,hy,ey,(fixed y (out hy) (by rw [low _ cy]; decide)).trans (low _ cy)⟩
  intro v hv w hw
  obtain ⟨v,_,rfl⟩ := mem_image.mp hv
  obtain ⟨w,_,rfl⟩ := mem_image.mp hw
  exact card_le_one.mp (show (A.erase 0).card ≤ 1 by rw [card_erase_of_mem zero,s])
    _ (mem_erase.mpr ⟨nz v,mem v⟩) _ (mem_erase.mpr ⟨nz w,mem w⟩)

end V5.A.Fork

end

/-! ## Exchange.C.Fan -/

section
namespace V5.C.Fan

open BK9 BK9.Reverse BK9.F BK9.MuleLists BK9.MuleLemmas Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K T : Finset V} {x v : V} {c : V → ℕ} {a b : ℕ}

structure Join (G : SimpleGraph V) (K T : Finset V) : Prop where
  core : G.IsNClique 5 K
  three : T.card = 3
  stable : Indep G T
  adj : ∀ k ∈ K, ∀ t ∈ T, G.Adj k t

def ext (K T : Finset V) := univ \ (K ∪ T)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Join.dis (u : Join G K T) : Disjoint K T :=
  disjoint_left.mpr fun k h i => (u.adj k h k i).ne rfl

theorem Join.two (u : Join G K T) (m : Minimum G) (vk : v ∈ K) :
    degIn G (ext K T) v ≤ 2 := by
  have e := deg_compl m.childMinimal (K ∪ T) v
  have i := le_degIn_of_subset (G := G) (v := v) (erase_subset v (K ∪ T)) (by
    intro w hw
    obtain ⟨n,h⟩ := mem_erase.mp hw
    exact (mem_union.mp h).elim (fun t => u.core.isClique vk t n.symm) (u.adj v vk w))
  rw [card_erase_of_mem (mem_union_left _ vk),card_union_of_disjoint u.dis,
    u.core.card_eq,u.three] at i
  unfold ext
  omega

theorem Join.four (u : Join G K T) (m : Minimum G) (vt : v ∈ T) :
    degIn G (ext K T) v ≤ 4 := by
  have e := deg_compl m.childMinimal (K ∪ T) v
  have i := le_degIn_of_subset (G := G) (v := v) (show K ⊆ K ∪ T from subset_union_left)
    (fun k hk => (u.adj k hk v vt).symm)
  rw [u.core.card_eq] at i
  unfold ext
  omega

theorem Join.force (u : Join G K T) (m : Minimum G) (gc : Good G c (ext K T))
    (ab : a < 8) (bb : b < 8)
    (cover : ∀ t ∈ T, a ∉ seen G c (ext K T) t ∨ b ∉ seen G c (ext K T) t) :
    a ≠ b ∧ ∃ B : Finset ℕ, B.card = 2 ∧ a ∉ B ∧ b ∉ B ∧
      ∀ v ∈ K, seen G c (ext K T) v = B := by
  let R := ext K T
  let f := fun w => if w ∈ T then if a ∈ seen G c R w then b else a else c w
  have sel (t) (ht : t ∈ T) : f t ∈ ({a,b} : Finset ℕ) ∧ f t ∉ seen G c R t := by
    simp only [f,ite_eq_left ht]
    split
    · exact ⟨by simp,(cover _ ht).resolve_left (fun h => h (by assumption))⟩
    exact ⟨by simp,by assumption⟩
  have old (w) (wr : w ∈ R) : f w = c w :=
    ite_eq_right fun t => (mem_sdiff.mp wr).2 (mem_union_right _ t)
  have within (w) (h : w ∈ univ \ K) (n : w ∉ T) : w ∈ R :=
    mem_sdiff.mpr ⟨mem_univ _,fun r => (mem_union.mp r).elim (mem_sdiff.mp h).2 n⟩
  have cross (t) (ht : t ∈ T) (w) (hw : w ∈ R) (e : G.Adj t w) : f t ≠ f w :=
    fun eq => (sel t ht).2 (mem_seen.mpr ⟨w,hw,e,(old _ hw).symm.trans eq.symm⟩)
  have good : Good G f (univ \ K) := by
    constructor
    · intro w hw
      by_cases h : w ∈ T
      · have := (sel _ h).1; simp at this; omega
      rw [old _ (within w hw h)]
      exact gc.1 _ (within w hw h)
    intro x hx y hy e
    by_cases t : x ∈ T
    · exact cross x t y (within y hy (fun n => u.stable _ t _ n e)) e
    by_cases s : y ∈ T
    · exact (cross y s x (within x hx t) e.symm).symm
    rw [old _ (within _ hx t),old _ (within _ hy s)]
    exact gc.2 _ (within _ hx t) _ (within _ hy s) e
  obtain ⟨S,s,D,n,d,k⟩ := A.Pins.obstruction m good u.core
  have l := card_le_card s
  rw [u.core.card_eq] at l
  have inc (v) (hv : v ∈ S) : D ⊆ {a,b} ∪ seen G c R v := by
    intro i hi
    obtain ⟨w,hw,e,rfl⟩ := mem_seen.mp (k _ hv hi)
    by_cases h : w ∈ T
    · exact mem_union_left _ (sel w h).1
    exact mem_union_right _ (mem_seen.mpr ⟨w,within _ hw h,e,(old _ (within _ hw h)).symm⟩)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < S.card by omega)
  have k := (card_le_card (inc v hv)).trans (card_union_le ..)
  have two (v) (hv : v ∈ K) := (card_seen_le c R v).trans (u.two m hv)
  have := two v (s hv)
  have ne : a ≠ b := by
    intro eq
    rw [eq,insert_eq_of_mem (mem_singleton_self b),card_singleton] at k
    omega
  rw [card_pair ne] at k
  have eq := eq_of_subset_of_card_le s (by rw [u.core.card_eq]; omega)
  have card : (D \ {a,b}).card = 2 := by
    have lb := le_card_sdiff ({a,b} : Finset ℕ) D
    rw [card_pair ne] at lb
    have ub := card_le_card (show D \ {a,b} ⊆ seen G c R v from
      fun _ h => (mem_union.mp (inc _ hv (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2)
    omega
  refine ⟨ne,_,card,by simp,by simp,?_⟩
  intro w hw
  exact (eq_of_subset_of_card_le (show D \ {a,b} ⊆ seen G c R w from fun _ h =>
    (mem_union.mp (inc w (eq.symm ▸ hw) (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2)
    (by rw [card]; exact two _ hw)).symm

theorem Join.avoid (u : Join G K T) (m : Minimum G) (gc : Good G c (ext K T))
    (ha : a < 8) (vt : v ∈ T) (av : a ∉ seen G c (ext K T) v) :
    ∃ B : Finset ℕ, B.card = 2 ∧ a ∉ B ∧ ∀ w ∈ K, seen G c (ext K T) w = B := by
  let A t := seen G c (ext K T) t
  let D := (T.erase v).filter fun t => a ∈ A t
  have size (t) (h : t ∈ T) : (A t).card ≤ 4 := (card_seen_le ..).trans (u.four m h)
  have n : D.card ≤ 2 := (card_filter_le ..).trans (by rw [card_erase_of_mem vt,u.three])
  have sub : D.biUnion A ⊆ insert a (D.biUnion fun t => (A t).erase a) := by
    intro i hi
    obtain ⟨t,ht,l⟩ := mem_biUnion.mp hi
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun e =>
      mem_biUnion.mpr ⟨t,ht,mem_erase.mpr ⟨e,l⟩⟩)
  have h : (D.biUnion fun t => (A t).erase a).card ≤ 6 := by
    refine card_biUnion_le.trans (le_trans (b := ∑ _t ∈ D, (3 : ℕ)) (sum_le_sum ?_) ?_)
    · intro t ht
      obtain ⟨l,i⟩ := mem_filter.mp ht
      have := size _ (mem_erase.mp l).2
      rw [card_erase_of_mem i]
      omega
    rw [sum_const,smul_eq_mul]
    omega
  obtain ⟨b,br,bn⟩ := exists_mem_notMem_of_card_lt_card (show (D.biUnion A).card < (range 8).card by
    have := (card_le_card sub).trans (card_insert_le ..)
    rw [card_range]; omega)
  have cover : ∀ t ∈ T, a ∉ A t ∨ b ∉ A t := by
    intro t ht
    by_cases k : a ∈ A t
    · have ne : t ≠ v := fun e => av (e ▸ k)
      exact .inr fun e => bn (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,ht⟩,k⟩,e⟩)
    exact .inl k
  obtain ⟨_,B,n,a',_,r⟩ := u.force m gc ha (mem_range.mp br) cover
  exact ⟨B,n,a',r⟩

theorem Join.rows (u : Join G K T) (m : Minimum G) (gc : Good G c (ext K T)) :
    ∃ B : Finset ℕ, B.card = 2 ∧ (∀ w ∈ K, seen G c (ext K T) w = B) ∧
      (∀ t ∈ T, B ⊆ seen G c (ext K T) t) ∧
      ∀ a ∈ range 8, ∃ t ∈ T, a ∈ seen G c (ext K T) t := by
  obtain ⟨v,vt⟩ := card_pos.mp (show 0 < T.card by rw [u.three]; decide)
  obtain ⟨a,ar,av⟩ := exists_mem_notMem_of_card_lt_card
    (show (seen G c (ext K T) v).card < (range 8).card by
      rw [card_range]; exact ((card_seen_le ..).trans (u.four m vt)).trans_lt (by decide))
  obtain ⟨B,n,_,r⟩ := u.avoid m gc (mem_range.mp ar) vt av
  refine ⟨B,n,r,?_,?_⟩
  · intro t ht i hi
    obtain ⟨w,wk⟩ := card_pos.mp (show 0 < K.card by rw [u.core.card_eq]; decide)
    obtain ⟨z,zr,_,zi⟩ := mem_seen.mp (show i ∈ seen G c (ext K T) w by rw [r _ wk]; exact hi)
    by_contra no
    obtain ⟨D,_,h,l⟩ := u.avoid m gc (zi ▸ gc.1 z zr) ht no
    exact h ((r _ wk).symm.trans (l _ wk) ▸ hi)
  intro i ir
  by_contra! no
  exact (u.force m gc (mem_range.mp ir) (mem_range.mp ir) (fun t ht => .inl (no _ ht))).1 rfl

theorem Join.overlap (u : Join G K T) (m : Minimum G) (gc : Good G c (ext K T))
    {p q : V} (hp : p ∈ T) (hq : q ∈ T) (pq : p ≠ q) (kv : v ∈ K) :
    (seen G c (ext K T) p).card = 4 ∧
      (seen G c (ext K T) p ∩ seen G c (ext K T) q) ⊆ seen G c (ext K T) v := by
  obtain ⟨B,n,core,tip,all⟩ := u.rows m gc
  obtain ⟨r,hr,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,q} : Finset V).card < T.card by rw [card_pair pq,u.three]; decide)
  simp only [mem_insert,mem_singleton,not_or] at ne
  have eq : insert r {p,q} = T := eq_of_subset_of_card_le
    (insert_subset hr (insert_subset hp (singleton_subset_iff.mpr hq)))
    (by rw [card_insert_of_notMem (by simp [ne]),card_pair pq,u.three])
  let A t := seen G c (ext K T) t
  have cover : range 8 ⊆ A p ∪ A q ∪ A r := by
    intro i hi
    obtain ⟨t,ht,h⟩ := all _ hi
    rw [← eq] at ht
    simp only [mem_insert,mem_singleton] at ht
    change i ∈ A t at h
    rcases ht with rfl|rfl|rfl <;> simp [h]
  have eight := card_le_card cover
  rw [card_range] at eight
  have four (w) (ht : w ∈ T) : (A w).card ≤ 4 := (card_seen_le ..).trans (u.four m ht)
  have f1 := four p hp
  have f2 := four q hq
  have f3 := four r hr
  have t : B ⊆ A p ∩ A q := subset_inter (tip p hp) (tip q hq)
  have s : B ⊆ (A p ∪ A q) ∩ A r := subset_inter ((tip p hp).trans subset_union_left) (tip r hr)
  have := card_le_card t
  have := card_le_card s
  have := card_union_add_card_inter (A p ∪ A q) (A r)
  have := card_union_add_card_inter (A p) (A q)
  rw [core _ kv]
  exact ⟨by change (A p).card = 4; omega,(eq_of_subset_of_card_le t (by omega)).ge⟩

theorem Join.full (u : Join G K T) (m : Minimum G) (gc : Good G c (ext K T))
    (vt : v ∈ T) : Set.InjOn c (anchors G (ext K T) v : Set V) := by
  obtain ⟨w,wk⟩ := card_pos.mp (show 0 < K.card by rw [u.core.card_eq]; decide)
  obtain ⟨t,ht,ne⟩ := exists_mem_ne (show 1 < T.card by rw [u.three]; decide) v
  exact injOn_of_card_image_eq (le_antisymm card_image_le
    ((u.four m vt).trans (u.overlap m gc vt ht ne.symm wk).1.ge))

theorem Join.narrow (u : Join G K T) (m : Minimum G) (xr : x ∈ ext K T) :
    degIn G (K ∪ T) x ≤ 1 := by
  by_contra! two
  obtain ⟨k,kk,nkx⟩ : ∃ k ∈ K, ¬ G.Adj k x := by
    by_contra! h
    have six := u.core.insert (a := x) (fun i hi => (h _ hi).symm)
    obtain ⟨p,q,r,pq,pr,qr,eq⟩ := card_eq_three.mp u.three
    have dis : x ∉ T := fun i => (mem_sdiff.mp xr).2 (mem_union_right _ i)
    have cnt : degIn G T x ≤ 2 := by
      by_contra! n
      have eq' := eq_of_subset_of_card_le (show anchors G T x ⊆ T from filter_subset ..)
        (by rw [u.three]; exact n)
      have join (t) (ht : t ∈ T) : ∀ c ∈ insert x K, G.Adj c t := by
        intro c hc
        rcases mem_insert.mp hc with eqc|hc
        · subst c
          exact (mem_anchors.mp (show t ∈ anchors G T x by rw [eq']; exact ht)).2
        exact u.adj _ hc _ ht
      exact m.childMinimal.no_K6_join_three six
        (join p (by simp [eq])) (join q (by simp [eq])) (join r (by simp [eq])) pq pr qr
    have small : degIn G (ext K T) x + degIn G T x ≤ 4 := by
      have a := deg_compl m.childMinimal (K ∪ T) x
      rw [degIn_union u.dis] at a
      have l := le_degIn_of_subset (G := G) (v := x) (Subset.refl K) (fun k hk => (h k hk).symm)
      rw [u.core.card_eq] at l
      unfold ext
      omega
    obtain ⟨k,kk⟩ := card_pos.mp (show 0 < K.card by rw [u.core.card_eq]; decide)
    have proper : ext K T ≠ univ := fun f =>
      (mem_sdiff.mp (show k ∈ ext K T by rw [f]; simp)).2 (mem_union_left _ kk)
    obtain ⟨g,hg⟩ := m.childMinimal.colOn proper
    have gc : Good G g (ext K T) := hg
    let W := T \ anchors G T x
    have count : W.card + degIn G T x = 3 := by
      rw [← u.three]
      exact card_sdiff_add_card_eq_card (filter_subset ..)
    obtain ⟨t,tw⟩ := card_pos.mp (show 0 < W.card by omega)
    let D := W.inf' ⟨t,tw⟩ (fun t => seen G g (ext K T) t)
    have dt : D ⊆ seen G g (ext K T) t := inf'_le _ tw
    have smallD : D.card + degIn G (ext K T) x ≤ 6 := by
      by_cases n : 1 < W.card
      · obtain ⟨w,ww,ne⟩ := exists_mem_ne n t
        have sub : D ⊆ seen G g (ext K T) k := (subset_inter dt (inf'_le _ ww)).trans
          (u.overlap m gc (mem_sdiff.mp tw).1 (mem_sdiff.mp ww).1 ne.symm kk).2
        have := (card_le_card sub).trans ((card_seen_le ..).trans (u.two m kk))
        omega
      have := (card_le_card dt).trans ((card_seen_le ..).trans (u.four m (mem_sdiff.mp tw).1))
      omega
    obtain ⟨d,dr,dn⟩ := exists_mem_notMem_of_card_lt_card
      (show (seen G g (ext K T) x ∪ D).card < (range 8).card by
        have := card_union_le (seen G g (ext K T) x) D
        have := card_seen_le (G := G) g (ext K T) x
        rw [card_range]; omega)
    have g' := extend_one (gc.mono (erase_subset x _)) (notMem_erase x _)
      (mem_range.mp dr) (by
        intro l
        obtain ⟨w,i,e,dw⟩ := mem_seen.mp l
        exact dn (mem_union_left _ (mem_seen.mpr ⟨_,(mem_erase.mp i).2,e,dw⟩)))
    rw [insert_erase xr] at g'
    obtain ⟨B,n,core,tip,_⟩ := u.rows m g'
    have db : d ∈ B := by
      rw [← core k kk]
      exact mem_seen.mpr ⟨_,xr,h _ kk,Function.update_self ..⟩
    apply dn
    apply mem_union_right
    apply singleton_subset_iff.mp
    apply le_inf'
    intro w ww
    apply singleton_subset_iff.mpr
    obtain ⟨wt,nx⟩ := mem_sdiff.mp ww
    obtain ⟨v,vr,e,vd⟩ := mem_seen.mp (tip w wt db)
    rw [Function.update_of_ne (show v ≠ x from fun a =>
      nx (mem_anchors.mpr ⟨wt,a ▸ e.symm⟩))] at vd
    exact mem_seen.mpr ⟨v,vr,e,vd⟩
  obtain ⟨g,gc,no⟩ := A.Fork.star m (mem_sdiff.mp xr).2 two (mem_union_left _ kk) nkx (u.two m kk)
  obtain ⟨B,_,core,_,_⟩ := u.rows m gc
  change g x ∉ seen G g (ext K T) k at no
  have kt (a) (ak : a ∈ K) (ax : G.Adj x a) : False := by
    apply no
    rw [core k kk,← core a ak]
    exact mem_seen.mpr ⟨x,xr,ax.symm,rfl⟩
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp two
  obtain ⟨ph,px⟩ := mem_anchors.mp hp
  obtain ⟨qh,qx⟩ := mem_anchors.mp hq
  have pt := (mem_union.mp ph).resolve_left (fun w => kt p w px)
  have qt := (mem_union.mp qh).resolve_left (fun w => kt q w qx)
  exact no ((u.overlap m gc pt qt pq kk).2 (mem_inter.mpr
    ⟨mem_seen.mpr ⟨_,xr,px.symm,rfl⟩,mem_seen.mpr ⟨_,xr,qx.symm,rfl⟩⟩))

end V5.C.Fan

end

/-! ## Exchange.C.Crown -/

section
namespace V5.C.Crown

open Finset BK9 BK9.Reverse BK9.F BK9.MuleLists BK9.MuleLemmas Fan

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {K T Q D R : Finset V} {c d : V → ℕ} {k i j w v t : V} {a : ℕ}

structure Patch (G : SimpleGraph V) [DecidableRel G.Adj] (K T Q D : Finset V) (j : V) : Prop where
  u : Join G K T
  q : G.IsNClique 7 Q
  sub : Q ⊆ ext K T
  eq : insert j D = Q
  out : j ∉ D
  miss : ∀ t ∈ T, ¬ G.Adj t j
  hit : ∀ i ∈ D, ∃ t ∈ T, G.Adj t i
  bound : ∀ t ∈ T, degIn G D t ≤ 2

theorem Patch.ds (p : Patch G K T Q D j) : D ⊆ Q :=
  fun _ h => p.eq ▸ mem_insert_of_mem h

theorem Patch.jq (p : Patch G K T Q D j) : j ∈ Q := p.eq ▸ mem_insert_self ..

theorem Patch.six (p : Patch G K T Q D j) : D.card = 6 := by
  have h := p.q.card_eq
  rw [← p.eq,card_insert_of_notMem p.out] at h
  omega

theorem Patch.only (p : Patch G K T Q D j) (m : Minimum G)
    (id : i ∈ D) (tk : t ∈ T) (ti : G.Adj t i) (wkt : w ∈ K ∪ T) (wi : G.Adj w i) : t = w :=
  card_le_one.mp (p.u.narrow m (p.sub (p.ds id)))
    _ (mem_anchors.mpr ⟨mem_union_right _ tk,ti.symm⟩) _ (mem_anchors.mpr ⟨wkt,wi.symm⟩)

theorem Patch.root (p : Patch G K T Q D j) (m : Minimum G) :
    ∃ k ∈ K, ∀ v ∈ Q, ¬ G.Adj k v := by
  have lt : (anchors G K j).card < K.card := by
    rw [p.u.core.card_eq]
    exact lt_of_le_of_lt ((degIn_mono subset_union_left j).trans (p.u.narrow m (p.sub p.jq)))
      (by decide)
  obtain ⟨k,kk,kj⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨k,kk,?_⟩
  intro v vq e
  rw [← p.eq] at vq
  rcases mem_insert.mp vq with eq|vd
  · subst v; exact kj (mem_anchors.mpr ⟨kk,e.symm⟩)
  obtain ⟨t,tt,tv⟩ := p.hit _ vd
  have eq := p.only m vd tt tv (mem_union_left _ kk) e
  exact disjoint_left.mp p.u.dis kk (eq ▸ tt)

theorem Patch.shrink (p : Patch G K T Q D j) (m : Minimum G) (kk : k ∈ K) :
    ∃ g, Good G g (ext K T) ∧ ∃ a ∈ range 8, a ∉ D.image g ∧ a ∉ seen G g (ext K T) k := by
  classical
  let R := ext K T
  have off : k ∉ R := fun h => (mem_sdiff.mp h).2 (mem_union_left _ kk)
  have kd : k ∉ D := fun h => off (p.sub (p.ds h))
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∨ (x = k ∧ y ∈ D) ∨ (y = k ∧ x ∈ D)
    symm := ⟨fun x y h => h.imp (fun e => e.symm) Or.symm⟩
    loopless := ⟨fun x h => by
      rcases h with e|⟨rfl,t⟩|⟨rfl,t⟩
      · exact e.ne rfl
      · contradiction
      · contradiction⟩ }
  have kn : ∀ v ∈ R, v ≠ k := fun v h e => off (e ▸ h)
  have col : ColOn H (insert k R) 8 := by
    refine m.childMinimal.colOn_of_le H (fun _ _ h => .inl h) ?_ ?_ ?_
    · obtain ⟨s,st⟩ := card_pos.mp (show 0 < T.card by rw [p.u.three]; decide)
      intro eq
      have h : s ∈ insert k R := by rw [eq]; simp
      rcases mem_insert.mp h with rfl|r
      · exact disjoint_left.mp p.u.dis kk st
      exact (mem_sdiff.mp r).2 (mem_union_right _ st)
    · intro v hv
      rcases mem_insert.mp hv with h|vr
      · subst v
        have sub : anchors H (insert k R) k ⊆ anchors G R k ∪ D := by
          intro y hy
          obtain ⟨r,e⟩ := mem_anchors.mp hy
          have yr := (mem_insert.mp r).resolve_left e.ne.symm
          rcases e with e|h|h
          · exact mem_union_left _ (mem_anchors.mpr ⟨yr,e⟩)
          · exact mem_union_right _ h.2
          exact (kd h.2).elim
        exact (card_le_card sub).trans ((card_union_le ..).trans
          ((Nat.add_le_add (p.u.two m kk) p.six.le).trans (by decide)))
      have sub : anchors H (insert k R) v ⊆ insert k (anchors G R v) := by
        intro y hy
        obtain ⟨r,e⟩ := mem_anchors.mp hy
        by_cases yk : y = k
        · exact mem_insert.mpr (.inl yk)
        exact mem_insert_of_mem (mem_anchors.mpr ⟨(mem_insert.mp r).resolve_left yk,
          Or.resolve_right e fun h => h.elim (fun l => kn _ vr l.1) (fun l => yk l.1)⟩)
      by_cases vd : v ∈ D
      · obtain ⟨t,tt,tv⟩ := p.hit _ vd
        have pos : 0 < degIn G (K ∪ T) v := degIn_pos_iff.mpr
          ⟨t,mem_union_right _ tt,tv.symm⟩
        have cap : degIn G R v + degIn G (K ∪ T) v ≤ 9 := deg_compl m.childMinimal _ _
        exact (card_le_card sub).trans ((card_insert_le ..).trans (by unfold degIn at cap pos; omega))
      have sub' : anchors H (insert k R) v ⊆ anchors G (insert k R) v := by
        intro y hy
        obtain ⟨r,e⟩ := mem_anchors.mp hy
        exact mem_anchors.mpr ⟨r,Or.resolve_right e fun h =>
          h.elim (fun l => kn _ vr l.1) (fun l => vd l.2)⟩
      exact (card_le_card sub').trans ((degIn_le_degree _ _).trans (m.degree_le _))
    intro W sub wc
    have inside {x y : V} (hx : x ∈ W) (hy : y ∈ W) (nx : x ≠ k) (ny : y ≠ k)
        (ne : x ≠ y) : G.Adj x y :=
      Or.resolve_right (wc.isClique hx hy ne) fun h =>
        h.elim (fun l => nx l.1) (fun l => ny l.1)
    by_cases ks : k ∈ W
    · have e : G.IsNClique 8 (W.erase k) := by
        refine ⟨?_,by rw [card_erase_of_mem ks,wc.card_eq]⟩
        intro x hx y hy
        exact inside (mem_erase.mp hx).2 (mem_erase.mp hy).2 (mem_erase.mp hx).1 (mem_erase.mp hy).1
      have one := m.childMinimal.degIn_eight_le_one _ e k (notMem_erase k W)
      have s : W.erase k ⊆ anchors G (W.erase k) k ∪ D := by
        intro v hv
        obtain ⟨n,l⟩ := mem_erase.mp hv
        rcases wc.isClique ks l n.symm with a|h|h
        · exact mem_union_left _ (mem_anchors.mpr ⟨hv,a⟩)
        · exact mem_union_right _ h.2
        exact (n h.1).elim
      have := (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add one p.six.le))
      rw [e.card_eq] at this
      contradiction
    exact m.cliqueFree W ⟨fun _ hx _ hy => inside hx hy (fun e => ks (e ▸ hx)) (fun e => ks (e ▸ hy)),
      wc.card_eq⟩
  obtain ⟨g,b,h⟩ := col
  have kr : k ∈ insert k R := mem_insert_self ..
  refine ⟨g,⟨fun _ i => b _ (mem_insert_of_mem i),fun _ i _ l e =>
    h _ (mem_insert_of_mem i) _ (mem_insert_of_mem l) (.inl e)⟩,g k,mem_range.mpr (b _ kr),?_,?_⟩
  · intro i
    obtain ⟨v,hv,eq⟩ := mem_image.mp i
    exact h _ (mem_insert_of_mem (p.sub (p.ds hv))) _ kr (.inr (.inr ⟨rfl,hv⟩)) eq
  intro i
  obtain ⟨v,hv,e,eq⟩ := mem_seen.mp i
  exact h _ (mem_insert_of_mem hv) _ kr (.inl e.symm) eq

theorem Patch.fixed (p : Patch G K T Q D j) (m : Minimum G) (kk : k ∈ K)
    (off : ∀ v ∈ Q, ¬ G.Adj k v) (gc : Good G c (ext K T)) (gd : Good G d (ext K T))
    (out : ∀ v ∈ ext K T, v ∉ Q → d v = c v)
    (id : i ∈ D) (tt : t ∈ T) (ti : G.Adj t i)
    (stay : ∀ v ∈ anchors G (ext K T) t, v ≠ i → d v = c v)
    (cond : c i ∈ seen G c (ext K T) k ∨
      ∀ w ∈ T, w ≠ t → ∀ v ∈ anchors G (ext K T) w, d v = c v) :
    d i = c i := by
  have key : c i ∈ seen G d (ext K T) t := by
    obtain ⟨B,_,core,tips,all⟩ := p.u.rows m gd
    have extra (ci : c i ∈ seen G c (ext K T) k) : c i ∈ seen G d (ext K T) t := by
      apply tips _ tt
      rw [← core k kk]
      obtain ⟨v,vr,e,h⟩ := mem_seen.mp ci
      exact mem_seen.mpr ⟨v,vr,e,(out v vr (fun vq => off _ vq e)).trans h⟩
    rcases cond with h|h
    · exact extra h
    obtain ⟨w,wt,wc⟩ := all (c i) (mem_range.mpr (gc.1 _ (p.sub (p.ds id))))
    by_cases e : w = t
    · exact e ▸ wc
    have wc' : c i ∈ seen G c (ext K T) w := by
      change c i ∈ (anchors G (ext K T) w).image d at wc
      rwa [image_congr (h w wt e)] at wc
    exact extra ((p.u.overlap m gc wt tt e kk).2 (mem_inter.mpr ⟨wc',
      mem_seen.mpr ⟨i,p.sub (p.ds id),ti,rfl⟩⟩))
  obtain ⟨v,hv,e⟩ := mem_image.mp key
  by_cases vi : v = i
  · subst v; exact e
  exact (vi (p.u.full m gc tt hv (mem_anchors.mpr ⟨p.sub (p.ds id),ti⟩)
    ((stay _ hv vi).symm.trans e))).elim

theorem Patch.swap (p : Patch G K T Q D j)
    (gc : Good G c (ext K T)) (iq : i ∈ Q) (wq : w ∈ Q)
    (ai : c w ∉ seen G c (ext K T \ Q) i) (aw : c i ∉ seen G c (ext K T \ Q) w) :
    ∃ d, Good G d (ext K T) ∧ d i = c w ∧
      ∀ v ∈ ext K T, v ≠ i → v ≠ w → d v = c v := by
  let f := Equiv.swap i w
  have fq (x) (h : x ∈ Q) : f x ∈ Q := by
    simp only [f,Equiv.swap_apply_def]
    split_ifs <;> assumption
  have non (x) (h : x ∉ Q) : f x = x :=
    Equiv.swap_apply_of_ne_of_ne (fun e => h (e.symm ▸ iq)) (fun e => h (e.symm ▸ wq))
  have fr (x) (h : x ∈ ext K T) : f x ∈ ext K T := by
    by_cases xq : x ∈ Q
    · exact p.sub (fq _ xq)
    rwa [non _ xq]
  have cross (x) (xr : x ∈ ext K T) (y) (yr : y ∈ ext K T) (n : y ∉ Q)
      (e : G.Adj x y) : c (f x) ≠ c (f y) := by
    rw [non _ n]
    by_cases xi : x = i
    · subst x
      rw [show f i = w from Equiv.swap_apply_left ..]
      exact fun eq => ai (mem_seen.mpr ⟨y,mem_sdiff.mpr ⟨yr,n⟩,e,eq.symm⟩)
    by_cases xw : x = w
    · subst x
      rw [show f w = i from Equiv.swap_apply_right ..]
      exact fun eq => aw (mem_seen.mpr ⟨y,mem_sdiff.mpr ⟨yr,n⟩,e,eq.symm⟩)
    rw [show f x = x from Equiv.swap_apply_of_ne_of_ne xi xw]
    exact gc.2 _ xr _ yr e
  refine ⟨fun v => c (f v),⟨fun _ h => gc.1 _ (fr _ h),?_⟩,congrArg c (Equiv.swap_apply_left ..),
    fun _ _ vi vw => congrArg c (Equiv.swap_apply_of_ne_of_ne vi vw)⟩
  intro x xr y yr e
  by_cases yn : y ∈ Q
  · by_cases xn : x ∈ Q
    · exact gc.2 _ (fr _ xr) _ (fr _ yr)
        (p.q.isClique (fq _ xn) (fq _ yn) (fun s => e.ne (f.injective s)))
    exact (cross y yr x xr xn e.symm).symm
  exact cross x xr y yr yn e

theorem Patch.ban (p : Patch G K T Q D j) (m : Minimum G) (kk : k ∈ K)
    (off : ∀ v ∈ Q, ¬ G.Adj k v) (gc : Good G c (ext K T)) (id : i ∈ D)
    (aa : a ∈ range 8) (aq : a ∉ Q.image c) : a ∈ seen G c (ext K T \ Q) i := by
  obtain ⟨t,tt,ti⟩ := p.hit _ id
  have iq := p.ds id
  have ir := p.sub iq
  by_contra no
  let d := Function.update c i a
  have gd : Good G d (ext K T) := by
    have h := extend_one (gc.mono (erase_subset i _)) (notMem_erase i _) (mem_range.mp aa) (by
      intro h
      obtain ⟨w,wr,e,wa⟩ := mem_seen.mp h
      exact no (mem_seen.mpr ⟨w,mem_sdiff.mpr ⟨(mem_erase.mp wr).2,fun wq =>
        aq (mem_image.mpr ⟨w,wq,wa⟩)⟩,e,wa⟩))
    rwa [insert_erase ir] at h
  have eq := p.fixed m kk off gc gd
    (fun v _ vn => Function.update_of_ne (show v ≠ i from fun e => vn (e.symm ▸ iq)) ..)
    id tt ti (fun _ _ h => Function.update_of_ne h ..)
    (.inr (fun w wt ne v hv => Function.update_of_ne (show v ≠ i from fun e =>
      ne (p.only m id tt ti (mem_union_right _ wt) (e ▸ (mem_anchors.mp hv).2)).symm) ..))
  exact aq (mem_image.mpr ⟨i,iq,eq.symm.trans (Function.update_self ..)⟩)

theorem Patch.switch (p : Patch G K T Q D j) (m : Minimum G) (kk : k ∈ K)
    (off : ∀ v ∈ Q, ¬ G.Adj k v) (gc : Good G c (ext K T)) (id : i ∈ D)
    (wq : w ∈ Q) (tt : t ∈ T) (ti : G.Adj t i) (tw : ¬ G.Adj t w)
    (aw : c i ∉ seen G c (ext K T \ Q) w)
    (cond : c i ∈ seen G c (ext K T) k ∨ w = j) :
    c w ∈ seen G c (ext K T \ Q) i := by
  by_contra ai
  obtain ⟨d,gd,di,h⟩ := p.swap gc (p.ds id) wq ai aw
  have eq := p.fixed m kk off gc gd (fun v vr n =>
    h v vr (fun e => n (e.symm ▸ p.ds id)) (fun e => n (e.symm ▸ wq))) id tt ti
    (fun v hv vi => h _ (mem_anchors.mp hv).1 vi (fun e => tw (e ▸ (mem_anchors.mp hv).2)))
    (cond.imp_right (by
      rintro rfl s st ne v hv
      obtain ⟨vr,sv⟩ := mem_anchors.mp hv
      exact h _ vr (fun e => ne (p.only m id tt ti (mem_union_right _ st) (e ▸ sv)).symm)
        (fun e => p.miss s st (e ▸ sv))))
  exact gc.2 _ (p.sub wq) _ (p.sub (p.ds id))
    (p.q.isClique wq (p.ds id) (fun e => tw (e.symm ▸ ti))) (di.symm.trans eq)

theorem Patch.impossible (p : Patch G K T Q D j) (m : Minimum G) : False := by
  classical
  obtain ⟨k,kk,off⟩ := p.root m
  obtain ⟨g,gc,a,ar,ad,an⟩ := p.shrink m kk
  have inj : Set.InjOn g (Q : Set V) := fun v hv w hw e => by_contra fun n =>
    gc.2 _ (p.sub hv) _ (p.sub hw) (p.q.isClique hv hw n) e
  obtain ⟨B,n,core,_⟩ := p.u.rows m gc
  have br : B ⊆ range 8 := by
    rw [← core k kk]
    intro c hc
    obtain ⟨v,vr,_,rfl⟩ := mem_seen.mp hc
    exact mem_range.mpr (gc.1 _ vr)
  obtain ⟨i,id,ib⟩ : ∃ i ∈ D, g i ∈ seen G g (ext K T) k := by
    by_contra! all
    have sub : insert a (D.image g) ⊆ range 8 \ B := by
      rw [← core k kk]
      refine insert_subset (mem_sdiff.mpr ⟨ar,an⟩) ?_
      intro c hc
      obtain ⟨v,vd,rfl⟩ := mem_image.mp hc
      exact mem_sdiff.mpr ⟨mem_range.mpr (gc.1 _ (p.sub (p.ds vd))),all v vd⟩
    have l := card_le_card sub
    rw [card_insert_of_notMem ad,card_image_of_injOn (inj.mono (show (D : Set V) ⊆ Q from p.ds)),
      p.six,card_sdiff_of_subset br,n,card_range] at l
    contradiction
  obtain ⟨t,tt,ti⟩ := p.hit _ id
  let R := ext K T \ Q
  let L := seen G g R
  have bound (v) (vd : v ∈ D) : (L v).card ≤ 2 := by
    obtain ⟨s,st,sv⟩ := p.hit _ vd
    have d : s ∉ Q := fun sq => (mem_sdiff.mp (p.sub sq)).2 (mem_union_right _ st)
    have l : insert s (anchors G R v) ⊆ anchors G (univ \ Q) v := by
      refine insert_subset (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,d⟩,sv.symm⟩)
        (filter_subset_filter _ ?_)
      exact fun _ h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
    have no : s ∉ anchors G R v := fun h =>
      (mem_sdiff.mp (mem_sdiff.mp (mem_anchors.mp h).1).1).2 (mem_union_right _ st)
    have z := card_le_card l
    rw [card_insert_of_notMem no] at z
    have := outer p.q (p.ds vd)
    have := m.degree_le v
    unfold degIn at *
    exact card_image_le.trans (by omega)
  obtain ⟨d,dr,dn⟩ := exists_mem_notMem_of_card_lt_card
    (show (Q.image g).card < (range 8).card by
      rw [card_image_of_injOn inj,p.q.card_eq,card_range]; decide)
  have ban (v) (vd : v ∈ D) : d ∈ L v := p.ban m kk off gc vd dr dn
  let U := D.filter (fun w => g w ∉ L j)
  have us : U ⊆ D := filter_subset ..
  have many : 3 ≤ U.card := by
    have b : (L j).card ≤ 3 := by
      have s : R ⊆ univ \ Q := fun _ h => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
      have := outer p.q p.jq
      have := m.degree_le j
      exact (card_seen_le ..).trans ((degIn_mono s _).trans (by omega))
    have l := card_le_card_of_injOn (s := D \ U) (t := L j) g (fun w hw =>
      by_contra fun n => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,n⟩))
      (inj.mono (show ((D \ U : Finset V) : Set V) ⊆ Q from sdiff_subset.trans p.ds))
    rw [card_sdiff_of_subset us,p.six] at l
    omega
  have see (w) (wu : w ∈ U) : g j ∈ L w := by
    obtain ⟨s,st,sw⟩ := p.hit w (us wu)
    exact p.switch m kk off gc (us wu) p.jq st sw (p.miss s st) (mem_filter.mp wu).2 (.inr rfl)
  have one (w) (wd : w ∈ D) : ((L w).erase d).card ≤ 1 := by
    rw [card_erase_of_mem (ban w wd)]
    have := bound w wd
    omega
  have away (v) (vq : v ∈ Q) : g v ≠ d :=
    fun e => dn (mem_image.mpr ⟨v,vq,e⟩)
  have no (v) (vd : v ∈ D) (w) (wu : w ∈ U) : g v ∉ L w := fun e => p.out
    ((inj (p.ds vd) p.jq (card_le_one.mp (one _ (us wu)) _ (mem_erase.mpr ⟨away v (p.ds vd),e⟩)
      _ (mem_erase.mpr ⟨away _ p.jq,see _ wu⟩))) ▸ vd)
  let E := anchors G D t
  have forced (w) (hw : w ∈ U \ E) : g w ∈ (L i).erase d := by
    obtain ⟨wu,we⟩ := mem_sdiff.mp hw
    have wd := us wu
    exact mem_erase.mpr ⟨away _ (p.ds wd),p.switch m kk off gc id (p.ds wd) tt ti
      (fun tw => we (mem_anchors.mpr ⟨wd,tw⟩)) (no _ id w wu) (.inl ib)⟩
  have card := (card_le_card_of_injOn g forced
    (inj.mono (show ((U \ E : Finset V) : Set V) ⊆ Q from sdiff_subset.trans (us.trans p.ds)))).trans
    (one i id)
  have a := card_sdiff_add_card_inter U E
  have b : E.card ≤ 2 := p.bound t tt
  have e := eq_of_subset_of_card_le (show U ∩ E ⊆ E from inter_subset_right) (by omega)
  have iu : i ∈ U := (mem_inter.mp (show i ∈ U ∩ E by rw [e]; exact mem_anchors.mpr ⟨id,ti⟩)).1
  obtain ⟨w,wu,we⟩ := exists_mem_notMem_of_card_lt_card (show E.card < U.card by omega)
  exact no w (us wu) i iu (mem_erase.mp (forced w (mem_sdiff.mpr ⟨wu,we⟩))).2

end V5.C.Crown

end
