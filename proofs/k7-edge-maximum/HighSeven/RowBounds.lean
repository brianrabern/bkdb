import HighSeven.Crown

/-! ## Exchange.C.Mantle -/

section
namespace V5.C.Mantle

open Finset BK9 BK9.Reverse BK9.F BK9.MuleLists BK9.MuleLemmas Fan

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {K T Q R : Finset V} {c d : V → ℕ} {k i j w v t : V} {a : ℕ}

structure Band (G : SimpleGraph V) [DecidableRel G.Adj] (K T Q : Finset V) : Prop where
  u : Join G K T
  q : G.IsNClique 7 Q
  sub : Q ⊆ ext K T
  pure : BK9.F.Pure G Q
  hit : ∀ i ∈ Q, ∃ t ∈ T, G.Adj t i

theorem Band.only (p : Band G K T Q) (m : Minimum G)
    (id : i ∈ Q) (tk : t ∈ T) (ti : G.Adj t i) (wkt : w ∈ K ∪ T) (wi : G.Adj w i) : t = w :=
  card_le_one.mp (p.u.narrow m (p.sub (id)))
    _ (mem_anchors.mpr ⟨mem_union_right _ tk,ti.symm⟩) _ (mem_anchors.mpr ⟨wkt,wi.symm⟩)

theorem Band.off (p : Band G K T Q) (m : Minimum G) (kk : k ∈ K) :
    ∀ v ∈ Q, ¬ G.Adj k v := by
  intro v vq e
  obtain ⟨t,tt,tv⟩ := p.hit _ vq
  have eq := p.only m vq tt tv (mem_union_left _ kk) e
  exact disjoint_left.mp p.u.dis kk (eq ▸ tt)

theorem Band.shrink (p : Band G K T Q) (m : Minimum G) (kk : k ∈ K) :
    ∃ g, Good G g (ext K T) ∧ ∃ a ∈ range 8, a ∉ Q.image g ∧ a ∉ seen G g (ext K T) k := by
  classical
  let R := ext K T
  have off : k ∉ R := fun h => (mem_sdiff.mp h).2 (mem_union_left _ kk)
  have kd : k ∉ Q := fun h => off (p.sub (h))
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∨ (x = k ∧ y ∈ Q) ∨ (y = k ∧ x ∈ Q)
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
        have sub : anchors H (insert k R) k ⊆ anchors G R k ∪ Q := by
          intro y hy
          obtain ⟨r,e⟩ := mem_anchors.mp hy
          have yr := (mem_insert.mp r).resolve_left e.ne.symm
          rcases e with e|h|h
          · exact mem_union_left _ (mem_anchors.mpr ⟨yr,e⟩)
          · exact mem_union_right _ h.2
          exact (kd h.2).elim
        exact (card_le_card sub).trans ((card_union_le ..).trans
          ((Nat.add_le_add (p.u.two m kk) p.q.card_eq.le).trans (by decide)))
      have sub : anchors H (insert k R) v ⊆ insert k (anchors G R v) := by
        intro y hy
        obtain ⟨r,e⟩ := mem_anchors.mp hy
        by_cases yk : y = k
        · exact mem_insert.mpr (.inl yk)
        exact mem_insert_of_mem (mem_anchors.mpr ⟨(mem_insert.mp r).resolve_left yk,
          Or.resolve_right e fun h => h.elim (fun l => kn _ vr l.1) (fun l => yk l.1)⟩)
      by_cases vd : v ∈ Q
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
      have s : W.erase k ⊆ anchors G (W.erase k) k ∪ Q := by
        intro v hv
        obtain ⟨n,l⟩ := mem_erase.mp hv
        rcases wc.isClique ks l n.symm with a|h|h
        · exact mem_union_left _ (mem_anchors.mpr ⟨hv,a⟩)
        · exact mem_union_right _ h.2
        exact (n h.1).elim
      obtain ⟨x,xw,xq⟩ := exists_mem_notMem_of_card_lt_card (show Q.card < (W.erase k).card by
        rw [p.q.card_eq,e.card_eq]; decide)
      have inc : (W.erase k).erase x ⊆ Q := by
        intro v hv
        obtain ⟨n,l⟩ := mem_erase.mp hv
        exact (mem_union.mp (s l)).resolve_left (fun h =>
          n (card_le_one.mp one _ h _ ((mem_union.mp (s xw)).resolve_right xq)))
      have h := le_degIn_of_subset (G := G) (v := x) inc fun v hv =>
        e.isClique xw (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
      rw [card_erase_of_mem xw,e.card_eq] at h
      exact absurd (h.trans (p.pure _ xq)) (by decide)
    exact m.cliqueFree W ⟨fun _ hx _ hy => inside hx hy (fun e => ks (e ▸ hx)) (fun e => ks (e ▸ hy)),
      wc.card_eq⟩
  obtain ⟨g,b,h⟩ := col
  have kr : k ∈ insert k R := mem_insert_self ..
  refine ⟨g,⟨fun _ i => b _ (mem_insert_of_mem i),fun _ i _ l e =>
    h _ (mem_insert_of_mem i) _ (mem_insert_of_mem l) (.inl e)⟩,g k,mem_range.mpr (b _ kr),?_,?_⟩
  · intro i
    obtain ⟨v,hv,eq⟩ := mem_image.mp i
    exact h _ (mem_insert_of_mem (p.sub (hv))) _ kr (.inr (.inr ⟨rfl,hv⟩)) eq
  intro i
  obtain ⟨v,hv,e,eq⟩ := mem_seen.mp i
  exact h _ (mem_insert_of_mem hv) _ kr (.inl e.symm) eq

theorem Band.fixed (p : Band G K T Q) (m : Minimum G) (kk : k ∈ K)
    (off : ∀ v ∈ Q, ¬ G.Adj k v) (gc : Good G c (ext K T)) (gd : Good G d (ext K T))
    (out : ∀ v ∈ ext K T, v ∉ Q → d v = c v)
    (id : i ∈ Q) (tt : t ∈ T) (ti : G.Adj t i)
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
    obtain ⟨w,wt,wc⟩ := all (c i) (mem_range.mpr (gc.1 _ (p.sub (id))))
    by_cases e : w = t
    · exact e ▸ wc
    have wc' : c i ∈ seen G c (ext K T) w := by
      change c i ∈ (anchors G (ext K T) w).image d at wc
      rwa [image_congr (h w wt e)] at wc
    exact extra ((p.u.overlap m gc wt tt e kk).2 (mem_inter.mpr ⟨wc',
      mem_seen.mpr ⟨i,p.sub (id),ti,rfl⟩⟩))
  obtain ⟨v,hv,e⟩ := mem_image.mp key
  by_cases vi : v = i
  · subst v; exact e
  exact (vi (p.u.full m gc tt hv (mem_anchors.mpr ⟨p.sub (id),ti⟩)
    ((stay _ hv vi).symm.trans e))).elim

theorem Band.swap (p : Band G K T Q)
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

theorem Band.ban (p : Band G K T Q) (m : Minimum G) (kk : k ∈ K)
    (off : ∀ v ∈ Q, ¬ G.Adj k v) (gc : Good G c (ext K T)) (id : i ∈ Q)
    (aa : a ∈ range 8) (aq : a ∉ Q.image c) : a ∈ seen G c (ext K T \ Q) i := by
  obtain ⟨t,tt,ti⟩ := p.hit _ id
  have iq := id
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

theorem Band.switch (p : Band G K T Q) (m : Minimum G) (kk : k ∈ K)
    (off : ∀ v ∈ Q, ¬ G.Adj k v) (gc : Good G c (ext K T)) (id : i ∈ Q)
    (wq : w ∈ Q) (tt : t ∈ T) (ti : G.Adj t i) (tw : ¬ G.Adj t w)
    (aw : c i ∉ seen G c (ext K T \ Q) w)
    (cond : c i ∈ seen G c (ext K T) k) :
    c w ∈ seen G c (ext K T \ Q) i := by
  by_contra ai
  obtain ⟨d,gd,di,h⟩ := p.swap gc id wq ai aw
  have eq := p.fixed m kk off gc gd (fun v vr n =>
    h v vr (fun e => n (e.symm ▸ id)) (fun e => n (e.symm ▸ wq))) id tt ti
    (fun v hv vi => h _ (mem_anchors.mp hv).1 vi (fun e => tw (e ▸ (mem_anchors.mp hv).2)))
    (.inl cond)
  exact gc.2 _ (p.sub wq) _ (p.sub id)
    (p.q.isClique wq id (fun e => tw (e.symm ▸ ti))) (di.symm.trans eq)

theorem Band.impossible (p : Band G K T Q) (m : Minimum G) : False := by
  classical
  obtain ⟨k,kk⟩ := card_pos.mp (show 0 < K.card by rw [p.u.core.card_eq]; decide)
  have off := p.off m kk
  obtain ⟨g,gc,d,dr,dn,dk⟩ := p.shrink m kk
  have inj : Set.InjOn g (Q : Set V) := fun v hv w hw e => by_contra fun n =>
    gc.2 _ (p.sub hv) _ (p.sub hw) (p.q.isClique hv hw n) e
  have all : insert d (Q.image g) = range 8 := eq_of_subset_of_card_le
    (insert_subset dr (fun _ h => by
      obtain ⟨v,vq,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (gc.1 _ (p.sub vq)))) (by
        rw [card_insert_of_notMem dn,card_image_of_injOn inj,p.q.card_eq,card_range])
  let R := ext K T \ Q
  let L := seen G g R
  have bound (v) (vd : v ∈ Q) : (L v).card ≤ 2 := by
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
    have := outer p.q (vd)
    have := m.degree_le v
    unfold degIn at *
    exact card_image_le.trans (by omega)
  have ban (v) (vq : v ∈ Q) : d ∈ L v := p.ban m kk off gc vq dr dn
  have one (v) (vq : v ∈ Q) : ((L v).erase d).card ≤ 1 := by
    rw [card_erase_of_mem (ban v vq)]
    have := bound _ vq
    omega
  have away (v) (vq : v ∈ Q) : g v ≠ d :=
    fun e => dn (mem_image.mpr ⟨v,vq,e⟩)
  have unique (v) (vq : v ∈ Q) (i) (iq : i ∈ Q) (w) (wq : w ∈ Q)
      (hi : g i ∈ L v) (hw : g w ∈ L v) : i = w :=
    inj iq wq (card_le_one.mp (one _ vq) _ (mem_erase.mpr ⟨away _ iq,hi⟩)
      _ (mem_erase.mpr ⟨away _ wq,hw⟩))
  have force (i) (iq : i ∈ Q) (ib : g i ∈ seen G g (ext K T) k) (t) (tt : t ∈ T) (ti : G.Adj t i)
      (w) (wq : w ∈ Q) (tw : ¬ G.Adj t w) : g i ∈ L w := by
    by_contra no
    have wi := p.switch m kk off gc iq wq tt ti tw no ib
    let U := (Q \ anchors G Q t).erase w
    have big : 3 ≤ U.card := by
      have h : (anchors G Q t).card ≤ 3 := p.pure t
        (fun tq => (mem_sdiff.mp (p.sub tq)).2 (mem_union_right _ tt))
      have := le_card_sdiff (anchors G Q t) Q
      have wn : w ∈ Q \ anchors G Q t :=
        mem_sdiff.mpr ⟨wq,fun h => tw (mem_anchors.mp h).2⟩
      unfold U
      rw [card_erase_of_mem wn]
      rw [p.q.card_eq] at this
      omega
    obtain ⟨u,hu,wu⟩ : ∃ u ∈ U, g u ∉ L w := by
      by_contra! neg
      have sub : U ⊆ Q := (erase_subset ..).trans sdiff_subset
      have l := card_le_card_of_injOn (s := U) (t := (L w).erase d) g
        (fun u hu => mem_erase.mpr ⟨away _ (sub hu),neg u hu⟩)
        (inj.mono (show (U : Set V) ⊆ Q from sub))
      have := one w wq
      omega
    obtain ⟨uw,h⟩ := mem_erase.mp hu
    obtain ⟨uq,ut⟩ := mem_sdiff.mp h
    have tu : ¬ G.Adj t u := fun e => ut (mem_anchors.mpr ⟨uq,e⟩)
    have iu : g u ∉ L i := fun h => uw (unique i iq u uq w wq h wi)
    have ui : g i ∈ L u := by_contra fun h => iu (p.switch m kk off gc iq uq tt ti tu h ib)
    have iw : i ≠ w := fun e => tw (e ▸ ti)
    have uw' : g w ∉ L u := fun h => iw (unique u uq i iq w wq ui h)
    obtain ⟨f,gf,fw,hf⟩ := p.swap gc wq uq wu uw'
    have fi := hf i (p.sub iq) iw (fun e => tu (e ▸ ti))
    have same (v) (vr : v ∈ ext K T) (vn : v ∉ Q) : f v = g v :=
      hf v vr (fun e => vn (e.symm ▸ wq)) (fun e => vn (e.symm ▸ uq))
    have eq (v) : seen G f R v = L v := image_congr (by
      intro z hz
      obtain ⟨zr,n⟩ := mem_sdiff.mp (mem_anchors.mp hz).1
      exact same z zr n)
    have fk : f i ∈ seen G f (ext K T) k := by
      obtain ⟨z,zr,e,h⟩ := mem_seen.mp ib
      exact mem_seen.mpr ⟨z,zr,e,(same z zr (fun zq => off _ zq e)).trans (h.trans fi.symm)⟩
    have res := p.switch m kk off gf iq wq tt ti tw (by rw [fi,eq]; exact no) fk
    rw [fw,eq] at res
    contradiction
  obtain ⟨B,n,core,_⟩ := p.u.rows m gc
  have repr (b) (hb : b ∈ B) : ∃ i ∈ Q, g i = b := by
    rw [← core k kk] at hb
    have h : b ∈ range 8 := by
      obtain ⟨v,vr,_,rfl⟩ := mem_seen.mp hb
      exact mem_range.mpr (gc.1 _ vr)
    rw [← all] at h
    exact mem_image.mp ((mem_insert.mp h).resolve_left (fun e => dk (e ▸ hb)))
  obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp (show 1 < B.card by omega)
  obtain ⟨i,iq,rfl⟩ := repr a ha
  obtain ⟨j,jq,rfl⟩ := repr b hb
  obtain ⟨t,tt,ti⟩ := p.hit i iq
  obtain ⟨s,st,sj⟩ := p.hit j jq
  have small (v) (vt : v ∈ T) : (anchors G Q v).card ≤ 3 := p.pure v
    (fun vq => (mem_sdiff.mp (p.sub vq)).2 (mem_union_right _ vt))
  obtain ⟨w,wq,wn⟩ := exists_mem_notMem_of_card_lt_card
    (show (anchors G Q t ∪ anchors G Q s).card < Q.card by
      rw [p.q.card_eq]
      exact lt_of_le_of_lt ((card_union_le ..).trans (Nat.add_le_add (small _ tt) (small _ st))) (by decide))
  rw [← core k kk] at ha hb
  exact ne (congrArg g (unique w wq i iq j jq
    (force i iq ha t tt ti w wq (fun tw => wn (mem_union_left _ (mem_anchors.mpr ⟨wq,tw⟩))))
    (force j jq hb s st sj w wq (fun sw => wn (mem_union_right _ (mem_anchors.mpr ⟨wq,sw⟩))))))

end V5.C.Mantle

end

/-! ## Exchange.C.Orbit -/

section
namespace V5.C.Orbit

open Finset BK9 BK9.Reverse BK9.F BK9.MuleLists BK9.MuleLemmas
open V5.Questions V5.A.Seven V5.B.Palette V5.B.Pins V5.A.Triad V5.C.Fan

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q D T K : Finset V} {c f : V → ℕ} {H P : Finset ℕ} {a b r : ℕ} {i j x y : V}

structure Group (G : SimpleGraph V) [DecidableRel G.Adj] (Q D T : Finset V)
    (c : V → ℕ) (H : Finset ℕ) (a b : ℕ) (j : V) : Prop where
  good : Good G c (univ \ Q)
  jq : j ∈ Q
  jd : j ∉ D
  ds : D ⊆ Q
  dn : D.card = 6
  hs : H ⊆ range 8
  hn : H.card = 2
  ah : a ∈ H
  bh : b ∉ H
  tr : T ⊆ univ \ Q
  eq : ∀ x ∈ T, c x = b
  port : ∀ x ∈ T, Port G D x
  hit : ∀ i ∈ D, ∃ x ∈ T, G.Adj x i
  pin : ∀ P, Cut G Q c P → H ⊆ P → b ∉ P → ∀ f, Changes G Q c P j a f →
    ∃ t, t ∉ P ∧ ∀ x ∈ T, f x = t

def free (H : Finset ℕ) (b : ℕ) := range 8 \ insert b H

theorem Group.size (p : Group G Q D T c H a b j) : (free H b).card = 5 := by
  obtain ⟨i,id⟩ := card_pos.mp (show 0 < D.card by rw [p.dn]; decide)
  obtain ⟨x,xt,_⟩ := p.hit i id
  have br : b ∈ range 8 := p.eq x xt ▸ mem_range.mpr (p.good.1 x (p.tr xt))
  rw [free,card_sdiff_of_subset (insert_subset br p.hs),card_insert_of_notMem p.bh,p.hn,card_range]

theorem Group.cut (p : Group G Q D T c H a b j) (rf : r ∈ free H b) :
    Cut G Q c (insert r H) ∧ b ∉ insert r H := by
  obtain ⟨rr,rn⟩ := mem_sdiff.mp rf
  simp only [mem_insert,not_or] at rn
  exact ⟨⟨p.good,insert_subset rr p.hs,by rw [card_insert_of_notMem rn.2,p.hn]⟩,
    fun h => (mem_insert.mp h).elim (Ne.symm rn.1) p.bh⟩

theorem Group.saturated (p : Group G Q D T c H a b j) (xt : x ∈ T)
    (rr : r ∈ range 8) (rb : r ≠ b) (avoid : G.Adj j x → r ≠ a) :
    r ∈ seen G c (univ \ Q) x := by
  have t : ∃ P, Cut G Q c P ∧ H ⊆ P ∧ b ∉ P ∧ r ∈ P := by
    by_cases rh : r ∈ H
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (free H b).card by rw [p.size]; decide)
      exact ⟨_,(p.cut hv).1,subset_insert ..,(p.cut hv).2,mem_insert_of_mem rh⟩
    have rf : r ∈ free H b := mem_sdiff.mpr ⟨rr,fun h => (mem_insert.mp h).elim rb rh⟩
    exact ⟨_,(p.cut rf).1,subset_insert ..,(p.cut rf).2,mem_insert_self ..⟩
  obtain ⟨P,k,hp,bp,rp⟩ := t
  by_contra no
  let f := Function.update c x r
  have fx : f x = r := Function.update_self ..
  have old (v) (ne : v ≠ x) : f v = c v := Function.update_of_ne ne ..
  have only (v) (vb : v ∈ back Q c P) (h : f v ∈ P) : v = x :=
    by_contra fun ne => (mem_filter.mp vb).2 ((old v ne) ▸ h)
  have ch : Changes G Q c P j a f := by
    refine ⟨?_,?_,fun v hv i w hw l => (only v hv i).trans (only w hw l).symm,?_⟩
    · have g := extend_one (p.good.mono (erase_subset x _)) (notMem_erase x _) (mem_range.mp rr)
        (fun h => no (by
          obtain ⟨v,hv,e,d⟩ := mem_seen.mp h
          exact mem_seen.mpr ⟨v,(mem_erase.mp hv).2,e,d⟩))
      rwa [insert_erase (p.tr xt)] at g
    · intro v hv
      apply old
      rintro rfl
      exact bp (p.eq _ xt ▸ (mem_filter.mp hv).2)
    intro v hv e h
    have vx := only _ hv (h.symm ▸ hp p.ah)
    subst v
    exact avoid e (fx.symm.trans h)
  obtain ⟨t,tp,eq⟩ := p.pin _ k hp bp _ ch
  exact tp ((fx.symm.trans (eq x xt)) ▸ rp)

theorem Group.capacity (p : Group G Q D T c H a b j) (m : Minimum G) (xt : x ∈ T)
    (ps : P ⊆ range 8) (bp : b ∉ P) :
    P.card + degIn G (back Q c P) x + degIn G D x ≤ 9 := by
  have cap := deg_compl m.childMinimal Q x
  have part : front Q c P ∪ back Q c P = univ \ Q := by ext; simp [front,back]; tauto
  have dis : Disjoint (front Q c P) (back Q c P) :=
    disjoint_left.mpr fun _ h i => (mem_filter.mp i).2 (mem_filter.mp h).2
  rw [← part,degIn_union dis] at cap
  have exposed (z) (zp : z ∈ P) (n : G.Adj j x → z ≠ a) : z ∈ seen G c (front Q c P) x := by
    obtain ⟨v,vr,e,h⟩ := mem_seen.mp (p.saturated xt (ps zp) (fun eq => bp (eq ▸ zp)) n)
    exact mem_seen.mpr ⟨v,mem_filter.mpr ⟨vr,h.symm ▸ zp⟩,e,h⟩
  by_cases e : G.Adj j x
  · have sub : P ⊆ insert a (seen G c (front Q c P) x) := by
      intro z zp
      by_cases za : z = a
      · exact mem_insert.mpr (.inl za)
      exact mem_insert_of_mem (exposed z zp fun _ => za)
    have := (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right (card_seen_le ..) 1))
    have s : insert j (anchors G D x) ⊆ anchors G Q x :=
      insert_subset (mem_anchors.mpr ⟨p.jq,e.symm⟩) (filter_subset_filter _ p.ds)
    have h := card_le_card s
    rw [card_insert_of_notMem (fun z => p.jd (mem_anchors.mp z).1)] at h
    unfold degIn at *
    omega
  have := (card_le_card (show P ⊆ seen G c (front Q c P) x from
    fun z zp => exposed z zp (fun h => (e h).elim))).trans (card_seen_le ..)
  have := degIn_mono (G := G) p.ds x
  omega

theorem Group.five (p : Group G Q D T c H a b j) (xt : x ∈ T) :
    free H b ⊆ (anchors G (back Q c H) x).image c := by
  intro r rf
  obtain ⟨rr,rn⟩ := mem_sdiff.mp rf
  simp only [mem_insert,not_or] at rn
  obtain ⟨v,vr,e,h⟩ := mem_seen.mp (p.saturated xt rr rn.1 fun _ eq => rn.2 (eq.symm ▸ p.ah))
  exact mem_image.mpr ⟨v,mem_anchors.mpr ⟨mem_filter.mpr ⟨vr,h.symm ▸ rn.2⟩,e⟩,h⟩

theorem Group.bound (p : Group G Q D T c H a b j) (m : Minimum G) (xt : x ∈ T) :
    degIn G D x ≤ 2 := by
  have := (card_le_card (p.five xt)).trans card_image_le
  rw [p.size] at this
  have := p.capacity m xt p.hs p.bh
  rw [p.hn] at this
  unfold degIn at *
  omega

theorem Group.bond (p : Group G Q D T c H a b j) (m : Minimum G)
    (xt : x ∈ T) (yt : y ∈ T) (ne : x ≠ y) (rf : r ∈ free H b) :
    Bond G Q c (insert r H) x y := by
  have k := (p.cut rf).1
  let P := insert r H
  have bp : b ∉ P := (p.cut rf).2
  have ha : a ∈ P := mem_insert_of_mem p.ah
  have jq := p.jq
  have data (v) (vt : v ∈ T) :
      v ∈ back Q c P ∧ Port G Q v ∧ degIn G (back Q c P) v ≤ 5 := by
    obtain ⟨i,id,e⟩ := p.port _ vt
    have hi : 0 < degIn G D v := degIn_pos_iff.mpr ⟨i,id,e.symm⟩
    have cap := p.capacity (P := P) m vt k.sub bp
    have n : P.card = 3 := k.size
    exact ⟨mem_filter.mpr ⟨p.tr vt,by rw [p.eq _ vt]; exact bp⟩,⟨i,p.ds id,e⟩,by omega⟩
  obtain ⟨xl,px,dx⟩ := data x xt
  obtain ⟨yl,py,dy⟩ := data y yt
  have h : V5.B.Palette.Lock G Q c P j a x y := by
    intro f ch
    obtain ⟨t,tp,eq⟩ := p.pin P k (subset_insert ..) bp f ch
    rw [eq x xt,eq y yt]
    exact ⟨tp,tp,rfl⟩
  obtain ⟨un,sp,fc,lc⟩ := k.parts
  refine ⟨un,sp,fc,lc,xl,yl,ne,px,py,?_,dx,dy,?_⟩
  · intro d b r
    have ee : back Q c P \ front Q c P = back Q c P := sdiff_eq_self_of_disjoint sp.symm
    obtain ⟨g,q,_,o⟩ := k.glue c k.fit Subset.rfl (filter_subset ..)
      (fun _ _ => rfl) (fun _ i l => (disjoint_left.mp sp i l).elim)
      (fun _ i l => (disjoint_left.mp sp i l).elim) ha (d := d)
      (by rw [ee]; exact b) (by rw [ee]; exact r)
    rw [ee] at o
    exact o x xl y yl (h g q).2.2
  intro v u vx vy hi d b r
  obtain ⟨g,q,_,o⟩ := k.shift m jq ha u (.inl hi) b r
  exact o _ (mem_erase.mpr ⟨vx.symm,xl⟩) _ (mem_erase.mpr ⟨vy.symm,yl⟩) (h g q).2.2

theorem Group.equal (p : Group G Q D T c H a b j) (m : Minimum G)
    (no : ¬ ForcedPair G Q) : T.card = 3 ∧ ∀ x ∈ T, degIn G D x = 2 := by
  have le : T.card ≤ 3 := by
    by_contra! hi
    obtain ⟨S,s,n⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
    obtain ⟨x,y,z,w,xy,xz,xw,yz,yw,zw,e⟩ := card_eq_four.mp n
    rw [e,insert_subset_iff,insert_subset_iff,insert_subset_iff,singleton_subset_iff] at s
    obtain ⟨xt,yt,zt,wt⟩ := s
    obtain ⟨r,rf⟩ := card_pos.mp (show 0 < (free H b).card by rw [p.size]; decide)
    have k := (p.cut rf).1
    exact no (triad k k k (p.bond m xt yt xy rf) (p.bond m xt zt xz rf) (p.bond m xt wt xw rf)
      (by rw [union_self,union_self,k.size]; decide) yz yw zw
      ((p.eq _ yt).trans (p.eq _ xt).symm) ((p.eq _ zt).trans (p.eq _ xt).symm)
      ((p.eq _ wt).trans (p.eq _ xt).symm))
  have inc : D ⊆ T.biUnion (anchors G D) := by
    intro i id
    obtain ⟨x,xt,e⟩ := p.hit i id
    exact mem_biUnion.mpr ⟨x,xt,mem_anchors.mpr ⟨id,e⟩⟩
  have l := (card_le_card inc).trans card_biUnion_le
  rw [p.dn] at l
  have h (v) (vt : v ∈ T) : (anchors G D v).card ≤ 2 := p.bound m vt
  have u := sum_le_sum h
  simp only [sum_const,smul_eq_mul] at u
  refine ⟨by omega,?_⟩
  intro x xt
  apply le_antisymm (p.bound m xt)
  by_contra! bad
  have lt := sum_lt_sum h ⟨x,xt,bad⟩
  simp only [sum_const,smul_eq_mul] at lt
  omega

theorem Group.join (p : Group G Q D T c H a b j) (m : Minimum G)
    (no : ¬ ForcedPair G Q) : ∃ K ⊆ univ \ Q, Join G K T := by
  obtain ⟨n,all⟩ := p.equal m no
  obtain ⟨x,y,xt,yt,xy⟩ := one_lt_card_iff.mp (show 1 < T.card by omega)
  let K := anchors G (back Q c H) x
  have size : K.card = 5 := by
    have h := (card_le_card (p.five xt)).trans card_image_le
    rw [p.size] at h
    have d := p.capacity m xt p.hs p.bh
    rw [p.hn,all x xt] at d
    unfold K
    unfold degIn at *
    omega
  have sub : K ⊆ univ \ Q := (filter_subset ..).trans (filter_subset ..)
  have place (v w) (vk : v ∈ K) (wk : w ∈ K)
      (t) (tt : t ∈ T) (tx : x ≠ t) :
      ∃ A, G.IsNClique 4 A ∧ v ∈ A ∧ w ∈ A ∧ G.Adj t v := by
    obtain ⟨r,rf,rn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({c v,c w} : Finset ℕ).card < (free H b).card by
        rw [p.size]; have := card_insert_le (c v) {c w}; rw [card_singleton] at this; omega)
    have bond := p.bond m xt tt tx rf
    obtain ⟨A,k⟩ := bond.block no
    have s : A ⊆ K := by
      intro u hu
      obtain ⟨ur,up⟩ := mem_filter.mp (k.sub hu)
      exact mem_anchors.mpr ⟨mem_filter.mpr ⟨ur,fun h => up (mem_insert_of_mem h)⟩,k.left u hu⟩
    obtain ⟨u,uk,ur⟩ := mem_image.mp (p.five xt rf)
    have ua : u ∉ A := fun h => (mem_filter.mp (k.sub h)).2 (ur.symm ▸ mem_insert_self ..)
    have e : insert u A = K := eq_of_subset_of_card_le (insert_subset uk s) (by
      rw [card_insert_of_notMem ua,k.four.card_eq,size])
    have l : v ∈ A := (mem_insert.mp (show v ∈ insert u A by rwa [e])).resolve_left
      (fun z => rn (mem_insert.mpr (.inl (ur.symm.trans (congrArg c z.symm)))))
    have h : w ∈ A := (mem_insert.mp (show w ∈ insert u A by rwa [e])).resolve_left
      (fun z => rn (mem_insert_of_mem (mem_singleton.mpr (ur.symm.trans (congrArg c z.symm)))))
    exact ⟨_,k.four,l,h,k.right v l⟩
  refine ⟨K,sub,⟨?_,size⟩,n,?_,?_⟩
  · intro v vk w wk ne
    obtain ⟨A,k,h,l,_⟩ := place v w vk wk _ yt xy
    exact k.isClique h l ne
  · intro u ut v vt e
    exact p.good.2 u (p.tr ut) v (p.tr vt) e ((p.eq u ut).trans (p.eq v vt).symm)
  intro v vk t tt
  by_cases tx : x = t
  · subst t; exact (mem_anchors.mp vk).2.symm
  obtain ⟨_,_,_,_,e⟩ := place v v vk vk t tt tx
  exact e.symm

theorem Group.force (p : Group G Q D T c H a b j) (m : Minimum G) (q : G.IsNClique 7 Q)
    (s : BK9.F.Pure G Q) : ForcedPair G Q := by
  by_contra no
  obtain ⟨K,ks,u⟩ := p.join m no
  have sub : Q ⊆ ext K T := fun v vq => mem_sdiff.mpr ⟨mem_univ _,fun h =>
    (mem_sdiff.mp (union_subset ks p.tr h)).2 vq⟩
  have eq : insert j D = Q := eq_of_subset_of_card_le (insert_subset p.jq p.ds)
    (by rw [q.card_eq,card_insert_of_notMem p.jd,p.dn])
  by_cases h : ∃ t ∈ T, G.Adj t j
  · have hit (i) (iq : i ∈ Q) : ∃ x ∈ T, G.Adj x i := by
      rw [← eq] at iq
      rcases mem_insert.mp iq with rfl|id
      · exact h
      exact p.hit i id
    exact Mantle.Band.impossible ⟨u,q,sub,s,hit⟩ m
  push Not at h
  exact Crown.Patch.impossible ⟨u,q,sub,eq,p.jd,h,p.hit,fun _ xt => p.bound m xt⟩ m

theorem shift (m : Minimum G) (q : G.IsNClique 7 Q)
    (s : BK9.F.Pure G Q) (h : Shift G Q) : ForcedPair G Q := by
  obtain ⟨c,gc,ne,D,ds,dn,H,n,all⟩ := h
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
    rcases mem_insert.mp hi with rfl|id
    · exact (eq_of_subset_of_card_le sub (by rw [n]; exact card_image_le.trans (width m q jq))).symm
    exact all _ id)
  obtain ⟨b,bh,ba⟩ := exists_mem_ne (show 1 < H.card by omega) a
  classical
  let T := (univ \ Q).filter (fun x => c x = b ∧ Port G D x)
  have hs : H ⊆ range 8 := by
    obtain ⟨i,id⟩ := card_pos.mp (show 0 < D.card by omega)
    intro r rh
    rw [← all i id] at rh
    obtain ⟨v,vr,_,rfl⟩ := mem_seen.mp rh
    exact mem_range.mpr (gc.1 v vr)
  apply Group.force (G := G) (D := D) (T := T) (c := c) (H := H.erase b) (a := a)
    (b := b) (j := j) _ m q s
  refine ⟨gc,jq,jd,ds,dn,(erase_subset ..).trans hs,by rw [card_erase_of_mem bh,n],
    mem_erase.mpr ⟨ba.symm,ah⟩,notMem_erase b H,filter_subset ..,fun _ h => (mem_filter.mp h).2.1,
    fun _ h => (mem_filter.mp h).2.2,?_,?_⟩
  · intro i id
    obtain ⟨x,xr,e,h⟩ := mem_seen.mp (show b ∈ seen G c (univ \ Q) i by rwa [all i id])
    exact ⟨x,mem_filter.mpr ⟨xr,h,i,id,e⟩,e.symm⟩
  intro P _ hp bp f ch
  obtain ⟨t,tp,sub⟩ := dense m q s ds dn n all jq aj ah bh ba.symm
    (hp (mem_erase.mpr ⟨ba.symm,ah⟩)) bp ch
  refine ⟨t,tp,?_⟩
  intro x xt
  obtain ⟨xr,cx,i,id,e⟩ := mem_filter.mp xt
  have inj : Set.InjOn c (anchors G (univ \ Q) i : Set V) := by
    apply injOn_of_card_image_eq
    change (seen G c (univ \ Q) i).card = _
    exact le_antisymm card_image_le ((width m q (ds id)).trans (by rw [all i id,n]))
  obtain ⟨v,hv,eq⟩ := mem_image.mp (mem_filter.mp (sub id)).2
  by_cases vb : c v = b
  · exact (inj hv (mem_anchors.mpr ⟨xr,e⟩) (vb.trans cx.symm)) ▸ eq
  have cp := hp (mem_erase.mpr ⟨vb,by rw [← all i id]; exact mem_image_of_mem c hv⟩)
  exact (tp (((ch.fix v (mem_filter.mpr ⟨(mem_anchors.mp hv).1,cp⟩)).symm.trans eq) ▸ cp)).elim

end V5.C.Orbit

end

/-! ## Exchange.C.Regular -/

section
namespace V5.C.Regular

open Finset BK9 BK9.Reverse BK9.F BK9.MuleLists BK9.MuleLemmas
open V5.Questions V5.A.Seven V5.B.Palette V5.B.Pins V5.A.Triad V5.C.Spectrum

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q D T K : Finset V} {c f : V → ℕ} {H P : Finset ℕ} {a b r t : ℕ} {i j x y : V}

structure Common (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    (c : V → ℕ) (a b : ℕ) : Prop where
  m : Minimum G
  q : G.IsNClique 7 Q
  pure : BK9.F.Pure G Q
  no : ¬ Shift G Q
  good : Good G c (univ \ Q)
  loose : ¬ Exact G Q c
  ab : a ≠ b
  left : hits G Q c a = Q
  right : hits G Q c b = Q

theorem Common.flip (p : Common G Q c a b) : Common G Q c b a :=
  ⟨p.m,p.q,p.pure,p.no,p.good,p.loose,p.ab.symm,p.right,p.left⟩

theorem two (m : Minimum G) (q : G.IsNClique 7 Q) (no : ¬ Shift G Q)
    (gc : Good G c (univ \ Q)) :
    ∃ a b, a ≠ b ∧ hits G Q c a = Q ∧ hits G Q c b = Q := by
  rcases trend m q gc with z|z
  · exact z
  have t : Exact G Q c := by_contra fun n => no ⟨c,gc,n,z⟩
  obtain ⟨H,n,h⟩ := t
  obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp (show 1 < H.card by omega)
  have full (u) (hu : u ∈ H) : hits G Q c u = Q := Subset.antisymm hit_sub
    (fun i hi => mem_filter.mpr ⟨hi,by rw [h i hi]; exact hu⟩)
  exact ⟨a,b,ne,full a ha,full b hb⟩

theorem start (m : Minimum G) (q : G.IsNClique 7 Q) (s : BK9.F.Pure G Q)
    (no : ¬ Shift G Q) : ∃ c a b, Common G Q c a b := by
  obtain ⟨c,gc,nc⟩ := initial m q
  obtain ⟨a,b,ab,ha,hb⟩ := two m q no gc
  exact ⟨c,a,b,m,q,s,no,gc,nc,ab,ha,hb⟩

theorem Common.atRow (p : Common G Q c a b) (iq : i ∈ Q) :
    a ∈ seen G c (univ \ Q) i :=
  (mem_filter.mp (show i ∈ hits G Q c a by rwa [p.left])).2

theorem Common.limit (p : Common G Q c a b) (ra : r ≠ a) (rb : r ≠ b) :
    (hits G Q c r).card ≤ 5 := by
  by_contra! hi
  obtain ⟨D,ds,dn⟩ := exists_subset_card_eq (show 6 ≤ (hits G Q c r).card by omega)
  have h : ({r,a,b} : Finset ℕ).card = 3 := card_eq_three.mpr ⟨_,_,_,ra,rb,p.ab,rfl⟩
  apply p.no
  refine ⟨c,p.good,p.loose,D,ds.trans hit_sub,dn,_,h,?_⟩
  intro v vd
  have vq := hit_sub (ds vd)
  exact (eq_of_subset_of_card_le (insert_subset (mem_filter.mp (ds vd)).2
    (insert_subset (p.atRow vq) (singleton_subset_iff.mpr (p.flip.atRow vq))))
    ((card_image_le.trans (width p.m p.q vq)).trans h.ge)).symm

theorem Common.heavy (p : Common G Q c a b)
    (ra : r ≠ a) (rb : r ≠ b) (hr : 4 ≤ (hits G Q c r).card)
    (ta : t ≠ a) (tb : t ≠ b) (ht : 4 ≤ (hits G Q c t).card) : r = t := by
  have n := card_le_card (union_subset (hit_sub (G := G) (Q := Q) (g := c) (a := r))
    (hit_sub (G := G) (Q := Q) (g := c) (a := t)))
  rw [p.q.card_eq] at n
  have := card_union_add_card_inter (hits G Q c r) (hits G Q c t)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (hits G Q c r ∩ hits G Q c t).card by omega)
  obtain ⟨vr,vt⟩ := mem_inter.mp hv
  have vq := hit_sub vr
  have inc : ({r,t,a,b} : Finset ℕ) ⊆ seen G c (univ \ Q) v :=
    insert_subset (mem_filter.mp vr).2 (insert_subset (mem_filter.mp vt).2
      (insert_subset (p.atRow vq) (singleton_subset_iff.mpr (p.flip.atRow vq))))
  have bd := (card_le_card inc).trans (card_image_le.trans (width p.m p.q vq))
  by_contra ne
  rw [card_eq_four.mpr ⟨_,_,_,_,ne,ra,rb,ta,tb,p.ab,rfl⟩] at bd
  contradiction

theorem Common.growth (p : Common G Q c a b) (ch : Changes G Q c P j t f)
    (rp : r ∈ P) (fr : hits G Q f r = Q) : 4 ≤ (hits G Q c r).card := by
  let X := (back Q c P).filter fun v => f v ∈ P
  have one : X.card ≤ 1 := card_le_one.mpr fun v hv w hw =>
    ch.one _ (mem_filter.mp hv).1 (mem_filter.mp hv).2 _ (mem_filter.mp hw).1 (mem_filter.mp hw).2
  have small : (X.biUnion (anchors G Q)).card ≤ 3 := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 3)
      (fun v hv => p.pure v (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hv).1).1).2)).trans ?_)
    simp only [sum_const,smul_eq_mul]
    change X.card * 3 ≤ 3
    omega
  have sub : Q ⊆ X.biUnion (anchors G Q) ∪ hits G Q c r := by
    intro i iq
    obtain ⟨v,vr,e,h⟩ := mem_seen.mp (mem_filter.mp (show i ∈ hits G Q f r by rwa [fr])).2
    by_cases cp : c v ∈ P
    · exact mem_union_right _ (mem_filter.mpr ⟨iq,
        mem_seen.mpr ⟨v,vr,e,(ch.fix _ (mem_filter.mpr ⟨vr,cp⟩)).symm.trans h⟩⟩)
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨vr,cp⟩,h.symm ▸ rp⟩,mem_anchors.mpr ⟨iq,e.symm⟩⟩)
  have := (card_le_card sub).trans (card_union_le ..)
  rw [p.q.card_eq] at this
  omega

theorem Common.guard (p : Common G Q c a b) (ap : a ∈ P) (bp : b ∉ P) (v : V) :
    ∃ j ∈ Q, j ≠ v ∧ ∃ t ∈ P, ∀ f, Changes G Q c P j t f →
      ∃ d, d ∉ P ∧ hits G Q f d = Q := by
  have pick : ∃ j ∈ Q, j ≠ v ∧ ∃ t ∈ P, ∀ f, Changes G Q c P j t f →
      ∀ r ∈ P, hits G Q f r = Q → r = a := by
    by_cases h : ∃ t ∈ P, t ≠ a ∧ 4 ≤ (hits G Q c t).card
    · obtain ⟨t,tp,ta,ht⟩ := h
      have tb : t ≠ b := fun e => bp (e ▸ tp)
      obtain ⟨j,jq,jn⟩ := exists_mem_notMem_of_card_lt_card
        (show (insert v (hits G Q c t)).card < Q.card by
          rw [p.q.card_eq]; have := p.limit ta tb; have := card_insert_le v (hits G Q c t); omega)
      refine ⟨j,jq,fun e => jn (mem_insert.mpr (.inl e)),t,tp,?_⟩
      intro f ch r rp fr
      by_contra ra
      have e := p.heavy ra (fun e => bp (e ▸ rp)) (p.growth ch rp fr) ta tb ht
      subst r
      obtain ⟨w,wr,jw,eq⟩ := mem_seen.mp (mem_filter.mp (show j ∈ hits G Q f t by rwa [fr])).2
      by_cases wp : c w ∈ P
      · exact jn (mem_insert_of_mem (mem_filter.mpr ⟨jq,
          mem_seen.mpr ⟨w,wr,jw,(ch.fix _ (mem_filter.mpr ⟨wr,wp⟩)).symm.trans eq⟩⟩))
      exact ch.avoid _ (mem_filter.mpr ⟨wr,wp⟩) jw eq
    obtain ⟨j,jq,ne⟩ := exists_mem_ne (show 1 < Q.card by rw [p.q.card_eq]; decide) v
    exact ⟨j,jq,ne,a,ap,fun _ ch r rp fr =>
      by_contra fun ra => h ⟨r,rp,ra,p.growth ch rp fr⟩⟩
  obtain ⟨j,jq,jv,t,tp,fix⟩ := pick
  refine ⟨j,jq,jv,t,tp,?_⟩
  intro f ch
  obtain ⟨u,w,ne,hu,hw⟩ := two p.m p.q p.no ch.good
  by_cases up : u ∈ P
  · exact ⟨w,fun wp => ne ((fix f ch _ up hu).trans (fix f ch _ wp hw).symm),hw⟩
  exact ⟨u,up,hu⟩

structure Point (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ)
    (b : ℕ) (i x : V) : Prop where
  iq : i ∈ Q
  hit : x ∈ anchors G (univ \ Q) i
  color : c x = b
  unique : ∀ v ∈ anchors G (univ \ Q) i, v ≠ x → c v ≠ b

def need (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ)
    (b : ℕ) (i : V) := (seen G c (univ \ Q) i).erase b

theorem Point.back_mem (h : Point G Q c b i x) (bp : b ∉ P) : x ∈ back Q c P :=
  mem_filter.mpr ⟨(mem_anchors.mp h.hit).1,by rw [h.color]; exact bp⟩

theorem Point.port (h : Point G Q c b i x) : Port G Q x :=
  ⟨i,h.iq,(mem_anchors.mp h.hit).2⟩

theorem Point.fixed (h : Point G Q c b i x) (np : need G Q c b i ⊆ P)
    (ch : Changes G Q c P j t f) (rp : r ∉ P) (fr : hits G Q f r = Q) : f x = r := by
  obtain ⟨v,hv,eq⟩ := mem_image.mp (mem_filter.mp (show i ∈ hits G Q f r by rw [fr]; exact h.iq)).2
  by_cases vx : v = x
  · rwa [← vx]
  have cp := np (mem_erase.mpr ⟨h.unique _ hv vx,mem_image_of_mem c hv⟩)
  exact (rp (((ch.fix v (mem_filter.mpr ⟨(mem_anchors.mp hv).1,cp⟩)).symm.trans eq) ▸ cp)).elim

theorem Point.bound (h : Point G Q c b i x) (p : Common G Q c a b) (k : Cut G Q c P)
    (ap : a ∈ P) (bp : b ∉ P) (np : need G Q c b i ⊆ P) :
    degIn G (back Q c P) x ≤ 5 := by
  by_contra! hi
  obtain ⟨j,jq,ji,t,tp,fix⟩ := p.guard ap bp i
  let L := back Q c P
  let F := front Q c P
  have xl := h.back_mem bp
  have pos : 0 < degIn G Q x := degIn_pos_iff.mpr ⟨i,h.iq,(mem_anchors.mp h.hit).2.symm⟩
  have cap := deg_compl p.m.childMinimal Q x
  rw [← k.parts.1,degIn_union k.parts.2.1] at cap
  have pick : ∃ r ∈ P, r ∉ seen G c F x ∧ (G.Adj j x → r ≠ t) := by
    have sz : (seen G c F x).card ≤ degIn G (front Q c P) x := card_seen_le ..
    have := k.size
    by_cases e : G.Adj j x
    · have l := le_degIn_of_subset (G := G) (v := x) (insert_subset jq
        (singleton_subset_iff.mpr h.iq)) (by
          intro v hv
          rcases mem_insert.mp hv with rfl|u
          · exact e.symm
          rw [mem_singleton.mp u]
          exact (mem_anchors.mp h.hit).2.symm)
      rw [card_pair ji] at l
      have := card_insert_le t (seen G c F x)
      obtain ⟨r,rp,rn⟩ := exists_mem_notMem_of_card_lt_card
        (show (insert t (seen G c F x)).card < P.card by omega)
      exact ⟨r,rp,fun m => rn (mem_insert_of_mem m),fun _ e => rn (mem_insert.mpr (.inl e))⟩
    obtain ⟨r,rp,rn⟩ := exists_mem_notMem_of_card_lt_card
      (show (seen G c F x).card < P.card by omega)
    exact ⟨r,rp,rn,fun a => (e a).elim⟩
  obtain ⟨r,rp,free,avoid⟩ := pick
  let f := Function.update c x r
  have fx : f x = r := Function.update_self ..
  have old (v) (ne : v ≠ x) : f v = c v := Function.update_of_ne ne ..
  have only (v) (vb : v ∈ L) (h : f v ∈ P) : v = x :=
    by_contra fun ne => (mem_filter.mp vb).2 ((old v ne) ▸ h)
  have ch : Changes G Q c P j t f := by
    refine ⟨?_,fun v hv => old v (fun e => disjoint_left.mp k.parts.2.1 hv (e.symm ▸ xl)),
      fun v hv i w hw l => (only v hv i).trans (only w hw l).symm,?_⟩
    · have g := extend_one (p.good.mono (erase_subset x _)) (notMem_erase x _) (mem_range.mp (k.sub rp))
        (fun h => free (by
          obtain ⟨v,hv,e,d⟩ := mem_seen.mp h
          exact mem_seen.mpr ⟨v,mem_filter.mpr ⟨(mem_erase.mp hv).2,d.symm ▸ rp⟩,e,d⟩))
      rwa [insert_erase (mem_filter.mp xl).1] at g
    intro v hv e h
    have vx := only _ hv (h.symm ▸ tp)
    subst v
    exact avoid e (fx.symm.trans h)
  obtain ⟨d,dp,eq⟩ := fix f ch
  exact dp ((fx.symm.trans (h.fixed np ch dp eq)) ▸ rp)

theorem Common.bond {l : V} (p : Common G Q c a b) (k : Cut G Q c P) (ap : a ∈ P) (bp : b ∉ P)
    (h : Point G Q c b i x) (u : Point G Q c b l y) (xy : x ≠ y)
    (np : need G Q c b i ⊆ P) (mp : need G Q c b l ⊆ P) : Bond G Q c P x y := by
  obtain ⟨j,jq,_,t,tp,fix⟩ := p.guard ap bp i
  obtain ⟨un,sp,fc,lc⟩ := k.parts
  have xl := h.back_mem bp
  have yl := u.back_mem bp
  have same (f) (ch : Changes G Q c P j t f) : f x = f y := by
    obtain ⟨d,dp,eq⟩ := fix f ch
    exact (h.fixed np ch dp eq).trans (u.fixed mp ch dp eq).symm
  refine ⟨un,sp,fc,lc,xl,yl,xy,h.port,u.port,?_,h.bound p k ap bp np,u.bound p k ap bp mp,?_⟩
  · intro d b r
    have ee : back Q c P \ front Q c P = back Q c P := sdiff_eq_self_of_disjoint sp.symm
    obtain ⟨g,q,_,o⟩ := k.glue c k.fit Subset.rfl (filter_subset ..)
      (fun _ _ => rfl) (fun _ i l => (disjoint_left.mp sp i l).elim)
      (fun _ i l => (disjoint_left.mp sp i l).elim) tp (d := d)
      (by rw [ee]; exact b) (by rw [ee]; exact r)
    rw [ee] at o
    exact o x xl y yl (same g q)
  intro v vq vx vy hi d b r
  obtain ⟨g,q,_,o⟩ := k.shift p.m jq tp vq (.inl hi) b r
  exact o _ (mem_erase.mpr ⟨vx.symm,xl⟩) _ (mem_erase.mpr ⟨vy.symm,yl⟩) (same g q)

theorem Common.points (p : Common G Q c a b) (no : ¬ ForcedPair G Q)
    (ts : ∀ v ∈ T, ∃ i, Point G Q c b i v) : T.card ≤ 3 := by
  by_contra! high
  obtain ⟨T,sub,four⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by omega)
  let _ : Nonempty V := ⟨w⟩
  choose! idx pick using fun v (hv : v ∈ T) => ts v (sub hv)
  let U v := need G Q c b (idx v)
  let M := (range 8).erase b
  have mn : 5 ≤ M.card := by
    unfold M
    by_cases h : b ∈ range 8
    · rw [card_erase_of_mem h,card_range]; decide
    rw [erase_eq_of_notMem h,card_range]; decide
  have info (v) (h : v ∈ T) : a ∈ U v ∧ U v ⊆ M ∧ (U v).card ≤ 2 := by
    have av := p.atRow (pick v h).iq
    refine ⟨mem_erase.mpr ⟨p.ab,av⟩,?_,?_⟩
    · intro d hd
      obtain ⟨db,dv⟩ := mem_erase.mp hd
      obtain ⟨z,hz,_,rfl⟩ := mem_seen.mp dv
      exact mem_erase.mpr ⟨db,mem_range.mpr (p.good.1 _ hz)⟩
    have hb : b ∈ seen G c (univ \ Q) (idx v) := p.flip.atRow (pick v h).iq
    have k : (seen G c (univ \ Q) (idx v)).card ≤ 3 := card_image_le.trans (width p.m p.q (pick v h).iq)
    unfold U need
    rw [card_erase_of_mem hb]
    omega
  obtain ⟨i,l,r,t,il,ir,it,lr,lt,rt,eq⟩ := card_eq_four.mp four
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
  have bond (v) (hv : v ∈ T) (iv : i ≠ v) :
      ∃ P ⊆ H, Cut G Q c P ∧ Bond G Q c P i v := by
    obtain ⟨P,k,ph,n⟩ := exists_subsuperset_card_eq (union_subset (all i hi) (all v hv))
      ((join _ (info i hi).1 v hv).trans (Nat.add_le_add_right (info i hi).2.2 1))
      (by rw [h5]; decide : 3 ≤ H.card)
    have cut : Cut G Q c P := ⟨p.good,ph.trans (hm.trans (erase_subset ..)),n⟩
    have bp : b ∉ P := fun h => (mem_erase.mp (hm (ph h))).1 rfl
    exact ⟨P,ph,cut,p.bond cut (k (mem_union_left _ (info i hi).1)) bp (pick i hi)
      (pick v hv) iv (subset_union_left.trans k) (subset_union_right.trans k)⟩
  obtain ⟨P,hp,cp,bp⟩ := bond _ hl il
  obtain ⟨R,hR,cr,br⟩ := bond _ hr ir
  obtain ⟨S,hS,cs,bs⟩ := bond _ ht it
  exact no (triad cp cr cs bp br bs ((card_le_card (union_subset (union_subset hp hR) hS)).trans h5.le)
    lr lt rt ((pick l hl).color.trans (pick i hi).color.symm)
    ((pick r hr).color.trans (pick i hi).color.symm) ((pick t ht).color.trans (pick i hi).color.symm))

end V5.C.Regular

end

/-! ## Exchange.A.Rows -/

section
namespace V5.A.Rows
open Finset BK9 BK9.Reverse BK9.F BK9.MuleLists BK9.K6Free
open V5.C.Spectrum V5.B.Palette V5.B.Pins V5.Questions V5.C.Fan Seven

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {K T Q D : Finset V} {c f : V → ℕ} {P R H : Finset ℕ}
  {x y j i : V} {a b : ℕ}

theorem must (gc : Good G c (univ \ Q)) (ps : P ⊆ range 8)
    (ap : a ∈ P) (xl : x ∈ back Q c P) (lock : ∀ f, Changes G Q c P j a f → f x ∉ P)
    {u : ℕ} (up : u ∈ P) (ad : G.Adj j x → u ≠ a) :
    u ∈ seen G c (front Q c P) x := by
  by_contra n
  have xr := (mem_filter.mp xl).1
  have no : u ∉ seen G c ((univ \ Q).erase x) x := by
    intro h
    obtain ⟨w,wr,e,rfl⟩ := mem_seen.mp h
    exact n (mem_seen.mpr ⟨w,mem_filter.mpr ⟨(mem_erase.mp wr).2,up⟩,e,rfl⟩)
  have good := extend_one (gc.mono (erase_subset x _)) (notMem_erase x _) (mem_range.mp (ps up)) no
  rw [insert_erase xr] at good
  let f := Function.update c x u
  have only (v) (h : v ∈ back Q c P) (k : f v ∈ P) : v = x := by
    by_contra vx
    rw [show f v = c v from Function.update_of_ne vx ..] at k
    exact (mem_filter.mp h).2 k
  apply lock f _ (by simpa [f] using up)
  refine ⟨good,?_,fun v h k w l t => (only v h k).trans (only w l t).symm,?_⟩
  · intro v hv
    exact Function.update_of_ne (by rintro rfl; exact (mem_filter.mp xl).2 (mem_filter.mp hv).2) ..
  intro v hv e r
  by_cases vx : v = x
  · subst v
    exact ad e ((Function.update_self ..).symm.trans r)
  have h : c v = a := (Function.update_of_ne vx ..).symm.trans r
  exact (mem_filter.mp hv).2 (h.symm ▸ ap)

theorem cap (m : Minimum G) (gc : Good G c (univ \ Q)) (ps : P ⊆ range 8)
    (ap : a ∈ P) (ds : D ⊆ Q) (jq : j ∈ Q) (jd : j ∉ D)
    (xl : x ∈ back Q c P) (lock : ∀ f, Changes G Q c P j a f → f x ∉ P) :
    degIn G (back Q c P) x + degIn G D x + P.card ≤ 9 := by
  have un : front Q c P ∪ back Q c P = univ \ Q := by ext; simp [front,back]; tauto
  have dis : Disjoint (front Q c P) (back Q c P) :=
    disjoint_left.mpr fun _ h k => (mem_filter.mp k).2 (mem_filter.mp h).2
  have h := MuleLemmas.deg_compl m.childMinimal Q x
  rw [← un,degIn_union dis] at h
  have l := card_seen_le (G := G) c (front Q c P) x
  by_cases e : G.Adj j x
  · have k := degIn_mono (G := G) (insert_subset jq ds) x
    rw [degIn_insert_of_notMem jd,ite_eq_left e.symm] at k
    have r := card_le_card (show P.erase a ⊆ seen G c (front Q c P) x from fun _ z =>
      must gc ps ap xl lock (mem_erase.mp z).2 (fun _ => (mem_erase.mp z).1))
    rw [card_erase_of_mem ap] at r
    omega
  have k := degIn_mono (G := G) ds x
  have r := card_le_card (show P ⊆ seen G c (front Q c P) x from fun _ z =>
    must gc ps ap xl lock z (fun t => (e t).elim))
  omega

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    (c : V → ℕ) (a b : ℕ) : Prop where
  m : Minimum G
  q : G.IsNClique 7 Q
  pure : Pure G Q
  no : ¬ ForcedPair G Q
  good : Good G c (univ \ Q)
  exact' : ¬ Exact G Q c
  ab : a ≠ b
  pair : ∀ i ∈ Q, {a,b} ⊆ seen G c (univ \ Q) i

theorem Frame.flip (p : Frame G Q c a b) : Frame G Q c b a :=
  ⟨p.m,p.q,p.pure,p.no,p.good,p.exact',p.ab.symm,fun i h => by rw [pair_comm]; exact p.pair i h⟩

theorem Frame.common (p : Frame G Q c a b) : C.Regular.Common G Q c a b := by
  refine ⟨p.m,p.q,p.pure,fun h => p.no (C.Orbit.shift p.m p.q p.pure h),p.good,p.exact',p.ab,
    Subset.antisymm hit_sub ?_,Subset.antisymm hit_sub ?_⟩
  · exact fun i h => mem_filter.mpr ⟨h,p.pair _ h (by simp)⟩
  exact fun i h => mem_filter.mpr ⟨h,p.pair _ h (by simp)⟩

theorem Frame.five (p : Frame G Q c a b) {u : ℕ} (ua : u ≠ a) (ub : u ≠ b) :
    (hits G Q c u).card ≤ 5 := p.common.limit ua ub

def Tall (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ)
    (a b u : ℕ) : Prop :=
  u ≠ a ∧ u ≠ b ∧ 4 ≤ (hits G Q c u).card

theorem Frame.unique (p : Frame G Q c a b) {u v : ℕ}
    (hu : Tall G Q c a b u) (hv : Tall G Q c a b v) : u = v := by
  by_contra ne
  have h := card_le_card (union_subset (show hits G Q c u ⊆ Q from hit_sub)
    (show hits G Q c v ⊆ Q from hit_sub))
  rw [p.q.card_eq] at h
  obtain ⟨ua,ub,us⟩ := hu
  obtain ⟨va,vb,vs⟩ := hv
  have := card_union_add_card_inter (hits G Q c u) (hits G Q c v)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (hits G Q c u ∩ hits G Q c v).card by omega)
  obtain ⟨iu,iv⟩ := mem_inter.mp hi
  have iq := hit_sub iu
  have e := (card_le_card (insert_subset (mem_filter.mp iu).2
    (insert_subset (mem_filter.mp iv).2 (p.pair _ iq)))).trans
    (card_image_le.trans (width p.m p.q iq))
  rw [show ({u,v,a,b} : Finset ℕ).card = 4 from
    card_eq_four.mpr ⟨_,_,_,_,ne,ua,ub,va,vb,p.ab,rfl⟩] at e
  contradiction

def Guard (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ)
    (a b : ℕ) (j : V) : Prop :=
  j ∈ Q ∧ ∀ u, Tall G Q c a b u → u ∉ seen G c (univ \ Q) j

theorem Frame.guards (p : Frame G Q c a b) :
    ∃ D : Finset V, D.card = 2 ∧ ∀ j ∈ D, Guard G Q c a b j := by
  by_cases h : ∃ u, Tall G Q c a b u
  · obtain ⟨u,hu⟩ := h
    have n := p.five hu.1 hu.2.1
    obtain ⟨D,ds,dn⟩ := exists_subset_card_eq (show 2 ≤ (Q \ hits G Q c u).card by
      rw [card_sdiff_of_subset hit_sub,p.q.card_eq]; omega)
    refine ⟨D,dn,?_⟩
    intro j hj
    obtain ⟨jq,jn⟩ := mem_sdiff.mp (ds hj)
    exact ⟨jq,fun v hv => by rw [p.unique hv hu]; exact fun l => jn (mem_filter.mpr ⟨jq,l⟩)⟩
  obtain ⟨D,ds,dn⟩ := exists_subset_card_eq (show 2 ≤ Q.card by rw [p.q.card_eq]; decide)
  exact ⟨D,dn,fun j hj => ⟨ds hj,fun u hu => (h ⟨u,hu⟩).elim⟩⟩

theorem Frame.protect (p : Frame G Q c a b) (g : Guard G Q c a b j)
    (bp : b ∉ P) {d : ℕ} (choice : ∀ u ∈ P, Tall G Q c a b u → u = d) :
    ∀ f, Changes G Q c P j d f → ∃ t, t ∉ P ∧ hits G Q f t = Q := by
  intro f ch
  have only (w) (wp : w ∈ P) (wf : hits G Q f w = Q) : w = a := by
    by_contra wa
    have wb : w ≠ b := fun e => bp (e ▸ wp)
    have step (i) (iq : i ∈ Q) (n : i ∉ hits G Q c w) :
        ∃ v ∈ back Q c P, G.Adj i v ∧ f v = w := by
      obtain ⟨v,hv,e,k⟩ := mem_seen.mp (mem_filter.mp (show i ∈ hits G Q f w by rwa [wf])).2
      refine ⟨v,mem_filter.mpr ⟨hv,fun cp => n (mem_filter.mpr ⟨iq,
        mem_seen.mpr ⟨v,hv,e,(ch.fix v (mem_filter.mpr ⟨hv,cp⟩)).symm.trans k⟩⟩)⟩,e,k⟩
    have sz := p.five wa wb
    obtain ⟨i,iq,im⟩ := exists_mem_notMem_of_card_lt_card
      (show (hits G Q c w).card < Q.card by rw [p.q.card_eq]; omega)
    obtain ⟨v,hv,_,ev⟩ := step _ iq im
    have sub : Q \ hits G Q c w ⊆ anchors G Q v := by
      intro l hl
      obtain ⟨lq,ln⟩ := mem_sdiff.mp hl
      obtain ⟨z,hz,e,ez⟩ := step _ lq ln
      have eq := ch.one v hv (ev.symm ▸ wp) z hz (ez.symm ▸ wp)
      exact mem_anchors.mpr ⟨lq,eq.symm ▸ e.symm⟩
    have small := (card_le_card sub).trans (p.pure v (mem_sdiff.mp (mem_filter.mp hv).1).2)
    rw [card_sdiff_of_subset hit_sub,p.q.card_eq] at small
    have t : Tall G Q c a b w := ⟨wa,wb,by omega⟩
    obtain ⟨u,hu,e,r⟩ := step j g.1 (fun h => g.2 w t (mem_filter.mp h).2)
    exact ch.avoid _ hu e (r.trans (choice _ wp t))
  obtain ⟨u,v,ne,hu,hv⟩ := C.Regular.two p.m p.q p.common.no ch.good
  by_cases up : u ∈ P
  · exact ⟨v,fun vp => ne ((only u up hu).trans (only v vp hv).symm),hv⟩
  exact ⟨u,up,hu⟩

theorem Frame.change (p : Frame G Q c a b) (g : Guard G Q c a b j)
    (ap : a ∈ P) (bp : b ∉ P) :
    ∃ d ∈ P, ∀ f, Changes G Q c P j d f → ∃ t, t ∉ P ∧ hits G Q f t = Q := by
  obtain ⟨d,dp,choice⟩ : ∃ d ∈ P, ∀ u ∈ P, Tall G Q c a b u → u = d := by
    by_cases h : ∃ u ∈ P, Tall G Q c a b u
    · obtain ⟨d,l,r⟩ := h
      exact ⟨_,l,fun u _ t => p.unique t r⟩
    exact ⟨a,ap,fun u hu t => (h ⟨u,hu,t⟩).elim⟩
  exact ⟨d,dp,p.protect g bp choice⟩

structure Sole (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ)
    (b : ℕ) (x i : V) : Prop where
  iq : i ∈ Q
  hx : x ∈ anchors G (univ \ Q) i
  xb : c x = b
  un : ∀ u ∈ anchors G (univ \ Q) i, u ≠ x → c u ≠ b

def low (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (c : V → ℕ)
    (b : ℕ) (i : V) := (seen G c (univ \ Q) i).erase b

theorem Sole.info (h : Sole G Q c b x i) (p : Frame G Q c a b) :
    a ∈ low G Q c b i ∧ low G Q c b i ⊆ (range 8).erase b ∧ (low G Q c b i).card ≤ 2 := by
  refine ⟨mem_erase.mpr ⟨p.ab,p.pair i h.iq (by simp)⟩,?_,?_⟩
  · intro d hd
    obtain ⟨db,dv⟩ := mem_erase.mp hd
    obtain ⟨z,hz,_,rfl⟩ := mem_seen.mp dv
    exact mem_erase.mpr ⟨db,mem_range.mpr (p.good.1 _ hz)⟩
  have hb : b ∈ seen G c (univ \ Q) i := mem_image.mpr ⟨_,h.hx,h.xb⟩
  have k : (seen G c (univ \ Q) i).card ≤ 3 := card_image_le.trans (width p.m p.q h.iq)
  unfold low
  rw [card_erase_of_mem hb]
  omega

theorem Sole.hold (h : Sole G Q c b x i) (s : low G Q c b i ⊆ P)
    (ch : Changes G Q c P j a f) {t : ℕ} (tp : t ∉ P) (hf : hits G Q f t = Q) : f x = t := by
  obtain ⟨w,hw,ew⟩ := mem_image.mp (mem_filter.mp (show i ∈ hits G Q f t by rw [hf]; exact h.iq)).2
  by_cases e : w = x
  · rwa [← e]
  have cp := s (mem_erase.mpr ⟨h.un _ hw e,mem_image_of_mem c hw⟩)
  exact (tp (ew ▸ ((ch.fix w (mem_filter.mpr ⟨(mem_anchors.mp hw).1,cp⟩)).symm ▸ cp))).elim

theorem Sole.back (h : Sole G Q c b x i) (bp : b ∉ P) : x ∈ B.Palette.back Q c P :=
  mem_filter.mpr ⟨(mem_anchors.mp h.hx).1,h.xb.symm ▸ bp⟩

theorem Sole.point (h : Sole G Q c b x i) : C.Regular.Point G Q c b i x :=
  ⟨h.iq,h.hx,h.xb,h.un⟩

theorem Frame.three (p : Frame G Q c a b) (sol : ∀ x ∈ T, ∃ i, Sole G Q c b x i) :
    T.card ≤ 3 := p.common.points p.no (fun _ hv => by
  obtain ⟨i,h⟩ := sol _ hv
  exact ⟨i,h.point⟩)

theorem Sole.degree (h : Sole G Q c b x i) (p : Frame G Q c a b)
    (g : Guard G Q c a b j) : degIn G (Q.erase j) x ≤ 2 := by
  let P := (range 8).erase b
  have ap : a ∈ P := (h.info p).2.1 (h.info p).1
  obtain ⟨d,dp,fix⟩ := p.change g ap (notMem_erase b _)
  have u := cap p.m p.good (erase_subset b _) dp (erase_subset ..) g.1 (notMem_erase j Q)
    (h.back (notMem_erase b _)) (fun f ch => by
      obtain ⟨t,tp,ht⟩ := fix f ch
      rwa [h.hold (h.info p).2.1 ch tp ht])
  have br : b ∈ range 8 := h.xb ▸ mem_range.mpr (p.good.1 x (mem_anchors.mp h.hx).1)
  rw [card_erase_of_mem br,card_range] at u
  omega

theorem Sole.triple (h : Sole G Q c b x i) (p : Frame G Q c a b)
    (e : 3 ≤ degIn G Q x) (g : Guard G Q c a b j) : G.Adj x j := by
  by_contra n
  have k := degIn_insert_of_notMem (G := G) (x := x) (notMem_erase j Q)
  rw [insert_erase g.1,ite_eq_right n] at k
  have := h.degree p g
  omega

noncomputable def reps (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    (c : V → ℕ) (b : ℕ) (D : Finset V) : Finset V := by
  classical
  exact univ.filter fun x => ∃ i ∈ D, Sole G Q c b x i

theorem mem_reps : x ∈ reps G Q c b D ↔ ∃ i ∈ D, Sole G Q c b x i := by
  classical
  simp [reps]

theorem Frame.reps (p : Frame G Q c a b) (D : Finset V) :
    (Rows.reps G Q c b D).card ≤ 3 :=
  p.three (fun _ h => by obtain ⟨i,_,k⟩ := mem_reps.mp h; exact ⟨i,k⟩)

theorem covered (ds : D ⊆ Q) (sing : ∀ i ∈ D, Single G Q c b i) :
    ∀ i ∈ D, ∃ x ∈ reps G Q c b D, G.Adj x i := by
  intro i hi
  obtain ⟨x,hx,xb,u⟩ := sing i hi
  exact ⟨x,mem_reps.mpr ⟨i,hi,ds hi,hx,xb,u⟩,(mem_anchors.mp hx).2.symm⟩

omit [Fintype V] in
theorem counting (hit : ∀ i ∈ D, ∃ x ∈ T, G.Adj x i) (bound : ∀ x ∈ T, degIn G D x ≤ 2) :
    D.card ≤ T.card * 2 := by
  have sub : D ⊆ T.biUnion (anchors G D) := by
    intro i hi
    obtain ⟨x,xt,e⟩ := hit i hi
    exact mem_biUnion.mpr ⟨x,xt,mem_anchors.mpr ⟨hi,e⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum (g := fun _ => 2) (fun v h => bound v h)).trans (by simp)))

theorem Frame.large (p : Frame G Q c a b) (all : ∀ i ∈ Q, Single G Q c b i) :
    ∃ x i, Sole G Q c b x i ∧ degIn G Q x = 3 ∧
      ∀ j, Guard G Q c a b j → G.Adj x j := by
  have h : ∃ x ∈ Rows.reps G Q c b Q, 3 ≤ degIn G Q x := by
    by_contra! n
    have b := counting (covered Subset.rfl all) (fun v hv => Nat.le_of_lt_succ (n v hv))
    rw [p.q.card_eq] at b
    have := p.reps Q
    omega
  obtain ⟨x,xt,e⟩ := h
  obtain ⟨i,_,u⟩ := mem_reps.mp xt
  exact ⟨_,_,u,le_antisymm (p.pure x (mem_sdiff.mp (mem_anchors.mp u.hx).1).2) e,
    fun _ g => u.triple p e g⟩

theorem Frame.tall (p : Frame G Q c a b) (all : ∀ i ∈ Q, Single G Q c b i) :
    ∃ u, Tall G Q c a b u := by
  obtain ⟨x,i,_,e,h⟩ := p.large all
  by_contra! n
  have sub : Q ⊆ anchors G Q x := fun j hq =>
    mem_anchors.mpr ⟨hq,h j ⟨hq,fun t kl => (n t kl).elim⟩⟩
  have z := card_le_card sub
  rw [p.q.card_eq] at z
  change (anchors G Q x).card = 3 at e
  omega

theorem Frame.exhaust (p : Frame G Q c a b) (ds : D ⊆ Q) (dn : D.card = 5)
    (sing : ∀ i ∈ D, Single G Q c b i)
    (hs : H ⊆ range 8) (hn : H.card = 2) (bh : b ∉ H)
    {d : ℕ} (dh : d ∈ H) (choice : ∀ u, Tall G Q c a b u → u = d)
    (inside : hits G Q c d ⊆ D)
    (low : ∀ i ∈ D, Rows.low G Q c b i ⊆ H)
    (iq : i ∈ Q) (id : i ∉ D) : ¬ Single G Q c b i := by
  intro new
  obtain ⟨j,jq,jd⟩ := exists_mem_notMem_of_card_lt_card (show (insert i D).card < Q.card by
    rw [card_insert_of_notMem id,dn,p.q.card_eq]; decide)
  have g : Guard G Q c a b j := by
    refine ⟨jq,?_⟩
    intro u hu hj
    rw [choice u hu] at hj
    exact jd (mem_insert_of_mem (inside (mem_filter.mpr ⟨jq,hj⟩)))
  let U := Rows.reps G Q c b D
  have bound (x) (xt : x ∈ U) : degIn G D x ≤ 2 := by
    obtain ⟨v,_,l⟩ := mem_reps.mp xt
    exact (degIn_mono (show D ⊆ Q.erase j from fun z h => mem_erase.mpr
      ⟨fun e => jd (mem_insert_of_mem (e ▸ h)),ds h⟩) x).trans (l.degree p g)
  have sz := counting (covered ds sing) bound
  change D.card ≤ U.card * 2 at sz
  have sub : U ⊆ Rows.reps G Q c b Q := by
    intro x xt
    obtain ⟨v,vd,k⟩ := mem_reps.mp xt
    exact mem_reps.mpr ⟨_,ds vd,k⟩
  have eq : U = Rows.reps G Q c b Q := eq_of_subset_of_card_le sub ((p.reps Q).trans (by omega))
  have hi : ∃ x ∈ U, G.Adj x i := by
    obtain ⟨x,hx,xb,u⟩ := new
    exact ⟨x,by rw [eq]; exact mem_reps.mpr ⟨i,iq,iq,hx,xb,u⟩,(mem_anchors.mp hx).2.symm⟩
  have grp (x) (xt : x ∈ U) :
      x ∈ univ \ Q ∧ c x = b ∧ Port G (insert i D) x := by
    obtain ⟨v,vd,k⟩ := mem_reps.mp xt
    obtain ⟨xr,e⟩ := mem_anchors.mp k.hx
    exact ⟨xr,k.xb,_,mem_insert_of_mem vd,e⟩
  apply p.no
  apply C.Orbit.Group.force (G := G) (D := insert i D) (T := U) (c := c) (H := H)
    (a := d) (b := b) (j := j) _ p.m p.q p.pure
  refine ⟨p.good,jq,jd,insert_subset iq ds,by rw [card_insert_of_notMem id,dn],hs,hn,dh,bh,
    fun x h => (grp x h).1,fun x h => (grp x h).2.1,fun x h => (grp x h).2.2,?_,?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|l
    · exact hi
    exact covered ds sing _ l
  intro P _ hp bp f ch
  obtain ⟨t,tp,h⟩ := p.protect g bp (fun u _ => choice u) f ch
  refine ⟨t,tp,?_⟩
  intro x xt
  obtain ⟨w,wd,k⟩ := mem_reps.mp xt
  exact k.hold ((low w wd).trans hp) ch tp h

variable {u : ℕ}

theorem Frame.rigid (p : Frame G Q c a b) (t : Tall G Q c a b u)
    (hi : i ∈ hits G Q c u) :
    Single G Q c b i ∧ low G Q c b i ⊆ {a,u} := by
  obtain ⟨iq,iv⟩ := mem_filter.mp hi
  have n : ({u,a,b} : Finset ℕ).card = 3 := card_eq_three.mpr ⟨_,_,_,t.1,t.2.1,p.ab,rfl⟩
  have e : seen G c (univ \ Q) i = {u,a,b} :=
    (eq_of_subset_of_card_le (insert_subset iv (p.pair i iq))
    ((card_image_le.trans (width p.m p.q iq)).trans n.ge)).symm
  have inj : Set.InjOn c (anchors G (univ \ Q) i : Set V) := by
    apply injOn_of_card_image_eq
    change (seen G c (univ \ Q) i).card = _
    exact le_antisymm card_image_le ((width p.m p.q iq).trans (by rw [e,n]))
  obtain ⟨x,hx,xb⟩ := mem_image.mp (p.pair _ iq (show b ∈ ({a,b} : Finset ℕ) by simp))
  refine ⟨⟨x,hx,xb,fun y hy ne r => ne (inj hy hx (r.trans xb.symm))⟩,?_⟩
  unfold low
  rw [e]
  intro d hd
  simp only [mem_erase,mem_insert,mem_singleton] at *
  tauto

theorem Frame.exclude (p : Frame G Q c a b) (t : Tall G Q c a b u)
    (sub : hits G Q c u ⊆ D) (ds : D ⊆ Q) (dn : D.card = 5)
    (extra : ∀ v ∈ D, v ∉ hits G Q c u → Single G Q c b v ∧ low G Q c b v ⊆ {a,u})
    (iq : i ∈ Q) (id : i ∉ D) : ¬ Single G Q c b i := by
  have aux (v) (h : v ∈ D) : Single G Q c b v ∧ low G Q c b v ⊆ {a,u} := by
    by_cases l : v ∈ hits G Q c u
    · exact p.rigid t l
    exact extra _ h l
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (hits G Q c u).card from lt_of_lt_of_le (by decide) t.2.2)
  have rng (d) (h : d ∈ seen G c (univ \ Q) w) : d ∈ range 8 := by
    obtain ⟨v,hv,_,rfl⟩ := mem_seen.mp h
    exact mem_range.mpr (p.good.1 _ hv)
  have a8 := rng a (p.pair _ (hit_sub hw) (by simp))
  have u8 := rng u (mem_filter.mp hw).2
  exact p.exhaust ds dn (fun v h => (aux v h).1)
    (insert_subset a8 (singleton_subset_iff.mpr u8)) (card_pair t.1.symm)
    (by simp [p.ab.symm,t.2.1.symm]) (by simp : u ∈ ({a,u} : Finset ℕ))
    (fun _ h => p.unique h t) sub (fun v h => (aux v h).2) iq id

theorem Frame.one (p : Frame G Q c a b) (iq : i ∈ Q) :
    Single G Q c a i ∨ Single G Q c b i :=
  single p.m p.q iq p.ab (p.pair _ iq (by simp)) (p.pair _ iq (by simp))

theorem Frame.four (p : Frame G Q c a b) (t : Tall G Q c a b u) :
    (hits G Q c u).card = 4 := by
  have h := p.five t.1 t.2.1
  have := t.2.2
  by_contra ne
  have n : (hits G Q c u).card = 5 := by omega
  obtain ⟨v,hv,off⟩ := exists_mem_notMem_of_card_lt_card
    (show (hits G Q c u).card < Q.card by rw [p.q.card_eq]; omega)
  rcases p.one hv with l|l
  · have t' : Tall G Q c b a u := ⟨t.2.1,t.1,t.2.2⟩
    exact p.flip.exclude t' Subset.rfl hit_sub n (fun _ h r => (r h).elim) hv off l
  exact p.exclude t Subset.rfl hit_sub n (fun _ h r => (r h).elim) hv off l

theorem Frame.dup (p : Frame G Q c a b) (iq : i ∈ Q) (d : ¬ Single G Q c a i) (u : ℕ) :
    Single G Q c b i ∧ low G Q c b i ⊆ {a,u} := by
  refine ⟨(p.one iq).resolve_left d,?_⟩
  intro v hv
  obtain ⟨vb,vis⟩ := mem_erase.mp hv
  by_cases va : v = a
  · simp [va]
  have n : ({v,a,b} : Finset ℕ).card = 3 := card_eq_three.mpr ⟨_,_,_,va,vb,p.ab,rfl⟩
  have e : seen G c (univ \ Q) i = {v,a,b} :=
    (eq_of_subset_of_card_le (insert_subset vis (p.pair i iq))
    ((card_image_le.trans (width p.m p.q iq)).trans n.ge)).symm
  have inj : Set.InjOn c (anchors G (univ \ Q) i : Set V) := by
    apply injOn_of_card_image_eq
    change (seen G c (univ \ Q) i).card = _
    exact le_antisymm card_image_le ((width p.m p.q iq).trans (by rw [e,n]))
  obtain ⟨x,hx,xa⟩ := mem_image.mp (p.pair _ iq (show a ∈ ({a,b} : Finset ℕ) by simp))
  exact (d ⟨x,hx,xa,fun y hy ne r => ne (inj hy hx (r.trans xa.symm))⟩).elim

theorem Frame.all (p : Frame G Q c a b) (t : Tall G Q c a b u) :
    ∀ i ∈ Q, Single G Q c a i := by
  intro i iq
  by_contra n
  have t' : Tall G Q c b a u := ⟨t.2.1,t.1,t.2.2⟩
  let D := hits G Q c u
  have sz : D.card = 4 := p.four t
  have off : i ∉ D := fun h => n (p.flip.rigid t' h).1
  have s : D ⊆ Q := hit_sub
  have k (v) (hv : v ∈ Q) (vD : v ∉ insert i D) : ¬ Single G Q c b v :=
    p.exclude t (subset_insert ..) (insert_subset iq s) (by rw [card_insert_of_notMem off,sz])
      (fun _ l r => by rw [(mem_insert.mp l).resolve_right r]; exact p.dup iq n u) hv vD
  obtain ⟨v,w,hv,hw,ne⟩ := one_lt_card_iff.mp (show 1 < (Q \ insert i D).card by
    rw [card_sdiff_of_subset (insert_subset iq s),p.q.card_eq,card_insert_of_notMem off,sz]; decide)
  obtain ⟨vq,vn⟩ := mem_sdiff.mp hv
  obtain ⟨wq,wn⟩ := mem_sdiff.mp hw
  have vd : v ∉ D := fun h => vn (mem_insert_of_mem h)
  exact p.flip.exclude t' (subset_insert v D) (insert_subset vq s)
    (by rw [card_insert_of_notMem vd,sz])
    (fun _ l r => by rw [(mem_insert.mp l).resolve_right r]; exact p.flip.dup vq (k v vq vn) u)
    wq (fun h => ne ((mem_insert.mp h).resolve_right (fun r => wn (mem_insert_of_mem r))).symm)
    ((p.one wq).resolve_right (k w wq wn))

theorem Frame.branch (p : Frame G Q c a b) (t : Tall G Q c a b u) :
    ∃ x ∈ univ \ Q, c x = b ∧ anchors G Q x = Q \ hits G Q c u := by
  have t' : Tall G Q c b a u := ⟨t.2.1,t.1,t.2.2⟩
  obtain ⟨x,i,h,e,k⟩ := p.large (p.flip.all t')
  refine ⟨x,(mem_anchors.mp h.hx).1,h.xb,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro w hw
    obtain ⟨wq,wn⟩ := mem_sdiff.mp hw
    exact mem_anchors.mpr ⟨wq,k w ⟨wq,fun v l => by
      rw [p.unique l t]; exact fun m => wn (mem_filter.mpr ⟨wq,m⟩)⟩⟩
  rw [card_sdiff_of_subset hit_sub,p.q.card_eq,p.four t]
  exact e.le

theorem Frame.split (p : Frame G Q c a b) :
    ((∃ i ∈ Q, ¬ Single G Q c a i) ∧ (∃ i ∈ Q, ¬ Single G Q c b i) ∧
      ∀ u, u ≠ a → u ≠ b → (hits G Q c u).card ≤ 3) ∨
    ∃ u, Tall G Q c a b u ∧ (hits G Q c u).card = 4 ∧
      (∀ i ∈ Q, Single G Q c a i ∧ Single G Q c b i) ∧
      ∃ x ∈ univ \ Q, ∃ y ∈ univ \ Q, x ≠ y ∧ c x = a ∧ c y = b ∧
        anchors G Q x = Q \ hits G Q c u ∧ anchors G Q y = anchors G Q x := by
  by_cases h : ∃ u, Tall G Q c a b u
  · obtain ⟨u,t⟩ := h
    have t' : Tall G Q c b a u := ⟨t.2.1,t.1,t.2.2⟩
    obtain ⟨x,xr,xa,hx⟩ := p.flip.branch t'
    obtain ⟨y,yr,yb,hy⟩ := p.branch t
    exact .inr ⟨u,t,p.four t,fun i iq => ⟨p.all t i iq,p.flip.all t' i iq⟩,
      x,xr,y,yr,fun e => p.ab (xa.symm.trans ((congrArg c e).trans yb)),xa,yb,hx,hy.trans hx.symm⟩
  left
  refine ⟨?_,?_,fun u ua ub => Nat.le_of_not_gt (fun e => h ⟨u,ua,ub,e⟩)⟩
  · by_contra! all
    obtain ⟨u,ua,ub,n⟩ := p.flip.tall all
    exact h ⟨u,ub,ua,n⟩
  by_contra! all
  exact h (p.tall all)

end V5.A.Rows

end
