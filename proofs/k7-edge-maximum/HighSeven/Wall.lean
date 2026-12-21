import HighSeven.RowBounds
import HighSeven.Binding
import HighSeven.Crown
import HighSeven.Budget

/-! ## Exchange.C.Pivot -/

section
namespace V5.C.Pivot

open Finset BK9 BK9.Reverse BK9.F BK9.MuleLists BK9.MuleLemmas
open V5.Questions V5.A.Seven V5.B.Palette V5.B.Pins V5.A.Triad V5.C.Spectrum V5.C.Regular

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q D T K : Finset V} {c f : V → ℕ} {H P : Finset ℕ} {a b r t d : ℕ} {i j x y v : V}

theorem recolor (gc : Good G c (univ \ Q)) (xr : x ∈ univ \ Q) (rr : r ∈ range 8)
    (free : r ∉ seen G c (univ \ Q) x) : Good G (Function.update c x r) (univ \ Q) := by
  have g := extend_one (gc.mono (erase_subset x _)) (notMem_erase x _) (mem_range.mp rr)
    (fun h => free (by
      obtain ⟨v,hv,e,d⟩ := mem_seen.mp h
      exact mem_seen.mpr ⟨v,(mem_erase.mp hv).2,e,d⟩))
  rwa [insert_erase xr] at g

theorem unchanged (xt : c x ≠ t) (rt : r ≠ t) :
    hits G Q (Function.update c x r) t = hits G Q c t := by
  ext v
  simp only [hits,mem_filter,mem_seen]
  have eq (u) : Function.update c x r u = t ↔ c u = t := by
    by_cases h : u = x
    · subst u; simp [rt,xt]
    rw [Function.update_of_ne h]
  simp_rw [eq]

theorem grow (p : Common G Q c a b) (h : Point G Q c b i x)
    (rb : r ≠ b) (g : Good G (Function.update c x r) (univ \ Q)) :
    r ≠ a ∧ hits G Q (Function.update c x r) r = Q ∧
      b ∉ seen G (Function.update c x r) (univ \ Q) i := by
  let f := Function.update c x r
  have miss : b ∉ seen G f (univ \ Q) i := by
    intro hx
    obtain ⟨v,hv,e⟩ := mem_image.mp hx
    by_cases vx : v = x
    · subst v; exact rb ((Function.update_self ..).symm.trans e)
    exact h.unique _ hv vx ((Function.update_of_ne vx ..).symm.trans e)
  have only (z) (hz : hits G Q f z = Q) (za : z ≠ a) : z = r := by
    by_contra zr
    have zb : z ≠ b := by
      rintro rfl; exact miss (mem_filter.mp (show i ∈ hits G Q f z by rw [hz]; exact h.iq)).2
    have t := p.limit za zb
    rw [← unchanged (x := x) (r := r) (c := c) (t := z) (by rw [h.color]; exact zb.symm) (Ne.symm zr),hz,p.q.card_eq] at t
    contradiction
  obtain ⟨u,w,ne,hu,hw⟩ := two p.m p.q p.no g
  by_cases ua : u = a
  · have wr := only w hw (fun e => ne (ua.trans e.symm))
    exact ⟨fun e => ne (ua.trans (wr.trans e).symm),wr ▸ hw,miss⟩
  have ur := only u hu ua
  exact ⟨fun e => ua (ur.trans e),ur ▸ hu,miss⟩

structure Turn (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    (c : V → ℕ) (a b r : ℕ) (i x : V) : Prop where
  p : Common G Q c a b
  h : Point G Q c b i x
  high : 3 ≤ degIn G Q x
  rr : r ∈ range 8
  rb : r ≠ b
  free : r ∉ seen G c (univ \ Q) x

theorem turn (p : Common G Q c a b) (h : Point G Q c b i x)
    (high : 3 ≤ degIn G Q x) : ∃ r, Turn G Q c a b r i x := by
  obtain ⟨r,rr,off⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert b (seen G c (univ \ Q) x)).card < (range 8).card by
      have := card_insert_le b (seen G c (univ \ Q) x)
      have := card_seen_le (G := G) c (univ \ Q) x
      have := deg_compl p.m.childMinimal Q x
      rw [card_range]; omega)
  exact ⟨r,p,h,high,rr,fun e => off (mem_insert.mpr (.inl e)),fun a => off (mem_insert_of_mem a)⟩

theorem Turn.good (u : Turn G Q c a b r i x) :
    Good G (Function.update c x r) (univ \ Q) :=
  recolor u.p.good (mem_anchors.mp u.h.hit).1 u.rr u.free

theorem Turn.ra (u : Turn G Q c a b r i x) : r ≠ a := (grow u.p u.h u.rb u.good).1

theorem Turn.out (u : Turn G Q c a b r i x) :
    Q \ anchors G Q x ⊆ hits G Q c r := by
  intro v hv
  obtain ⟨vq,vn⟩ := mem_sdiff.mp hv
  obtain ⟨w,wr,e,k⟩ := mem_seen.mp (mem_filter.mp
    (show v ∈ hits G Q (Function.update c x r) r by rw [(grow u.p u.h u.rb u.good).2.1]; exact vq)).2
  have wx : w ≠ x := fun h => vn (mem_anchors.mpr ⟨vq,h ▸ e.symm⟩)
  exact mem_filter.mpr ⟨vq,mem_seen.mpr ⟨w,wr,e,(Function.update_of_ne wx ..).symm.trans k⟩⟩

theorem Turn.heavy (u : Turn G Q c a b r i x) : 4 ≤ (hits G Q c r).card := by
  have := card_le_card u.out
  have cap : (anchors G Q x).card ≤ 3 := u.p.pure x (mem_sdiff.mp (mem_anchors.mp u.h.hit).1).2
  have := le_card_sdiff (anchors G Q x) Q
  rw [u.p.q.card_eq] at this
  omega

theorem Turn.all (u : Turn G Q c a b r i x) :
    seen G c (univ \ Q) x = (range 8 \ {r,b}) := by
  apply Subset.antisymm
  · intro d hd
    have ne : d ≠ r := fun e => u.free (e ▸ hd)
    obtain ⟨v,vr,e,rfl⟩ := mem_seen.mp hd
    have nb := (u.p.good.2 _ (mem_anchors.mp u.h.hit).1 _ vr e).symm
    rw [u.h.color] at nb
    exact mem_sdiff.mpr ⟨mem_range.mpr (u.p.good.1 _ vr),by simp [ne,nb]⟩
  intro d hd
  obtain ⟨dr,dn⟩ := mem_sdiff.mp hd
  simp only [mem_insert,mem_singleton,not_or] at dn
  by_contra off
  have t : Turn G Q c a b d i x := ⟨u.p,u.h,u.high,dr,dn.2,off⟩
  exact dn.1 (u.p.heavy t.ra t.rb t.heavy u.ra u.rb u.heavy)

theorem Turn.inj (u : Turn G Q c a b r i x) :
    Set.InjOn c (anchors G (univ \ Q) x : Set V) := by
  apply injOn_of_card_image_eq
  apply le_antisymm card_image_le
  change degIn G (univ \ Q) x ≤ (seen G c (univ \ Q) x).card
  have := deg_compl u.p.m.childMinimal Q x
  have := u.high
  rw [u.all]
  have := le_card_sdiff ({r,b} : Finset ℕ) (range 8)
  rw [card_range,card_pair u.rb] at this
  omega

theorem Turn.fixed (u : Turn G Q c a b r i x)
    (vx : v ∈ anchors G (univ \ Q) x) (vr : c v ≠ r) (vb : c v ≠ b) (va : c v ≠ a)
    (dt : d ∈ range 8) (db : d ≠ b) (dr : d ≠ r) (dv : d ≠ c v) :
    d ∈ seen G c (univ \ Q) v := by
  by_contra free
  let f := Function.update c v d
  have fv : f v = d := Function.update_self ..
  have old (z) (ne : z ≠ v) : f z = c z := Function.update_of_ne ne ..
  have xh := mem_anchors.mp vx
  have hr : hits G Q f r = hits G Q c r := unchanged vr dr
  have fp : Common G Q f a b := by
    refine ⟨u.p.m,u.p.q,u.p.pure,u.p.no,recolor u.p.good xh.1 dt free,?_,u.p.ab,?_,
      (unchanged vb db).trans u.p.right⟩
    · rintro ⟨H,n,all⟩
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (hits G Q f r).card by rw [hr]; have := u.heavy; omega)
      have rh := (mem_filter.mp hw).2
      rw [all w (hit_sub hw)] at rh
      have ss : Q ⊆ hits G Q f r := fun w wq => mem_filter.mpr ⟨wq,by rw [all w wq]; exact rh⟩
      have h := card_le_card ss
      rw [hr,u.p.q.card_eq] at h
      have := u.p.limit u.ra u.rb
      omega
    apply Subset.antisymm hit_sub
    intro w wq
    obtain ⟨z,zr,e,h⟩ := mem_seen.mp (u.p.atRow wq)
    exact mem_filter.mpr ⟨wq,mem_seen.mpr ⟨z,zr,e,(old z (fun k => va (k ▸ h))).trans h⟩⟩
  have fh : Point G Q f b i x := by
    refine ⟨u.h.iq,u.h.hit,(old _ xh.2.ne).trans u.h.color,?_⟩
    intro z hz zx h
    by_cases zv : z = v
    · subst z; exact db (fv.symm.trans h)
    exact u.h.unique _ hz zx ((old z zv).symm.trans h)
  have fu : Turn G Q f a b r i x := by
    refine ⟨fp,fh,u.high,u.rr,u.rb,?_⟩
    intro h
    obtain ⟨z,hz,e⟩ := mem_image.mp h
    by_cases zv : z = v
    · subst z; exact dr (fv.symm.trans e)
    exact u.free (mem_image.mpr ⟨z,hz,(old z zv).symm.trans e⟩)
  have h := mem_image_of_mem c vx
  change c v ∈ seen G c (univ \ Q) x at h
  rw [u.all,← fu.all] at h
  obtain ⟨z,hz,e⟩ := mem_image.mp h
  by_cases zv : z = v
  · subst z; exact dv (fv.symm.trans e)
  exact zv (u.inj hz vx ((old z zv).symm.trans e))

theorem pair (p : Common G Q c a b) (h : Point G Q c b i x)
    (ra : r ≠ a) (rb : r ≠ b) (ri : r ∈ seen G c (univ \ Q) i) :
    need G Q c b i ⊆ {a,r} := by
  have n : ({b,a,r} : Finset ℕ).card = 3 := card_eq_three.mpr ⟨_,_,_,p.ab.symm,rb.symm,ra.symm,rfl⟩
  have eq := eq_of_subset_of_card_le (insert_subset (p.flip.atRow h.iq)
    (insert_subset (p.atRow h.iq) (singleton_subset_iff.mpr ri)))
    ((card_image_le.trans (width p.m p.q h.iq)).trans n.ge)
  intro t ht
  obtain ⟨tb,h⟩ := mem_erase.mp ht
  rw [← eq] at h
  exact (mem_insert.mp h).resolve_left tb

theorem Turn.dual (u : Turn G Q c a b r i x) (jq : j ∈ Q)
    (jr : r ∉ seen G c (univ \ Q) j) :
    Turn G Q (Function.update c x r) a r b j x := by
  let f := Function.update c x r
  obtain ⟨ra,fr,bi⟩ := grow u.p u.h u.rb u.good
  have jx : x ∈ anchors G (univ \ Q) j := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp (mem_filter.mp
      (show j ∈ hits G Q (Function.update c x r) r by rwa [fr])).2
    by_cases zx : z = x
    · rwa [← zx]
    exact (jr (mem_image.mpr ⟨z,hz,(Function.update_of_ne zx ..).symm.trans eq⟩)).elim
  refine ⟨⟨u.p.m,u.p.q,u.p.pure,u.p.no,u.good,?_,ra.symm,
    (unchanged (u.h.color ▸ u.p.ab.symm) u.ra).trans u.p.left,fr⟩,
    ⟨jq,jx,Function.update_self ..,?_⟩,u.high,u.h.color ▸ mem_range.mpr
      (u.p.good.1 x (mem_anchors.mp u.h.hit).1),u.rb.symm,?_⟩
  · rintro ⟨H,n,all⟩
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (Q \ anchors G Q x).card by
      have cap : (anchors G Q x).card ≤ 3 := u.p.pure x (mem_sdiff.mp (mem_anchors.mp u.h.hit).1).2
      have := le_card_sdiff (anchors G Q x) Q
      rw [u.p.q.card_eq] at this
      omega)
    obtain ⟨vq,vn⟩ := mem_sdiff.mp hv
    obtain ⟨w,wr,e,h⟩ := mem_seen.mp (u.p.flip.atRow vq)
    have hb : b ∈ seen G f (univ \ Q) v := mem_seen.mpr
      ⟨w,wr,e,(Function.update_of_ne (show w ≠ x from fun z =>
        vn (mem_anchors.mpr ⟨vq,z ▸ e.symm⟩)) ..).trans h⟩
    unfold f at hb
    rw [all v vq,← all i u.h.iq] at hb
    exact bi hb
  · exact fun v hv vx h => jr (mem_image.mpr ⟨v,hv,(Function.update_of_ne vx ..).symm.trans h⟩)
  intro h
  obtain ⟨v,hv,e⟩ := mem_image.mp h
  obtain ⟨vr,xv⟩ := mem_anchors.mp hv
  exact u.p.good.2 _ vr _ (mem_anchors.mp u.h.hit).1 xv.symm
    (((Function.update_of_ne xv.ne.symm ..).symm.trans e).trans u.h.color.symm)

theorem Turn.reach (u : Turn G Q c a b r i x) (no : ¬ ForcedPair G Q)
    (vx : v ∈ anchors G (univ \ Q) x)
    (nv : c v ∉ need G Q c b i)
    (l : j ∈ Q \ anchors G Q x) :
    ∃ y ∈ anchors G (univ \ Q) v, y ≠ x ∧ c y = b ∧ G.Adj y j := by
  have jq := (mem_sdiff.mp l).1
  have rj := (mem_filter.mp (u.out l)).2
  have triple : ({a,b,r} : Finset ℕ).card = 3 :=
    card_eq_three.mpr ⟨_,_,_,u.p.ab,u.ra.symm,u.rb.symm,rfl⟩
  have sub : {a,b,r} ⊆ seen G c (univ \ Q) j := insert_subset (u.p.atRow jq)
    (insert_subset (u.p.flip.atRow jq) (singleton_subset_iff.mpr rj))
  have inj : Set.InjOn c (anchors G (univ \ Q) j : Set V) := by
    apply injOn_of_card_image_eq
    exact le_antisymm card_image_le ((width u.p.m u.p.q jq).trans
      (by rw [← triple]; exact card_le_card sub))
  obtain ⟨y,yh,yb⟩ := mem_image.mp (u.p.flip.atRow jq)
  have jy := (mem_anchors.mp yh).2
  have xy : x ≠ y := fun e => (mem_sdiff.mp l).2 (mem_anchors.mpr ⟨jq,e.symm ▸ jy.symm⟩)
  have yp : Point G Q c b j y :=
    ⟨jq,yh,yb,fun w hw wy eq => wy (inj hw yh (eq.trans yb.symm))⟩
  have cr : c v ∈ range 8 \ {r,b} := by rw [← u.all]; exact mem_image_of_mem c vx
  obtain ⟨cv,cn⟩ := mem_sdiff.mp cr
  simp only [mem_insert,mem_singleton,not_or] at cn
  let M := (range 8 \ {c v,b})
  have ms : 3 ≤ M.card := by
    have := le_card_sdiff ({c v,b} : Finset ℕ) (range 8)
    rw [card_pair (show c v ≠ b from cn.2),card_range] at this
    unfold M; omega
  have ai : a ∈ need G Q c b i := mem_erase.mpr ⟨u.p.ab,u.p.atRow u.h.iq⟩
  have ub : (need G Q c b i).card ≤ 2 := by
    have z : (seen G c (univ \ Q) i).card ≤ 3 := card_image_le.trans (width u.p.m u.p.q u.h.iq)
    rw [need,card_erase_of_mem (u.p.flip.atRow u.h.iq)]
    omega
  have inc : insert r (need G Q c b i) ⊆ M := by
    refine insert_subset (mem_sdiff.mpr ⟨u.rr,by simp [Ne.symm cn.1,u.rb]⟩) ?_
    intro s hs
    obtain ⟨sb,si⟩ := mem_erase.mp hs
    obtain ⟨w,wr,_,rfl⟩ := mem_seen.mp si
    have sn : c w ≠ c v := fun e => nv (e ▸ hs)
    exact mem_sdiff.mpr ⟨mem_range.mpr (u.p.good.1 _ wr),by simp [sn,sb]⟩
  obtain ⟨P,lp,pm,n⟩ := exists_subsuperset_card_eq inc ((card_insert_le ..).trans
    (Nat.add_le_add_right ub 1)) ms
  have k : Cut G Q c P := ⟨u.p.good,pm.trans sdiff_subset,n⟩
  have ap := lp (mem_insert_of_mem ai)
  have bp : b ∉ P := fun h => (mem_sdiff.mp (pm h)).2 (by simp)
  have vp : c v ∉ P := fun h => (mem_sdiff.mp (pm h)).2 (by simp)
  have bond := u.p.bond k ap bp u.h yp xy ((subset_insert ..).trans lp)
    ((pair u.p yp u.ra u.rb rj).trans (insert_subset ap (singleton_subset_iff.mpr (lp (mem_insert_self ..)))))
  obtain ⟨K,q⟩ := bond.block no
  obtain ⟨w,wk,eq⟩ := mem_image.mp (show c v ∈ K.image c by
    rw [colors k q bond.xl,u.h.color]
    exact mem_erase.mpr ⟨cn.2,mem_sdiff.mpr ⟨cv,vp⟩⟩)
  have wv := u.inj (mem_anchors.mpr ⟨(mem_filter.mp (q.sub wk)).1,q.left _ wk⟩) vx eq
  subst w
  exact ⟨y,mem_anchors.mpr ⟨(mem_anchors.mp yh).1,(q.right _ wk).symm⟩,xy.symm,yb,jy.symm⟩

theorem Turn.spread (u : Turn G Q c a b r i x) (no : ¬ ForcedPair G Q)
    (vx : v ∈ anchors G (univ \ Q) x)
    (nv : c v ∉ need G Q c b i) :
    ∃ y z, y ∈ anchors G (univ \ Q) v ∧ z ∈ anchors G (univ \ Q) v ∧
      y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ c y = b ∧ c z = b := by
  let D := Q \ anchors G Q x
  have large : 4 ≤ D.card := by
    have cap : (anchors G Q x).card ≤ 3 := u.p.pure x (mem_sdiff.mp (mem_anchors.mp u.h.hit).1).2
    have := le_card_sdiff (anchors G Q x) Q
    rw [u.p.q.card_eq] at this
    unfold D; omega
  obtain ⟨j,jd⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨y,yv,yx,yb,_⟩ := u.reach no vx nv jd
  have cap : (anchors G Q y).card ≤ 3 := u.p.pure _ (mem_sdiff.mp (mem_anchors.mp yv).1).2
  obtain ⟨w,wd,wn⟩ := exists_mem_notMem_of_card_lt_card (show (anchors G Q y).card < D.card by omega)
  obtain ⟨z,zv,zx,zb,e⟩ := u.reach no vx nv wd
  exact ⟨y,z,yv,zv,yx,zx,fun eq => wn (mem_anchors.mpr ⟨(mem_sdiff.mp wd).1,eq.symm ▸ e⟩),yb,zb⟩

theorem Turn.need_two (u : Turn G Q c a b r i x) : (need G Q c b i).card ≤ 2 := by
  have z : (seen G c (univ \ Q) i).card ≤ 3 := card_image_le.trans (width u.p.m u.p.q u.h.iq)
  rw [need,card_erase_of_mem (u.p.flip.atRow u.h.iq)]
  omega

theorem Turn.impossible (u : Turn G Q c a b r i x) (no : ¬ ForcedPair G Q) : False := by
  let f := Function.update c x r
  obtain ⟨j,jq,jn⟩ := exists_mem_notMem_of_card_lt_card
    (show (hits G Q c r).card < Q.card by rw [u.p.q.card_eq]; have := u.p.limit u.ra u.rb; omega)
  have w : Turn G Q f a r b j x := u.dual jq (fun h => jn (mem_filter.mpr ⟨jq,h⟩))
  obtain ⟨d,dc,dn⟩ := exists_mem_notMem_of_card_lt_card
    (show (need G Q c b i ∪ need G Q f r j).card < (seen G c (univ \ Q) x).card by
      have e := (card_union_le ..).trans (Nat.add_le_add u.need_two w.need_two)
      have := le_card_sdiff ({r,b} : Finset ℕ) (range 8)
      rw [card_range,card_pair u.rb] at this
      rw [u.all]; omega)
  obtain ⟨v,vx,rfl⟩ := mem_image.mp dc
  obtain ⟨nv,nv'⟩ := not_or.mp (mt mem_union.mpr dn)
  have xv := (mem_anchors.mp vx).2
  obtain ⟨y,z,yv,zv,yx,zx,yz,yb,zb⟩ := u.spread no vx nv
  have fn : f v ∉ need G Q f r j := by rw [show f v = c v from Function.update_of_ne xv.ne.symm ..]; exact nv'
  obtain ⟨l,k,lv,kv,lx,kx,lk,lr',kr'⟩ := w.spread no vx fn
  have lr : c l = r := (Function.update_of_ne lx ..).symm.trans lr'
  have kr : c k = r := (Function.update_of_ne kx ..).symm.trans kr'
  have xb := u.h.color
  have va : c v ≠ a := fun e => nv (e.symm ▸ mem_erase.mpr ⟨u.p.ab,u.p.atRow u.h.iq⟩)
  have cn : c v ∈ range 8 \ {r,b} := by rw [← u.all]; exact mem_image_of_mem c vx
  obtain ⟨cv,vn⟩ := mem_sdiff.mp cn
  simp only [mem_insert,mem_singleton,not_or] at vn
  let E : Finset V := {x,y,z,l,k}
  have sub : E ⊆ anchors G (univ \ Q) v := insert_subset
    (mem_anchors.mpr ⟨(mem_anchors.mp u.h.hit).1,xv.symm⟩)
    (insert_subset yv (insert_subset zv (insert_subset lv (singleton_subset_iff.mpr kv))))
  have size : E.card = 5 := by
    have rb := u.rb
    simp [E,Ne.symm yx,Ne.symm zx,Ne.symm lx,Ne.symm kx,lk,yz,
      show y ≠ l by grind,show y ≠ k by grind,show z ≠ l by grind,show z ≠ k by grind]
  let S := range 8 \ ({c v,b,r} : Finset ℕ)
  have many : 5 ≤ S.card := by
    have := le_card_sdiff ({c v,b,r} : Finset ℕ) (range 8)
    rw [card_range,card_eq_three.mpr ⟨_,_,_,vn.2,vn.1,u.rb.symm,rfl⟩] at this
    unfold S; omega
  have inc : S ⊆ (anchors G (univ \ Q) v \ E).image c := by
    intro d hd
    obtain ⟨dr,da⟩ := mem_sdiff.mp hd
    simp only [mem_insert,mem_singleton,not_or] at da
    obtain ⟨s,hs,cs⟩ := mem_image.mp (u.fixed vx vn.1 vn.2 va dr da.2.1 da.2.2 da.1)
    refine mem_image.mpr ⟨s,mem_sdiff.mpr ⟨hs,?_⟩,cs⟩
    simp only [E,mem_insert,mem_singleton]
    grind
  have big := (card_le_card inc).trans card_image_le
  rw [card_sdiff_of_subset sub,size] at big
  have lim : (anchors G (univ \ Q) v).card ≤ 9 := (degIn_le_degree _ _).trans (u.p.m.degree_le _)
  omega

theorem point_degree (p : Common G Q c a b) (no : ¬ ForcedPair G Q) (h : Point G Q c b i x) :
    degIn G Q x ≤ 2 := by
  by_contra! hi
  obtain ⟨r,u⟩ := turn p h hi
  exact u.impossible no

theorem sparse (p : V5.A.Rows.Frame G Q c a b) :
    (∃ i ∈ Q, ¬ Single G Q c a i) ∧ (∃ i ∈ Q, ¬ Single G Q c b i) ∧
      ∀ u, u ≠ a → u ≠ b → (hits G Q c u).card ≤ 3 := by
  rcases p.split with h|⟨u,_,_,all,_⟩
  · exact h
  obtain ⟨x,i,h,e,_⟩ := p.large (fun v hv => (all v hv).2)
  have := point_degree p.common p.no h.point
  omega

theorem saturated (p : V5.A.Rows.Frame G Q c a b) (h : Point G Q c b i x) :
    (range 8).erase b ⊆ seen G c (univ \ Q) x := by
  intro t ht
  obtain ⟨tb,tr⟩ := mem_erase.mp ht
  by_contra free
  obtain ⟨ta,fr,_⟩ := grow p.common h tb
    (recolor p.good (mem_anchors.mp h.hit).1 tr free)
  have sub : Q ⊆ hits G Q c t ∪ anchors G Q x := by
    intro v vq
    obtain ⟨w,wr,e,k⟩ := mem_seen.mp (mem_filter.mp
      (show v ∈ hits G Q (Function.update c x t) t by rwa [fr])).2
    by_cases wx : w = x
    · exact mem_union_right _ (mem_anchors.mpr ⟨vq,wx ▸ e.symm⟩)
    exact mem_union_left _ (mem_filter.mpr
      ⟨vq,mem_seen.mpr ⟨w,wr,e,(Function.update_of_ne wx ..).symm.trans k⟩⟩)
  have l := (card_le_card sub).trans (card_union_le ..)
  rw [p.q.card_eq] at l
  have := (sparse p).2.2 _ ta tb
  have z : (anchors G Q x).card ≤ 2 := point_degree p.common p.no h
  omega

end V5.C.Pivot

end

/-! ## Exchange.C.Exterior -/

section
namespace V5.C.Exterior

open Finset BK9 BK9.Reverse BK9.F BK9.MuleLists BK9.MuleLemmas
open V5.Questions V5.A.Seven V5.B.Palette V5.B.Pins V5.A.Triad V5.C.Spectrum
open V5.A.Rows V5.C.Pivot

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q D T K : Finset V} {c f : V → ℕ} {H P : Finset ℕ} {a b r t d : ℕ} {i j x y v : V}

structure Best (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    (c : V → ℕ) (a b : ℕ) : Prop extends Frame G Q c a b where
  max : ∀ f g h, Frame G Q f g h → (reps G Q f h Q).card ≤ (reps G Q c b Q).card

theorem best (p : Frame G Q c a b) : ∃ f g h, Best G Q f g h := by
  classical
  let A := fun n => ∃ f g h, Frame G Q f g h ∧ (reps G Q f h Q).card = n
  obtain ⟨f,g,h,w,e⟩ := Nat.findGreatest_spec (P := A) (p.reps Q) ⟨c,a,b,p,rfl⟩
  exact ⟨f,g,h,w,fun d l t u => e.symm ▸ Nat.le_findGreatest (P := A) (u.reps Q) ⟨d,l,t,u,rfl⟩⟩

theorem degree (p : Frame G Q c a b) (xt : x ∈ reps G Q c b Q) :
    degIn G Q x ≤ 2 := by
  obtain ⟨i,_,h⟩ := mem_reps.mp xt
  exact point_degree p.common p.no h.point

theorem Best.two (p : Best G Q c a b) : 2 ≤ (reps G Q c b Q).card := by
  let S := reps G Q c a Q ∪ reps G Q c b Q
  have hit (i) (iq : i ∈ Q) : ∃ x ∈ S, G.Adj x i := by
    rcases p.toFrame.one iq with ⟨x,hx,xa,un⟩|⟨x,hx,xb,un⟩
    · exact ⟨x,mem_union_left _ (mem_reps.mpr ⟨i,iq,iq,hx,xa,un⟩),(mem_anchors.mp hx).2.symm⟩
    exact ⟨x,mem_union_right _ (mem_reps.mpr ⟨i,iq,iq,hx,xb,un⟩),(mem_anchors.mp hx).2.symm⟩
  have l := counting hit (fun v hv => (mem_union.mp hv).elim (degree p.flip) (degree p.toFrame))
  rw [p.q.card_eq] at l
  have lim : S.card ≤ (reps G Q c a Q).card + (reps G Q c b Q).card := card_union_le ..
  have := p.max c b a p.flip
  omega

theorem Best.miss (p : Best G Q c a b) :
    ∃ j ∈ Q, ∀ x ∈ reps G Q c b Q, ¬ G.Adj j x := by
  by_contra! bad
  have l := counting (G := G) (fun i iq => by
    obtain ⟨x,h,e⟩ := bad i iq
    exact ⟨x,h,e.symm⟩) (fun _ h => degree p.toFrame h)
  rw [p.q.card_eq] at l
  have := p.toFrame.reps Q
  omega

structure Focus (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)
    (c : V → ℕ) (a b : ℕ) (P : Finset ℕ) : Prop extends Best G Q c a b where
  cut : Cut G Q c P
  ap : a ∈ P
  bp : b ∉ P
  fit : ∀ x ∈ reps G Q c b Q, ∃ i, Sole G Q c b x i ∧ low G Q c b i ⊆ P

theorem Best.focus (p : Best G Q c a b) : ∃ P, Focus G Q c a b P := by
  classical
  obtain ⟨i,iq,dup⟩ := (sparse p.toFrame).1
  obtain ⟨⟨x,hx,xb,un⟩,sub⟩ := p.dup iq dup a
  have sx : Sole G Q c b x i := ⟨iq,hx,xb,un⟩
  have ax := sx.info p.toFrame
  let T := reps G Q c b Q
  have xt : x ∈ T := mem_reps.mpr ⟨i,iq,sx⟩
  have n : (T.erase x).card ≤ 2 := by
    rw [card_erase_of_mem xt]; unfold T; have := p.toFrame.reps Q; omega
  let _ : Nonempty V := ⟨x⟩
  choose! idx hq pick using fun v (hv : v ∈ T) => mem_reps.mp hv
  let U := fun v => (low G Q c b (idx v)).erase a
  let M := (range 8).erase b
  have h (v) (hv : v ∈ T.erase x) : U v ⊆ M ∧ (U v).card ≤ 1 := by
    obtain ⟨av,s,l⟩ := (pick _ (mem_erase.mp hv).2).info p.toFrame
    exact ⟨(erase_subset ..).trans s,by unfold U; rw [card_erase_of_mem av]; omega⟩
  have hU : (T.erase x).biUnion U ⊆ M := by
    intro d hd
    obtain ⟨v,hv,du⟩ := mem_biUnion.mp hd
    exact (h v hv).1 du
  have small : ((T.erase x).biUnion U).card ≤ 2 := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 1) (fun v hv => (h v hv).2)).trans ?_)
    simpa using n
  have br : b ∈ range 8 := xb ▸ mem_range.mpr (p.good.1 x (mem_anchors.mp hx).1)
  have mn : 3 ≤ M.card := by unfold M; rw [card_erase_of_mem br,card_range]; decide
  obtain ⟨P,k,pm,sz⟩ := exists_subsuperset_card_eq (insert_subset (ax.2.1 ax.1) hU)
    ((card_insert_le ..).trans (by omega)) mn
  have ap := k (mem_insert_self ..)
  refine ⟨P,p,⟨p.good,pm.trans (erase_subset ..),sz⟩,ap,
    fun hb => (mem_erase.mp (pm hb)).1 rfl,?_⟩
  intro v hv
  by_cases vx : v = x
  · subst v
    rw [insert_eq_of_mem (mem_singleton_self a)] at sub
    exact ⟨_,sx,sub.trans (singleton_subset_iff.mpr ap)⟩
  refine ⟨_,pick v hv,?_⟩
  intro d hd
  by_cases da : d = a
  · rwa [da]
  exact k (mem_insert_of_mem (mem_biUnion.mpr
    ⟨v,mem_erase.mpr ⟨vx,hv⟩,mem_erase.mpr ⟨da,hd⟩⟩))

theorem Focus.move (p : Focus G Q c a b P) (ch : Changes G Q c P j d f) :
    ∃ t, t ∉ P ∧ Frame G Q f a t ∧ reps G Q f t Q = reps G Q c b Q := by
  obtain ⟨i,iq,dup⟩ := (sparse p.toFrame).1
  obtain ⟨⟨x,hx,xb,un⟩,sub⟩ := p.dup iq dup a
  rw [insert_eq_of_mem (mem_singleton_self a)] at sub
  have ne : ¬ Exact G Q f := by
    rintro ⟨H,n,all⟩
    have h : seen G f (univ \ Q) i ⊆ {a,f x} := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      by_cases vx : v = x
      · simp [vx]
      have va := mem_singleton.mp (sub (mem_erase.mpr ⟨un _ hv vx,mem_image_of_mem c hv⟩))
      exact mem_insert.mpr (.inl ((ch.fix _ (mem_filter.mpr
        ⟨(mem_anchors.mp hv).1,va.symm ▸ p.ap⟩)).trans va))
    have k := (card_le_card h).trans (card_insert_le ..)
    rw [all i iq,n,card_singleton] at k
    contradiction
  obtain ⟨u,w,uw,hu,hw⟩ := Regular.two p.m p.q p.common.no ch.good
  have only (v) (vp : v ∈ P) (h : hits G Q f v = Q) : v = a := by
    by_contra va
    have := (sparse p.toFrame).2.2 v va (fun e => p.bp (e ▸ vp))
    have := p.common.growth ch vp h
    omega
  obtain ⟨t,tp,ft⟩ : ∃ t, t ∉ P ∧ hits G Q f t = Q := by
    by_cases up : u ∈ P
    · exact ⟨w,fun wp => uw ((only _ up hu).trans (only _ wp hw).symm),hw⟩
    exact ⟨u,up,hu⟩
  have q : Frame G Q f a t := by
    refine ⟨p.m,p.q,p.pure,p.no,ch.good,ne,fun e => tp (e ▸ p.ap),?_⟩
    intro l lq
    obtain ⟨z,zr,e,k⟩ := mem_seen.mp (p.common.atRow lq)
    exact insert_subset (mem_seen.mpr ⟨z,zr,e,(ch.fix _ (mem_filter.mpr ⟨zr,k.symm ▸ p.ap⟩)).trans k⟩)
      (singleton_subset_iff.mpr (mem_filter.mp (show l ∈ hits G Q f t by rwa [ft])).2)
  refine ⟨t,tp,q,(eq_of_subset_of_card_le ?_ (p.max _ _ _ q)).symm⟩
  intro v hv
  obtain ⟨l,h,s⟩ := p.fit v hv
  refine mem_reps.mpr ⟨l,h.iq,h.iq,h.hx,h.hold s ch tp ft,?_⟩
  intro z hz zv zt
  have zp := s (mem_erase.mpr ⟨h.un z hz zv,mem_image_of_mem c hz⟩)
  exact tp (((ch.fix _ (mem_filter.mpr ⟨(mem_anchors.mp hz).1,zp⟩)).symm.trans zt) ▸ zp)

theorem Focus.more (p : Focus G Q c a b P)
    (jq : j ∈ Q) (miss : ∀ x ∈ reps G Q c b Q, ¬ G.Adj j x) :
    ∃ y z, y ∈ anchors G (univ \ Q) j ∧ z ∈ anchors G (univ \ Q) j ∧
      y ≠ z ∧ c y = b ∧ c z = b ∧ ∀ f t, Frame G Q f a t →
      reps G Q f t Q = reps G Q c b Q → (∀ v ∈ front Q c P, f v = c v) →
      f y = t ∧ f z = t := by
  obtain ⟨y,hy,yb⟩ := mem_image.mp (p.common.flip.atRow jq)
  obtain ⟨z,hz,zy,zb⟩ : ∃ z ∈ anchors G (univ \ Q) j, z ≠ y ∧ c z = b := by
    by_contra! un
    exact miss y (mem_reps.mpr ⟨j,jq,jq,hy,yb,un⟩) (mem_anchors.mp hy).2
  obtain ⟨w,hw,wa⟩ := mem_image.mp (p.common.atRow jq)
  have wy : w ≠ y := fun e => p.ab (wa.symm.trans ((congrArg c e).trans yb))
  have wz : w ≠ z := fun e => p.ab (wa.symm.trans ((congrArg c e).trans zb))
  have tri : ({w,z,y} : Finset V).card = 3 := card_eq_three.mpr ⟨_,_,_,wz,wy,zy,rfl⟩
  have eq := eq_of_subset_of_card_le (insert_subset hw (insert_subset hz (singleton_subset_iff.mpr hy)))
    ((width p.m p.q jq).trans tri.ge)
  refine ⟨y,z,hy,hz,zy.symm,yb,zb,?_⟩
  intro f t q e fix
  have fw := (fix w (mem_filter.mpr ⟨(mem_anchors.mp hw).1,wa.symm ▸ p.ap⟩)).trans wa
  have tw : f w ≠ t := fun l => q.ab (fw.symm.trans l)
  obtain ⟨v,hv,hvt⟩ := mem_image.mp (q.common.flip.atRow jq)
  obtain ⟨l,hl,lv,hlt⟩ : ∃ l ∈ anchors G (univ \ Q) j, l ≠ v ∧ f l = t := by
    by_contra! un
    exact miss v (e ▸ mem_reps.mpr ⟨j,jq,jq,hv,hvt,un⟩) (mem_anchors.mp hv).2
  rw [← eq] at hv hl
  simp only [mem_insert,mem_singleton] at hv hl
  grind

theorem Focus.impossible (p : Focus G Q c a b P) : False := by
  obtain ⟨j,jq,miss⟩ := p.toBest.miss
  obtain ⟨y,z,hy,hz,yz,yb,zb,more⟩ := p.more jq miss
  let T := reps G Q c b Q
  let S := insert y (insert z T)
  have yn : y ∉ T := fun h => miss y h (mem_anchors.mp hy).2
  have zn : z ∉ T := fun h => miss z h (mem_anchors.mp hz).2
  obtain ⟨x,w,xt,wt,xw⟩ := one_lt_card_iff.mp (show 1 < T.card from p.toBest.two)
  have xs : x ∈ S := mem_insert_of_mem (mem_insert_of_mem xt)
  have ws : w ∈ S := mem_insert_of_mem (mem_insert_of_mem wt)
  have ys : y ∈ S := mem_insert_self ..
  have zs : z ∈ S := mem_insert_of_mem (mem_insert_self ..)
  have data (v) (vs : v ∈ S) : v ∈ univ \ Q ∧ c v = b ∧ Port G Q v := by
    rcases mem_insert.mp vs with rfl|v
    · exact ⟨(mem_anchors.mp hy).1,yb,j,jq,(mem_anchors.mp hy).2⟩
    rcases mem_insert.mp v with rfl|vt
    · exact ⟨(mem_anchors.mp hz).1,zb,j,jq,(mem_anchors.mp hz).2⟩
    obtain ⟨i,h,_⟩ := p.fit _ vt
    exact ⟨(mem_anchors.mp h.hx).1,h.xb,h.point.port⟩
  have lock (l : V) (f) (ch : Changes G Q c P l a f) :
      ∃ t, t ∉ P ∧ ∀ v ∈ S, f v = t := by
    obtain ⟨t,tp,q,e⟩ := p.move ch
    obtain ⟨fy,fz⟩ := more f t q e ch.fix
    refine ⟨t,tp,?_⟩
    intro v vs
    rcases mem_insert.mp vs with rfl|h
    · exact fy
    rcases mem_insert.mp h with rfl|vt
    · exact fz
    obtain ⟨i,_,k⟩ := mem_reps.mp (show v ∈ reps G Q f t Q by rwa [e])
    exact k.xb
  have small (v) (vs : v ∈ S) : (anchors G Q v).card ≤ 3 :=
    p.pure v (mem_sdiff.mp (data _ vs).1).2
  have inside (v) (vs : v ∈ S) : v ∈ back Q c P :=
    mem_filter.mpr ⟨(data _ vs).1,by rw [(data _ vs).2.1]; exact p.bp⟩
  have link (v) (vs : v ∈ S) (ne : x ≠ v) : Bond G Q c P x v := by
    obtain ⟨l,lq,ln⟩ := exists_mem_notMem_of_card_lt_card
      (show (anchors G Q x ∪ anchors G Q v).card < Q.card by
        rw [p.q.card_eq]
        exact lt_of_le_of_lt ((card_union_le ..).trans (Nat.add_le_add (small x xs) (small v vs))) (by decide))
    apply tie p.cut p.m lq p.ap (inside _ xs) (inside _ vs) ne (data _ xs).2.2 (data _ vs).2.2
      (fun e => ln (mem_union_left _ (mem_anchors.mpr ⟨lq,e.symm⟩)))
      (fun e => ln (mem_union_right _ (mem_anchors.mpr ⟨lq,e.symm⟩)))
    intro f ch
    obtain ⟨t,tp,eq⟩ := lock l f ch
    rw [eq _ xs,eq _ vs]
    exact ⟨tp,tp,rfl⟩
  exact p.no (triad p.cut p.cut p.cut (link _ ws xw) (link _ ys (fun e => yn (e ▸ xt)))
    (link _ zs (fun e => zn (e ▸ xt))) (by rw [union_self,union_self,p.cut.size]; decide)
    (fun e => yn (e ▸ wt)) (fun e => zn (e ▸ wt)) yz
    ((data _ ws).2.1.trans (data _ xs).2.1.symm) (yb.trans (data _ xs).2.1.symm)
    (zb.trans (data _ xs).2.1.symm))

theorem seven (m : Minimum G) (q : G.IsNClique 7 Q) (s : BK9.F.Pure G Q) : ForcedPair G Q := by
  by_contra no
  obtain ⟨c,a,b,u⟩ := Regular.start m q s (fun h => no (Orbit.shift m q s h))
  have p : Frame G Q c a b := ⟨m,q,s,no,u.good,u.loose,u.ab,fun _ iq =>
    insert_subset (u.atRow iq) (singleton_subset_iff.mpr (u.flip.atRow iq))⟩
  obtain ⟨_,_,_,p⟩ := best p
  obtain ⟨_,h⟩ := p.focus
  exact h.impossible

theorem exterior : ExteriorFive := by
  intro V _ _ G _ m Q h
  rcases h with q|⟨q,s,_⟩
  · exact Binding.exterior_eight m q
  exact seven m q s

theorem seven_free (m : Minimum G) (free : G.CliqueFree 8) (q : G.IsNClique 7 Q) :
    ForcedPair G Q := by
  rcases classify m q with s|⟨K,h⟩|⟨K,a,b,rfl,u,_⟩
  · exact seven m q s
  · exact (free K h).elim
  exact V5.A.Fork.forced m u (subset_insert ..)
    (insert_subset (mem_insert_self ..) ((subset_insert ..).trans (subset_insert ..)))

theorem minimum (m : Minimum G) :
    ∃ Q, (G.IsNClique 8 Q ∨ G.CliqueFree 8 ∧ G.IsNClique 7 Q) ∧ ForcedPair G Q := by
  by_cases h : ∃ K, G.IsNClique 8 K
  · obtain ⟨K,k⟩ := h
    exact ⟨K,.inl k,Binding.exterior_eight m k⟩
  obtain ⟨Q,q⟩ := minimum_seven m
  have f : G.CliqueFree 8 := fun K k => h ⟨K,k⟩
  exact ⟨Q,.inr ⟨f,q⟩,seven_free m f q⟩

def Need : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Mule G → ∀ Q, (G.IsNClique 8 Q ∨ G.CliqueFree 8 ∧ G.IsNClique 7 Q) → ¬ ForcedPair G Q

theorem sufficient (need : Need) : BK9.Statement := by
  apply V5.via_minimality
  intro V _ _ G _ m
  obtain ⟨Q,q,p⟩ := minimum (minimum_of_mule m)
  exact need V G m Q q p

end V5.C.Exterior

end

/-! ## Exchange.A.Fence -/

section
namespace V5.A.Fence
open Finset BK9 BK9.F BK9.Reverse BK9.MuleLists
open V5.C.Spectrum V5.C.Match

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Q A B U S L R X Y : Finset V} {i j k l x y : V}
    {J H : V → V → Prop}

def tips (G : SimpleGraph V) [DecidableRel G.Adj] (Q U : Finset V) :=
  U.biUnion (anchors G (univ \ Q))

structure Link (X : Finset V) (J : V → V → Prop) : Prop where
  sym : ∀ v w, J v w → J w v
  ne : ∀ v w, J v w → v ≠ w
  one : ∀ v w z, J v w → J v z → w = z
  mem : ∀ v w, J v w → v ∈ X

omit [Fintype V] in
theorem Link.join (a : Link X J) (b : Link Y H) (d : Disjoint X Y) :
    Link (X ∪ Y) (fun v w => J v w ∨ H v w) := by
  refine ⟨fun v w h => h.imp (a.sym v w) (b.sym v w),
    fun v w h => h.elim (a.ne v w) (b.ne v w),?_,
    fun v w h => h.elim (fun m => mem_union_left _ (a.mem _ _ m))
      (fun m => mem_union_right _ (b.mem _ _ m))⟩
  intro v w z h k
  rcases h with h|h <;> rcases k with k|k
  · exact a.one _ _ _ h k
  · exact (disjoint_left.mp d (a.mem _ _ h) (b.mem _ _ k)).elim
  · exact (disjoint_left.mp d (a.mem _ _ k) (b.mem _ _ h)).elim
  exact b.one _ _ _ h k

def cross (L R : Finset V) (v w : V) := (v ∈ L ∧ w ∈ R) ∨ (w ∈ L ∧ v ∈ R)

omit [Fintype V] in
theorem link (d : Disjoint L R) (l : L.card ≤ 1) (r : R.card ≤ 1) :
    Link (L ∪ R) (cross L R) := by
  refine ⟨fun v w h => h.symm,?_,?_,?_⟩
  · rintro v w h rfl
    exact disjoint_left.mp d (h.elim And.left And.left) (h.elim And.right And.right)
  · intro v w z h k
    rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rcases k with ⟨u,t⟩|⟨u,t⟩
    · exact card_le_one.mp r _ b _ t
    · exact (disjoint_left.mp d a t).elim
    · exact (disjoint_left.mp d u b).elim
    exact card_le_one.mp l _ a _ u
  intro v w h
  exact h.elim (fun a => mem_union_left _ a.1) (fun a => mem_union_right _ a.2)

def Thin (G : SimpleGraph V) [DecidableRel G.Adj] (Q A : Finset V) : Prop :=
  A ⊆ Q ∧ ∃ L ⊆ tips G Q A, L.card ≤ 1 ∧ ∃ J,
    Link (tips G Q A \ L) J ∧
    ∀ c, Good G c (univ \ Q) → (∀ v w, J v w → c v ≠ c w) →
      ∀ b, A ⊆ hits G Q c b → b ∈ L.image c

theorem tips_disjoint (m : Minimum G) (q : G.IsNClique 8 Q) (a : A ⊆ Q) (b : B ⊆ Q)
    (d : Disjoint A B) : Disjoint (tips G Q A) (tips G Q B) := by
  intro U h k v hv
  obtain ⟨i,ia,iv⟩ := mem_biUnion.mp (h hv)
  obtain ⟨j,jb,jv⟩ := mem_biUnion.mp (k hv)
  exact (C.Binding.separate m q (a ia) (b jb)
    (fun e => disjoint_left.mp d (e ▸ ia) jb) iv (mem_anchors.mp jv).2).elim

theorem color (m : Minimum G) (q : G.IsNClique 8 Q)
    (s : X ⊆ tips G Q Q) (a : Link X J) :
    ∃ c, Good G c (univ \ Q) ∧ ∀ v w, J v w → c v ≠ c w := by
  obtain ⟨i,iq⟩ := card_pos.mp (show 0 < Q.card by rw [q.card_eq]; decide)
  have proper : univ \ Q ≠ univ := fun e =>
    (mem_sdiff.mp (show i ∈ univ \ Q by rw [e]; simp)).2 iq
  have sub (v) (h : v ∈ X) : v ∈ univ \ Q ∧ degIn G (univ \ Q) v ≤ 8 := by
    obtain ⟨j,jq,e⟩ := mem_biUnion.mp (s h)
    obtain ⟨r,k⟩ := mem_anchors.mp e
    have pos : 0 < degIn G Q v := degIn_pos_iff.mpr ⟨j,jq,k.symm⟩
    have := MuleLemmas.deg_compl m.childMinimal Q v
    exact ⟨r,by omega⟩
  obtain ⟨c,gc,h⟩ := extend_matching m.childMinimal proper a.sym
    (fun v h => a.ne _ _ h rfl) a.one (fun v _ w _ k => (sub _ (a.mem v w k)).2)
  exact ⟨c,gc,fun v w l => h v (sub _ (a.mem _ _ l)).1 w (sub _ (a.mem _ _ (a.sym _ _ l))).1 l⟩

theorem Thin.meet (m : Minimum G) (q : G.IsNClique 8 Q)
    (a : Thin G Q A) (b : Thin G Q B) (d : Disjoint A B) : False := by
  obtain ⟨aq,L,ls,ln,J,hJ,j⟩ := a
  obtain ⟨bq,R,rs,rn,H,hH,h⟩ := b
  have dis := tips_disjoint m q aq bq d
  have l := link ((dis.mono_left ls).mono_right rs) ln rn
  have k := hJ.join hH ((dis.mono_left sdiff_subset).mono_right sdiff_subset)
  have d' : Disjoint ((tips G Q A \ L) ∪ (tips G Q B \ R)) (L ∪ R) := by
    refine disjoint_left.mpr ?_
    intro v hv hw
    rcases mem_union.mp hv with u|u <;> rcases mem_union.mp hw with r|r
    · exact (mem_sdiff.mp u).2 r
    · exact disjoint_left.mp dis (mem_sdiff.mp u).1 (rs r)
    · exact disjoint_left.mp dis (ls r) (mem_sdiff.mp u).1
    exact (mem_sdiff.mp u).2 r
  have sub : tips G Q A ∪ tips G Q B ⊆ tips G Q Q := by
    intro v hv
    rcases mem_union.mp hv with u|u
    · obtain ⟨i,hi,e⟩ := mem_biUnion.mp u
      exact mem_biUnion.mpr ⟨i,aq hi,e⟩
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp u
    exact mem_biUnion.mpr ⟨i,bq hi,e⟩
  obtain ⟨c,gc,neq⟩ := color m q ((union_subset
    (union_subset_union sdiff_subset sdiff_subset) (union_subset_union ls rs)).trans sub)
    (k.join l d')
  have f := j c gc (fun _ _ z => neq _ _ (.inl (.inl z)))
  have g := h c gc (fun _ _ z => neq _ _ (.inl (.inr z)))
  rcases common m q gc with ⟨t,tq⟩ | ⟨t,u,ne,n⟩
  · obtain ⟨x,xl,e⟩ := mem_image.mp (f t (by rwa [tq]))
    obtain ⟨y,yr,r⟩ := mem_image.mp (g t (by rwa [tq]))
    exact neq x y (.inr (.inl ⟨xl,yr⟩)) (e.trans r.symm)
  let W := hits G Q c t ∩ hits G Q c u
  have small : (Q \ W).card ≤ 1 := by
    rw [card_sdiff_of_subset (inter_subset_left.trans hit_sub),q.card_eq]
    omega
  by_cases v : A ⊆ W
  · exact ne (card_le_one.mp (card_image_le.trans ln) _ (f t (v.trans inter_subset_left))
      _ (f u (v.trans inter_subset_right)))
  by_cases w : B ⊆ W
  · exact ne (card_le_one.mp (card_image_le.trans rn) _ (g t (w.trans inter_subset_left))
      _ (g u (w.trans inter_subset_right)))
  obtain ⟨x,xa,xw⟩ := not_subset.mp v
  obtain ⟨y,yb,yw⟩ := not_subset.mp w
  have e := card_le_one.mp small x (mem_sdiff.mpr ⟨aq xa,xw⟩) y (mem_sdiff.mpr ⟨bq yb,yw⟩)
  exact disjoint_left.mp d (e ▸ xa) yb

theorem single (iq : i ∈ Q) (one : degIn G (univ \ Q) i ≤ 1) : Thin G Q {i} := by
  refine ⟨singleton_subset_iff.mpr iq,anchors G (univ \ Q) i,?_,one,fun _ _ => False,?_,?_⟩
  · intro v hv
    exact mem_biUnion.mpr ⟨_,mem_singleton_self _,hv⟩
  · exact ⟨fun _ _ => id,fun _ _ h => h.elim,fun _ _ _ h => h.elim,fun _ _ h => h.elim⟩
  intro c _ _ t h
  exact (mem_filter.mp (h (mem_singleton_self _))).2

theorem between (m : Minimum G) (q : G.IsNClique 8 Q) (iq : i ∈ Q) (jq : j ∈ Q) (ij : i ≠ j)
    (ix : x ∈ anchors G (univ \ Q) i) (jy : y ∈ anchors G (univ \ Q) j) (e : G.Adj x y) :
    Thin G Q {i,j} := by
  let U := anchors G (univ \ Q) i
  let W := anchors G (univ \ Q) j
  let L := U.erase x
  let R := W.erase y
  have us : U ⊆ tips G Q {i,j} := fun _ h => mem_biUnion.mpr ⟨i,by simp,h⟩
  have ws : W ⊆ tips G Q {i,j} := fun _ h => mem_biUnion.mpr ⟨j,by simp,h⟩
  have dis : Disjoint U W := disjoint_left.mpr fun _ h k =>
    C.Binding.separate m q iq jq ij h (mem_anchors.mp k).2
  have one (v) (vq : v ∈ Q) (w) (h : w ∈ anchors G (univ \ Q) v) :
      ((anchors G (univ \ Q) v).erase w).card ≤ 1 := by
    rw [card_erase_of_mem h]
    have b := outer q vq
    have := m.degree_le v
    unfold degIn at b
    omega
  have lr := link (show Disjoint {x} R from disjoint_left.mpr (fun v p h => disjoint_left.mp dis (show v ∈ U by rw [mem_singleton.mp p]; exact ix) (mem_erase.mp h).2))
    (by simp : ({x} : Finset V).card ≤ 1) (one j jq y jy)
  have sub : {x} ∪ R ⊆ tips G Q {i,j} \ L := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · rw [mem_singleton.mp h]
      exact mem_sdiff.mpr ⟨us ix,notMem_erase _ _⟩
    exact mem_sdiff.mpr ⟨ws (mem_erase.mp h).2,fun z =>
      disjoint_left.mp dis (mem_erase.mp z).2 (mem_erase.mp h).2⟩
  refine ⟨insert_subset iq (singleton_subset_iff.mpr jq),L,(erase_subset ..).trans us,
    one i iq x ix,cross {x} R,⟨lr.sym,lr.ne,lr.one,fun _ _ l => sub (lr.mem _ _ l)⟩,?_⟩
  intro c gc neq b h
  obtain ⟨v,hv,cv⟩ := mem_image.mp (mem_filter.mp (h (show i ∈ ({i,j} : Finset V) by simp))).2
  obtain ⟨w,hw,cw⟩ := mem_image.mp (mem_filter.mp (h (show j ∈ ({i,j} : Finset V) by simp))).2
  refine mem_image.mpr ⟨v,mem_erase.mpr ⟨?_,hv⟩,cv⟩
  rintro rfl
  by_cases l : w = y
  · subst w
    exact gc.2 _ (mem_anchors.mp ix).1 _ (mem_anchors.mp jy).1 e (cv.trans cw.symm)
  exact neq _ _ (.inl ⟨mem_singleton_self _,mem_erase.mpr ⟨l,hw⟩⟩) (cv.trans cw.symm)

theorem clean (m : Minimum G) (q : G.IsNClique 8 Q) :
    ∃ D ⊆ Q, 6 ≤ D.card ∧ (∀ i ∈ D, degIn G (univ \ Q) i = 2) ∧
      ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ x ∈ anchors G (univ \ Q) i,
        ∀ y ∈ anchors G (univ \ Q) j, ¬ G.Adj x y := by
  have pick : ∃ U ⊆ Q, U.card ≤ 2 ∧
      ∀ A ⊆ Q \ U, A.card ≤ 2 → ¬ Thin G Q A := by
    by_cases h : ∃ U, U.card ≤ 2 ∧ Thin G Q U
    · obtain ⟨U,n,u⟩ := h
      exact ⟨U,u.1,n,fun A s _ a => u.meet m q a
        (disjoint_right.mpr fun v hv => (mem_sdiff.mp (s hv)).2)⟩
    exact ⟨∅,empty_subset _,by simp,fun A _ n a => h ⟨A,n,a⟩⟩
  obtain ⟨U,us,n,h⟩ := pick
  refine ⟨Q \ U,sdiff_subset,by rw [card_sdiff_of_subset us,q.card_eq]; omega,?_,?_⟩
  · intro v hv
    have z := (mem_sdiff.mp hv).1
    have a := outer q z
    have := m.degree_le v
    have e := h _ (singleton_subset_iff.mpr hv) (by simp)
    have b : ¬ degIn G (univ \ Q) v ≤ 1 := fun r => e (single z r)
    omega
  intro i hi j hj ne x ix y jy xy
  exact h _ (insert_subset hi (singleton_subset_iff.mpr hj)) (by rw [card_pair ne])
    (between m q (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 ne ix jy xy)

theorem clique (m : Minimum G) (q : G.IsNClique 8 Q)
    {n : ℕ} (k : G.IsNClique n S) (d : Disjoint Q S) :
    (Q.filter (fun v => 0 < degIn G S v)).card ≤ 3 := by
  let U := Q.filter fun v => 0 < degIn G S v
  have a {v w} (h : v ∈ U) (t : w ∈ U) (ne : v ≠ w) : Thin G Q {v,w} := by
    obtain ⟨vq,p⟩ := mem_filter.mp h
    obtain ⟨wq,r⟩ := mem_filter.mp t
    obtain ⟨x,xs,vx⟩ := degIn_pos_iff.mp p
    obtain ⟨y,ys,wy⟩ := degIn_pos_iff.mp r
    have ix : x ∈ anchors G (univ \ Q) v := mem_anchors.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp d xs⟩,vx⟩
    have jy : y ∈ anchors G (univ \ Q) w := mem_anchors.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp d ys⟩,wy⟩
    exact between m q vq wq ne ix jy
      (k.isClique xs ys (fun e => C.Binding.separate m q vq wq ne ix (e.symm ▸ wy)))
  by_contra! big
  obtain ⟨D,s,n⟩ := exists_subset_card_eq big
  obtain ⟨v,w,x,y,vw,vx,vy,wx,wy,xy,e⟩ := card_eq_four.mp n
  have hv : v ∈ D := by rw [e]; simp
  have hw : w ∈ D := by rw [e]; simp
  have hx : x ∈ D := by rw [e]; simp
  have hy : y ∈ D := by rw [e]; simp
  exact Thin.meet m q (a (s hv) (s hw) vw) (a (s hx) (s hy) xy) (by
    rw [disjoint_left]; simp only [mem_insert,mem_singleton]; grind)

end V5.A.Fence

end

/-! ## Exchange.C.Press -/

section
namespace V5.C.Press

open Finset BK9 BK9.Reverse BK9.F BK9.MuleLists BK9.K6Free V5.C.Spectrum V5.B.Rings

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q J T L : Finset V} {i j x : V} {c : V → ℕ}

def Group (G : SimpleGraph V) [DecidableRel G.Adj] (Q J T : Finset V) (j : V) : Prop :=
  Indep G J ∧ j ∈ Q ∧ j ∈ J ∧ T ⊆ Q.erase j ∧ 3 ≤ T.card ∧
    ∀ i ∈ T, ∃ x ∈ anchors G (univ \ Q) i, x ∈ J

def outside (Q J : Finset V) : Finset V := (univ \ Q) \ J

def singles (G : SimpleGraph V) [DecidableRel G.Adj] (Q J T : Finset V) (j : V) :=
  (outside Q J).filter fun x => G.degree x = 9 ∧ degIn G J x = 1 ∧
    ∀ i ∈ Q, G.Adj i x → i = j ∨ i ∈ T

theorem Group.pick (p : Group G Q J T j) (m : Minimum G) (q : G.IsNClique 8 Q)
    (b : ∀ v ∈ outside Q J, c v < 7)
    (r : ∀ v ∈ outside Q J, ∀ w ∈ outside Q J, G.Adj v w → c v ≠ c w) :
    ∃ d, ∀ i ∈ T, ∃ x ∈ anchors G (outside Q J) i, c x = d := by
  let g (x : V) := if x ∈ J then 7 else c x
  have gc : Good G g (univ \ Q) := by
    constructor
    · intro v hv
      by_cases z : v ∈ J
      · simp [g,z]
      rw [show g v = c v from ite_eq_right z]
      exact (b v (mem_sdiff.mpr ⟨hv,z⟩)).trans (by decide)
    intro v hv w hw e
    by_cases a : v ∈ J <;> by_cases l : w ∈ J <;> simp only [g,a,l,ite_true,ite_false]
    · exact (p.1 _ a _ l e).elim
    · exact (b w (mem_sdiff.mpr ⟨hw,l⟩)).ne'
    · exact (b v (mem_sdiff.mpr ⟨hv,a⟩)).ne
    exact r _ (mem_sdiff.mpr ⟨hv,a⟩) _ (mem_sdiff.mpr ⟨hw,l⟩) e
  have off : j ∉ hits G Q g 7 := by
    intro h
    obtain ⟨v,hv,e,vg⟩ := mem_seen.mp (mem_filter.mp h).2
    have n : v ∉ J := fun vj => p.1 j p.2.2.1 v vj e
    exact (b v (mem_sdiff.mpr ⟨hv,n⟩)).ne ((ite_eq_right n : g v = c v).symm.trans vg)
  have sub : T ⊆ Q.erase j := p.2.2.2.1
  have inj : T ⊆ hits G Q g 7 := by
    intro i hi
    obtain ⟨v,hv,hj⟩ := p.2.2.2.2.2 i hi
    exact mem_filter.mpr ⟨(mem_erase.mp (sub hi)).2,mem_image.mpr ⟨v,hv,ite_eq_left hj⟩⟩
  have pass (d) (dn : d ≠ 7) (s : T ⊆ hits G Q g d) :
      ∃ d, ∀ i ∈ T, ∃ x ∈ anchors G (outside Q J) i, c x = d := by
    refine ⟨d,fun i hi => ?_⟩
    obtain ⟨x,xr,e,z⟩ := mem_seen.mp (mem_filter.mp (s hi)).2
    have xj : x ∉ J := fun t => dn (z.symm.trans (ite_eq_left t))
    exact ⟨x,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨xr,xj⟩,e⟩,(ite_eq_right xj : g x = c x).symm.trans z⟩
  rcases common m q gc with ⟨d,h⟩|⟨d,a,ne,n⟩
  · have dn : d ≠ 7 := by rintro rfl; exact off (by rw [h]; exact p.2.1)
    exact pass d dn (by rw [h]; exact sub.trans (erase_subset ..))
  have cover (t) (l : 7 ≤ (hits G Q g 7 ∩ hits G Q g t).card) :
      T ⊆ hits G Q g t := by
    have inc : hits G Q g 7 ∩ hits G Q g t ⊆ Q.erase j := fun v h =>
      mem_erase.mpr ⟨fun e => off (e ▸ (mem_inter.mp h).1),hit_sub (mem_inter.mp h).1⟩
    have eq := eq_of_subset_of_card_le inc (by rw [card_erase_of_mem p.2.1,q.card_eq]; exact l)
    exact sub.trans (by rw [← eq]; exact inter_subset_right)
  by_cases dn : d = 7
  · subst d
    exact pass a ne.symm (cover a n)
  by_cases an : a = 7
  · subst a
    exact pass d ne (cover d (by rwa [inter_comm]))
  have s := card_le_card (union_subset (sub.trans (erase_subset ..))
    (show hits G Q g d ∩ hits G Q g a ⊆ Q from inter_subset_left.trans hit_sub))
  rw [q.card_eq] at s
  have := card_union_add_card_inter T (hits G Q g d ∩ hits G Q g a)
  have := p.2.2.2.2.1
  obtain ⟨i,h⟩ := card_pos.mp (show 0 < (T ∩ (hits G Q g d ∩ hits G Q g a)).card by omega)
  obtain ⟨it,ih⟩ := mem_inter.mp h
  obtain ⟨u,v⟩ := mem_inter.mp ih
  have l := width (g := g) m q (hit_sub u)
  have k := (card_le_card (show {d,a,7} ⊆ seen G g (univ \ Q) i from
    insert_subset (mem_filter.mp u).2 (insert_subset (mem_filter.mp v).2
      (singleton_subset_iff.mpr (mem_filter.mp (inj it)).2)))).trans l
  rw [card_insert_of_notMem (by simp [ne,dn]),card_pair an] at k
  contradiction

theorem Group.small (p : Group G Q J T j) (m : Minimum G) (q : G.IsNClique 8 Q)
    (h : i ∈ T) : (anchors G (outside Q J) i).card ≤ 1 := by
  obtain ⟨x,t,u⟩ := p.2.2.2.2.2 i h
  have inc : anchors G (outside Q J) i ⊆ (anchors G (univ \ Q) i).erase x := by
    intro v hv
    obtain ⟨r,e⟩ := mem_anchors.mp hv
    exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp r).2 (eq ▸ u),
      mem_anchors.mpr ⟨(mem_sdiff.mp r).1,e⟩⟩
  have lim := card_le_card inc
  rw [card_erase_of_mem t] at lim
  have := outer q (mem_erase.mp (p.2.2.2.1 h)).2
  have := m.degree_le i
  unfold degIn at *
  omega

theorem Group.tied (p : Group G Q J T j) (m : Minimum G) (q : G.IsNClique 8 Q)
    (col : ColOn G (outside Q J) 7) :
    ∃ X ⊆ outside Q J, 3 ≤ X.card ∧ (∀ x ∈ X, ∃ i ∈ T, G.Adj i x) ∧
      ∀ c : V → ℕ, (∀ v ∈ outside Q J, c v < 7) →
        (∀ v ∈ outside Q J, ∀ w ∈ outside Q J, G.Adj v w → c v ≠ c w) →
          ∀ x ∈ X, ∀ y ∈ X, c x = c y := by
  classical
  obtain ⟨_,b,r⟩ := col
  obtain ⟨_,z⟩ := p.pick m q b r
  choose! f hf _ using z
  have inj : Set.InjOn f (T : Set V) := by
    intro i hi k hk e
    obtain ⟨v,a⟩ := mem_anchors.mp (hf _ hi)
    have g := (mem_anchors.mp (hf _ hk)).2
    rw [← e] at g
    by_contra ne
    exact Binding.separate m q (mem_erase.mp (p.2.2.2.1 hi)).2
      (mem_erase.mp (p.2.2.2.1 hk)).2 ne (mem_anchors.mpr ⟨(mem_sdiff.mp v).1,a⟩) g
  refine ⟨T.image f,?_,by rw [card_image_iff.mpr inj]; exact p.2.2.2.2.1,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_anchors.mp (hf _ hi)).1
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨i,hi,(mem_anchors.mp (hf _ hi)).2⟩
  intro c b r
  obtain ⟨d,u⟩ := p.pick m q b r
  have same (x) (h : x ∈ T.image f) : c x = d := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨t,ht,e⟩ := u i hi
    rwa [card_le_one.mp (p.small m q hi) _ (hf _ hi) _ ht]
  exact fun _ hx _ hy => (same _ hx).trans (same _ hy).symm

theorem Group.limits (p : Group G Q J T j) (m : Minimum G) (q : G.IsNClique 8 Q)
    (dom : ∀ v ∉ J, 1 ≤ degIn G J v)
    {X : Finset V} (sub : ∀ x ∈ X, ∃ i ∈ T, G.Adj i x)
    (h : x ∈ outside Q J) :
    degIn G (outside Q J) x + (if x ∈ X then 1 else 0) ≤ 7 + 1 ∧
      (degIn G (outside Q J) x + (if x ∈ X then 1 else 0) = 7 + 1 →
        x ∈ singles G Q J T j) := by
  let R := Q.erase j
  have xr : x ∈ univ \ Q := (mem_sdiff.mp h).1
  have dj : Disjoint R J := by
    apply disjoint_left.mpr
    intro v hv vj
    obtain ⟨ne,vq⟩ := mem_erase.mp hv
    exact p.1 v vj _ p.2.2.1 (q.isClique vq p.2.1 ne)
  have d : Disjoint (outside Q J) (R ∪ J) := by
    apply disjoint_left.mpr
    intro v hv g
    exact (mem_union.mp g).elim (fun t =>
      (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (mem_erase.mp t).2) (mem_sdiff.mp hv).2
  have b := degIn_le_degree (G := G) (outside Q J ∪ (R ∪ J)) x
  rw [degIn_union d,degIn_union dj] at b
  have main : (if x ∈ X then 1 else 0) ≤ degIn G R x := by
    split
    · obtain ⟨i,hi,a⟩ := sub x ‹_›
      exact degIn_pos_iff.mpr ⟨i,p.2.2.2.1 hi,a.symm⟩
    exact Nat.zero_le _
  have := dom _ (mem_sdiff.mp h).2
  have := m.degree_le x
  refine ⟨by omega,fun e => mem_filter.mpr ⟨h,by omega,by omega,?_⟩⟩
  intro i hi a
  by_cases ne : i = j
  · exact .inl ne
  have pos : 0 < degIn G R x := degIn_pos_iff.mpr ⟨i,mem_erase.mpr ⟨ne,hi⟩,a.symm⟩
  have t : x ∈ X := by by_contra n; rw [ite_eq_right n] at e; omega
  obtain ⟨k,hk,g⟩ := sub x t
  by_cases eq : i = k
  · exact .inr (eq ▸ hk)
  exact (Binding.separate m q hi (mem_erase.mp (p.2.2.2.1 hk)).2 eq
    (mem_anchors.mpr ⟨xr,a⟩) g).elim

theorem Group.cluster (p : Group G Q J T j) (m : Minimum G) (q : G.IsNClique 8 Q)
    (dom : ∀ v ∉ J, 1 ≤ degIn G J v) :
    (∃ K ⊆ outside Q J, G.IsNClique 8 K) ∨ ∃ C, Cluster G (singles G Q J T j) C 7 := by
  by_cases col : ColOn G (outside Q J) 7
  · obtain ⟨X,s,n,t,f⟩ := p.tied m q col
    exact Trace.tied (by decide) s n f (fun v h => (p.limits m q dom t h).1)
      (fun v h => (p.limits m q dom t h).2)
  have l := fun v (h : v ∈ outside Q J) =>
    p.limits m q dom (X := ∅) (by simp) h
  simp only [notMem_empty,ite_false,Nat.add_zero] at l
  exact Trace.blocked (by decide) col (fun v h => (l v h).1) (fun v h => (l v h).2)

omit [DecidableRel G.Adj] in
theorem enlarge (h : Indep G J) :
    ∃ B, J ⊆ B ∧ Indep G B ∧ ∀ v ∉ B, ∃ u ∈ B, G.Adj v u := by
  classical
  obtain ⟨B,m,max⟩ := (univ.filter fun B : Finset V => J ⊆ B ∧ Indep G B).exists_max_image card
    ⟨J,mem_filter.mpr ⟨mem_univ _,Subset.rfl,h⟩⟩
  obtain ⟨s,b⟩ := (mem_filter.mp m).2
  refine ⟨B,s,b,?_⟩
  intro v hv
  by_contra! f
  have l := max _ (mem_filter.mpr ⟨mem_univ _,s.trans (subset_insert v B),b.insert_of f⟩)
  rw [card_insert_of_notMem hv] at l
  omega

theorem seed (m : Minimum G) (q : G.IsNClique 8 Q) :
    ∃ T J j, 6 ≤ T.card ∧ Group G Q J T j ∧ (∀ v ∉ J, 1 ≤ degIn G J v) := by
  classical
  obtain ⟨D,s,n,g,h⟩ := A.Fence.clean m q
  obtain ⟨T,u,t⟩ := exists_subset_card_eq n
  obtain ⟨j,jq,jt⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < Q.card by rw [t,q.card_eq]; decide)
  have get (i) (hi : i ∈ T) : ∃ x, x ∈ anchors G (univ \ Q) i := by
    apply card_pos.mp
    change 0 < degIn _ _ _
    rw [g _ (u hi)]
    decide
  choose! f hf using get
  have ind : Indep G (T.image f) := by
    intro v hv w hw e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    exact h i (u hi) k (u hk) (fun a => e.ne (congrArg f a)) _ (hf _ hi) _ (hf _ hk) e
  have a : Indep G (insert j (T.image f)) := by
    apply ind.insert_of
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact Binding.separate m q (s (u hi)) jq (fun e => jt (e ▸ hi)) (hf _ hi)
  obtain ⟨J,b,c,d⟩ := enlarge a
  refine ⟨T,J,j,t.ge,⟨c,jq,b (mem_insert_self ..),?_,by omega,?_⟩,
    fun v hv => degIn_pos_iff.mpr (d v hv)⟩
  · exact fun i hi => mem_erase.mpr ⟨fun e => jt (e ▸ hi),s (u hi)⟩
  exact fun i hi => ⟨f i,hf _ hi,b (mem_insert_of_mem (mem_image_of_mem f hi))⟩

theorem run (m : Minimum G) (q : G.IsNClique 8 Q) :
    (∃ K, G.IsNClique 8 K ∧ Disjoint Q K) ∨
    ∃ T J j, 6 ≤ T.card ∧ Group G Q J T j ∧ (∀ v ∉ J, 1 ≤ degIn G J v) ∧
      ∀ D ⊆ T, 3 ≤ D.card → ∃ C, Cluster G (singles G Q J D j) C 7 := by
  by_cases e : ∃ K, G.IsNClique 8 K ∧ Disjoint Q K
  · exact .inl e
  obtain ⟨T,J,j,n,p,d⟩ := seed m q
  refine .inr ⟨T,J,j,n,p,d,?_⟩
  intro D s k
  have b : Group G Q J D j := ⟨p.1,p.2.1,p.2.2.1,s.trans p.2.2.2.1,k,
    fun i h => p.2.2.2.2.2 i (s h)⟩
  exact (b.cluster m q d).resolve_left (fun ⟨K,t,l⟩ => e ⟨K,l,disjoint_right.mpr fun _ h =>
    (mem_sdiff.mp (mem_sdiff.mp (t h)).1).2⟩)

end V5.C.Press

end

/-! ## Exchange.C.Wall -/

section
namespace V5.C.Wall

open Finset BK9 BK9.Reverse BK9.K6Free V5.B.Layers V5.B.Rings V5.A.Fence

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q U B P D L : Finset V} {x y : V}

structure Gate (G : SimpleGraph V) (U P : Finset V) : Prop where
  size : U.card ≤ 6
  sub : Disjoint U P
  two : ColOn G P 2
  edge : ∀ x ∈ U, ∀ y, y ∉ U → G.Adj x y → y ∈ P

theorem clean (m : Minimum G) (q : G.IsNClique 8 Q) :
    ∃ U ⊆ Q, U.card = 6 ∧ Gate G U ((Q \ U) ∪ tips G Q U) := by
  obtain ⟨T,t,n,k,r⟩ := A.Fence.clean m q
  obtain ⟨U,u,z⟩ := exists_subset_card_eq n
  have s := u.trans t
  have bip (D : Finset V) (d : D ⊆ U) : ColOn G (tips G Q D) 2 := by
    induction D using Finset.induction_on with
    | empty => exact colOn_of_card_le (by simp [tips])
    | @insert i D ni ih =>
      have a := u (d (mem_insert_self ..))
      rw [tips,biUnion_insert]
      apply colOn_union_of_no_edges (colOn_of_card_le (k _ a).le)
        (ih ((subset_insert ..).trans d))
      intro v hv w hw _
      obtain ⟨j,jd,f⟩ := mem_biUnion.mp hw
      exact r _ a _ (u (d (mem_insert_of_mem jd))) (fun e => ni (e ▸ jd)) _ hv _ f
  refine ⟨U,s,z,z.le,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro v hv kv
    rcases mem_union.mp kv with h|h
    · exact (mem_sdiff.mp h).2 hv
    obtain ⟨i,_,iv⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp (mem_anchors.mp iv).1).2 (s hv)
  · apply colOn_union_of_no_edges
      (colOn_of_card_le (by rw [card_sdiff_of_subset s,q.card_eq,z])) (bip _ Subset.rfl)
    intro v hv w hw _
    obtain ⟨i,iu,iw⟩ := mem_biUnion.mp hw
    exact Binding.separate m q (s iu) (mem_sdiff.mp hv).1
      (fun e => (mem_sdiff.mp hv).2 (e ▸ iu)) iw
  intro x xu y yu e
  by_cases h : y ∈ Q
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,yu⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨x,xu,mem_anchors.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,e⟩⟩)

omit [DecidableRel G.Adj] in
theorem Gate.bad (a : Gate G U P) (bad : ¬ G.Colorable 8) (s : P ⊆ B) (b : ColOn G B 2) :
    ¬ ColOn G (univ \ (U ∪ B)) 6 := by
  intro f
  have g := colOn_union_of_no_edges (colOn_of_card_le (G := G) a.size) f
    (fun v hv w hw wu e => (mem_sdiff.mp hw).2 (mem_union_right _ (s (a.edge v hv w wu e))))
  have h := colOn_union_add b g
  rw [← union_assoc,union_comm B U,union_sdiff_of_subset (subset_univ _)] at h
  exact bad ((colOn_univ_iff ..).mp h)

structure Closed (G : SimpleGraph V) (U P B : Finset V) : Prop where
  gate : Gate G U P
  pins : P ⊆ B
  dis : Disjoint U B
  two : ColOn G B 2
  max : ∀ D, P ⊆ D → Disjoint U D → ColOn G D 2 → D.card ≤ B.card

omit [DecidableRel G.Adj] in
theorem Gate.close (a : Gate G U P) (s : P ⊆ D) (d : Disjoint U D) (t : ColOn G D 2) :
    ∃ B, D ⊆ B ∧ Closed G U D B := by
  classical
  obtain ⟨B,h,b⟩ := (univ.filter (fun B : Finset V => D ⊆ B ∧ Disjoint U B ∧ ColOn G B 2)).exists_max_image
    card ⟨D,mem_filter.mpr ⟨mem_univ _,Subset.rfl,d,t⟩⟩
  obtain ⟨g,j,k⟩ := (mem_filter.mp h).2
  exact ⟨B,g,⟨a.size,d,t,fun _ i _ m e => s (a.edge _ i _ m e)⟩,g,j,k,
    fun _ p q r => b _ (mem_filter.mpr ⟨mem_univ _,p,q,r⟩)⟩

omit [DecidableRel G.Adj] in
theorem Closed.block (a : Closed G U P B) (h : x ∈ univ \ (U ∪ B)) :
    ¬ ColOn G (insert x B) 2 := by
  intro c
  have n := mem_union.not.mp (mem_sdiff.mp h).2
  have g := a.max _ (a.pins.trans (subset_insert x B)) (by
    rw [disjoint_insert_right]; exact ⟨fun k => n (.inl k),a.dis⟩) c
  rw [card_insert_of_notMem (fun k => n (.inr k))] at g
  omega

theorem Closed.cap (a : Closed G U P B) (m : Minimum G)
    (s : L ⊆ univ \ (U ∪ B)) (h : x ∈ L) : 2 ≤ degIn G B x ∧ degIn G L x ≤ 7 := by
  have n : x ∉ B := fun f => (mem_sdiff.mp (s h)).2 (mem_union_right _ f)
  have k : 2 ≤ degIn G B x := by
    by_contra! g
    exact a.block (s h) (colOn_of_degIn_lt (by rw [erase_insert n]; exact a.two)
      (by rwa [degIn_insert_self]))
  have d : Disjoint L B :=
    disjoint_left.mpr (fun _ i t => (mem_sdiff.mp (s i)).2 (mem_union_right _ t))
  have l := (degIn_le_degree (G := G) (L ∪ B) x).trans (m.degree_le _)
  rw [degIn_union d] at l
  exact ⟨k,by omega⟩

theorem Closed.trade (a : Closed G U P B) (h : x ∈ univ \ (U ∪ B)) (n : degIn G B x = 2)
    (yb : y ∈ B) (yp : y ∉ P) (e : G.Adj x y) :
    Closed G U P (insert x (B.erase y)) := by
  have xu : x ∉ U := fun f => (mem_sdiff.mp h).2 (mem_union_left _ f)
  have xb : x ∉ B := fun f => (mem_sdiff.mp h).2 (mem_union_right _ f)
  have out : x ∉ B.erase y := fun f => xb (mem_erase.mp f).2
  refine ⟨a.gate,fun v hv => mem_insert_of_mem
      (mem_erase.mpr ⟨fun g => yp (g ▸ hv),a.pins hv⟩),
    disjoint_insert_right.mpr ⟨xu,a.dis.mono_right (erase_subset ..)⟩,?_,?_⟩
  · apply colOn_of_degIn_lt (v := x)
    · rw [erase_insert out]
      exact a.two.mono (erase_subset ..)
    rw [degIn_insert_self]
    have := GallaiForest.degIn_erase_lt yb e
    omega
  intro D p d b
  rw [card_insert_of_notMem out,card_erase_of_mem yb]
  have := a.max D p d b
  omega

theorem Closed.private_clique (a : Closed G U P B) (m : Minimum G) (yb : y ∈ B) (yp : y ∉ P) :
    CliqueOn G ((univ \ (U ∪ B)).filter fun v => degIn G B v = 2 ∧ G.Adj v y) := by
  intro v hv w hw ne
  obtain ⟨u,n,e⟩ := mem_filter.mp hv
  obtain ⟨t,l,r⟩ := mem_filter.mp hw
  have b := a.trade u n yb yp e
  have k : w ∈ univ \ (U ∪ insert v (B.erase y)) := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun z => (mem_sdiff.mp t).2 ?_⟩
    rcases mem_union.mp z with i|i
    · exact mem_union_left _ i
    exact mem_union_right _ (mem_erase.mp ((mem_insert.mp i).resolve_left ne.symm)).2
  have z := (b.cap m Subset.rfl k).1
  have out : v ∉ B.erase y :=
    fun f => (mem_sdiff.mp u).2 (mem_union_right _ (mem_erase.mp f).2)
  by_contra g
  rw [degIn_insert_of_notMem out,ite_eq_right (fun h => g h.symm)] at z
  have := GallaiForest.degIn_erase_lt yb r
  omega

structure Tail (G : SimpleGraph V) [DecidableRel G.Adj] (U B L : Finset V) : Prop where
  sub : L ⊆ univ \ (U ∪ B)
  crit : Crit G 6 L
  cap : ∀ v ∈ L, degIn G L v ≤ 7
  high : ∀ v ∈ dense G L, G.degree v = 9 ∧ degIn G B v = 2 ∧
    ∀ w, G.Adj v w → w ∈ L ∪ B

theorem Closed.tail (a : Closed G U P B) (m : Minimum G) : ∃ L, Tail G U B L := by
  obtain ⟨L,s,c⟩ := exists_crit _ (a.gate.bad m.not_colorable a.pins a.two)
  refine ⟨L,s,c,fun _ h => (a.cap m s h).2,?_⟩
  intro v h
  obtain ⟨t,k⟩ := mem_filter.mp h
  have vl := (mem_removable.mp t).1
  have d : Disjoint L B :=
    disjoint_left.mpr (fun _ i u => (mem_sdiff.mp (s i)).2 (mem_union_right _ u))
  have l := degIn_le_degree (G := G) (L ∪ B) v
  rw [degIn_union d] at l
  have := (a.cap m s vl).1
  have := m.degree_le v
  refine ⟨by omega,by omega,?_⟩
  intro w e
  by_contra n
  have b := degIn_le_degree (G := G) (insert w (L ∪ B)) v
  rw [degIn_insert_of_notMem n,ite_eq_left e,degIn_union d] at b
  omega

theorem Tail.choice (t : Tail G U B L) :
    (∃ K ⊆ L, G.IsNClique 7 K) ∨
      (¬ CliqueOn G (dense G L)) ∧ ∃ C, Cluster G (dense G L) C 6 := by
  by_cases a : ∃ K ⊆ L, G.IsNClique 7 K
  · exact .inl a
  have free : ∀ K ⊆ L, ¬ G.IsNClique 7 K := fun _ s k => a ⟨_,s,k⟩
  obtain ⟨v,hv⟩ := t.crit.nonempty
  exact .inr ⟨V5.B.Budget.off_clique t.crit t.cap free,
    V5.B.Rings.six ⟨t.crit.1,⟨v,mem_removable.mpr ⟨hv,t.crit.2 _ hv⟩⟩,
      fun _ h => t.cap _ (mem_removable.mp h).1,free⟩⟩

theorem shelter (m : Minimum G) (q : G.IsNClique 8 Q) :
    ∃ U ⊆ Q, U.card = 6 ∧ ∃ P, Gate G U P ∧ Q ⊆ U ∪ P ∧
      ∀ D, P ⊆ D → Disjoint U D → ColOn G D 2 →
        ∃ B L, Closed G U D B ∧ Tail G U B L ∧ Disjoint Q L ∧
          ∀ x ∈ L, ∀ i ∈ U, ¬ G.Adj i x := by
  obtain ⟨U,u,n,g⟩ := clean m q
  have inc : Q ⊆ U ∪ ((Q \ U) ∪ tips G Q U) := by
    intro i hi
    by_cases b : i ∈ U
    · exact mem_union_left _ b
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hi,b⟩))
  refine ⟨U,u,n,_,g,inc,?_⟩
  intro D s d c
  obtain ⟨B,b,p⟩ := g.close s d c
  obtain ⟨L,t⟩ := p.tail m
  have sub := s.trans b
  refine ⟨B,L,p,t,disjoint_right.mpr fun x i h =>
    (mem_sdiff.mp (t.sub i)).2 ((union_subset_union Subset.rfl sub) (inc h)),?_⟩
  intro x h i r e
  have off := (mem_sdiff.mp (t.sub h)).2
  exact off (mem_union_right _ (sub (g.edge _ r _ (fun k => off (mem_union_left _ k)) e)))

end V5.C.Wall

end
