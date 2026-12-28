import LowCompare

/-! Entering a low four-clique from opposite sides. -/
namespace Reopen.Door.Clear.LowEdge
open Finset Function Joint SimpleGraph
open scoped Classical
variable {W Q : Type} {B : Net W Q} {f g h : State W} {q r : Q}
  {x y z : W} {s t u : Slot} {a b i : C} {n : ℕ} {L : SimpleGraph W}

/-- Two ends of a component with a four-clique leaf. The path from z to
the cut vertex d has length one or goes through a saturated cut vertex. -/
def Leaf [Fintype W] (L : SimpleGraph W) [DecidableRel L.Adj] (y z : W) :=
  ∃ w v d, L.degree w ≤ 3 ∧ L.degree v ≤ 3 ∧ L.Adj y w ∧ L.Adj y v ∧ L.Adj y d ∧ L.Adj w v ∧ L.Adj w d ∧ L.Adj v d ∧
    z ≠ d ∧ z ≠ w ∧ z ≠ v ∧ (L.Adj z d ∨ ∃ p, L.Adj z p ∧ L.Adj p d ∧
      L.degree z ≥ 3 ∧ L.degree p ≥ 4)

variable [Fintype W] [Fintype Q] [DecidableRel L.Adj]

theorem lone (H : Trap B L f) (e : L.Adj x y) (k : L.Adj x z) {w}
    (j : L.Adj x w) (d : L.Adj y z) (m : L.Adj y w) (l : L.Adj z w)
    (hit : Meets B q x) : ∀ r, Meets B r x → r = q := by
  have sub : ({y,z,w} : Finset W) ⊆ L.neighborFinset x := by
    intro v h; simp at h
    rcases h with rfl|rfl|rfl <;> simp [e,k,j]
  have le := card_le_card sub
  rw [card_neighborFinset_eq_degree] at le
  simp [d.ne,m.ne,l.ne] at le
  have cap := H.cap x
  have bound : deg B x ≤ 1 := by omega
  exact fun r mr => card_le_one.mp bound _ (mem_filter.mpr ⟨mem_univ _,mr⟩) _
    (mem_filter.mpr ⟨mem_univ _,hit⟩)

theorem missing (H : Trap B L f) (P : AtHole B L f g x)
    {w} (e : L.Adj x y) (k : L.Adj x z) (j : L.Adj x w)
    (d : L.Adj y z) (m : L.Adj y w) (l : L.Adj z w)
    (ay : g y ≠ some a) (az : g z ≠ some a) (aw : g w ≠ some a) (r : Q) (hy : Meets B r y) :
    ∃ b, g y = some b ∧ ¬Accept B (slide g x y b) r y a := by
  obtain ⟨b,v⟩ := (distinct H P).color _ e
  have R := walk H P e v
  obtain ⟨c,no⟩ := not_forall.mp (show ¬∀ c, Accept B _ r y c from (distinct H R).veto r hy)
  have bj : b ≠ a := fun eq => ay (v.trans (congrArg some eq))
  obtain ⟨i,vi⟩ := (distinct H P).color _ k
  obtain ⟨o,vo⟩ := (distinct H P).color _ j
  have ia : i ≠ a := fun eq => az (vi.trans (congrArg some eq))
  have oa : o ≠ a := fun eq => aw (vo.trans (congrArg some eq))
  have bi : b ≠ i := fun eq => P.good.proper d b v (vi.trans (congrArg some eq.symm))
  have bo : b ≠ o := fun eq => P.good.proper m b v (vo.trans (congrArg some eq.symm))
  have io : i ≠ o := fun eq => P.good.proper l i vi (vo.trans (congrArg some eq.symm))
  have cover : ({a,b,i,o} : Finset C) = univ :=
    eq_univ_of_card _ (by simp [bj.symm,ia.symm,oa.symm,bi,bo,io,C])
  have mem : c ∈ ({a,b,i,o} : Finset C) := by rw [cover]; simp
  simp at mem
  refine ⟨b,v,?_⟩
  rcases mem with rfl|rfl|rfl|rfl
  · exact no
  · exact (no ((distinct H R).pass _ e.symm _ (by simp [slide,cut,e.ne]) r)).elim
  · exact (no ((distinct H R).pass _ d _ (by simp [slide,cut,put,d.ne.symm,k.ne.symm,vi]) r)).elim
  exact (no ((distinct H R).pass _ m _ (by simp [slide,cut,put,m.ne.symm,j.ne.symm,vo]) r)).elim

theorem issued (H : Trap B L f) (A : First B L f q) (e : Paid A t)
    (single : Single (view B f q) a t.1 t.2) :
    A.g (B q t) = some a ∧ AtHole B L f (slide A.g (B q A.s) (B q t) a) (B q t) ∧
      ¬Accept B (slide A.g (B q A.s) (B q t) a) q (B q t) a := by
  obtain ⟨b,col,no,p⟩ := issue H A e
  have tx : B q t ≠ B q A.s := by intro eq; rw [eq,A.run.blank] at col; contradiction
  have ba := Option.some.inj (col.symm.trans ((A.visit.old _ tx).trans single.1))
  subst b
  refine ⟨col,p.atHole H,fun yes => ?_⟩
  apply no
  intro k ch v
  have e : Change (slide A.g (B q A.s) (B q t) a) k (B q t) := by
    intro w ne
    rw [slide,cutting _ _ _ ne]
    by_cases d : w = B q A.s
    · rw [d,v,placed]
    rw [ch _ d,putting _ _ _ _ d]
  have m := yes k e ((ch _ tx).trans col)
  exact ⟨m.1,fun w => ((p.atHole H).good.dry q (m.2 w)).elim⟩

/-- A second noncut vertex cannot see a different port of the issuer. -/
theorem otherPort (H : Trap B L f) (A : First B L f q)
    (e : Paid A t) (m : Paid A u) (tu : t.1 ≠ u.1)
    {π} (legal : Legal (view B f q) π) (pa : π A.s.1 = a)
    (pin : ¬Mobile (view B f q) A.s.1)
    (st : Single (view B f q) a t.1 t.2) (su : Single (view B f q) a u.1 u.2)
    (ws : s.1 ≠ t.1)
    (ne : b ≠ a)
    (ban : ¬Accept B (slide (slide A.g (B q A.s) (B q t) a) (B q t) (B q s) b) q (B q s) a) :
    False := by
  let g := slide A.g (B q A.s) (B q t) a
  let h := slide g (B q t) (B q s) b
  have tx : t.1 ≠ A.s.1 := fun eq => pin (eq ▸ e.1.mobile)
  have ux : u.1 ≠ A.s.1 := fun eq => pin (eq ▸ m.1.mobile)
  have diff {v w : Slot} (n : v.1 ≠ w.1) : B q v ≠ B q w :=
    (H.simple q).ne (fun h => n (congrArg Prod.fst h))
  have read (v) (vt : v ≠ t) (vx : v ≠ A.s) : g (B q v) = f (B q v) :=
    (cutting _ _ _ ((H.simple q).ne vt)).trans ((putting _ _ _ _ ((H.simple q).ne vx)).trans
      (A.visit.old _ ((H.simple q).ne vx)))
  have miss {v : Slot} (vs : Single (view B f q) a v.1 v.2) :
      f (B q (v.1,!v.2)) ≠ some a := fun h => by have := vs.2 _ h; simp at this
  have mate : g (B q (t.1,!t.2)) ≠ some a := by
    rw [read (t.1,!t.2) (fun h => by have := congrArg Prod.snd h; simp at this)
      (fun h => tx (by have z := congrArg Prod.fst h; exact z))]
    exact miss (v := t) st
  obtain ⟨_,G,no⟩ := issued H A e st
  obtain ⟨ρ,l⟩ := G.good.live q
  have force : ρ t.1 = a := by
    apply vetoPin H.simple l no
    rintro ⟨i,c,N⟩
    have eq : a = c := by
      obtain ⟨d,yes⟩ := singleBan H.simple G.good.live q (B q t)
      exact (show a = d from Classical.byContradiction fun h => no (yes a h)).trans
        (Classical.byContradiction fun h => nearVeto H.simple G.good.live N (yes c (Ne.symm h)))
    exact mate ((N.2.2 _ (touchPanel B q (t.1,!t.2) (pinPanel H.simple (s := t) N.1))
      ((H.simple q).ne (fun h => by have := congrArg Prod.snd h; simp at this))).trans (congrArg some eq.symm))
  have ts := (diff ws).symm
  have good : Legal (view B h q) ρ :=
    eraseLegal (cutting _ _) (cutAt ..) (still H.simple l (putting _ _ _)
      (by rw [placed,force]; exact fun v => ne (Option.some.inj v)))
  have dry : ¬Wall (view B h q) := by
    obtain ⟨c,yes⟩ := singleBan H.simple G.good.live q (B q t)
    have ca : c = a := Classical.byContradiction fun v => no (yes a (Ne.symm v))
    have o := yes b (ne.trans_eq ca.symm) _ (putting g (B q t) b) (placed ..)
    exact (eraseLocal (cutting _ _) (cutAt ..) o.1 (fun w => G.good.dry q (o.2 w))).2
  apply ban
  intro k ch kcol
  refine ⟨⟨ρ,still H.simple good ch (by rw [kcol,← force]; exact fun he => ws (l.1 (Option.some.inj he).symm))⟩,?_⟩
  intro wall
  obtain ⟨i,c,N,_,v⟩ := creates ch wall dry
  have eq := Option.some.inj (v.symm.trans kcol)
  subst c
  have it : t.1 = i := by
    by_contra d
    have z := N.2.2 _ (touchPanel B q t d) ts
    have w : h (B q t) = some b := (cutting _ _ _ ts).trans (placed ..)
    exact ne (Option.some.inj (w.symm.trans z))
  have must (v : Slot) (vt : v.1 ≠ t.1) (vx : v ≠ A.s) (bad : f (B q v) ≠ some a) : v = s := by
    by_contra out
    have ev := (H.simple q).ne out
    have val' := N.2.2 _ (touchPanel B q v (vt.trans_eq it)) ev
    apply bad
    rw [← read v (fun h => vt (congrArg Prod.fst h)) vx,← putting g (B q t) b _ (diff vt),
      ← cutting (put g (B q t) b) (B q s) _ ev]
    exact val'
  have one := must (u.1,!u.2) tu.symm (fun h => ux (by have z := congrArg Prod.fst h; exact z)) (miss (v := u) su)
  have two := must (A.s.1,!A.s.2) tx.symm
    (fun h => by have := congrArg Prod.snd h; simp at this) (fun z => legal.2 (A.s.1,!A.s.2)
      (z.trans (congrArg some pa.symm)))
  exact (ux (by have z := congrArg Prod.fst (one.trans two.symm); exact z)).elim

theorem bridge (H : Trap B L f) (P : AtHole B L f g z) {d : W}
    (path : L.Adj z d ∨ ∃ p, L.Adj z p ∧ L.Adj p d ∧ L.degree z ≥ 3 ∧ L.degree p ≥ 4)
    (zd : z ≠ d) (hit : Meets B q z) (off : r ≠ q) (val : g d = some b) (sd : 4 ≤ L.degree d) :
    ∃ h, AtHole B L f h d ∧ SameOff B r h g z ∧ (Meets B r z → h z = some b) ∧
      ∀ w, w ≠ z → w ≠ d → L.degree w ≤ 3 → h w = g w := by
  have hd : ¬Meets B r d := by
    intro m
    have := H.cap d
    have pos : 0 < deg B d := card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,m⟩⟩
    omega
  rcases path with e|⟨p,j,k,sz,sp⟩
  · exact ⟨_,walk H P e val,fun w m n => (cutting _ _ _ (show w ≠ d by rintro rfl; contradiction)).trans
      (putting _ _ _ _ n),fun _ => (cutting _ _ _ zd).trans (placed ..),
      fun w n m _ => (cutting _ _ _ m).trans (putting _ _ _ _ n)⟩
  obtain ⟨c,l⟩ := (distinct H P).color _ j
  have K := walk H P j l
  have vd : slide g z p c d = some b :=
    (cutting _ _ _ k.ne.symm).trans ((putting _ _ _ _ zd.symm).trans val)
  have same (w) (wz : w ≠ z) (wd : w ≠ d) (wp : w ≠ p) :
      slide (slide g z p c) p d b w = g w :=
    (cutting _ _ _ wd).trans ((putting _ _ _ _ wp).trans
      ((cutting _ _ _ wp).trans (putting _ _ _ _ wz)))
  refine ⟨_,walk H K k vd,fun w m n => same w n (by rintro rfl; contradiction) ?_,?_,
    fun w n m l => same w n m (by rintro rfl; omega)⟩
  · rintro rfl
    have := H.cap w
    have pos : 0 < deg B w := card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,m⟩⟩
    omega
  intro m
  have le : deg B z ≤ 1 := by have := H.cap z; omega
  exact (off (card_le_one.mp le r (mem_filter.mpr ⟨mem_univ _,m⟩) q
    (mem_filter.mpr ⟨mem_univ _,hit⟩))).elim

/-- The common missing color changes when we enter through the bridge.
An outside clique cannot account for this change at a third vertex. -/
theorem noLeaf (H : Trap B L f) (A : First B L f q)
    (e : Paid A t) (m : Paid A u) (tu : t.1 ≠ u.1)
    {π} (legal : Legal (view B f q) π) (pa : π A.s.1 = a)
    (pin : ¬Mobile (view B f q) A.s.1)
    (st : Single (view B f q) a t.1 t.2) (su : Single (view B f q) a u.1 u.2) :
    ¬Leaf L (B q t) (B q u) := by
  let y := B q t
  let z := B q u
  let base := put A.g (B q A.s) a
  let g := cut base y
  let h := cut base z
  rintro ⟨w,v,d,sw,sv,yw,yv,yd,wv,wd,vd,zd,zw,zv,path⟩
  have yz : y ≠ z := (H.simple q).ne (fun h => tu (congrArg Prod.fst h))
  change L.Adj y w at yw
  change L.Adj y v at yv
  change L.Adj y d at yd
  have sd : 4 ≤ L.degree d := by
    obtain ⟨p,pd,py,pw,pv⟩ : ∃ p, L.Adj p d ∧ p ≠ y ∧ p ≠ w ∧ p ≠ v := by
      rcases path with j|⟨p,_,j,_,sp⟩
      · exact ⟨_,j,yz.symm,zw,zv⟩
      have sy : L.degree y ≤ 3 := by
        have := H.cap y
        have pos : 0 < deg B y := card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,t,rfl⟩⟩
        omega
      exact ⟨_,j,by rintro rfl; omega,by rintro rfl; omega,by rintro rfl; omega⟩
    have sub : ({p,y,w,v} : Finset W) ⊆ L.neighborFinset d := by
      intro x l; simp at l
      rcases l with rfl|rfl|rfl|rfl <;> simp [pd.symm,yd.symm,wd.symm,vd.symm]
    have le := card_le_card sub
    simpa [py,pw,pv,yw.ne,yv.ne,wv.ne] using le
  obtain ⟨ct,G,ban⟩ := issued H A e st
  obtain ⟨cu,K,_⟩ := issued H A m su
  have col (x) (j : A.g x = some a) : base x = some a := by
    by_cases h : x = B q A.s
    · simp [base,h]
    exact (putting _ _ _ _ h).trans j
  have ga : g z = some a := (cutting _ _ _ yz.symm).trans (col _ cu)
  have ha : h y = some a := (cutting _ _ _ yz).trans (col _ ct)
  have miss (x) (adj : L.Adj y x) : g x ≠ some a :=
    fun val => ban ((distinct H G).pass _ adj _ val q)
  obtain ⟨b,bd⟩ := (distinct H G).color _ yd
  have ab : a ≠ b := fun he => miss _ yd (bd.trans (congrArg some he.symm))
  have eq (x) (xy : x ≠ y) (xz : x ≠ z) : g x = h x :=
    (cutting _ _ _ xy).trans (cutting _ _ _ xz).symm
  have hb : h d = some b := (eq d yd.ne.symm zd.symm).symm.trans bd
  have force (w v : W) (sw : L.degree w ≤ 3) (sv : L.degree v ≤ 3)
      (yw : L.Adj y w) (yv : L.Adj y v) (wv : L.Adj w v)
      (wd : L.Adj w d) (vd : L.Adj v d) (zw : z ≠ w) (zv : z ≠ v) :
      ∃ s, B q s = w ∧ s.1 = t.1 := by
    obtain ⟨c,cw⟩ := (distinct H G).color _ yw
    have W' := walk H G yw cw
    have full := (distinct H W').full
    obtain ⟨r,mr⟩ : ∃ r, Meets B r w := by
      obtain ⟨r,h⟩ := card_pos.mp (show 0 < deg B w by omega)
      exact ⟨r,(mem_filter.mp h).2⟩
    obtain ⟨i,vi,ni⟩ := missing H G yw yv yd wv wd vd (miss _ yw) (miss _ yv) (miss _ yd) r mr
    by_cases rq : r = q
    · subst r
      obtain ⟨s,rfl⟩ := mr
      exact ⟨s,rfl,Classical.byContradiction fun d => otherPort H A e m tu legal pa pin st su d
        (fun he => miss _ yw (vi.trans (congrArg some he))) ni⟩
    have yr : ¬Meets B r y := fun a => rq (lone H yw yv yd wv wd vd ⟨t,rfl⟩ r a)
    have dr : ¬Meets B r d := by
      intro a
      have pos : 0 < deg B d := card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,a⟩⟩
      have := H.cap d
      omega
    change AtHole B L f h z at K
    obtain ⟨l,R,E,J,M⟩ := bridge H K path zd ⟨u,rfl⟩ rq hb sd
    have sy : L.degree y ≤ 3 := by
      have := H.cap y
      have pos : 0 < deg B y := card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,t,rfl⟩⟩
      omega
    obtain ⟨o,vo,no⟩ := missing H R wd.symm yd.symm vd.symm yw.symm wv yv
      (by rw [M w zw.symm wd.ne sw]; exact K.good.proper wd.symm b hb)
      (by rw [M y yz yd.ne sy,ha]; exact fun he => ab (Option.some.inj he))
      (by rw [M v zv.symm vd.ne sv]; exact K.good.proper vd.symm b hb) r mr
    have lift {j : State W} {x} (off : ¬Meets B r x) (U : Valid B j) {c s}
        (n : ¬Accept B (slide j x w c) r w s) : ¬Accept B j r w s := by
      have same : SameOff B r j (slide j x w c) w :=
        fun v mv ne => ((cutting _ _ _ ne).trans
          (putting _ _ _ _ (show v ≠ x by rintro rfl; contradiction))).symm
      exact fun h => n (same.send (U.dry r) h)
    exact (ab (commonVeto H.simple K.good.toValid G.good.toValid R.good.toValid
      (fun x mx nx => eq x (by rintro rfl; contradiction) nx) E ga J zw.symm
      ((distinct H K).veto r) (lift yr G.good.toValid ni) (lift dr R.good.toValid no))).elim
  obtain ⟨s,es,ds⟩ := force w v sw sv yw yv wv wd vd zw zv
  obtain ⟨l,el,dl⟩ := force v w sv sw yv yw wv.symm vd wd zv zw
  have st' : s.2 ≠ t.2 := fun h => yw.ne (congrArg (B q) (Prod.ext ds h).symm |>.trans es)
  have lt : l.2 ≠ t.2 := fun h => yv.ne (congrArg (B q) (Prod.ext dl h).symm |>.trans el)
  have sl := (by decide : ∀ i j k : Bool, i ≠ k → j ≠ k → i = j) _ _ _ st' lt
  exact wv.ne (es.symm.trans ((congrArg (B q) (Prod.ext (ds.trans dl.symm) sl)).trans el))

end Reopen.Door.Clear.LowEdge
