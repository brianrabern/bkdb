import AgreementRequests

/-! A fork requesting either xy or zy forces contacts in the opposite
component even at vertices other than y in its high clique. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}

variable {U T : Finset V} {K : Finset ℕ}

def Clustered (G : SimpleGraph V) (W : Finset V) :=
  ∀ i ∈ W, ∀ j ∈ W, Reach G W i j → i ≠ j → G.Adj i j

omit [Fintype V] in
theorem Least.clustered (h : Least G S) : Clustered G (S \ lowPart G 4 S) := by
  have hi {j} (n : j ∈ S \ lowPart G 4 S) : HighAt G S j := by
    obtain ⟨s,l⟩ := mem_sdiff.mp n
    have := h.crit.min_degree s
    have := h.frame.cap _ s
    exact ⟨s,by by_contra e; exact l (mem_filter.mpr ⟨s,by omega⟩)⟩
  intro i m j _ path d
  by_contra no
  obtain ⟨_,a,k,_⟩ := leaveClique h.frame (hi m) m path d no
  exact k (hi a)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem exchangePeers (cl : Clustered G W) (hc : FourOn G W c)
    (m : y ∈ W) (n : v ∈ W) (e : G.Adj y v) :
    ∃ d, FourOn G W d ∧ d y = c v ∧ d v = c y ∧
      ∀ i ∈ W, i ≠ y → i ≠ v → d i = c i := by
  have path : Reach G W y v := .single ⟨e,n⟩
  refine ⟨_,swapShore hc y (hc.bound _ m) (hc.bound _ n),?_,?_,?_⟩
  · simp only [ite_eq_left (show Reach G W y y from .refl),Equiv.swap_apply_left]
  · simp only [ite_eq_left path,Equiv.swap_apply_right]
  intro i a r s
  split
  next p =>
    exact Equiv.swap_apply_of_ne_of_ne
      (hc.valid _ a _ m (cl _ m _ a p r.symm).symm)
      (hc.valid _ a _ n (cl _ n _ a ((Reach.symm path m).trans p) s.symm).symm)
  rfl

omit [Fintype V] in
theorem Frozen.fork (p : Frozen G S T D c K) (sz : K.card ≤ 1)
    (a : Request G (S \ T) D x y) (b : Request G (S \ T) D z y)
    (e : G.Adj x z) : c y ∈ K := by
  obtain ⟨i,m,l,r⟩ := a.row
  obtain ⟨j,n,s,t⟩ := b.row
  by_contra f
  have u := (p.clash (mem_anchors.mpr ⟨a.l,l⟩) (mem_anchors.mpr ⟨a.r,r⟩) m a.sep).1
  have v := (p.clash (mem_anchors.mpr ⟨b.l,s⟩) (mem_anchors.mpr ⟨b.r,t⟩) n b.sep).1
  exact p.proper.valid _ a.l _ b.l e (card_le_one.mp sz _ (u.resolve_right f) _ (v.resolve_right f))

theorem Frozen.full (p : Frozen G S T D c K) (sz : K.card ≤ 1)
    (m : y ∈ S \ T) (n : v ∈ S \ T) (e : G.Adj y v) (fixed : c y ∈ K)
    (one : degIn G D v = 1) : 3 ≤ degIn G (S \ T) v := by
  have d := p.proper.valid _ n _ m e.symm
  have free : c v ∉ K := fun t => d (card_le_one.mp sz _ t _ fixed)
  have sub : (range 4).erase (c v) ⊆ (anchors G (S \ T) v).image c := by
    intro k mk
    obtain ⟨r,s⟩ := mem_erase.mp mk
    by_cases a : k ∈ K
    · exact mem_image.mpr ⟨_,mem_anchors.mpr ⟨m,e.symm⟩,card_le_one.mp sz _ fixed _ a⟩
    obtain ⟨j,u,g,l⟩ := p.occupied n one free (mem_range.mp s) a r.symm
    exact mem_image.mpr ⟨_,mem_anchors.mpr ⟨u,g⟩,l⟩
  have bound := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_range.mpr (p.proper.bound _ n)),card_range] at bound
  exact bound

theorem Duo.both (p : Duo G S T D U) (a : Request G (S \ T) D x y)
    (m : v ∈ S \ T) (e : G.Adj y v) (small : degIn G (S \ T) v < 3) :
    degIn G U v ≠ 1 := by
  obtain ⟨d,hd,l⟩ := p.aligned a
  exact fun one => small.not_ge ((p.pin a hd l).full (by simp) a.r m e
    (mem_singleton.mpr l.symm) one)


theorem Least.noSplitPeer (h : Least G S) (p : Duo G S (lowPart G 4 S) D U)
    (mD : D ∈ components G (lowPart G 4 S)) (two : (components G (lowPart G 4 S)).card ≤ 2)
    (a : Request G (S \ lowPart G 4 S) D x y) (b : Request G (S \ lowPart G 4 S) D z y)
    (e : G.Adj x z) (m : v ∈ S \ lowPart G 4 S) (g : G.Adj y v)
    (small : degIn G (S \ lowPart G 4 S) v < 3) :
    degIn G D v ≠ 1 ∧ degIn G U v ≠ 1 := by
  obtain ⟨_,_,f,_,sz⟩ := freeze h.crit mD
  have k := Nat.le_of_lt_succ (sz.trans_le two)
  exact ⟨fun one => small.not_ge (f.full k a.r m g (f.fork k a b e) one),
    p.both a m g small⟩

theorem Duo.noSpare (p : Duo G S T D U) (cl : Clustered G (S \ T))
    (a : Request G (S \ T) D x y) (b : Request G (S \ T) D z y)
    (e : G.Adj x z) (m : v ∈ S \ T) (g : G.Adj y v)
    (one : degIn G U y = 1) (zero : degIn G U v = 0) : False := by
  obtain ⟨f,hf,eq⟩ := p.aligned a
  have yz : Reach G (S \ T) y v := .single ⟨g,m⟩
  have nz : ¬ Reach G (S \ T) y z := b.flip.sep
  have xv : ¬ Reach G (S \ T) y x := a.flip.sep
  have ny := hf.valid _ b.l _ a.l e.symm
  have nv := hf.valid _ m _ a.r g.symm
  let d i := if Reach G (S \ T) y i then Equiv.swap (f v) (f z) (f i) else f i
  have hd : FourOn G (S \ T) d := swapShore hf y (hf.bound _ m) (hf.bound _ b.l)
  have dy : d y = f y := by
    rw [show d y = Equiv.swap (f v) (f z) (f y) from ite_eq_left .refl]
    exact Equiv.swap_apply_of_ne_of_ne nv.symm (eq ▸ ny.symm)
  have dx : d x = d y := by rw [dy]; exact (ite_eq_right xv).trans eq
  have dz : d z = d v := by simp only [d,ite_eq_right nz,ite_eq_left yz,Equiv.swap_apply_left]
  obtain ⟨r,hr,ry,rv,rest⟩ := exchangePeers cl hd a.r m g
  have vz : v ≠ z := fun t => nz (t ▸ yz)
  have rz : r z = r y := (rest _ b.l (fun t => b.sep (t ▸ .refl)) vz.symm).trans
    (dz.trans ry.symm)
  obtain ⟨w,bal,l⟩ := unitLoad p.second.cn one
  have j : load G U w v = 0 := by
    apply sum_eq_zero
    intro i n
    exact ite_eq_right (fun t : G.Adj i v =>
      (degIn_pos_iff.mpr ⟨i,n,t.symm⟩).ne' zero)
  have same (i) (n : i ∈ Common.off S T y v) : d i = r i := by
    obtain ⟨u,o⟩ := mem_sdiff.mp n
    simp only [mem_insert,mem_singleton,not_or] at o
    exact (rest _ u o.1 o.2).symm
  have fact := p.second.compare bal a.r m g.ne same (p.pin a hd dx).base (p.pin b hr rz).base
    (hd.bound _ a.r)
  have diff := hd.valid _ m _ a.r g.symm
  simp [ry,diff,l,j] at fact


open Reopen.Door.Clear.Tri.Signed

theorem Duo.requirePeer (p : Duo G S (lowPart G 4 S) D U)
    (mD : D ∈ components G (lowPart G 4 S)) (mU : U ∈ components G (lowPart G 4 S))
    (diff : U ≠ D) (cl : Clustered G (S \ lowPart G 4 S))
    (a : Request G (S \ lowPart G 4 S) D x y) (b : Request G (S \ lowPart G 4 S) D z y)
    (e : G.Adj x z) (m : v ∈ S \ lowPart G 4 S) (g : G.Adj y v)
    (thin : degIn G U y ≤ 1) : 0 < degIn G U v := by
  by_contra! none
  have zero := Nat.eq_zero_of_le_zero none
  have empty : degIn G U y = 0 := by
    have : degIn G U y ≠ 1 := fun one => p.noSpare cl a b e m g one zero
    omega
  let T := lowPart G 4 S
  obtain ⟨c,hc,other⟩ := (irredundant p.crit).2 D mD
  have ex : ∃ k < 4, Opens G S T U c k := by
    by_contra! no
    exact other U mU diff no
  obtain ⟨k,_,ok⟩ := ex
  have lock {d} (hd : FourOn G (S \ T) d) (same : Keeps G S T U c d k) : d y = k := by
    have f : Frozen G S T D d {k} := by
      refine ⟨p.first,hd,?_⟩
      intro r hr fix good
      have all : ListCol G T (residual G S T r) := by
        apply byRegion
        intro A n
        rcases p.cover A n with l|l
        · rw [l]; exact good
        rw [l]
        exact ok _ (fun i s j w => (same i s j w).trans
          (fix _ (mem_anchors.mp w).1 _ (mem_singleton_self _)))
      obtain ⟨w,hw,_⟩ := restore hr all
      exact p.crit.bad ⟨w,hw.bound,hw.valid⟩
    exact mem_singleton.mp (f.fork (by simp) a b e)
  obtain ⟨d,hd,dy,_,rest⟩ := exchangePeers cl hc a.r m g
  have keep : Keeps G S T U c d k := by
    intro i n j l
    obtain ⟨r,t⟩ := mem_anchors.mp l
    have pos : 0 < degIn G U j := degIn_pos_iff.mpr ⟨i,n,t.symm⟩
    rw [rest _ r (by rintro rfl; omega) (by rintro rfl; omega)]
  exact hc.valid _ a.r _ m g ((lock hc (fun _ _ _ _ => Iff.rfl)).trans
    ((lock hd keep).symm.trans dy))

end BK9.V3.Agreement
