import HighSeven.Propagation

/-! ## Escape -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner.Basis
open Walk (Ordinary Remote)
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {A B X R : Finset V}
  {a b p q t v i x y : V} {D : Basis E}

theorem Good.remote (h : D.Good X) (r : Rem (leftOver E X) 4 i) : Remote E ∅ i :=
  ⟨rem_lift h.cand.2.1 r,notMem_empty _,fun _ m => (notMem_empty _ m).elim⟩

theorem Good.minus (g : D.Good X) (m : K5Minus (leftOver E X) a b t x y) :
    Ordinary E ∅ := by
  obtain ⟨ra,rb,rt,rx,dx,ry,dy,ne,ab,at',bt,ax,bx,tx,ay,by',ty⟩ := m
  have edge {i j} (k : ({i,j} : Finset V) ∈ leftOver E X) : OAdj E i j :=
    ⟨ne_of_pair_mem g.four.wf k,(mem_inside.mp k).1⟩
  have all : Far E ∅ {a,b,t,x,y} := by
    intro i h
    apply g.remote
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact ra.1 | exact rb.1 | exact rt.1
  by_cases xy : ({x,y} : Finset V) ∈ E
  · refine .inl ⟨_,?_,?_,all⟩
    · simp [(edge ab).1,(edge at').1,(edge bt).1,(edge ax).1,(edge bx).1,
        (edge tx).1,(edge ay).1,(edge by').1,(edge ty).1,ne]
    intro i hi j hj nij
    have h1 := (edge ab).2
    have h2 := (edge at').2
    have h3 := (edge bt).2
    have h4 := (edge ax).2
    have h5 := (edge bx).2
    have h6 := (edge tx).2
    have h7 := (edge ay).2
    have h8 := (edge by').2
    have h9 := (edge ty).2
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | exact (nij rfl).elim | rwa [pair_comm]
  exact .inr ⟨a,b,t,x,y,all,(g.high rx dx).2,(g.high ry dy).2,ne,xy,(edge ab).2,
    (edge at').2,(edge bt).2,(edge ax).2,(edge bx).2,(edge tx).2,(edge ay).2,(edge by').2,(edge ty).2⟩

def Shown (D : Basis E) (X : Finset V) (v : V) :=
  ∃ x A B p q t, D.Best X x A B ∧ Signal E X x A p q t v

theorem Best.pick (u : D.Best X x A B) (n : ¬ ∃ p q t v, Signal E X x A p q t v) :
    ∃ i j, i ∈ smark (leftOver E X) x A ∧ j ∈ smark (leftOver E X) x A ∧
      D.Clear X i ∧ D.Clear X j ∧ j ≠ i ∧ ({i,j} : Finset V) ∈ leftOver E X ∧ i ≠ x := by
  obtain ⟨p,h,q,k,i,j,pq,e⟩ := u.step n
  by_cases px : p = x
  · subst p
    exact ⟨_,_,k,h,j,i,pq,by rwa [pair_comm],pq.symm⟩
  exact ⟨_,_,h,k,i,j,pq.symm,e,px⟩

/-- Every paired visit would have to use a specified vertex set R.
The first departure records all of R and leaves it behind. -/
theorem Best.escape (u : D.Best X x A B)
    (cover : ∀ v, D.Shown X v → v ∈ R)
    (hit : R ⊆ smark (leftOver E X) x A)
    (init : ∃ i j, i ∈ smark (leftOver E X) x A ∧ j ∈ smark (leftOver E X) x A ∧
      D.Clear X i ∧ D.Clear X j ∧ j ≠ i ∧ ({i,j} : Finset V) ∈ leftOver E X ∧ i ≠ x ∧ i ∉ R) :
    Ordinary E ∅ := by
  let L (i : V) (J K H : Finset V) := D.Best X i J K ∧
    ((i = x ∧ J = A ∧ K = B) ∨ (R ⊆ H ∧ i ∉ R))
  let G := leftOver E X
  have go : Branch.Trace.Step G L False := by
    intro i J K H s _ _ fresh
    have b := s.1
    have pick : ∃ p q, p ∈ smark G i J ∧ q ∈ smark G i J ∧ D.Clear X p ∧ D.Clear X q ∧
        q ≠ p ∧ ({p,q} : Finset V) ∈ G ∧ p ≠ i ∧ p ∉ R ∧ R ⊆ H ∪ smark G i J := by
      rcases s.2 with ⟨rfl,rfl,rfl⟩|⟨h,t⟩
      · obtain ⟨p,q,pm,qm,h,k,n,e,w,r⟩ := init
        exact ⟨_,_,pm,qm,h,k,n,e,w,r,hit.trans subset_union_right⟩
      have no : ¬ ∃ p q t v, Signal E X i J p q t v := by
        rintro ⟨p,q,z,v,f⟩
        have vr := cover v ⟨_,_,_,_,_,_,b,f⟩
        exact fresh v f.vm (fun eq => t (eq ▸ vr)) (h vr)
      obtain ⟨p,q,pm,qm,a,k,n,e,w⟩ := b.pick no
      exact ⟨p,q,pm,qm,a,k,n,e,w,fun v => fresh p pm w (h v),h.trans subset_union_left⟩
    obtain ⟨p,q,pm,qm,a,k,n,e,w,r,h⟩ := pick
    exact .inr ⟨_,_,pm,qm,a.1,k.1,n,e,w,(b.move pm).flip a.1.2 a.2,.inr ⟨h,r⟩⟩
  rcases Branch.Trace.escape u.good.four go (show L x A B ∅ from ⟨u,.inl ⟨rfl,rfl,rfl⟩⟩)
    u.opt u.deg with done|⟨Q,n,cl,r⟩|⟨_,_,_,_,_,m⟩
  · exact done.elim
  · exact .inl ⟨Q,n,fun i h j k e => (mem_inside.mp (cl _ h _ k e)).1,fun i h => u.good.remote (r i h)⟩
  exact u.good.minus m

theorem Best.shown (u : D.Best X x A B) (n : ¬ Ordinary E ∅) :
    ∃ v, D.Shown X v := by
  by_contra! h
  have no : ¬ ∃ p q t v, Signal E X x A p q t v := by
    rintro ⟨p,q,t,v,f⟩
    exact h v ⟨_,_,_,_,_,_,u,f⟩
  obtain ⟨i,j,a,b,p,q,e,k,w⟩ := u.pick no
  exact n (u.escape (R := ∅) (fun v m => (h v m).elim) (empty_subset _)
    ⟨_,_,a,b,p,q,e,k,w,notMem_empty _⟩)
end BK9.F.Inner.Basis

end

/-! ## ClusterTips -/

section
/- Additional steps at the C072 and C070 §1 interface with F005. -/
open Finset BK9.Hyper
namespace BK9.F.Inner
variable {V : Type} [DecidableEq V] {E J : Finset (Finset V)}
  {A Q T : Finset V} {x y z p q t w u v : V}

theorem neighbourBound {S : Finset V} (adj : ∀ i ∈ S, OAdj E w i) :
    S.card ≤ hdeg E w := by
  let f := fun i => ({w,i} : Finset V)
  have hi : Set.InjOn f ↑S :=
    fun a am _ _ h => pair_right_inj h (adj a am).1.symm
  have hs : S.image f ⊆ E.filter (fun g => w ∈ g) := by
    intro g h
    obtain ⟨i,im,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(adj i im).2,mem_insert_self ..⟩
  exact (card_image_of_injOn hi).symm.le.trans (card_le_card hs)

theorem Exc.atLow (a : Exc E x y z w) : ∀ i ∈ ({x,y,z} : Finset V), OAdj E w i := by
  intro i h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact a.wa
  · exact a.wb
  exact a.wc

/-- At most three different exceptional low vertices in a cluster, counting w. -/
theorem Exc.tipCount (a : Exc E x y z w) (m : Hyp E) (c : Cluster E) :
    (others E w).card ≤ 2 := by
  let T := ({x,y,z} : Finset V)
  have d : Disjoint T (others E w) := by
    apply disjoint_left.mpr
    intro i h k
    obtain ⟨_,_,_,_,b⟩ := mem_others.mp k
    have := (a.high h).2
    have := m.low b
    omega
  have adj : ∀ i ∈ T ∪ others E w, OAdj E w i := by
    intro i h
    rcases mem_union.mp h with old|other
    · exact a.atLow _ old
    obtain ⟨n,_,_,_,b⟩ := mem_others.mp other
    exact ⟨n.symm,c a b n.symm⟩
  have h := neighbourBound adj
  rw [card_union_of_disjoint d,m.low a] at h
  have sz : T.card = 3 := a.size
  omega

/-- Two high triangles sharing an exceptional low have the same three vertices. -/
theorem Exc.uniqueAt (a : Exc E x y z w) (b : Exc E p q t w) (m : Hyp E) :
    ({x,y,z} : Finset V) = {p,q,t} := by
  let S := ({x,y,z} : Finset V)
  let R := ({p,q,t} : Finset V)
  have sz : S.card = 3 := a.size
  have rz : R.card = 3 := b.size
  have adj : ∀ i ∈ S ∪ R, OAdj E w i := by
    intro i h
    exact (mem_union.mp h).elim (a.atLow i) (b.atLow i)
  have notDis : ¬ Disjoint S R := by
    intro d
    have h := neighbourBound adj
    rw [card_union_of_disjoint d,m.low a,sz,rz] at h
    omega
  obtain ⟨i,is,ir⟩ := not_disjoint_iff.mp notDis
  have rs : R ⊆ S := by
    intro j jr
    by_contra js
    have card : (S.erase i).card = 2 := by rw [card_erase_of_mem is,sz]
    obtain ⟨k,km,l,lm,kl⟩ := one_lt_card.mp (show 1 < (S.erase i).card by omega)
    obtain ⟨ki,ks⟩ := mem_erase.mp km
    obtain ⟨li,ls⟩ := mem_erase.mp lm
    have ij : i ≠ j := fun eq => js (eq ▸ is)
    exact m.chain.two (a.high is) (a.high ks) (a.high ls) (b.high jr)
      ⟨ki.symm,a.clique _ is _ ks ki.symm⟩ ⟨li.symm,a.clique _ is _ ls li.symm⟩
      ⟨ij,b.clique _ ir _ jr ij⟩ kl (fun eq => js (eq ▸ ks)) (fun eq => js (eq ▸ ls))
  exact (eq_of_subset_of_card_le rs (by omega)).symm

theorem missesPatch (size : Q.card = 5) (d : hdeg E w = 5)
    (full : w ∈ Q → ∀ i ∈ Q, w ≠ i → ({w,i} : Finset V) ∈ E)
    (n : u ≠ v) (e : OAdj E w u) (f : OAdj E w v)
    (out1 : u ∉ Q) (out2 : v ∉ Q) : w ∉ Q := by
  intro wm
  have adj : ∀ i ∈ insert u (insert v (Q.erase w)), OAdj E w i := by
    intro i h
    rcases mem_insert.mp h with rfl|h
    · exact e
    rcases mem_insert.mp h with rfl|h
    · exact f
    obtain ⟨ne,m⟩ := mem_erase.mp h
    exact ⟨ne.symm,full wm _ m ne.symm⟩
  have h := neighbourBound adj
  have nm : u ∉ insert v (Q.erase w) := by simp [n,out1]
  have nv : v ∉ Q.erase w := by simp [out2]
  rw [card_insert_of_notMem nm,card_insert_of_notMem nv,card_erase_of_mem wm,size,d] at h
  omega

/-- The low vertex w cannot be consumed when both u and v are still present.
Only one of the two retained edges is needed to prove presence at w. -/
theorem Step.lowBetween (s : Step E A J) (d : hdeg E w = 5)
    (n : u ≠ v) (e : OAdj E w u) (f : OAdj E w v)
    (du : hdeg E u = 5) (dv : hdeg E v = 5)
    (uj : u ∈ verts J) (vj : v ∈ verts J) : ({w,u} : Finset V) ∈ J := by
  have clean {P : Finset V} (h : ∀ g ∈ J, Disjoint g P) (a) (m : a ∈ verts J) : a ∉ P := by
    obtain ⟨g,gm,ag⟩ := mem_verts.mp m
    exact disjoint_left.mp (h _ gm) ag
  cases s with
  | @many Q m sz patch far k =>
    have out : ∀ i ∈ verts (b1_J E Q), i ∉ Q := by
      apply clean
      intro g hg
      rcases b1_mem_J.mp hg with rfl|old
      · exact disjoint_left.mpr fun i h => tails_notMem h
      exact old.2
    have uw := out _ uj
    have ww := missesPatch sz d (fun b => patch.full _ b d) n e f uw (out _ vj)
    exact b1_mem_J.mpr (.inr ⟨e.2,disjoint_insert_left.mpr ⟨ww,disjoint_singleton_left.mpr uw⟩⟩)
  | @single Q b a cfg far =>
    have out := clean (P := Q) (fun _ => b2_J_disj cfg)
    have uw := out _ uj
    have ww := missesPatch cfg.hQc d (cfg.hQ w) n e f uw (out _ vj)
    exact b2_mem_J.mpr (.inl ⟨e.2,disjoint_insert_left.mpr ⟨ww,disjoint_singleton_left.mpr uw⟩⟩)
  | @merge T x y fork far =>
    let Q := insert x (insert y T)
    have out (i) (di : hdeg E i = 5) (ij : i ∈ verts (ident E T x y)) : i ∉ Q := by
      obtain ⟨g,h,ig⟩ := mem_verts.mp ij
      have nx : i ≠ x := by rintro rfl; have := fork.hx.2; omega
      obtain ⟨t0,y0⟩ := notMem_of_mem_ident fork.nx fork.ne h ig
      simp [Q,nx,t0,y0]
    have sz : Q.card = 5 := by
      have m : x ∉ insert y T := by simp [fork.nx,fork.ne]
      unfold Q
      rw [card_insert_of_notMem m,card_insert_of_notMem fork.ny,fork.sz]
    have full (wm : w ∈ Q) (i) (im : i ∈ Q) (ne : w ≠ i) : ({w,i} : Finset V) ∈ E := by
      have wt : w ∈ T := by
        rcases mem_insert.mp wm with rfl|h
        · have := fork.hx.2; omega
        rcases mem_insert.mp h with rfl|t
        · have := fork.hy.2; omega
        exact t
      rcases mem_insert.mp im with rfl|h
      · exact (fork.ex _ wt).2
      rcases mem_insert.mp h with rfl|t
      · exact (fork.ey _ wt).2
      exact fork.cl _ wt _ t ne
    have uw := out u du uj
    have ww := missesPatch sz d full n e f uw (out v dv vj)
    have g : Disjoint ({w,u} : Finset V) Q :=
      disjoint_insert_left.mpr ⟨ww,disjoint_singleton_left.mpr uw⟩
    have gt : Disjoint ({w,u} : Finset V) T :=
      g.mono_right ((subset_insert ..).trans (subset_insert ..))
    have yg : y ∉ ({w,u} : Finset V) := disjoint_right.mp g (by simp [Q])
    exact mem_ident.mpr ⟨_,e.2,gt,sig_of_notMem yg⟩

/-- If two distinct tips survive a Step, a low incident to both of them
remains low and adjacent to both, even when its own triangle is lost. -/
theorem Step.lowTriangle (s : Step E A J) (m : Hyp E) (c : Cluster E)
    (a : Tip J u) (b : Tip J v) (n : u ≠ v) (d : hdeg E w = 5)
    (e : OAdj E w u) (f : OAdj E w v) :
    Rem J 5 w ∧ hdeg J w = 5 ∧ OAdj J w u ∧ OAdj J w v ∧ OAdj J u v := by
  obtain ⟨_,_,_,a⟩ := a
  obtain ⟨_,_,_,b⟩ := b
  have hu := s.child.2 a
  have hv := s.child.2 b
  have uj := subset_verts a.wa.2 (mem_insert_self ..)
  have vj := subset_verts b.wa.2 (mem_insert_self ..)
  have wu := s.lowBetween d n e f (m.low hu) (m.low hv) uj vj
  have wj := subset_verts wu (mem_insert_self ..)
  have h := s.child.1
  have r := rem_of_edge h.wf h.ncol a.rem (h.low a).le wu (by simp) (mem_insert_self ..) e.1
  exact ⟨r,le_antisymm (s.keepLow d r) (le_hdeg_of_rem h.wf h.ncol r),⟨e.1,wu⟩,
    ⟨f.1,s.pair wj vj f.2⟩,⟨n,s.cluster c a b n⟩⟩

end BK9.F.Inner

end

/-! ## PairInput -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (Ordinary)
variable {V : Type} [DecidableEq V] {E J : Finset (Finset V)} {A B X : Finset V}
  {p q t v i x : V} {D : Basis E}

theorem Step.liftTip (s : Step E A J) (h : Tip J v) : Tip E v := by
  obtain ⟨p,q,t,r⟩ := h
  exact ⟨p,q,t,s.child.2 r⟩

namespace Basis
theorem Signal.off (u : D.Best X x A B) (s : Signal E X x A p q t v) :
    Disjoint (insert v ({p,q,t} : Finset V)) B := by
  have k : Disjoint (insert x A) B := disjoint_insert_left.mpr ⟨u.sp.notMem_right,u.sp.2.2.1⟩
  have n := disjoint_left.mp k
  have nt : t ∉ B := by
    intro h
    have live : t ∈ verts (leftOver E X) := by rw [← u.sp.insert_union]; exact mem_union_right _ h
    exact (mem_sdiff.mp (support live)).2 s.tx
  simp [disjoint_insert_left,n (smark_subset s.vm),n (smark_subset s.pm),n (smark_subset s.qm),nt]

theorem Signal.change (u : D.Best X x A B) (s : Signal E X x A p q t v) :
    D.Best X v B ((insert x A).erase v) :=
  (u.move s.vm).flip (s.clear u).1.2 (s.clear u).2

theorem Shown.tip (h : D.Shown X v) : Tip E v := by
  obtain ⟨_,_,_,p,q,t,_,s⟩ := h
  exact ⟨p,q,t,s.exc⟩

theorem Shown.another (a : D.Shown X v) (no : ¬ Ordinary E ∅) :
    ∃ i, D.Shown X i ∧ i ≠ v := by
  obtain ⟨x,A,B,p,q,t,u,s⟩ := a
  by_contra! h
  have b := s.change u
  have none : ¬ ∃ i j k w, Signal E X v B i j k w := by
    rintro ⟨i,j,k,w,r⟩
    have eq := h w ⟨_,_,_,_,_,_,b,r⟩
    subst w
    have ib := mem_of_smark_ne r.pm r.exc.wa.1.symm
    have it : i ∈ ({p,q,t} : Finset V) := by rw [s.exc.uniqueAt r.exc D.M]; simp
    exact disjoint_left.mp (s.off u) (mem_insert_of_mem it) ib
  obtain ⟨i,j,m,n,d,e,k,g,r⟩ := b.pick none
  exact no (b.escape (R := {v}) (fun w f => mem_singleton.mpr (h _ f))
    (singleton_subset_iff.mpr b.mark.hole) ⟨_,_,m,n,d,e,k,g,r,by simpa⟩)
end Basis

theorem pairInput (V : Type) [DecidableEq V] : PairInput V := by
  suffices ∀ n, ∀ E : Finset (Finset V), (verts E).card = n →
      Hyp E → Cluster E → ¬ HasK6 E → ∃ u v, Tip E u ∧ Tip E v ∧ u ≠ v from
    fun E => this _ E rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E eq m c nk
    by_cases o : Ordinary E ∅
    · obtain ⟨J,s,b⟩ := descend m nk (emptyQuiet E) o
      obtain ⟨u,v,i,j,h⟩ := ih _ (s.smaller.trans_eq eq) J rfl s.child.1 (s.cluster c) b
      exact ⟨u,v,s.liftTip i,s.liftTip j,h⟩
    obtain ⟨D⟩ := Basis.start m
    obtain ⟨X,x,A,B,u⟩ := D.best
    obtain ⟨v,a⟩ := u.shown o
    obtain ⟨w,h,k⟩ := a.another o
    exact ⟨w,v,h.tip,a.tip,k⟩
end BK9.F.Inner

end

/-! ## Third -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (Ordinary)
variable {V : Type} [DecidableEq V] {E J : Finset (Finset V)} {A B X : Finset V}
  {p q t v i x w z : V} {D : Basis E}

theorem Tip.low (a : Tip E v) (m : Hyp E) : hdeg E v = 5 := by
  obtain ⟨_,_,_,a⟩ := a
  exact m.low a

theorem Tip.edge (a : Tip E v) (b : Tip E w) (c : Cluster E) (n : v ≠ w) : OAdj E v w := by
  obtain ⟨_,_,_,a⟩ := a
  obtain ⟨_,_,_,b⟩ := b
  exact ⟨n,c a b n⟩

theorem Exc.lowOff (a : Exc E p q t v) (d : hdeg E i = 5) :
    i ∉ ({p,q,t} : Finset V) := by
  intro m
  have := (a.high m).2
  omega

theorem Tip.exhaust (a : Tip E v) (b : Tip E w) (c : Cluster E) (m : Hyp E)
    (n : v ≠ w) (d : hdeg E z = 5) (vz : OAdj E v z) (wz : OAdj E w z)
    (h : Tip E i) (iz : i ≠ z) : i ∈ ({v,w} : Finset V) := by
  by_contra off
  simp only [mem_insert,mem_singleton,not_or] at off
  have t := a.edge b c n
  have k := a.edge h c (Ne.symm off.1)
  obtain ⟨p,q,t',f⟩ := a
  let S := ({p,q,t'} : Finset V)
  let R := ({w,z,i} : Finset V)
  have dis : Disjoint R S := by
    exact disjoint_insert_left.mpr ⟨f.lowOff (b.low m),disjoint_insert_left.mpr ⟨f.lowOff d,disjoint_singleton_left.mpr (f.lowOff (h.low m))⟩⟩
  have adj : ∀ j ∈ R ∪ S, OAdj E v j := by
    intro j hj
    rcases mem_union.mp hj with jr|js
    · simp only [R,mem_insert,mem_singleton] at jr
      rcases jr with rfl|rfl|rfl <;> assumption
    exact f.atLow j js
  have bound := neighbourBound adj
  have rs : R.card = 3 := by simp [R,wz.1,Ne.symm off.2,iz.symm]
  rw [card_union_of_disjoint dis,m.low f,rs,show S.card = 3 from f.size] at bound
  omega

namespace Basis

theorem Signal.around (u : D.Best X x A B) (s : Signal E X x A p q t v)
    (d : hdeg E i = 5) (ed : OAdj E v i) :
    i ∈ smark (leftOver E X) v B ∧ ({v,i} : Finset V) ∈ leftOver E X := by
  have b := s.change u
  have sub : inside (leftOver E X) (insert v B) ⊆ inside E (insert v B) := by
    intro g h
    obtain ⟨ge,k⟩ := mem_inside.mp h
    exact mem_inside.mpr ⟨(mem_inside.mp ge).1,k⟩
  have cap : hdeg E v ≤ hdeg (inside E (insert v B)) v + 3 := by
    have := hdeg_mono sub v
    rw [b.deg] at this
    rw [D.M.low s.exc]
    omega
  have ib := all_exterior s.exc.fourClique s.exc.fourCard (s.off u) (mem_insert_self ..)
    cap _ ed.2 (mem_insert_self ..) i (by simp) (by simp [ed.1.symm,s.exc.lowOff d])
  have live : i ∈ verts (leftOver E X) := by rw [← u.sp.insert_union]; exact mem_union_right _ ib
  have e : ({v,i} : Finset V) ∈ leftOver E X :=
    mem_inside.mpr ⟨ed.2,pair_subset_of_mem (u.good.mem b.sp.rem) (support live)⟩
  exact ⟨b.mark.closed e (by simp [ib]) (mem_insert_self ..) b.mark.hole (by simp),e⟩

theorem Shown.third (a : D.Shown X v) (b : D.Shown X w) (c : Cluster E)
    (no : ¬ Ordinary E ∅) (n : v ≠ w) (d : hdeg E z = 5)
    (vz : OAdj E v z) (wz : OAdj E w z) : D.Shown X z := by
  by_contra nz
  have cover (i) (h : D.Shown X i) := a.tip.exhaust b.tip c D.M n d vz wz h.tip
    (show i ≠ z from fun eq => nz (eq ▸ h))
  have vw := a.tip.edge b.tip c n
  obtain ⟨x,A,B,p,q,t,u,s⟩ := a
  have r := s.change u
  obtain ⟨wm,_⟩ := s.around u (b.tip.low D.M) vw
  obtain ⟨zm,edge⟩ := s.around u d vz
  have cz := u.good.clear (r.move zm).sp.rem d
  exact no (r.escape cover (pair_subset_of_mem r.mark.hole wm)
    ⟨z,v,zm,r.mark.hole,cz,s.clear u,vz.1,by rwa [pair_comm],vz.1.symm,by simp [vz.1.symm,wz.1.symm]⟩)

theorem showAll (m : Hyp E) (c : Cluster E) (no : ¬ Ordinary E ∅) :
    ∃ D : Basis E, ∃ X, ∀ v, Tip E v → D.Shown X v := by
  obtain ⟨D⟩ := start m
  obtain ⟨X,x,A,B,u⟩ := D.best
  obtain ⟨v,a⟩ := u.shown no
  obtain ⟨w,b,n⟩ := a.another no
  refine ⟨D,X,?_⟩
  intro i h
  by_cases iv : i = v
  · exact iv ▸ a
  by_cases iw : i = w
  · exact iw ▸ b
  exact a.third b c no n.symm (h.low m) (a.tip.edge h c (Ne.symm iv)) (b.tip.edge h c (Ne.symm iw))
end Basis
end BK9.F.Inner

end

/-! ## Preserve -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (Ordinary)
variable {V : Type} [DecidableEq V] {E J : Finset (Finset V)} {A : Finset V}
  {p q t v i w z : V}

def ClosedTips (E : Finset (Finset V)) : Prop :=
  ∀ {v w z}, Tip E v → Tip E w → v ≠ w → hdeg E z = 5 →
    OAdj E v z → OAdj E w z → Tip E z

theorem Step.allTips (s : Step E A J) (m : Hyp E) (c : Cluster E)
    (k : ¬ HasK6 J) (cl : ClosedTips J) (h : Tip E z) : Tip J z := by
  obtain ⟨v,w,a,b,n⟩ := pairInput V J s.child.1 (s.cluster c) k
  by_cases vz : v = z
  · exact vz ▸ a
  by_cases wz : w = z
  · exact wz ▸ b
  obtain ⟨_,d,e,f,_⟩ := s.lowTriangle m c a b n (h.low m)
    (h.edge (s.liftTip a) c (Ne.symm vz)) (h.edge (s.liftTip b) c (Ne.symm wz))
  exact cl a b n d e.symm f.symm

/-- C070 §1. Any degree-five common neighbour of distinct exceptional
lows is itself exceptional. Only the first section of C070 is used. -/
theorem closedTips (m : Hyp E) (c : Cluster E) (nk : ¬ HasK6 E) : ClosedTips E := by
  suffices ∀ n, ∀ J : Finset (Finset V), (verts J).card = n →
      Hyp J → Cluster J → ¬ HasK6 J → ClosedTips J from fun {_ _ _} => this _ E rfl m c nk
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro J eq h g k v w z a b vw d vz wz
    by_cases o : Ordinary J ∅
    · obtain ⟨K,s,t⟩ := descend h k (emptyQuiet J) o
      have cl : ClosedTips K := fun {_ _ _} => ih _ (s.smaller.trans_eq eq) K rfl s.child.1 (s.cluster g) t
      have u := s.allTips h g t cl a
      have y := s.allTips h g t cl b
      obtain ⟨_,l,e,f,_⟩ := s.lowTriangle h g u y vw d vz.symm wz.symm
      exact s.liftTip (cl u y vw l e.symm f.symm)
    obtain ⟨D,X,showing⟩ := Basis.showAll h g o
    exact ((showing _ a).third (showing _ b) g o vw d vz wz).tip

theorem Step.tips (s : Step E A J) (m : Hyp E) (c : Cluster E)
    (k : ¬ HasK6 J) (h : Tip E z) : Tip J z :=
  s.allTips m c k (closedTips s.child.1 (s.cluster c) k) h

theorem Step.others (s : Step E A J) (m : Hyp E) (c : Cluster E)
    (k : ¬ HasK6 J) (z : V) : others E z = others J z := by
  ext i
  rw [mem_others,mem_others]
  exact and_congr_right fun _ => ⟨s.tips m c k,s.liftTip⟩

theorem Step.allExc (s : Step E A J) (m : Hyp E) (c : Cluster E)
    (k : ¬ HasK6 J) (a : Exc E p q t z) : Exc J p q t z := by
  obtain ⟨x,y,u,b⟩ := s.tips m c k (show Tip E z from ⟨p,q,t,a⟩)
  have eq := a.uniqueAt (s.child.2 b) m
  have h : ∀ i ∈ ({p,q,t} : Finset V), High J i := by rw [eq]; exact fun _ => b.high
  have r : OClique J {p,q,t} := by rw [eq]; exact b.clique
  have low : ∀ i ∈ ({p,q,t} : Finset V), OAdj J z i := by rw [eq]; exact b.atLow
  exact ⟨h _ (by simp),h _ (by simp),h _ (by simp),
    ⟨a.ab.1,r _ (by simp) _ (by simp) a.ab.1⟩,⟨a.ac.1,r _ (by simp) _ (by simp) a.ac.1⟩,
    ⟨a.bc.1,r _ (by simp) _ (by simp) a.bc.1⟩,low _ (by simp),low _ (by simp),low _ (by simp),b.rem⟩
end BK9.F.Inner

end

/-! ## Extend -/

section
/- Extensions retaining the exterior colouring. Adapted from RedPatch and RedFill. -/
open Finset BK9.Hyper
namespace BK9.F.Inner
variable {V : Type} [DecidableEq V] {E J F : Finset (Finset V)} {Q S : Finset V}
  {p q t v x y a w : V}

def Proper (E : Finset (Finset V)) (c : V → ℕ) :=
  (∀ v, c v < 5) ∧ ∀ e ∈ E, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b

def Held (F : Finset (Finset V)) (Q : Finset V) (c : V → ℕ) :=
  ∀ e ∈ F, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b

def Fix (Q : Finset V) (d c : V → ℕ) := ∀ i, i ∉ Q → d i = c i

theorem spread (hM : Hyp E) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) {c γ : V → ℕ}
    (hc1 : ∀ v, c v < 5) (hc2 : Held E₁ Q c)
    (hγ : ∀ u ∈ Q, γ u < 5 ∧ γ u ∉ blockedAt E₁ Q c u)
    (sep : ∀ e ∈ E₁, ∀ i ∈ e, i ∈ Q → ∀ j ∈ e, j ∈ Q → i ≠ j → γ i ≠ γ j) :
    ∃ d, (∀ i ∈ Q, d i = γ i) ∧ Fix Q d c ∧ Proper E₁ d := by
  refine ⟨fun v => if v ∈ Q then γ v else c v, fun v m => by simp [m], fun v m => by simp [m], fun v => ?_, fun e he => ?_⟩
  · by_cases hv : v ∈ Q
    · simp only [hv, ite_true]
      exact (hγ v hv).1
    · simp only [hv, ite_false]
      exact hc1 v
  · by_cases hd : Disjoint e Q
    · obtain ⟨a, ha, b, hb, hab⟩ := hc2 e he hd
      refine ⟨a, ha, b, hb, ?_⟩
      have haQ : a ∉ Q := fun h => disjoint_left.mp hd ha h
      have hbQ : b ∉ Q := fun h => disjoint_left.mp hd hb h
      simp only [haQ, hbQ, ite_false]
      exact hab
    · obtain ⟨u, hue, huQ⟩ := not_disjoint_iff.mp hd
      by_cases h2 : ∃ u' ∈ e, u' ∈ Q ∧ u' ≠ u
      · -- two clique vertices in the edge
        obtain ⟨u', hu'e, hu'Q, hne⟩ := h2
        refine ⟨u', hu'e, u, hue, ?_⟩
        simp only [hu'Q, huQ, ite_true]
        exact sep _ he _ hu'e hu'Q _ hue huQ hne
      · -- the edge meets the clique only in `u`
        have h2' : ∀ x ∈ e, x ∈ Q → x = u := by
          intro x hx hxQ
          by_contra hxu
          exact h2 ⟨x, hx, hxQ, hxu⟩
        have heQ : e ∩ Q = {u} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hx, hxQ⟩
            exact h2' x hx hxQ
          · rintro rfl
            exact ⟨hue, huQ⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) hue
        have hpQ : pick u e ∉ Q := fun h => hp2 (h2' _ hp1 h)
        by_cases hall' : ∀ s ∈ e, s ≠ u → c s = c (pick u e)
        · refine ⟨u, hue, pick u e, hp1, ?_⟩
          simp only [huQ, hpQ, ite_true, ite_false]
          intro h
          exact (hγ u huQ).2 (mem_blockedAt.mpr ⟨(hγ u huQ).1, e, he, heQ, fun s hs hsu =>
            (hall' s hs hsu).trans h.symm⟩)
        · have hex : ∃ s ∈ e, s ≠ u ∧ c s ≠ c (pick u e) := by
            by_contra hnex
            refine hall' fun s hs hsu => ?_
            by_contra hcs
            exact hnex ⟨s, hs, hsu, hcs⟩
          obtain ⟨s, hs, hsu, hcs⟩ := hex
          have hsQ : s ∉ Q := fun h => hsu (h2' s hs h)
          refine ⟨s, hs, pick u e, hp1, ?_⟩
          simp only [hsQ, hpQ, ite_false]
          exact hcs

theorem extendLists (h : Hyp E) (sub : F ⊆ E) {c : V → ℕ}
    (lt : ∀ i, c i < 5) (ok : Held F Q c) (L : V → Finset ℕ)
    (good : ∀ i ∈ Q, L i ⊆ range 5 \ blockedAt F Q c i)
    (hall : ∀ U ⊆ Q, U.card ≤ (U.biUnion L).card) :
    ∃ d, (∀ i ∈ Q, d i ∈ L i) ∧ Fix Q d c ∧ Proper F d := by
  obtain ⟨g,m,n⟩ := clique_sdr hall
  have a (i) (im : i ∈ Q) : g i < 5 ∧ g i ∉ blockedAt F Q c i := by
    simpa only [mem_sdiff,mem_range] using good i im (m i im)
  obtain ⟨d,k,f,r⟩ := spread h sub lt ok a (fun _ _ i _ u j _ v ne eq => ne (n u v eq))
  exact ⟨d,fun i im => by rw [k i im]; exact m i im,f,r⟩

theorem freeExtension (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5) (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    (hno : ¬ ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d) :
    ∃ d, Fix Q d c ∧ Proper E₁ d := by
  -- Hall's condition
  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := by
    intro K' hK
    have hle := card_le_card hK
    rw [hQc] at hle
    have hone : ∀ u ∈ K', (range 5 \ blockedAt E₁ Q c u).card
        ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem (fun u => range 5 \ blockedAt E₁ Q c u) hu)
    rcases Nat.lt_or_ge K'.card 5 with h5 | h5
    · rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · simp
      · by_cases h3 : K'.card ≤ 2
        · have := hone u hu
          have := (patch_blocked hM hQc hQ hQr h₁ c (hK hu)).1
          have := hM.deg6 u (hQr u (hK hu))
          omega
        · obtain ⟨w, hw, hw5⟩ := clique_low_of_card hM hQ hQr hK (by omega)
          have := hone w hw
          have := (patch_blocked hM hQc hQ hQr h₁ c (hK hw)).2 hw5
          omega
    · have hKQ : K' = Q := eq_of_subset_of_card_le hK (by omega)
      rw [hKQ, hQc]
      have hsub : range 5 ⊆ Q.biUnion fun u => range 5 \ blockedAt E₁ Q c u := by
        intro d hd
        by_contra hnot
        refine hno ⟨d, mem_range.mp hd, fun u hu => ?_⟩
        by_contra hnb
        exact hnot (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hd, fun hb =>
          hnb (mem_blockedAt.mp hb).2⟩⟩)
      have := card_le_card hsub
      rw [card_range] at this
      exact this
  obtain ⟨d,_,f,r⟩ := extendLists hM h₁ hc1 hc2 _ (fun _ _ => Subset.rfl) hall
  exact ⟨d,f,r⟩

theorem fillFix (hM : Hyp E) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E)
    {Q P : Finset V} (sz : Q.card = 3) (dj : Disjoint Q P)
    (adj : ∀ u ∈ Q, ∀ v ∈ Q ∪ P, u ≠ v → ({u,v} : Finset V) ∈ E)
    (rem : ∀ u ∈ Q, Rem E 5 u) (low : ∃ u ∈ Q, hdeg E u = 5)
    {c : V → ℕ} (hc1 : ∀ v, c v < 5) (rep : (P.image c).card < P.card)
    (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, Fix Q d c ∧ Proper E₁ d := by
  have bound (u) (hu : u ∈ Q) : 8 ≤ (range 5 \ blockedAt E₁ Q c u).card + hdeg E u := by
    have sub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd => mem_range.mpr (mem_blockedAt.mp hd).1
    have l := card_sdiff_add_card_eq_card sub
    rw [card_range] at l
    have h : blockedAt E₁ Q c u ⊆ P.image c ∪ ((qrest E (Q ∪ P) u).image fun e => c (pick u e)) := by
      intro d hd
      obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
      by_cases t : Disjoint e P
      · apply mem_union_right
        obtain ⟨hp1,hp2⟩ := pick_spec (hM.wf _ (h₁ he)) (mem_of_inter_eq heQ)
        refine mem_image.mpr ⟨e,mem_qrest_of_inter (h₁ he) ?_,hall _ hp1 hp2⟩
        rw [inter_union_distrib_left,heQ,disjoint_iff_inter_eq_empty.mp t,union_empty]
      · obtain ⟨v,m,n⟩ := not_disjoint_iff.mp t
        exact mem_union_left _ (mem_image.mpr ⟨v,n,hall v m (fun e => disjoint_left.mp dj hu (e ▸ n))⟩)
    have a := (card_le_card h).trans (card_union_le _ _)
    have b := card_image_le (s := qrest E (Q ∪ P) u) (f := fun e => c (pick u e))
    have d := rest_card (mem_union_left P hu) (adj u hu)
    rw [card_union_of_disjoint dj] at d
    omega
  have hall : ∀ K' ⊆ Q, K'.card ≤ (K'.biUnion fun u => range 5 \ blockedAt E₁ Q c u).card := by
    intro K hK
    have hle := card_le_card hK
    have one (u) (hu : u ∈ K) := (bound _ (hK hu)).trans (Nat.add_le_add_right
      (card_le_card (subset_biUnion_of_mem (fun u => range 5 \ blockedAt E₁ Q c u) hu)) _)
    by_cases e : Q.card ≤ K.card
    · obtain ⟨u,m,n⟩ := low
      have := one u (by rw [eq_of_subset_of_card_le hK e]; exact m)
      omega
    rcases K.eq_empty_or_nonempty with rfl|⟨u,hu⟩
    · simp
    have := one _ hu
    have := hM.deg6 _ (rem u (hK hu))
    omega
  obtain ⟨d,_,f,r⟩ := extendLists hM h₁ hc1 hc2 _ (fun _ _ => Subset.rfl) hall
  exact ⟨d,f,r⟩
end BK9.F.Inner

end

/-! ## Stain -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (dropX)
variable {V : Type} [DecidableEq V] {E J F : Finset (Finset V)} {Q S A : Finset V}
  {p q t v x y a w i : V}

/-- C072 requires control on the full exterior entries of edges at A.
The last incidence at v need not be controlled. -/
structure Stain (E : Finset (Finset V)) (A : Finset V) (v : V) (c : V → ℕ) : Prop where
  ok : Proper (dropX E (insert v A)) c
  tips : ∀ i ∈ others E v, c i < 2
  shade : ∀ i ∈ A, ∀ g ∈ E, i ∈ g → ∀ j ∈ g, j ∉ insert v A → c j < 2

theorem Stain.paint {c : V → ℕ} (h : Stain E A v c) : Walk.Paint E A (others E v) v :=
  ⟨c,h.ok.1,h.tips,fun i m j n e => h.shade _ m _ e (mem_insert_self ..) _ (by simp) n,h.ok.2⟩

theorem Basis.Shown.stain {D : Basis E} {X : Finset V} (h : D.Shown X v)
    (k : Cluster E) (a : Exc E p q t v) : ∃ c, Stain E {p,q,t} v c := by
  obtain ⟨_,_,_,i,j,u,_,s⟩ := h
  have d := s.dye
  rw [s.exc.uniqueAt a D.M] at d
  obtain ⟨c,lt,h,ok⟩ := d
  refine ⟨c,⟨lt,ok⟩,?_,fun z m g ge zg => h g ge z (mem_insert_of_mem m) zg⟩
  intro z zm
  obtain ⟨ne,x,y,b,r⟩ := mem_others.mp zm
  exact h _ (k a r ne.symm) _ (mem_insert_self ..) (mem_insert_self ..) _ (by simp)
    (by simp [ne,a.lowOff (D.M.low r)])

theorem Tip.live (e : Tip E v) : v ∈ verts E := by
  obtain ⟨_,_,_,a⟩ := e
  exact subset_verts a.wa.2 (mem_insert_self ..)

theorem Exc.sub (a : Exc E p q t v) : insert v ({p,q,t} : Finset V) ⊆ verts E := by
  intro i h
  rcases mem_insert.mp h with rfl|k
  · exact subset_verts a.wa.2 (mem_insert_self ..)
  exact subset_verts (a.atLow i k).2 (by simp)

theorem noVerts (h : ∀ g ∈ J, Disjoint g Q) (m : i ∈ verts J) : i ∉ Q := by
  obtain ⟨g,k,n⟩ := mem_verts.mp m
  exact disjoint_left.mp (h g k) n

theorem Step.restore {R : Finset V} {c d : V → ℕ} (s : Step E R J) (m : Hyp E) (k : Cluster E)
    (n : ¬ HasK6 J) (b : Stain J A v c) (fix : ∀ z, Tip J z → d z = c z)
    (ok : Proper (dropX E (insert v A)) d)
    (shade : ∀ i ∈ A, ∀ g ∈ E, i ∈ g → ∀ j ∈ g, j ∉ insert v A → d j < 2) :
    Stain E A v d := by
  refine ⟨ok,?_,shade⟩
  rw [s.others m k n]
  intro z zm
  rw [fix _ (mem_others.mp zm).2]
  exact b.tips z zm

/-- A surviving member of the high triangle loses no edge unless replaced. -/
theorem fullStar (m : High E i) (k : High J i) (L : Finset (Finset V))
    (sub : L ⊆ E.filter (fun g => i ∈ g)) (f : Finset V → Finset V)
    (cover : ∀ g ∈ J, i ∈ g → ∃ e ∈ L, f e = g) {g} (ge : g ∈ E) (ig : i ∈ g) : g ∈ L := by
  have a : J.filter (fun g => i ∈ g) ⊆ L.image f := by
    intro e h
    obtain ⟨k,j⟩ := mem_filter.mp h
    exact mem_image.mpr (cover _ k j)
  have r : hdeg J i ≤ L.card := (card_le_card a).trans card_image_le
  rw [eq_of_subset_of_card_le sub (by change hdeg E i ≤ _; rw [m.2]; rwa [k.2] at r)]
  exact mem_filter.mpr ⟨ge,ig⟩
end BK9.F.Inner

end

/-! ## ShadePair -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
variable {V : Type} [DecidableEq V] {E F : Finset (Finset V)} {Q S : Finset V}
  {a b l : V} {c : V → ℕ}

/-- The one low needing a shade, plus the unrestricted outside colours
at every low. The lists are evaluated after dropping the protected set. -/
structure Job (E F : Finset (Finset V)) (Q : Finset V) (l : V) (c : V → ℕ) : Prop where
  h : Hyp E
  sub : F ⊆ E
  sz : Q.card = 5
  patch : Patch E Q
  rem : ∀ i ∈ Q, Rem E 5 i
  atQ : l ∈ Q
  low : hdeg E l = 5
  lt : ∀ i, c i < 5
  ok : Held F Q c
  free : ∀ d < 2, d ∉ blockedAt F Q c l
  outside : ∀ i ∈ Q, hdeg E i = 5 → ∀ d < 5, 2 ≤ d → d ∉ blockedAt F Q c i

namespace Job
variable (f : Job E F Q l c)
include f

/-- A high with a two-element list uses every incidence outside its
three low neighbours for a separate prohibition. -/
theorem separate (am : a ∈ Q) (ad : hdeg E a = 6) (bd : hdeg E b = 6) (bm : b ∈ Q)
    (ab : a ≠ b) (small : (range 5 \ blockedAt F Q c a).card = 2)
    {g} (ge : g ∈ E) (ag : a ∈ g) (bg : b ∈ g) : False := by
  let U := Q.filter fun i => hdeg E i = 5
  let R := insert a U
  let L := F.filter fun e => e ∩ Q = {a}
  have sub : blockedAt F Q c a ⊆ L.image fun e => c (pick a e) := by
    intro d hd
    obtain ⟨_,e,he,k,h⟩ := mem_blockedAt.mp hd
    obtain ⟨x,y⟩ := pick_spec (f.h.wf e (f.sub he)) (mem_of_inter_eq k)
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,k⟩,h _ x y⟩
  have bs : blockedAt F Q c a ⊆ range 5 := fun _ h => mem_range.mpr (mem_blockedAt.mp h).1
  have n := card_sdiff_add_card_eq_card bs
  rw [card_range] at n
  have le := (card_le_card sub).trans card_image_le
  have ar : a ∈ R := mem_insert_self ..
  have rq : R ⊆ Q := insert_subset am (filter_subset ..)
  have low (i) (im : i ∈ R) (ne : a ≠ i) : hdeg E i = 5 :=
    (mem_filter.mp ((mem_insert.mp im).resolve_left ne.symm)).2
  have count := rest_card (E := E) ar (fun i im ne => by
    rw [pair_comm]; exact f.patch.full i (rq im) (low _ im ne) a am ne.symm)
  have h3 : 3 ≤ U.card := clique_three_low f.h f.sz f.patch f.rem
  have rc : R.card = U.card + 1 := card_insert_of_notMem (by simp [U,ad])
  have subL : L ⊆ qrest E R a := by
    intro e em
    obtain ⟨fe,eq⟩ := mem_filter.mp em
    refine mem_qrest_of_inter (f.sub fe) (Subset.antisymm ?_ ?_)
    · rw [← eq]
      exact inter_subset_inter Subset.rfl rq
    exact singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_inter_eq eq,ar⟩)
  have gr : g ∈ qrest E R a := by
    refine mem_qrest.mpr ⟨ge,ag,?_⟩
    intro i im ne eq
    rw [eq] at bg
    have bi := mem_singleton.mp ((mem_insert.mp bg).resolve_left ab.symm)
    have := low i im ne.symm
    subst i
    omega
  rw [← eq_of_subset_of_card_le subL (by omega)] at gr
  have gm := mem_inter.mpr ⟨bg,bm⟩
  rw [(mem_filter.mp gr).2,mem_singleton] at gm
  exact ab gm.symm

theorem share (am : a ∈ Q) (ad : hdeg E a = 6) (bm : b ∈ Q) (bd : hdeg E b = 6)
    (ne : a ≠ b) (sa : range 5 \ blockedAt F Q c a = range 2)
    (sb : range 5 \ blockedAt F Q c b = range 2) :
    ∃ d, d l < 2 ∧ Fix Q d c ∧ Proper F d := by
  let U := Q.filter fun i => hdeg E i = 5
  have al : a ≠ l := by rintro rfl; have := f.low; omega
  have bl : b ≠ l := by rintro rfl; have := f.low; omega
  have u3 : U.card ≤ 3 := by
    have ua : a ∉ U := by simp [U,ad]
    have ub : b ∉ U := by simp [U,bd]
    have sub : insert a (insert b U) ⊆ Q := insert_subset am (insert_subset bm (filter_subset ..))
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp [ne,ua]),card_insert_of_notMem ub,f.sz] at this
    omega
  have ends (i) (im : i ∈ Q) (hi : hdeg E i ≠ 5) : i = a ∨ i = b := by
    by_contra! n
    have u : ({i,a,b} : Finset V) ⊆ Q.filter fun j => hdeg E j = 6 :=
      insert_subset (mem_filter.mpr ⟨im,(rem_deg f.h (f.rem _ im)).resolve_left hi⟩)
        (pair_subset_of_mem (mem_filter.mpr ⟨am,ad⟩) (mem_filter.mpr ⟨bm,bd⟩))
    have := (card_le_card u).trans f.patch.few
    simp [n.1,n.2,ne] at this
  obtain ⟨g,gm,inj⟩ := clique_sdr (K := U) (L := fun _ => range 5 \ range 2) (by
    intro K k
    rcases K.eq_empty_or_nonempty with rfl|⟨i,h⟩
    · simp
    have sub := subset_biUnion_of_mem (fun _ : V => range 5 \ range 2) h
    exact ((card_le_card k).trans u3).trans (le_trans (by decide) (card_le_card sub)))
  let d (i) := if i = l then 1 else if hdeg E i = 5 then g i else 0
  have lo (i) (im : i ∈ Q) (h : hdeg E i = 5) : 2 ≤ g i ∧ g i < 5 := by
    have := gm i (mem_filter.mpr ⟨im,h⟩)
    simp only [mem_sdiff,mem_range,not_lt] at this
    exact this.symm
  have good (i) (im : i ∈ Q) : d i < 5 ∧ d i ∉ blockedAt F Q c i := by
    by_cases il : i = l
    · subst i
      exact by simpa [d] using f.free 1 (by decide)
    by_cases hi : hdeg E i = 5
    · obtain ⟨m,k⟩ := lo _ im hi
      simpa [d,il,hi] using And.intro k (f.outside _ im hi _ k m)
    have sub : 0 ∈ range 5 \ blockedAt F Q c i := by
      rcases ends _ im hi with rfl|rfl
      · simp [sa]
      simp [sb]
    simpa [d,il,hi] using sub
  have sep (e) (em : e ∈ F) (i) (ie : i ∈ e) (im : i ∈ Q) (j) (je : j ∈ e)
      (jm : j ∈ Q) (ij : i ≠ j) : d i ≠ d j := by
    have dis (k) (km : k ∈ Q) (kl : k ≠ l) : d k ≠ 1 := by
      by_cases hi : hdeg E k = 5
      · have := (lo _ km hi).1
        simp only [d,kl,hi,ite_false,ite_true]
        omega
      simp [d,kl,hi]
    by_cases il : i = l
    · subst i
      simpa [d] using Ne.symm (dis _ jm ij.symm)
    by_cases jl : j = l
    · subst j
      simpa [d] using dis _ im ij
    simp only [d,il,jl,ite_false]
    split_ifs with hi hj hj
    · exact fun eq => ij (inj (mem_filter.mpr ⟨im,hi⟩) (mem_filter.mpr ⟨jm,hj⟩) eq)
    · have := (lo _ im hi).1; omega
    · have := (lo _ jm hj).1; omega
    have sm : (range 5 \ blockedAt F Q c a).card = 2 := by rw [sa,card_range]
    rcases ends _ im hi with rfl|rfl <;> rcases ends _ jm hj with rfl|rfl <;>
      first | exact (ij rfl).elim | exact (f.separate am ad bd bm ne sm (f.sub em) ie je).elim |
        exact (f.separate am ad bd bm ne sm (f.sub em) je ie).elim
  obtain ⟨r,k,b,z⟩ := spread f.h f.sub f.lt f.ok good sep
  exact ⟨r,by simp [k _ f.atQ,d],b,z⟩
end Job
end BK9.F.Inner

end

/-! ## ShadeHall -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
variable {V : Type} [DecidableEq V] {E F : Finset (Finset V)} {Q : Finset V}
  {l : V} {c : V → ℕ}

theorem Job.assign (f : Job E F Q l c) : ∃ d, d l < 2 ∧ Fix Q d c ∧ Proper F d := by
  let L (i) := if i = l then range 2 else range 5 \ blockedAt F Q c i
  have ll : L l = range 2 := by simp [L]
  have good (i) (_ : i ∈ Q) : L i ⊆ range 5 \ blockedAt F Q c i := by
    by_cases n : i = l
    · subst i
      rw [ll]
      intro d dm
      have h := mem_range.mp dm
      exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),f.free d h⟩
    simp [L,n]
  have sizes (i) (im : i ∈ Q) : 2 ≤ (L i).card ∧
      (i ≠ l → hdeg E i = 5 → 4 ≤ (L i).card) := by
    by_cases n : i = l
    · simp [L,n]
    simpa [L,n] using patch_blocked f.h f.sz f.patch f.rem f.sub c im
  by_cases hall : ∀ U ⊆ Q, U.card ≤ (U.biUnion L).card
  · obtain ⟨d,h,k,r⟩ := extendLists f.h f.sub f.lt f.ok L good hall
    exact ⟨d,by simpa [ll] using h _ f.atQ,k,r⟩
  push Not at hall
  obtain ⟨U,us,small⟩ := hall
  have size := (card_le_card us).trans_eq f.sz
  have lt5 : U.card < 5 := by
    by_contra! big
    have eq := eq_of_subset_of_card_le us (by rw [f.sz]; exact big)
    subst U
    obtain ⟨i,im,n⟩ := exists_mem_ne (show 1 < (Q.filter fun u => hdeg E u = 5).card from
      lt_of_lt_of_le (by decide) (clique_three_low f.h f.sz f.patch f.rem)) l
    obtain ⟨iq,lo⟩ := mem_filter.mp im
    have r : range 5 ⊆ Q.biUnion L := by
      intro d dm
      by_cases s : d < 2
      · exact mem_biUnion.mpr ⟨l,f.atQ,ll.symm ▸ mem_range.mpr s⟩
      exact mem_biUnion.mpr ⟨i,iq,by
        simp only [L,n,ite_false]
        exact mem_sdiff.mpr ⟨dm,f.outside i iq lo _ (mem_range.mp dm) (le_of_not_gt s)⟩⟩
    have := card_le_card r
    rw [card_range] at this
    omega
  obtain ⟨i,im⟩ := card_pos.mp (show 0 < U.card by omega)
  have le (j) (jm : j ∈ U) := card_le_card (subset_biUnion_of_mem L jm)
  have bound := (sizes i (us im)).1.trans (le i im)
  have hi (j) (jm : j ∈ U) (n : j ≠ l) : hdeg E j = 6 := by
    apply (rem_deg f.h (f.rem _ (us jm))).resolve_left
    intro d
    have := ((sizes _ (us jm)).2 n d).trans (le j jm)
    omega
  obtain ⟨u,um,lo⟩ := clique_low_of_card f.h f.patch f.rem us (by omega)
  have ul : u = l := by
    by_contra n
    have := hi u um n; omega
  subst u
  have u2 : (U.erase l).card ≤ 2 := by
    apply le_trans _ f.patch.few
    apply card_le_card
    intro j jm
    obtain ⟨n,k⟩ := mem_erase.mp jm
    exact mem_filter.mpr ⟨us k,hi _ k n⟩
  rw [card_erase_of_mem um] at u2
  have same (j) (jm : j ∈ U) (n : j ≠ l) : range 5 \ blockedAt F Q c j = range 2 := by
    have eq (i) (im : i ∈ U) : L i = U.biUnion L :=
      eq_of_subset_of_card_le (subset_biUnion_of_mem L im) (by have := (sizes i (us im)).1; omega)
    simpa [L,n] using (eq j jm).trans (eq l um).symm
  obtain ⟨a,am,b,bm,ne⟩ := one_lt_card.mp (show 1 < (U.erase l).card by rw [card_erase_of_mem um]; omega)
  obtain ⟨al,au⟩ := mem_erase.mp am
  obtain ⟨bl,bu⟩ := mem_erase.mp bm
  exact f.share (us au) (hi _ au al) (us bu) (hi _ bu bl) ne (same _ au al) (same _ bu bl)
end BK9.F.Inner

end

/-! ## ManyColor -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (dropX)
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {Q S : Finset V}
  {l i : V} {c : V → ℕ}

structure Many (E : Finset (Finset V)) (Q : Finset V) : Prop where
  h : Hyp E
  sz : Q.card = 5
  patch : Patch E Q
  rem : ∀ i ∈ Q, Rem E 5 i

namespace Many
local notation "J" => b1_J E Q
theorem off (m : i ∈ verts J) : i ∉ Q := by
  obtain ⟨g,h,k⟩ := mem_verts.mp m
  exact fun b => b1_notMem_of_mem_J h b k

theorem stays (m : High E i) (h : High J i)
    (n : i ∉ tails E Q) {g} (ge : g ∈ E) (ig : i ∈ g) : Disjoint g Q := by
  let L := (E.filter fun e => i ∈ e).filter fun e => Disjoint e Q
  have cover (e) (em : e ∈ J) (im : i ∈ e) : ∃ l ∈ L, id l = e := by
    obtain ⟨a,b⟩ := (b1_mem_J.mp em).resolve_left fun eq => n (eq ▸ im)
    exact ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨a,im⟩,b⟩,rfl⟩
  exact (mem_filter.mp (fullStar m h L (filter_subset ..) _ cover ge ig)).2

theorem held (h : Proper (dropX J S) c) : Held (dropX E S) Q c := by
  intro g gm d
  obtain ⟨e,r⟩ := mem_filter.mp gm
  exact h.2 _ (mem_filter.mpr ⟨b1_mem_J.mpr (.inr ⟨e,d⟩),r⟩)

variable (f : Many E Q)
include f

theorem independent {i j} (a : i ∈ tails E Q) (b : j ∈ tails E Q)
    (e : ({i,j} : Finset V) ∈ E) : False := by
  obtain ⟨d,lt,k⟩ := clique_exists_col f.h f.sz f.rem
  obtain ⟨_,_,h,_⟩ := tails_mono f.h f.sz f.patch f.rem lt k
  obtain ⟨x,xm,y,ym,n⟩ := k _ e (disjoint_insert_left.mpr
    ⟨tails_notMem a,disjoint_singleton_left.mpr (tails_notMem b)⟩)
  have sub := pair_subset_of_mem a b
  exact n ((h x (sub xm)).trans (h y (sub ym)).symm)

theorem free (h : Proper (dropX J S) c) : ∃ d, Fix Q d c ∧ Proper (dropX E S) d := by
  refine freeExtension f.h f.sz f.patch f.rem (filter_subset ..) h.1 (held h) ?_
  rintro ⟨b,_,all⟩
  have key (i) (im : i ∈ tails E Q) : c i = b ∧ i ∉ S := by
    obtain ⟨l,lq,d,e,ge,k,m,n⟩ := mem_tails.mp im
    obtain ⟨g,gm,t,r⟩ := all l lq
    obtain ⟨_,_,_,_,_,uniq,_⟩ := tails_of_low f.h f.sz f.patch f.rem lq d
    obtain ⟨u,z⟩ := mem_filter.mp gm
    have eq := (uniq _ ge k).trans (uniq _ u t).symm
    subst g
    exact ⟨r i m n,disjoint_left.mp z m⟩
  have sub : Disjoint (tails E Q) S := disjoint_left.mpr fun i m => (key i m).2
  obtain ⟨x,xm,y,ym,n⟩ := h.2 _ (mem_filter.mpr ⟨b1_mem_J.mpr (.inl rfl),sub⟩)
  exact n ((key _ xm).1.trans (key _ ym).1.symm)

theorem locked (h : Proper (dropX J S) c) (is : i ∈ S)
    (lq : l ∈ Q) (ld : hdeg E l = 5) {g} (ge : g ∈ E) (k : g ∩ Q = {l}) (ig : i ∈ g)
    (shade : ∀ j ∈ tails E Q, j ∉ S → c j < 2) :
    ∃ d, d l < 2 ∧ Fix Q d c ∧ Proper (dropX E S) d := by
  apply Job.assign
  refine ⟨f.h,filter_subset ..,f.sz,f.patch,f.rem,lq,ld,h.1,held h,?_,?_⟩
  · intro b _ h
    obtain ⟨_,e,m,z,_⟩ := mem_blockedAt.mp h
    obtain ⟨_,_,_,_,_,uniq,_⟩ := tails_of_low f.h f.sz f.patch f.rem lq ld
    obtain ⟨u,r⟩ := mem_filter.mp m
    have eq := (uniq _ ge k).trans (uniq _ u z).symm
    exact disjoint_left.mp r (eq ▸ ig) is
  intro j jq jd b _ big h
  obtain ⟨_,e,m,z,y⟩ := mem_blockedAt.mp h
  obtain ⟨u,r⟩ := mem_filter.mp m
  obtain ⟨a,w⟩ := pick_spec (f.h.wf e u) (mem_of_inter_eq z)
  have small := shade _ (mem_tails.mpr ⟨j,jq,jd,e,u,z,a,w⟩) (disjoint_left.mp r a)
  rw [y _ a w] at small
  omega
end Many
end BK9.F.Inner

end

/-! ## ManyLift -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner.Many
open Walk (dropX)
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {Q R : Finset V}
  {p q t v : V} {c : V → ℕ}
local notation "J" => b1_J E Q

theorem restore (f : Many E Q) (far : Far E R Q) (count : 2 ≤ (tails E Q).card)
    (k : Cluster E) (n : ¬ HasK6 J) (a : Exc E p q t v) (h : Stain J {p,q,t} v c) :
    ∃ d, Stain E {p,q,t} v d := by
  have s := Step.many f.h f.sz f.patch far count
  have r := s.allExc f.h k n a
  let A := ({p,q,t} : Finset V)
  let S := insert v A
  have free (d) (fix : Fix Q d c) (i) (im : i ∈ A) (m : i ∉ tails E Q)
      (g) (ge : g ∈ E) (ig : i ∈ g) (j) (jg : j ∈ g) (js : j ∉ S) : d j < 2 := by
    have dis := stays (a.high im) (r.high im) m ge ig
    rw [fix _ (disjoint_left.mp dis jg)]
    exact h.shade _ im _ (b1_mem_J.mpr (.inr ⟨ge,dis⟩)) ig j jg js
  by_cases ds : Disjoint A (tails E Q)
  · obtain ⟨d,z,b⟩ := f.free h.ok
    exact ⟨d,s.restore f.h k n h (fun _ m => z _ (off m.live)) b
      (fun i m => free _ z i m (disjoint_left.mp ds m))⟩
  obtain ⟨i,im,hit⟩ := not_disjoint_iff.mp ds
  have color := h.shade _ im _ (b1_mem_J.mpr (.inl rfl)) hit
  obtain ⟨l,lq,ld,e,em,eq,ie,il⟩ := mem_tails.mp hit
  obtain ⟨d,dl,fix,z⟩ := f.locked h.ok (mem_insert_of_mem im) lq ld em eq ie color
  refine ⟨d,s.restore f.h k n h (fun _ m => fix _ (off m.live)) z ?_⟩
  intro u um g ge ug j jg js
  by_cases hit' : u ∈ tails E Q
  · have ui : u = i := by
      by_contra ne
      exact f.independent hit' hit (a.clique _ um _ im ne)
    subst u
    by_cases dis : Disjoint g Q
    · rw [fix _ (disjoint_left.mp dis jg)]
      exact h.shade _ im _ (b1_mem_J.mpr (.inr ⟨ge,dis⟩)) ug j jg js
    have same : g = e := by
      by_contra ne
      have := b1_hdeg_two ge em ne ug ie dis (fun ds => disjoint_left.mp ds (mem_of_inter_eq eq) lq)
      rw [(a.high im).2,(r.high im).2] at this
      omega
    subst g
    by_cases jl : j = l
    · exact jl ▸ dl
    have b := mem_tails.mpr ⟨l,lq,ld,e,em,eq,jg,jl⟩
    rw [fix _ (tails_notMem b)]
    exact color _ b js
  exact free d fix u um hit' g ge ug j jg js
end BK9.F.Inner.Many

end

/-! ## SingleColor -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (dropX)
variable {V : Type} [DecidableEq V] {E J : Finset (Finset V)} {Q S R : Finset V}
  {p q t v a w i : V}

theorem b2_Cfg.fix (b : b2_Cfg E Q w a) {c : V → ℕ} (n : w ∉ S)
    (ok : Proper (dropX (b2_J E Q w a) S) c) :
    ∃ d, d a = c w ∧ Fix Q d c ∧ Proper (dropX E S) d := by
  let F := dropX E S
  have sub : F ⊆ E := filter_subset _ _
  let L (i) := if i = a then {c w} else range 5 \ blockedAt F Q c i
  have fixed : L a = {c w} := by simp [L]
  have good (i) (im : i ∈ Q) : L i ⊆ range 5 \ blockedAt F Q c i := by
    by_cases ne : i = a
    · subst i
      rw [fixed,singleton_subset_iff]
      refine mem_sdiff.mpr ⟨mem_range.mpr (ok.1 w),?_⟩
      intro h
      obtain ⟨_,g,gm,k,hg⟩ := mem_blockedAt.mp h
      have z : insert w (g.erase a) ∈ b2_J E Q w a := b2_mem_J.mpr (.inr ⟨g,sub gm,k,rfl⟩)
      have ds : Disjoint (insert w (g.erase a)) S :=
        disjoint_insert_left.mpr ⟨n,((mem_filter.mp gm).2).mono_left (erase_subset ..)⟩
      obtain ⟨x,hx,y,hy,k⟩ := ok.2 _ (mem_filter.mpr ⟨z,ds⟩)
      have eq (u) (h : u ∈ insert w (g.erase a)) : c u = c w := by
        rcases mem_insert.mp h with rfl|m
        · rfl
        exact hg u (mem_erase.mp m).2 (mem_erase.mp m).1
      exact k ((eq x hx).trans (eq y hy).symm)
    simp [L,ne]
  have patch := b.hM.patch b.hQ b.hQr b.hQc.ge
  have hall (U : Finset V) (us : U ⊆ Q) : U.card ≤ (U.biUnion L).card := by
    have count := (card_le_card us).trans_eq b.hQc
    have wide (i) (im : i ∈ U) (ne : i ≠ a) :
        2 ≤ (U.biUnion L).card ∧ (hdeg E i = 5 → 4 ≤ (U.biUnion L).card) := by
      have h := card_le_card (subset_biUnion_of_mem L im)
      simp only [L,ite_false,ne] at h
      obtain ⟨y,z⟩ := patch_blocked b.hM b.hQc patch b.hQr sub c (us im)
      exact ⟨y.trans h,fun d => (z d).trans h⟩
    by_cases full : U = Q
    · subst U
      obtain ⟨u,um,lo⟩ := b.low
      have h : range 5 ⊆ Q.biUnion L := by
        intro k km
        by_cases eq : k = c w
        · exact mem_biUnion.mpr ⟨a,b.haQ,by simp [fixed,eq]⟩
        have ne : u ≠ a := by
          rintro rfl
          obtain ⟨c',lt,r⟩ := clique_exists_col b.hM b.hQc b.hQr
          obtain ⟨_,_,f⟩ := clique_blocked b.hM b.hQc patch b.hQr lt r
          obtain ⟨g,gm,d,_⟩ := f _ um
          exact b.high g gm d (by rw [lo g gm d]; simp)
        apply mem_biUnion.mpr
        refine ⟨u,um,?_⟩
        simp only [L,ite_false,ne]
        refine mem_sdiff.mpr ⟨km,?_⟩
        intro h
        obtain ⟨_,g,gm,r,f⟩ := mem_blockedAt.mp h
        exact eq (f w (by rw [lo g (sub gm) r]; simp) (fun e => b.hwQ (e ▸ um))).symm
      exact count.trans (by simpa using card_le_card h)
    have small : U.card < 5 := (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨us,full⟩)).trans_eq b.hQc
    by_cases big : 3 ≤ U.card
    · obtain ⟨i,im,d⟩ := clique_low_of_card b.hM patch b.hQr us big
      have ne : i ≠ a := by rintro rfl; have := b.ah.2; omega
      exact (show U.card ≤ 4 by omega).trans ((wide i im ne).2 d)
    by_cases yes : ∃ i ∈ U, i ≠ a
    · obtain ⟨i,im,ne⟩ := yes
      exact (show U.card ≤ 2 by omega).trans (wide i im ne).1
    push Not at yes
    rcases U.eq_empty_or_nonempty with rfl|⟨u,um⟩
    · simp
    have eq : U = {a} := eq_singleton_iff_unique_mem.mpr ⟨yes _ um ▸ um,yes⟩
    simp [eq,fixed]
  have held : Held F Q c := by
    intro g ge dg
    obtain ⟨e,r⟩ := mem_filter.mp ge
    exact ok.2 _ (mem_filter.mpr ⟨b2_mem_J.mpr (.inl ⟨e,dg⟩),r⟩)
  obtain ⟨d,h,f,k⟩ := extendLists b.hM sub ok.1 held L good hall
  exact ⟨d,by simpa [fixed] using h a b.haQ,f,k⟩
end BK9.F.Inner

end

/-! ## SingleLift -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {Q R : Finset V}
  {p q t v a w i : V}

theorem b2_Cfg.shade (b : b2_Cfg E Q w a) (m : High E i) (h : High (b2_J E Q w a) i)
    {g} (ge : g ∈ E) (ig : i ∈ g) : Disjoint g Q ∨ g ∩ Q = {a} := by
  have n : i ≠ w := by rintro rfl; have := b2_J_deg_w b; have := h.2; omega
  let L := (E.filter fun e => i ∈ e).filter fun e => Disjoint e Q ∨ e ∩ Q = {a}
  let f (e : Finset V) := if Disjoint e Q then e else insert w (e.erase a)
  have cover (e) (em : e ∈ b2_J E Q w a) (im : i ∈ e) : ∃ l ∈ L, f l = e := by
    rcases b2_mem_J.mp em with ⟨k,d⟩|⟨l,lm,r,rfl⟩
    · exact ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨k,im⟩,.inl d⟩,by simp [f,d]⟩
    have il := (mem_erase.mp ((mem_insert.mp im).resolve_left n)).2
    have nd : ¬ Disjoint l Q := fun d => disjoint_left.mp d (mem_of_inter_eq r) b.haQ
    exact ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨lm,il⟩,.inr r⟩,by simp [f,nd]⟩
  exact (mem_filter.mp (fullStar m h L (filter_subset ..) f cover ge ig)).2

theorem b2_Cfg.restore (b : b2_Cfg E Q w a) (far : Far E R Q)
    (k : Cluster E) (n : ¬ HasK6 (b2_J E Q w a)) (u : Exc E p q t v)
    {c : V → ℕ} (h : Stain (b2_J E Q w a) {p,q,t} v c) : ∃ d, Stain E {p,q,t} v d := by
  have s := Step.single b far
  have y := s.allExc b.hM k n u
  have nw : w ∉ insert v ({p,q,t} : Finset V) := by
    intro m
    rcases mem_insert.mp m with rfl|g
    · have := b.hM.low u; have := b.wh.2; omega
    have := (y.high g).2; have := b2_J_deg_w b; omega
  obtain ⟨d,eq,f,r⟩ := b.fix nw h.ok
  have off (i) (im : i ∈ verts (b2_J E Q w a)) : i ∉ Q := noVerts (fun _ => b2_J_disj b) im
  refine ⟨d,s.restore b.hM k n h (fun z m => f z (off z m.live)) r ?_⟩
  intro i im g ge ig j jg js
  rcases b.shade (u.high im) (y.high im) ge ig with dis|hit
  · rw [f j (disjoint_left.mp dis jg)]
    exact h.shade _ im _ (b2_mem_J.mpr (.inl ⟨ge,dis⟩)) ig _ jg js
  have ia : i ≠ a := fun e => off _ (y.sub (mem_insert_of_mem im)) (e ▸ b.haQ)
  have em : insert w (g.erase a) ∈ b2_J E Q w a := b2_mem_J.mpr (.inr ⟨g,ge,hit,rfl⟩)
  have color := h.shade _ im _ em (mem_insert_of_mem (mem_erase.mpr ⟨ia,ig⟩))
  by_cases ja : j = a
  · rw [ja,eq]
    exact color w (mem_insert_self ..) nw
  have jq : j ∉ Q := by
    intro m
    have : j ∈ g ∩ Q := mem_inter.mpr ⟨jg,m⟩
    rw [hit,mem_singleton] at this
    exact ja this
  rw [f j jq]
  exact color j (mem_insert_of_mem (mem_erase.mpr ⟨ja,jg⟩)) js
end BK9.F.Inner

end

/-! ## MergeColor -/

section
open Finset BK9.Hyper
namespace BK9.F.Inner
open Walk (dropX)
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T R : Finset V}
  {p q t v x y i : V}

namespace Fork
variable (f : Fork E T x y) {a b c w : V}
include f
local notation "J" => ident E T x y

theorem fix {F : Finset (Finset V)} (sub : F ⊆ E) {g : V → ℕ} (lt : ∀ v, g v < 5)
    (ok : ∀ e ∈ F, Disjoint e T → ∃ u ∈ sig x y e, ∃ v ∈ sig x y e, g u ≠ g v) :
    ∃ d, (∀ i, i ∉ T → d i = if i = y then g x else g i) ∧ Proper F d := by
  let d (i) := if i = y then g x else g i
  refine fillFix f.M sub f.sz (P := {x,y}) ?_ ?_ f.rem f.low (c := d) ?_ ?_ ?_
  · exact disjoint_right.mpr fun u m => by
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl | rfl
      · exact f.nx
      exact f.ny
  · intro u m v n ne
    simp only [mem_union,mem_insert,mem_singleton] at n
    rcases n with n|rfl|rfl
    · exact f.cl _ m _ n ne
    · exact (f.ex _ m).2
    exact (f.ey _ m).2
  · intro i
    unfold d
    split <;> apply lt
  · rw [card_pair f.ne]
    simp [d,f.ne]
  · intro e he hd
    have back (i) (m : i ∈ sig x y e) : ∃ j ∈ e, d j = g i := by
      by_cases n : y ∈ e
      · rw [sig_of_mem n] at m
        rcases mem_insert.mp m with rfl|m
        · exact ⟨y,n,by simp [d]⟩
        exact ⟨i,(mem_erase.mp m).2,by simp [d,(mem_erase.mp m).1]⟩
      rw [sig_of_notMem n] at m
      exact ⟨i,m,by simp [d,show i ≠ y from fun h => n (h ▸ m)]⟩
    obtain ⟨u,hu,v,hv,l⟩ := ok e he hd
    obtain ⟨a,ha,ia⟩ := back _ hu
    obtain ⟨b,hb,ib⟩ := back _ hv
    exact ⟨a,ha,b,hb,by rwa [ia,ib]⟩

theorem off (a : Exc J p q t v) : x ∉ ({p,q,t} : Finset V) := by
  apply f.outside _ (fun _ m => a.high m)
  intro u m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨_,by simp,_,by simp,a.bc.1,a.ab,a.ac⟩
  · exact ⟨_,by simp,_,by simp,a.ac.1,a.ab.symm,a.bc⟩
  exact ⟨_,by simp,_,by simp,a.ab.1,a.ac.symm,a.bc.symm⟩

theorem fresh (m : i ∈ verts J) : i ∉ T ∧ i ≠ y := by
  obtain ⟨g,gm,ig⟩ := mem_verts.mp m
  exact notMem_of_mem_ident f.nx f.ne gm ig

omit f in
theorem keep (m : High E i) (h : High J i) (n : i ≠ x)
    {g} (ge : g ∈ E) (ig : i ∈ g) : Disjoint g T := by
  let L := (E.filter fun e => i ∈ e).filter fun e => Disjoint e T
  have cover (e) (em : e ∈ J) (im : i ∈ e) : ∃ l ∈ L, sig x y l = e := by
    obtain ⟨l,lm,d,rfl⟩ := mem_ident.mp em
    have il : i ∈ l := by
      by_cases yes : y ∈ l
      · rw [sig_of_mem yes] at im
        exact (mem_erase.mp ((mem_insert.mp im).resolve_left n)).2
      rwa [sig_of_notMem yes] at im
    exact ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨lm,il⟩,d⟩,rfl⟩
  exact (mem_filter.mp (fullStar m h L (filter_subset ..) _ cover ge ig)).2

theorem restore (far : Far E R (insert x (insert y T))) (k : Cluster E)
    (n : ¬ HasK6 J) (a : Exc E p q t v) {c : V → ℕ} (h : Stain J {p,q,t} v c) :
    ∃ d, Stain E {p,q,t} v d := by
  have s := Step.merge f far
  have r := s.allExc f.M k n a
  let S := insert v ({p,q,t} : Finset V)
  have xn : x ∉ S := by
    intro m
    rcases mem_insert.mp m with rfl|m
    · have := f.M.low a; have := f.hx.2; omega
    exact f.off r m
  have ok (g) (gm : g ∈ dropX E S) (gt : Disjoint g T) :
      ∃ u ∈ sig x y g, ∃ v ∈ sig x y g, c u ≠ c v := by
    obtain ⟨ge,dis⟩ := mem_filter.mp gm
    apply h.ok.2
    apply mem_filter.mpr
    refine ⟨sig_mem_ident ge gt,?_⟩
    by_cases yes : y ∈ g
    · rw [sig_of_mem yes]
      exact disjoint_insert_left.mpr ⟨xn,dis.mono_left (erase_subset ..)⟩
    rwa [sig_of_notMem yes]
  obtain ⟨d,z,pr⟩ := f.fix (filter_subset _ _) h.ok.1 ok
  have fix (i) (u : Tip J i) : d i = c i := by
    obtain ⟨it,iy⟩ := f.fresh u.live
    simp [z i it,iy]
  refine ⟨d,s.restore f.M k n h fix pr ?_⟩
  intro i im g ge ig j jg js
  have ix : i ≠ x := fun eq => f.off r (eq ▸ im)
  have iy := (f.fresh (r.sub (mem_insert_of_mem im))).2
  have dis := keep (a.high im) (r.high im) ix ge ig
  have lift (z) (zg : z ∈ g) (ny : z ≠ y) : z ∈ sig x y g := by
    by_cases yes : y ∈ g
    · rw [sig_of_mem yes]
      exact mem_insert_of_mem (mem_erase.mpr ⟨ny,zg⟩)
    rwa [sig_of_notMem yes]
  have shade := h.shade _ im _ (sig_mem_ident ge dis) (lift i ig iy)
  rw [z _ (disjoint_left.mp dis jg)]
  split
  · rename_i jy
    exact shade x (p_mem_sig.mpr (.inr (jy ▸ jg))) xn
  · rename_i jy
    exact shade j (lift j jg jy) js
end Fork
end BK9.F.Inner

end
