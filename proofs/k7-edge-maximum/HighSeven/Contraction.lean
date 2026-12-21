import HighSeven.States
import HighSeven.Weights

/-! ## Retain -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {L J : Finset (Finset V)} {A F T : Finset V}
  {e i j p q r : V}

def tri (A : Finset V) (e r : V) : Finset V := insert e (A.erase r)

theorem tri_sub : tri A e r ⊆ insert e A := insert_subset_insert _ (erase_subset ..)

theorem join_tri (m : r ∈ A) : insert r (tri A e r) = insert e A := by
  rw [tri,insert_comm,insert_erase m]

theorem tri_out (n : e ∉ A) (m : r ∈ A) : r ∉ tri A e r :=
  fun h => (mem_insert.mp h).elim (fun eq => n (eq ▸ m)) (fun k => (mem_erase.mp k).1 rfl)

theorem restore_tri (n : e ∉ A) (m : r ∈ A) : insert r ((tri A e r).erase e) = A := by
  rw [tri,erase_insert (show e ∉ A.erase r from fun h => n (mem_erase.mp h).2),insert_erase m]

def Retain (J : Finset (Finset V)) (A : Finset V) (e r : V) : Prop :=
  r ∈ A ∧ ∀ i ∉ insert e A, Rem J 5 i → ∃ b ∈ tri A e r, ({b,i} : Finset V) ∉ J

theorem Scene.retain (a : Scene L A F e) (s : Shadow L J e) :
    ∃ r, Retain J A e r := by
  classical
  by_contra no
  have bad : ∀ r ∈ A, ∃ i ∉ insert e A, Rem J 5 i ∧
      ∀ b ∈ tri A e r, ({b,i} : Finset V) ∈ J := by
    intro r h
    by_contra! n
    exact no ⟨r,h,n⟩
  have nz : Nonempty V := ⟨e⟩
  choose! f off rem all using bad
  have absent (r) (hr : r ∈ A) : ({r,f r} : Finset V) ∉ J := by
    intro present
    obtain ⟨u,ua,miss⟩ := a.only (f r) (off r hr) (s.rem _ (rem r hr))
    apply miss
    apply s.away
    · by_cases eq : u = r
      · rwa [eq]
      exact all _ hr u (mem_insert_of_mem (mem_erase.mpr ⟨eq,ua⟩))
    · simp [show e ≠ u from fun eq => a.ne (eq.symm ▸ ua),
        show e ≠ f r from fun eq => off r hr (mem_insert.mpr (.inl eq.symm))]
  have le : A.card ≤ (qrest J (insert e A) e).card := by
    apply card_le_card_of_injOn (fun r => ({e,f r} : Finset V))
    · exact fun r hr => extra_pair (all _ hr e (mem_insert_self ..)) (off r hr)
    intro u hu v hv eq
    have um : f u ∈ ({e,f v} : Finset V) := by
      change ({e,f u} : Finset V) = {e,f v} at eq
      rw [← eq]; simp
    have uv := mem_singleton.mp ((mem_insert.mp um).resolve_left
      (fun h => off u hu (mem_insert.mpr (.inl h))))
    by_contra n
    apply absent _ hu
    rw [uv]
    exact all _ hv _ (mem_insert_of_mem (mem_erase.mpr ⟨n,hu⟩))
  rw [a.size] at le
  have := a.count s
  omega

noncomputable def required (J : Finset (Finset V)) (A F : Finset V) (e r : V) :=
  by classical exact insert r (F ∪ ((verts J).filter fun i => i ∉ insert e A ∧
    ∃ u ∈ A.erase r, ({u,i} : Finset V) ∈ J))

theorem reqR : r ∈ required J A F e r := by classical exact mem_insert_self ..
theorem reqF : F ⊆ required J A F e r := by
  classical exact subset_union_left.trans (subset_insert ..)
theorem reqA (off : i ∉ insert e A) (m : j ∈ A.erase r) (h : ({j,i} : Finset V) ∈ J) :
    i ∈ required J A F e r := by
  classical exact mem_insert_of_mem (mem_union_right _
    (mem_filter.mpr ⟨subset_verts h (by simp),off,j,m,h⟩))

theorem Scene.contact (a : Scene L A F e) (s : Shadow L J e)
    (m : i ∈ required J A F e r) (n : i ≠ r) :
    i ∉ insert e A ∧ (Rem J 5 i → hdeg J i ≤ 5) ∧
      (∃ u ∈ tri A e r, ({i,u} : Finset V) ∈ J) ∧
      (i ∈ F ∨ ∃ u ∈ A.erase r, ({u,i} : Finset V) ∈ J) := by
  classical
  rcases mem_union.mp ((mem_insert.mp m).resolve_left n) with h|h
  · obtain ⟨off,low,adj⟩ := a.more _ h
    exact ⟨off,fun _ => (s.deg i).trans low,⟨e,mem_insert_self ..,by rw [pair_comm]; exact s.pair _ _ adj⟩,
      .inl h⟩
  obtain ⟨_,off,u,um,ui⟩ := mem_filter.mp h
  exact ⟨off,fun ri => a.lowAt s (mem_erase.mp um).2 off ri ui,
    ⟨u,mem_insert_of_mem um,by rwa [pair_comm]⟩,.inr ⟨u,um,ui⟩⟩

theorem Scene.links (a : Scene L A F e) (s : Shadow L J e) (m : r ∈ A) :
    ∃ x, Links J (tri A e r) (required J A F e r) e x := by
  obtain ⟨x,h⟩ := a.spare s
  refine ⟨x,?_,mem_insert_self ..,fun i k => a.simple s (tri_sub k),?_⟩
  · unfold tri
    rw [card_insert_of_notMem (show e ∉ A.erase r from fun i => a.ne (mem_erase.mp i).2),
      card_erase_of_mem m,a.size]
  intro v vt u un vu
  by_cases ur : u = r
  · exact .inl (ur.symm ▸ reqR)
  have off : u ∉ insert e A := by rw [← join_tri (e := e) m]; simp [ur,un]
  rcases mem_insert.mp vt with rfl|va
  · exact (h _ off vu).imp (fun i => reqF i) (fun i => ⟨rfl,i⟩)
  exact .inl (reqA off va vu)

theorem Scene.covered (a : Scene L A F e) (s : Shadow L J e) (r : V) :
    Covered J (tri A e r) (required J A F e r) := by
  intro i j k u v off rv iv jv kv
  have hi := fun {i} (h : i ∈ highs J \ tri A e r) =>
    s.high a.bound a.low (mem_sdiff.mp h).1
  have old : Trio L (highs L) i j k :=
    ⟨(hi u.a).1,(hi u.b).1,(hi u.c).1,s.old (hi u.a).2 (hi u.b).2 u.ab,
      s.old (hi u.a).2 (hi u.c).2 u.ac,s.old (hi u.b).2 (hi u.c).2 u.bc⟩
  have ne : v ≠ e := fun h => off (mem_insert.mpr (.inl h))
  exact reqF (a.all i j k old v ne (s.rem _ rv)
    (s.away _ iv (by simp [(hi u.a).2.symm,ne.symm]))
    (s.away _ jv (by simp [(hi u.b).2.symm,ne.symm]))
    (s.away _ kv (by simp [(hi u.c).2.symm,ne.symm])))
end BK9.F.Walk

end

/-! ## FromPaint -/

section
open Finset BK9.Hyper
namespace BK9.F.Walk
variable {V : Type} [DecidableEq V] {L J : Finset (Finset V)} {A F : Finset V}
  {e r i : V}

theorem Scene.outAt (_a : Scene L A F e) (s : Shadow L J e) (m : r ∈ A)
    (h : ({r,i} : Finset V) ∈ dropX J (tri A e r)) : i ∉ insert e A := by
  have ne : i ≠ r := by
    rintro rfl
    have := s.wf _ (drop_sub h)
    simp at this
  rw [← join_tri (e := e) m]
  exact fun b => outside (subset_verts h (by simp)) ((mem_insert.mp b).resolve_left ne)

theorem Scene.degree (a : Scene L A F e) (s : Shadow L J e) (m : r ∈ A) :
    hdeg (dropX J (tri A e r)) r ≤ 3 := by
  have sub : (dropX J (tri A e r)).filter (fun g => r ∈ g) ⊆ qrest J (insert e A) r := by
    intro g h
    obtain ⟨k,rg⟩ := mem_filter.mp h
    refine mem_qrest.mpr ⟨drop_sub k,rg,?_⟩
    intro i mi n eq
    rw [eq] at k
    exact a.outAt s m k mi
  have l := card_le_card sub
  have count := qrest_card (a.clique s) (mem_insert_of_mem m)
  rw [card_insert_of_notMem a.ne,a.size] at count
  have d := s.deg r
  rw [(mem_highs.mp (a.high m)).2] at d
  exact l.trans (by omega)

theorem Scene.start (a : Scene L A F e) (s : Shadow L J e) (m : r ∈ A) (c : Paint L A F e) :
    Start (dropX J (tri A e r)) (required J A F e r) r := by
  obtain ⟨c,d,u,b,good⟩ := c
  have atA (t) (h : t ∈ A) (i) (off : i ∉ insert e A) (ed : ({t,i} : Finset V) ∈ J) :
      c i < 2 := by
    have et : e ≠ t := fun eq => a.ne (eq.symm ▸ h)
    have ei : e ≠ i := fun eq => off (mem_insert.mpr (.inl eq.symm))
    exact b _ h i off (s.away _ ed (by simp [et,ei]))
  refine ⟨Function.update c r 0,?_,?_,?_,?_⟩
  · intro i
    by_cases n : i = r
    · simp [n]
    rw [Function.update_of_ne n]
    exact d i
  · intro i h
    by_cases n : i = r
    · simp [n]
    rw [Function.update_of_ne n]
    obtain ⟨off,_,_,f|⟨v,va,ev⟩⟩ := a.contact s h n
    · exact u _ f
    exact atA _ (mem_erase.mp va).2 i off ev
  · intro i h
    have out := a.outAt s m h
    rw [Function.update_of_ne (show i ≠ r from fun eq => out (mem_insert_of_mem (eq ▸ m)))]
    exact atA _ m i out (drop_sub h)
  intro g h
  obtain ⟨k,rg⟩ := mem_del.mp h
  have dis : Disjoint g (insert e A) := by
    rw [← join_tri (e := e) m,disjoint_insert_right]
    exact ⟨rg,(mem_filter.mp k).2⟩
  obtain ⟨v,hv,w,hw,ne⟩ := good g (mem_filter.mpr
    ⟨s.away _ (drop_sub k) (disjoint_right.mp dis (mem_insert_self ..)),dis⟩)
  exact ⟨v,hv,w,hw,by rw [Function.update_of_ne (show v ≠ r from fun eq => rg (eq ▸ hv)),
    Function.update_of_ne (show w ≠ r from fun eq => rg (eq ▸ hw))]; exact ne⟩

theorem Scene.pattern (a : Scene L A F e) (s : Shadow L J e) (m : Retain J A e r)
    (c : Paint L A F e) :
    ∃ x, Pattern J (tri A e r) (required J A F e r) e x r := by
  obtain ⟨x,ln⟩ := a.links s m.1
  refine ⟨x,s.wf,s.fail,fun i h => (s.deg _).trans (a.bound.deg6 _ (s.rem _ h)),
    ln,?_,reqR,?_,a.degree s m.1,fun g h => a.simple s (mem_insert_of_mem m.1) g (drop_sub h),
    ?_,a.start s m.1 c⟩
  · rw [disjoint_left]
    intro i h b
    by_cases n : i = r
    · exact tri_out a.ne m.1 (n ▸ b)
    exact (a.contact s h n).1 (tri_sub b)
  · intro i h n rem
    obtain ⟨off,lo,ex,_⟩ := a.contact s h n
    obtain ⟨b,bt,nb⟩ := m.2 i off rem
    exact ⟨lo rem,ex,b,bt,by rwa [pair_comm]⟩
  intro i h rem
  rw [pair_comm] at h
  exact a.lowAt s m.1 (a.outAt s m.1 h) rem (drop_sub h)

/-- C073 §§1–4 straight from a C072 colouring. The fifth incidence at e
can be arbitrary, even a larger edge. -/
theorem Scene.walk (a : Scene L A F e) (c : Paint L A F e) : Ordinary L A := by
  obtain ⟨J,s⟩ := shadow a.bound.wf a.bound.ncol e
  obtain ⟨r,h⟩ := a.retain s
  obtain ⟨x,b⟩ := a.pattern s h c
  have o := b.ordinaryOutput (s.lines a.bound a.low a.lines) (a.covered s r)
  rw [restore_tri a.ne h.1] at o
  exact s.lift a.bound ⟨r,h.1,a.adj _ h.1⟩ o
end BK9.F.Walk

end

/-! ## RedBase -/

section
/- Generalization of the V4 Branch hypotheses to at most one removable
common neighbour per high triangle. -/
open Finset
namespace BK9.F.Inner
open Hyper
open Branch (Two Triangle)
variable {V : Type} [DecidableEq V] {E J : Finset (Finset V)} {x y z w : V}

structure Chain (E : Finset (Finset V)) : Prop where
  two : ∀ {p x y z}, High E p → High E x → High E y → High E z →
    OAdj E p x → OAdj E p y → OAdj E p z → x ≠ y → x ≠ z → y ≠ z → False
  cycles : ∀ S : Finset V, S.Nonempty → (∀ x ∈ S, High E x) →
    (∀ x ∈ S, Two E S x) → Triangle E S

structure Exc (E : Finset (Finset V)) (x y z w : V) : Prop where
  a : High E x
  b : High E y
  c : High E z
  ab : OAdj E x y
  ac : OAdj E x z
  bc : OAdj E y z
  wa : OAdj E w x
  wb : OAdj E w y
  wc : OAdj E w z
  rem : Rem E 5 w

def Single (E : Finset (Finset V)) : Prop :=
  ∀ {x y z w v}, Exc E x y z w → Exc E x y z v → w = v

def Survives (E J : Finset (Finset V)) : Prop :=
  ∀ {x y z w}, Exc J x y z w → Exc E x y z w

structure Hyp (E : Finset (Finset V)) extends Branch.Bound E where
  chain : Chain E
  one : Single E

theorem Survives.one (s : Survives E J) (h : Hyp E) : Single J :=
  fun a b => h.one (s a) (s b)

theorem Hyp.low (h : Hyp E) (u : Exc E x y z w) : hdeg E w = 5 := by
  have n : hdeg E w ≠ 6 := fun e => h.chain.two u.a u.b u.c ⟨u.rem,e⟩
    u.ab u.ac u.wa.symm u.bc.1 u.wb.1.symm u.wc.1.symm
  have := le_hdeg_of_rem h.wf h.ncol u.rem
  have := h.deg6 w u.rem
  omega

theorem Chain.lines (c : Chain E) : Walk.Lines E (Walk.highs E) := by
  refine ⟨?_,fun S s n => c.cycles _ n (fun i m => Walk.mem_highs.mp (s m))⟩
  intro p a q b t d n u v i h e
  by_contra! k
  exact c.two (Walk.mem_highs.mp b) (Walk.mem_highs.mp a) (Walk.mem_highs.mp d)
    (Walk.mem_highs.mp h) u v e n k.1.symm k.2.symm

variable {F : Finset (Finset V)}
theorem Chain.transfer (k : Chain E) (hi : ∀ x, High F x → High E x)
    (edge : ∀ x y, High F x → High F y → OAdj F x y → OAdj E x y)
    : Chain F := by
  refine ⟨?_,?_⟩
  · intro p x y z hp hx hy hz a b c
    exact k.two (hi _ hp) (hi _ hx) (hi _ hy) (hi _ hz)
      (edge _ _ hp hx a) (edge _ _ hp hy b) (edge _ _ hp hz c)
  · intro S n h u
    have l : ∀ x ∈ S, Two E S x := by
      intro x hx
      obtain ⟨y,hy,z,hz,ne,xy,xz⟩ := u x hx
      exact ⟨y,hy,z,hz,ne,edge _ _ (h x hx) (h y hy) xy,edge _ _ (h x hx) (h z hz) xz⟩
    have back : ∀ x ∈ S, ∀ y ∈ S, OAdj E x y → OAdj F x y := by
      intro x hx y hy xy
      obtain ⟨p,hp,q,hq,ne,a,b⟩ := u x hx
      by_cases e : p = y
      · exact e ▸ a
      by_cases d : q = y
      · exact d ▸ b
      have m := h x hx
      exact False.elim (k.two (hi _ m) (hi _ (h p hp)) (hi _ (h q hq)) (hi _ (h y hy))
        (edge _ _ m (h p hp) a) (edge _ _ m (h q hq) b) xy ne e d)
    obtain ⟨x,hx,y,hy,z,hz,p,q,r⟩ := k.cycles S n (fun _ v => hi _ (h _ v)) l
    exact ⟨x,hx,y,hy,z,hz,back _ hx _ hy p,back _ hx _ hz q,back _ hy _ hz r⟩

end BK9.F.Inner

end

/-! ## RedPatch -/

section
/- Adapted in F from the V4 verified Branch/Patch.lean. -/
open Finset
namespace BK9.F.Inner
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem rem_deg (hM : Hyp E) {u : V} (hr : Rem E 5 u) : hdeg E u = 5 ∨ hdeg E u = 6 := by
  have h1 := le_hdeg_of_rem hM.wf hM.ncol hr
  have h2 := hM.deg6 u hr
  omega

/-- Five-set, or the larger clique in an induction step. -/
structure Patch (E : Finset (Finset V)) (Q : Finset V) : Prop where
  few : (Q.filter fun u => hdeg E u = 6).card ≤ 2
  full : ∀ u ∈ Q, hdeg E u = 5 → ∀ v ∈ Q, u ≠ v → ({u,v} : Finset V) ∈ E

theorem Hyp.patch (hM : Hyp E) {Q : Finset V} (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) (sz : 5 ≤ Q.card) : Patch E Q := by
  refine ⟨?_,fun u hu _ => hQ u hu⟩
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
  simp only [mem_filter] at ha hb hc
  obtain ⟨w,hw,ne⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b,c}) (t := Q) (lt_of_le_of_lt card_le_three (by omega))
  simp only [mem_insert,mem_singleton,not_or] at ne
  have ed (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (n : x ≠ y) : OAdj E x y :=
    ⟨n,hQ x hx y hy n⟩
  have small : ({a,b,c,w} : Finset V).card ≤ 4 := by
    have := card_insert_le a ({b,c,w} : Finset V)
    have := card_le_three (a := b) (b := c) (c := w)
    omega
  obtain ⟨v,hv,nv⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt sz)
  simp only [mem_insert,mem_singleton,not_or] at nv
  have exc (u) (m : u ∈ Q) (n : u ≠ a ∧ u ≠ b ∧ u ≠ c) : Exc E a b c u :=
    ⟨⟨hQr _ ha.1,ha.2⟩,⟨hQr _ hb.1,hb.2⟩,⟨hQr _ hc.1,hc.2⟩,ed _ ha.1 _ hb.1 ab,
      ed _ ha.1 _ hc.1 ac,ed _ hb.1 _ hc.1 bc,ed _ m _ ha.1 n.1,ed _ m _ hb.1 n.2.1,
      ed _ m _ hc.1 n.2.2,hQr _ m⟩
  exact nv.2.2.2 (hM.one (exc v hv ⟨nv.1,nv.2.1,nv.2.2.1⟩) (exc w hw ne))

theorem Hyp.fourLow (hM : Hyp E) {Q : Finset V} (cl : OClique E Q)
    (r : ∀ i ∈ Q, Rem E 5 i) {K : Finset V} (sub : K ⊆ Q) (n : 4 ≤ K.card) :
    ∃ u ∈ K, hdeg E u = 5 := by
  by_contra! no
  have hi (i) (m : i ∈ K) : High E i :=
    ⟨r _ (sub m),(rem_deg hM (r _ (sub m))).resolve_left (no i m)⟩
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp (show 2 < K.card by omega)
  obtain ⟨w,hw,ne⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b,c}) (t := K) (lt_of_le_of_lt card_le_three n)
  simp only [mem_insert,mem_singleton,not_or] at ne
  have ed (x) (m : x ∈ K) (n : w ≠ x) : OAdj E w x := ⟨n,cl _ (sub hw) _ (sub m) n⟩
  exact hM.chain.two (hi _ hw) (hi _ ha) (hi _ hb) (hi _ hc)
    (ed _ ha ne.1) (ed _ hb ne.2.1) (ed _ hc ne.2.2) ab ac bc

/-- Three vertices of the clique include one of degree five. -/
theorem clique_low_of_card (hM : Hyp E) {Q : Finset V} (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {K' : Finset V} (hK : K' ⊆ Q) (h3 : 3 ≤ K'.card) :
    ∃ u ∈ K', hdeg E u = 5 := by
  by_contra hno
  have hsub : K' ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    refine mem_filter.mpr ⟨hK hu, (rem_deg hM (hQr u (hK hu))).resolve_left fun h5 => ?_⟩
    exact hno ⟨u, hu, h5⟩
  have h1 := card_le_card hsub
  have h2 := hQ.few
  omega

/-- `Q` has at least three vertices of degree five. -/
theorem clique_three_low (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : 3 ≤ (Q.filter fun u => hdeg E u = 5).card := by
  have h1 := hQ.few
  have h2 : (Q.filter fun u => ¬ hdeg E u = 5) ⊆ Q.filter fun u => hdeg E u = 6 := by
    intro u hu
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huQ, (rem_deg hM (hQr u huQ)).resolve_left hu5⟩
  have h3 := card_le_card h2
  have h4 := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 5)
  omega

theorem rest_card {Q : Finset V} {u : V} (hu : u ∈ Q)
    (full : ∀ v ∈ Q, u ≠ v → ({u,v} : Finset V) ∈ E) :
    (qrest E Q u).card + Q.card = hdeg E u + 1 := by
  have hsub : qpairs Q u ⊆ E.filter fun e => u ∈ e := by
    intro g hg
    obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
    exact mem_filter.mpr ⟨full u' hu' hne.symm, by simp⟩
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := qpairs_card (Q := Q) hu
  unfold qrest hdeg
  omega

theorem patch_blocked (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E)
    (c : V → ℕ) {u : V} (hu : u ∈ Q) :
    2 ≤ (range 5 \ blockedAt E₁ Q c u).card ∧
      (hdeg E u = 5 → 4 ≤ (range 5 \ blockedAt E₁ Q c u).card) := by
  have hsub : blockedAt E₁ Q c u ⊆ range 5 := fun d hd => mem_range.mpr (mem_blockedAt.mp hd).1
  have l := card_sdiff_add_card_eq_card hsub
  rw [card_range] at l
  have bound (S : Finset V) (s : S ⊆ Q) (m : u ∈ S)
      (full : ∀ v ∈ S, u ≠ v → ({u,v} : Finset V) ∈ E) :
      (blockedAt E₁ Q c u).card + S.card ≤ hdeg E u + 1 := by
    have hsub : blockedAt E₁ Q c u ⊆
        ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)) := by
      intro d hd
      obtain ⟨-, e, he, heQ, hall⟩ := mem_blockedAt.mp hd
      obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf e (h₁ he)) (mem_of_inter_eq heQ)
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heQ⟩, hall _ hp1 hp2⟩
    have hsub2 : (E₁.filter fun e => e ∩ Q = {u}) ⊆ qrest E S u := by
      intro e he
      obtain ⟨he, heQ⟩ := mem_filter.mp he
      refine mem_qrest_of_inter (h₁ he) ?_
      have t : e ∩ S ⊆ e ∩ Q := inter_subset_inter Subset.rfl s
      rw [heQ] at t
      exact Subset.antisymm t (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_inter_eq heQ,m⟩))
    have h1 := card_le_card hsub
    have h2 : ((E₁.filter fun e => e ∩ Q = {u}).image fun e => c (pick u e)).card
        ≤ (E₁.filter fun e => e ∩ Q = {u}).card := card_image_le
    have h3 := card_le_card hsub2
    have h4 := rest_card m full
    omega
  by_cases d : hdeg E u = 5
  · have := bound Q Subset.rfl hu (hQ.full u hu d)
    omega
  let A := Q.filter fun v => hdeg E v = 5
  have sz : 3 ≤ A.card := clique_three_low hM hQc hQ hQr
  have n : u ∉ A := by simp [A,d]
  have k := bound (insert u A) (insert_subset hu (filter_subset ..)) (mem_insert_self ..) (by
    intro v hv ne
    obtain ⟨a,b⟩ := mem_filter.mp ((mem_insert.mp hv).resolve_left ne.symm)
    rw [pair_comm]
    exact hQ.full v a b u hu ne.symm)
  rw [card_insert_of_notMem n] at k
  have := hM.deg6 u (hQr u hu)
  omega

/-! ### Extension over the clique -/

/-- **Extension over the clique.**  Let `E₁ ⊆ E` and let `c` be a 5-colouring of the edges of
`E₁` that avoid `Q`.  If no colour is blocked at every vertex of `Q`, then `E₁` is 5-colourable. -/
theorem clique_extend (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {E₁ : Finset (Finset V)} (h₁ : E₁ ⊆ E) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5) (hc2 : ∀ e ∈ E₁, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b)
    (hno : ¬ ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E₁, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d) :
    HCol E₁ 5 := by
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
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ u ∈ Q, γ u < 5 ∧ γ u ∉ blockedAt E₁ Q c u := by
    intro u hu
    have := hγ1 u hu
    simp only [mem_sdiff, mem_range] at this
    exact this
  refine ⟨fun v => if v ∈ Q then γ v else c v, fun v => ?_, fun e he => ?_⟩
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
        exact fun h => hne (hγ2 (mem_coe.mpr hu'Q) (mem_coe.mpr huQ) h)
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

/-- In every colouring of the edges avoiding `Q`, some colour is blocked at every vertex of `Q`. -/
theorem clique_blocked (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  by_contra hno
  exact hM.ncol (clique_extend hM hQc hQ hQr (Subset.refl E) hc1 hc2 hno)

/-- A 5-colouring of the edges avoiding `Q` exists. -/
theorem clique_exists_col (_hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Rem E 5 u) :
    ∃ c : V → ℕ, (∀ v, c v < 5) ∧ ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b := by
  have hne : Q.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨u, hu⟩ := hne
  obtain ⟨c, hc1, hc2⟩ := hQr u hu
  exact ⟨c, hc1, fun e he hd => hc2 e (mem_del.mpr ⟨he, fun hue => disjoint_left.mp hd hue hu⟩)⟩

/-! ### The other edges at a clique vertex -/

/-- A vertex of `Q` of degree five lies in exactly one edge that is not a pair inside `Q`; that
edge meets `Q` only there. -/
theorem clique_low_edge (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (hlow : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  have hcard := rest_card hu (hQ.full u hu hlow)
  have h1 : (qrest E Q u).card = 1 := by omega
  obtain ⟨e, he⟩ := card_eq_one.mp h1
  obtain ⟨c, hc1, hc2⟩ := clique_exists_col hM hQc hQr
  obtain ⟨d, -, hd⟩ := clique_blocked hM hQc hQ hQr hc1 hc2
  obtain ⟨e', he', heQ', -⟩ := hd u hu
  have hee : e' = e := by
    have := mem_qrest_of_inter he' heQ'
    rw [he, mem_singleton] at this
    exact this
  refine ⟨e', he', heQ', fun g hg hug => ?_⟩
  rcases qrest_or (Q := Q) hg hug with h | h
  · rw [he, mem_singleton] at h
    exact Or.inl (h.trans hee.symm)
  · exact Or.inr h
theorem tails_rem (hM : Hyp E) {Q : Finset V} (hQr : ∀ u ∈ Q, Rem E 5 u) {s : V}
    (hs : s ∈ tails E Q) : Rem E 5 s := by
  obtain ⟨u, hu, h5, e, he, hQ, hse, hsu⟩ := mem_tails.mp hs
  exact rem_of_edge hM.wf hM.ncol (hQr u hu) h5.le he (mem_of_inter_eq hQ) hse hsu

/-- An edge meeting `Q` only in the low vertex `u` is the edge of `clique_low_edge`. -/
theorem tails_of_low (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {u : V} (hu : u ∈ Q) (h5 : hdeg E u = 5) :
    ∃ e ∈ E, e ∩ Q = {u} ∧ (e.erase u).Nonempty ∧ e.erase u ⊆ tails E Q ∧
      (∀ g ∈ E, g ∩ Q = {u} → g = e) ∧
      ∀ g ∈ E, u ∈ g → g = e ∨ ∃ u' ∈ Q, u' ≠ u ∧ g = {u, u'} := by
  obtain ⟨e, he, heQ, huniq⟩ := clique_low_edge hM hQc hQ hQr hu h5
  have hue := mem_of_inter_eq heQ
  refine ⟨e, he, heQ, ?_, ?_, ?_, huniq⟩
  · rw [← card_pos, card_erase_of_mem hue]
    have := hM.wf e he
    omega
  · intro s hs
    exact mem_tails.mpr ⟨u, hu, h5, e, he, heQ, (mem_erase.mp hs).2, (mem_erase.mp hs).1⟩
  · intro g hg hgQ
    rcases huniq g hg (mem_of_inter_eq hgQ) with h | ⟨u', hu', hne, rfl⟩
    · exact h
    · exfalso
      have : u' ∈ ({u, u'} : Finset V) ∩ Q := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgQ, mem_singleton] at this
      exact hne this

theorem tails_nonempty (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : (tails E Q).Nonempty := by
  have h3 := clique_three_low hM hQc hQ hQr
  obtain ⟨u, hu⟩ : (Q.filter fun u => hdeg E u = 5).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨huQ, h5⟩ := mem_filter.mp hu
  obtain ⟨e, -, -, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_low hM hQc hQ hQr huQ h5
  exact ⟨s, hsub hs⟩

/-- In every 5-colouring of the edges avoiding `Q`, the tails have one colour, which is blocked
at every vertex of `Q`. -/
theorem tails_mono (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {c : V → ℕ} (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ e ∈ E, Disjoint e Q → ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) :
    ∃ d, d < 5 ∧ (∀ s ∈ tails E Q, c s = d) ∧
      ∀ u ∈ Q, ∃ e ∈ E, e ∩ Q = {u} ∧ ∀ s ∈ e, s ≠ u → c s = d := by
  obtain ⟨d, hd, hall⟩ := clique_blocked hM hQc hQ hQr hc1 hc2
  refine ⟨d, hd, fun s hs => ?_, hall⟩
  obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
  obtain ⟨e', he', he'Q, hcol⟩ := hall u hu
  obtain ⟨e₀, -, -, -, -, key, -⟩ := tails_of_low hM hQc hQ hQr hu h5
  have h1 := key e he heQ
  have h2 := key e' he' he'Q
  rw [h1] at hse
  rw [h2] at hcol
  exact hcol s hse hsu

end BK9.F.Inner

end

/-! ## RedMany -/

section
/- Adapted in F from the V4 verified Branch/Many.lean. -/
open Finset
namespace BK9.F.Inner
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem b1_wf (hM : Hyp E) {Q : Finset V} (h2 : 2 ≤ (tails E Q).card) : WF (b1_J E Q) := by
  intro e he
  rcases b1_mem_J.mp he with rfl | ⟨he, -⟩
  · exact h2
  · exact hM.wf e he

theorem b1_ncol (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) : ¬ HCol (b1_J E Q) 5 := by
  rintro ⟨c, hc1, hc2⟩
  obtain ⟨d, -, hd, -⟩ := tails_mono hM hQc hQ hQr hc1
    (fun e he hdis => hc2 e (b1_mem_J.mpr (Or.inr ⟨he, hdis⟩)))
  obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (b1_mem_J.mpr (Or.inl rfl))
  exact hab ((hd a ha).trans (hd b hb).symm)

theorem b1_rem_tail (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {s : V} (hs : s ∈ tails E Q) : Rem (b1_J E Q) 5 s := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_col hM hQc hQr
  refine ⟨c, hc1, fun e he => ?_⟩
  obtain ⟨heJ, hse⟩ := mem_del.mp he
  rcases b1_mem_J.mp heJ with rfl | ⟨he, hdis⟩
  · exact absurd hs hse
  · exact hc2 e he hdis

/-! ### Step 4: lifting -/

/-- A vertex removable in `J` is removable in `E`. -/
theorem b1_lift (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V} (hw : Rem (b1_J E Q) 5 w) : Rem E 5 w := by
  obtain ⟨c, hc1, hc2⟩ := hw
  refine clique_extend hM hQc hQ hQr (E₁ := del E w) (fun e he => (mem_del.mp he).1) hc1 ?_ ?_
  · intro e he hdis
    obtain ⟨heE, hwe⟩ := mem_del.mp he
    exact hc2 e (mem_del.mpr ⟨b1_mem_J.mpr (Or.inr ⟨heE, hdis⟩), hwe⟩)
  · rintro ⟨d, -, hd⟩
    have key : ∀ s ∈ tails E Q, c s = d ∧ s ≠ w := by
      intro s hs
      obtain ⟨u, hu, h5, e, he, heQ, hse, hsu⟩ := mem_tails.mp hs
      obtain ⟨e', he', he'Q, hcol⟩ := hd u hu
      obtain ⟨he'E, hwe'⟩ := mem_del.mp he'
      obtain ⟨e₀, -, -, -, -, uniq, -⟩ := tails_of_low hM hQc hQ hQr hu h5
      have h1 : e = e₀ := uniq e he heQ
      have h2 : e' = e₀ := uniq e' he'E he'Q
      have hse' : s ∈ e' := by
        rw [h2, ← h1]
        exact hse
      exact ⟨hcol s hse' hsu, fun h : s = w => hwe' (h ▸ hse')⟩
    have hwS : w ∉ tails E Q := fun h => (key w h).2 rfl
    obtain ⟨a, ha, b, hb, hab⟩ := hc2 _ (mem_del.mpr ⟨b1_mem_J.mpr (Or.inl rfl), hwS⟩)
    exact hab ((key a ha).1.trans (key b hb).1.symm)

theorem b1_pair_false (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {p q : V} (hS : tails E Q = {p, q})
    (hp : hdeg E p ≤ hdeg (b1_J E Q) p) (hq : hdeg E q ≤ hdeg (b1_J E Q) q) : False := by
  have h3 := clique_three_low hM hQc hQ hQr
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    two_lt_card_iff.mp (by omega : 2 < (Q.filter fun u => hdeg E u = 5).card)
  simp only [mem_filter] at ha hb hc
  have hedge : ∀ u ∈ Q, hdeg E u = 5 →
      (∃ e ∈ E, e ∩ Q = {u} ∧ p ∈ e) ∨ (∃ e ∈ E, e ∩ Q = {u} ∧ q ∈ e) := by
    intro u hu h5
    obtain ⟨e, he, heQ, ⟨s, hs⟩, hsub, -, -⟩ := tails_of_low hM hQc hQ hQr hu h5
    have hsS := hsub hs
    rw [hS, mem_insert, mem_singleton] at hsS
    have hse := (mem_erase.mp hs).2
    rcases hsS with h | h
    · exact Or.inl ⟨e, he, heQ, h ▸ hse⟩
    · exact Or.inr ⟨e, he, heQ, h ▸ hse⟩
  have hshare : ∀ x ∈ tails E Q, hdeg E x ≤ hdeg (b1_J E Q) x → ∀ u ∈ Q, ∀ u' ∈ Q, u ≠ u' →
      (∃ e ∈ E, e ∩ Q = {u} ∧ x ∈ e) → (∃ e ∈ E, e ∩ Q = {u'} ∧ x ∈ e) → False := by
    rintro x hx hx6 u hu u' hu' hne ⟨e, he, heQ, hxe⟩ ⟨e', he', heQ', hxe'⟩
    have hee : e ≠ e' := by
      rintro rfl
      rw [heQ] at heQ'
      exact hne (singleton_injective heQ')
    have h1 := b1_hdeg_two (Q := Q) he he' hee hxe hxe'
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ) hu)
      (fun hdis => disjoint_left.mp hdis (mem_of_inter_eq heQ') hu')
    have h2 := hM.deg6 x (tails_rem hM hQr hx)
    omega
  have hpS : p ∈ tails E Q := by
    rw [hS]
    simp
  have hqS : q ∈ tails E Q := by
    rw [hS]
    simp
  have Pp := hshare p hpS hp
  have Pq := hshare q hqS hq
  rcases hedge a ha.1 ha.2 with h1 | h1 <;> rcases hedge b hb.1 hb.2 with h2 | h2 <;>
    rcases hedge c hc.1 hc.2 with h3 | h3
  all_goals first
    | exact Pp a ha.1 b hb.1 hab h1 h2
    | exact Pp a ha.1 c hc.1 hac h1 h3
    | exact Pp b hb.1 c hc.1 hbc h2 h3
    | exact Pq a ha.1 b hb.1 hab h1 h2
    | exact Pq a ha.1 c hc.1 hac h1 h3
    | exact Pq b hb.1 c hc.1 hbc h2 h3

theorem b1_mhyp (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) (h2 : 2 ≤ (tails E Q).card) : Hyp (b1_J E Q) ∧ Survives E (b1_J E Q) := by
  have lift6 : ∀ v, Rem (b1_J E Q) 5 v → hdeg (b1_J E Q) v = 6 →
      Rem E 5 v ∧ hdeg E v = 6 := by
    intro v hr h6
    have hr' := b1_lift hM hQc hQ hQr hr
    have h1 := hM.deg6 v hr'
    have h2 := b1_hdeg_le (E := E) (Q := Q) v
    exact ⟨hr', by omega⟩
  have bd : Branch.Bound (b1_J E Q) := by
    refine ⟨b1_wf hM h2, b1_ncol hM hQc hQ hQr, ?_, ?_⟩
    · obtain ⟨s, hs⟩ := tails_nonempty hM hQc hQ hQr
      exact ⟨s, b1_rem_tail hM hQc hQr hs⟩
    · intro v hr
      exact (b1_hdeg_le v).trans (hM.deg6 v (b1_lift hM hQc hQ hQr hr))
  · let J := b1_J E Q
    have hi (x : V) (h : High J x) : High E x := lift6 _ h.1 h.2
    have old (x y : V) (a : High J x) (b : High J y) (e : OAdj J x y) : OAdj E x y := by
      rcases b1_mem_J.mp e.2 with h | h
      · exact False.elim (b1_pair_false hM hQc hQ hQr h.symm
          ((hi x a).2.trans a.2.symm).le ((hi y b).2.trans b.2.symm).le)
      exact ⟨e.1,h.1⟩
    have chk (w x y z : V) (a : High J x) (b : High J y) (c : High J z)
        (xy : OAdj J x y) (xz : OAdj J x z) (yz : OAdj J y z)
        (wx : OAdj J w x) (wy : OAdj J w y) (wz : OAdj J w z) : OAdj E w x := by
      rcases b1_mem_J.mp wx.2 with s | s
      · have wr := tails_rem hM hQr (show w ∈ tails E Q by rw [← s]; simp)
        have wd := le_hdeg_of_rem (b1_wf hM h2) (b1_ncol hM hQc hQ hQr)
          (b1_rem_tail hM hQc hQr (show w ∈ tails E Q by rw [← s]; simp))
        have drop : ¬ hdeg E w ≤ hdeg J w := fun l =>
          b1_pair_false hM hQc hQ hQr s.symm l ((hi x a).2.trans a.2.symm).le
        have ub := hM.deg6 w wr
        have wh : High E w := ⟨wr,by unfold J at drop; omega⟩
        have t : OAdj E w y := by
          rcases b1_mem_J.mp wy.2 with u | u
          · exact False.elim (xy.1 (b2_pair_inj wx.1.symm (s.trans u.symm)))
          exact ⟨wy.1,u.1⟩
        exact False.elim (hM.chain.two (hi _ b) (hi _ a) (hi _ c) wh
          (old _ _ a b xy).symm (old _ _ b c yz) t.symm xz.1 wx.1.symm wz.1.symm)
      exact ⟨wx.1,s.1⟩
    have sv : Survives E J := by
      intro x y z w h
      obtain ⟨a,b,c,p,q,r,s,t,u,m⟩ := h
      exact ⟨hi _ a,hi _ b,hi _ c,old _ _ a b p,old _ _ a c q,old _ _ b c r,
        chk _ _ _ _ a b c p q r s t u,chk _ _ _ _ b a c p.symm r q t s u,
        chk _ _ _ _ c a b q.symm r.symm p u s t,b1_lift hM hQc hQ hQr m⟩
    exact ⟨⟨bd,hM.chain.transfer hi old,sv.one hM⟩,sv⟩

theorem b1_verts_lt (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
    (verts (b1_J E Q)).card < (verts E).card := by
  obtain ⟨u, hu, l⟩ := clique_low_of_card hM hQ hQr (Subset.refl _) (by omega)
  obtain ⟨u', hu', hne⟩ := exists_mem_ne (by omega : 1 < Q.card) u
  refine card_lt_card ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
    rcases b1_mem_J.mp he with rfl | ⟨he, -⟩
    · obtain ⟨-, -, -, e, he, -, hxe', -⟩ := mem_tails.mp hxe
      exact mem_verts.mpr ⟨e, he, hxe'⟩
    · exact mem_verts.mpr ⟨e, he, hxe⟩
  · intro hsub
    have hmem : u ∈ verts (b1_J E Q) :=
      hsub (mem_verts.mpr ⟨{u, u'}, hQ.full u hu l u' hu' hne.symm, by simp⟩)
    obtain ⟨e, he, hue⟩ := mem_verts.mp hmem
    exact b1_notMem_of_mem_J he hu hue

/-! ### Step 9: the six-clique of `J` consists of removable vertices -/
theorem b1_all_rem {G : Finset (Finset V)} (hMG : Hyp G) {K : Finset V} (hKc : K.card = 6)
    (hK : OClique G K) {w : V} (hw : w ∈ K) (hr : Rem G 5 w) : ∀ x ∈ K, Rem G 5 x := by
  classical
  have hNc : (K.filter fun x => ¬ Rem G 5 x).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter] at ha hb
    by_contra hab
    have haw : a ≠ w := by
      rintro rfl
      exact ha.2 hr
    have hbw : b ≠ w := by
      rintro rfl
      exact hb.2 hr
    rcases b1_mates hMG.wf hKc hK hw hr (hMG.deg6 w hr) ha.1 hb.1 haw hbw hab with h | h
    · exact ha.2 h
    · exact hb.2 h
  have hsum := card_filter_add_card_filter_not (s := K) (fun x => Rem G 5 x)
  have hRK : (K.filter fun x => Rem G 5 x) ⊆ K := filter_subset _ _
  have hRcl : OClique G (K.filter fun x => Rem G 5 x) := fun u hu v hv huv =>
    hK u (hRK hu) v (hRK hv) huv
  have hRr : ∀ u ∈ K.filter fun x => Rem G 5 x, Rem G 5 u := fun u hu => (mem_filter.mp hu).2
  obtain ⟨r, hrR, hr5⟩ := clique_low_of_card hMG (hMG.patch hRcl hRr (by omega)) hRr (Subset.refl _) (by omega)
  intro x hx
  by_cases hxr : x = r
  · subst hxr
    exact hRr x hrR
  · exact rem_of_edge hMG.wf hMG.ncol (hRr r hrR) hr5.le (hK r (hRK hrR) x hx (Ne.symm hxr))
      (by simp) (by simp) hxr

/-! ### Step 10: colouring `E` -/

/-- Six removable vertices of `E`, every pair of which except `{w, z}` is an edge while `{w, z}`
is not, give a 5-colouring of `E`. -/
theorem b1_colour (hM : Hyp E) {K : Finset V} (hKc : K.card = 6) {w z : V} (hw : w ∈ K)
    (hz : z ∈ K) (hwz : w ≠ z) (hnE : ({w, z} : Finset V) ∉ E)
    (hpair : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} → ({u, v} : Finset V) ∈ E)
    (hKr : ∀ x ∈ K, Rem E 5 x) : HCol E 5 := by
  classical
  have hpair' : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ¬ (u = w ∧ v = z) → ¬ (u = z ∧ v = w) →
      ({u, v} : Finset V) ∈ E := by
    intro u hu v hv huv h1 h2
    refine hpair u hu v hv huv fun heq => ?_
    have hu' : u ∈ ({w, z} : Finset V) := by
      rw [← heq]
      simp
    have hv' : v ∈ ({w, z} : Finset V) := by
      rw [← heq]
      simp
    rw [mem_insert, mem_singleton] at hu' hv'
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
    · exact huv (hu'.trans hv'.symm)
    · exact h1 ⟨hu', hv'⟩
    · exact h2 ⟨hu', hv'⟩
    · exact huv (hu'.trans hv'.symm)
  -- the four other vertices
  obtain ⟨F, hFdef⟩ : ∃ F : Finset V, F = (K.erase w).erase z := ⟨_, rfl⟩
  have hFmem : ∀ x, x ∈ F ↔ x ∈ K ∧ x ≠ w ∧ x ≠ z := by
    intro x
    rw [hFdef, mem_erase, mem_erase]
    tauto
  have hFc : F.card = 4 := by
    rw [hFdef, card_erase_of_mem (mem_erase.mpr ⟨hwz.symm, hz⟩), card_erase_of_mem hw, hKc]
  have hKcase : ∀ x ∈ K, x = w ∨ x = z ∨ x ∈ F := by
    intro x hx
    by_cases h1 : x = w
    · exact Or.inl h1
    · by_cases h2 : x = z
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((hFmem x).mpr ⟨hx, h1, h2⟩))
  -- the two five-cliques
  have hKz : OClique E (K.erase z) := by
    intro u hu v hv huv
    obtain ⟨huz, huK⟩ := mem_erase.mp hu
    obtain ⟨hvz, hvK⟩ := mem_erase.mp hv
    exact hpair' u huK v hvK huv (fun h => hvz h.2) (fun h => huz h.1)
  have hKw : OClique E (K.erase w) := by
    intro u hu v hv huv
    obtain ⟨huw, huK⟩ := mem_erase.mp hu
    obtain ⟨hvw, hvK⟩ := mem_erase.mp hv
    exact hpair' u huK v hvK huv (fun h => huw h.1) (fun h => hvw h.2)
  have hKzc : (K.erase z).card = 5 := by rw [card_erase_of_mem hz, hKc]
  have hKwc : (K.erase w).card = 5 := by rw [card_erase_of_mem hw, hKc]
  have hFcl : OClique E F := by
    intro u hu v hv huv
    obtain ⟨huK, huw, -⟩ := (hFmem u).mp hu
    obtain ⟨hvK, hvw, -⟩ := (hFmem v).mp hv
    exact hKw u (mem_erase.mpr ⟨huw, huK⟩) v (mem_erase.mpr ⟨hvw, hvK⟩) huv
  have hFr : ∀ f ∈ F, Rem E 5 f := fun f hf => hKr f ((hFmem f).mp hf).1
  have hdw := hM.deg6 w (hKr w hw)
  have hdz := hM.deg6 z (hKr z hz)
  -- the edges through `w` or `z` that avoid `F`
  obtain ⟨X, hXdef⟩ : ∃ X : Finset (Finset V),
      X = E.filter (fun g => (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z) := ⟨_, rfl⟩
  have hXmem : ∀ g, g ∈ X ↔ g ∈ E ∧ (w ∈ g ∨ z ∈ g) ∧ ∀ x ∈ g, x ∈ K → x = w ∨ x = z := by
    intro g
    rw [hXdef, mem_filter]
  have hXc : X.card ≤ 4 := by
    have hsub : X ⊆ qrest E (K.erase z) w ∪ qrest E (K.erase w) z := by
      intro g hg
      obtain ⟨hgE, hwz', hall⟩ := (hXmem g).mp hg
      rcases hwz' with h | h
      · refine mem_union_left _ (mem_qrest.mpr ⟨hgE, h, fun u' hu' hne heq => ?_⟩)
        obtain ⟨hu'z, hu'K⟩ := mem_erase.mp hu'
        have hu'g : u' ∈ g := by
          rw [heq]
          simp
        rcases hall u' hu'g hu'K with h' | h'
        · exact hne h'
        · exact hu'z h'
      · refine mem_union_right _ (mem_qrest.mpr ⟨hgE, h, fun u' hu' hne heq => ?_⟩)
        obtain ⟨hu'w, hu'K⟩ := mem_erase.mp hu'
        have hu'g : u' ∈ g := by
          rw [heq]
          simp
        rcases hall u' hu'g hu'K with h' | h'
        · exact hu'w h'
        · exact hne h'
    have h1 := qrest_card hKz (mem_erase.mpr ⟨hwz, hw⟩)
    have h2 := qrest_card hKw (mem_erase.mpr ⟨hwz.symm, hz⟩)
    have h3 := (card_le_card hsub).trans (card_union_le _ _)
    omega
  -- each such edge has a member other than `w`, `z`
  have ht : ∀ g ∈ X, ∃ t, t ∈ g ∧ t ≠ w ∧ t ≠ z := by
    intro g hg
    obtain ⟨hgE, -, -⟩ := (hXmem g).mp hg
    by_contra hno
    have hsub : g ⊆ {w, z} := by
      intro t ht
      rw [mem_insert, mem_singleton]
      by_cases h : t = w
      · exact Or.inl h
      · by_cases h' : t = z
        · exact Or.inr h'
        · exact absurd ⟨t, ht, h, h'⟩ hno
    have hcard := hM.wf g hgE
    have hgeq : g = {w, z} := eq_of_subset_of_card_le hsub (by
      rw [card_pair hwz]
      exact hcard)
    exact hnE (hgeq ▸ hgE)
  have : Nonempty V := ⟨w⟩
  choose! t ht1 ht2 ht3 using ht
  obtain ⟨c₀, hc1, hc2⟩ := hKr w hw
  -- the colour of `w` and `z`
  obtain ⟨α, hα, hαn⟩ : ∃ α ∈ range 5, α ∉ X.image (fun g => c₀ (t g)) := by
    apply exists_mem_notMem_of_card_lt_card
    rw [card_range]
    exact lt_of_le_of_lt card_image_le (by omega)
  rw [mem_range] at hα
  -- the lists of the vertices of `F`
  obtain ⟨L, hLdef⟩ : ∃ L : V → Finset ℕ, ∀ f, L f = ((range 5).erase α) \
      ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)) := ⟨_, fun _ => rfl⟩
  have hLc : ∀ f ∈ F, 9 ≤ (L f).card + hdeg E f := by
    intro f hf
    obtain ⟨hfK, hfw, hfz⟩ := (hFmem f).mp hf
    have hsub : qpairs K f ∪ (E.filter fun g => g ∩ K = {f}) ⊆ E.filter fun e => f ∈ e := by
      intro g hg
      rcases mem_union.mp hg with h | h
      · obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp h
        exact mem_filter.mpr ⟨hpair' f hfK u' hu' hne.symm (fun h => hfw h.1)
          (fun h => hfz h.1), by simp⟩
      · obtain ⟨hgE, hgK⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hgE, mem_of_inter_eq hgK⟩
    have hdisj : Disjoint (qpairs K f) (E.filter fun g => g ∩ K = {f}) := by
      rw [disjoint_left]
      intro g hg hg'
      obtain ⟨u', hu', hne, rfl⟩ := mem_qpairs.mp hg
      have hgK := (mem_filter.mp hg').2
      have hmem : u' ∈ ({f, u'} : Finset V) ∩ K := mem_inter.mpr ⟨by simp, hu'⟩
      rw [hgK, mem_singleton] at hmem
      exact hne hmem
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at h1
    have h2 := qpairs_card (Q := K) hfK
    have h3 : ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g)).card
        ≤ (E.filter fun g => g ∩ K = {f}).card := card_image_le
    have h4 := le_card_sdiff ((E.filter fun g => g ∩ K = {f}).image fun g => c₀ (pick f g))
      ((range 5).erase α)
    rw [card_erase_of_mem (mem_range.mpr hα), card_range] at h4
    have h5 : hdeg E f = (E.filter fun e => f ∈ e).card := rfl
    rw [hLdef f]
    omega
  -- Hall's condition
  have hall : ∀ K' ⊆ F, K'.card ≤ (K'.biUnion L).card := by
    intro K' hK'
    have hle := card_le_card hK'
    rw [hFc] at hle
    have hone : ∀ u ∈ K', (L u).card ≤ (K'.biUnion L).card := fun u hu =>
      card_le_card (subset_biUnion_of_mem L hu)
    rcases K'.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · by_cases h3 : K'.card ≤ 3
      · have := hone u hu
        have := hLc u (hK' hu)
        have := hM.deg6 u (hFr u (hK' hu))
        omega
      · obtain ⟨x, hx, hx5⟩ := hM.fourLow hFcl hFr hK' (by omega)
        have := hone x hx
        have := hLc x (hK' hx)
        omega
  obtain ⟨γ, hγ1, hγ2⟩ := clique_sdr hall
  have hγ : ∀ f ∈ F, γ f < 5 ∧ γ f ≠ α ∧ ∀ g ∈ E, g ∩ K = {f} → c₀ (pick f g) ≠ γ f := by
    intro f hf
    have hmem := hγ1 f hf
    rw [hLdef f, mem_sdiff, mem_erase, mem_range] at hmem
    exact ⟨hmem.1.2, hmem.1.1, fun g hg hgK heq =>
      hmem.2 (mem_image.mpr ⟨g, mem_filter.mpr ⟨hg, hgK⟩, heq⟩)⟩
  -- the colouring
  obtain ⟨col, hcol⟩ : ∃ col : V → ℕ, ∀ v, col v =
      if v = w ∨ v = z then α else if v ∈ F then γ v else c₀ v := ⟨_, fun _ => rfl⟩
  have hcw : col w = α := by
    rw [hcol]
    simp
  have hcz : col z = α := by
    rw [hcol]
    simp
  have hcF : ∀ f ∈ F, col f = γ f := by
    intro f hf
    obtain ⟨-, hfw, hfz⟩ := (hFmem f).mp hf
    rw [hcol]
    simp only [hfw, hfz, or_self, hf, ite_false, ite_true]
  have hcO : ∀ x, x ∉ K → col x = c₀ x := by
    intro x hx
    have hxw : x ≠ w := by
      rintro rfl
      exact hx hw
    have hxz : x ≠ z := by
      rintro rfl
      exact hx hz
    have hxF : x ∉ F := fun h => hx ((hFmem x).mp h).1
    rw [hcol]
    simp only [hxw, hxz, or_self, hxF, ite_false]
  refine ⟨col, fun v => ?_, fun g hg => ?_⟩
  · rw [hcol]
    split_ifs with h1 h2
    · exact hα
    · exact (hγ v h2).1
    · exact hc1 v
  · by_cases hf : ∃ f ∈ g, f ∈ F
    · obtain ⟨f, hfg, hfF⟩ := hf
      obtain ⟨hfK, hfw, hfz⟩ := (hFmem f).mp hfF
      by_cases hx : ∃ x ∈ g, x ∈ K ∧ x ≠ f
      · obtain ⟨x, hxg, hxK, hxf⟩ := hx
        refine ⟨x, hxg, f, hfg, ?_⟩
        rw [hcF f hfF]
        rcases hKcase x hxK with h | h | hxF
        · rw [h, hcw]
          exact (hγ f hfF).2.1.symm
        · rw [h, hcz]
          exact (hγ f hfF).2.1.symm
        · rw [hcF x hxF]
          exact fun h => hxf (hγ2 (mem_coe.mpr hxF) (mem_coe.mpr hfF) h)
      · have hgK : g ∩ K = {f} := by
          ext x
          simp only [mem_inter, mem_singleton]
          constructor
          · rintro ⟨hxg, hxK⟩
            by_contra hxf
            exact hx ⟨x, hxg, hxK, hxf⟩
          · rintro rfl
            exact ⟨hfg, hfK⟩
        obtain ⟨hp1, hp2⟩ := pick_spec (hM.wf g hg) hfg
        have hpK : pick f g ∉ K := fun h => hx ⟨_, hp1, h, hp2⟩
        refine ⟨pick f g, hp1, f, hfg, ?_⟩
        rw [hcO _ hpK, hcF f hfF]
        exact (hγ f hfF).2.2 g hg hgK
    · have hnoF : ∀ x ∈ g, x ∈ K → x = w ∨ x = z := by
        intro x hxg hxK
        rcases hKcase x hxK with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd ⟨x, hxg, h⟩ hf
      by_cases hwzg : w ∈ g ∨ z ∈ g
      · have hgX : g ∈ X := (hXmem g).mpr ⟨hg, hwzg, hnoF⟩
        have htK : t g ∉ K := fun h =>
          (hnoF _ (ht1 g hgX) h).elim (ht2 g hgX) (ht3 g hgX)
        have hne : c₀ (t g) ≠ α := fun h => hαn (mem_image.mpr ⟨g, hgX, h⟩)
        rcases hwzg with h | h
        · refine ⟨t g, ht1 g hgX, w, h, ?_⟩
          rw [hcO _ htK, hcw]
          exact hne
        · refine ⟨t g, ht1 g hgX, z, h, ?_⟩
          rw [hcO _ htK, hcz]
          exact hne
      · have hwg : w ∉ g := fun h => hwzg (Or.inl h)
        have hzg : z ∉ g := fun h => hwzg (Or.inr h)
        obtain ⟨a, ha, b, hb, hab⟩ := hc2 g (mem_del.mpr ⟨hg, hwg⟩)
        have hout : ∀ x ∈ g, x ∉ K := fun x hxg hxK =>
          (hnoF x hxg hxK).elim (fun h : x = w => hwg (h ▸ hxg)) (fun h : x = z => hzg (h ▸ hxg))
        refine ⟨a, ha, b, hb, ?_⟩
        rw [hcO a (hout a ha), hcO b (hout b hb)]
        exact hab

/-! ### The theorem -/

/-- **A-020 §2, many tails.**  If `E` has no ordinary six-clique and the matching theorem holds
for all hypergraphs with fewer vertices, the tails of an all-removable five-clique form at most
one vertex. -/
theorem tails_card_le_one (hM : Hyp E) (hK6 : ¬ HasK6 E) {Q : Finset V} (IH : 2 ≤ (tails E Q).card → HasK6 (b1_J E Q))
    (hQc : Q.card = 5) (hQ : Patch E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) :
    (tails E Q).card ≤ 1 := by
  by_contra hcon
  have h2 : 2 ≤ (tails E Q).card := by omega
  have hMJ := (b1_mhyp hM hQc hQ hQr h2).1
  obtain ⟨K, hKc, hK⟩ := IH h2
  by_cases h : ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧ ({u, v} : Finset V) = tails E Q
  · obtain ⟨w, hw, z, hz, hwz, hS⟩ := h
    have hother : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ({u, v} : Finset V) ≠ {w, z} →
        ({u, v} : Finset V) ∈ E := by
      intro u hu v hv huv hne
      rcases b1_mem_J.mp (hK u hu v hv huv) with h | h
      · exact absurd (h.trans hS.symm) hne
      · exact h.1
    have hnE : ({w, z} : Finset V) ∉ E := by
      intro hE
      refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
      by_cases hne : ({u, v} : Finset V) = {w, z}
      · rw [hne]
        exact hE
      · exact hother u hu v hv huv hne
    have hwS : w ∈ tails E Q := by
      rw [← hS]
      simp
    have hKrJ := b1_all_rem hMJ hKc hK hw (b1_rem_tail hM hQc hQr hwS)
    have hKr : ∀ x ∈ K, Rem E 5 x := fun x hx => b1_lift hM hQc hQ hQr (hKrJ x hx)
    exact hM.ncol (b1_colour hM hKc hw hz hwz hnE hother hKr)
  · refine hK6 ⟨K, hKc, fun u hu v hv huv => ?_⟩
    rcases b1_mem_J.mp (hK u hu v hv huv) with h' | h'
    · exact absurd ⟨u, hu, v, hv, huv, h'⟩ h
    · exact h'.1

end BK9.F.Inner

end

/-! ## RedSingle -/

section
/- Adapted in F from the V4 verified Branch/Single.lean. -/
open Finset
namespace BK9.F.Inner
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)}

theorem b2_low (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : Patch E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V} (hS : tails E Q = {w}) {u : V} (hu : u ∈ Q)
    (h5 : hdeg E u = 5) :
    ({u, w} : Finset V) ∈ E ∧ ∀ g ∈ E, g ∩ Q = {u} → g = {u, w} := by
  obtain ⟨e, he, heQ, hne, hsub, huniq, -⟩ := tails_of_low hM hQc hQ hQr hu h5
  rw [hS] at hsub
  have h1 : e.erase u = {w} := (Finset.Nonempty.subset_singleton_iff hne).mp hsub
  have h2 : insert u (e.erase u) = e := insert_erase (mem_of_inter_eq heQ)
  rw [h1] at h2
  refine ⟨?_, fun g hg hgQ => (huniq g hg hgQ).trans h2.symm⟩
  rw [h2]
  exact he

theorem b2_inter_card (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {a : V} (ha : a ∈ Q) :
    (E.filter fun e => e ∩ Q = {a}).card ≤ 2 := by
  have hsub : (E.filter fun e => e ∩ Q = {a}) ⊆ qrest E Q a := by
    intro e he
    exact mem_qrest_of_inter (mem_filter.mp he).1 (mem_filter.mp he).2
  have h1 := card_le_card hsub
  have h2 := qrest_card hQ ha
  have h3 := hM.deg6 a (hQr a ha)
  omega

/-- **Options.**  If `a ∈ Q` is not joined to `w`, every colour is either excluded at `w` by one
of the edges through `w` avoiding `Q`, or served by an edge meeting `Q` only in `a`. -/
theorem b2_opts (hM : Hyp E) {Q : Finset V} (hQc : Q.card = 5) (hQ : OClique E Q)
    (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V} (hS : tails E Q = {w}) {a : V} (ha : a ∈ Q)
    (haw : ({a, w} : Finset V) ∉ E) :
    5 ≤ ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card +
      (E.filter fun e => e ∩ Q = {a}).card := by
  obtain ⟨c₀, h01, h02⟩ := clique_exists_col hM hQc hQr
  have hwT : w ∈ tails E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMem hwT
  have haw' : a ≠ w := fun h => hwQ (h ▸ ha)
  have hsub : range 5 ⊆
      (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image fun g => c₀ (pick w g)) ∪
        ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g)) := by
    intro α hα
    rw [mem_union]
    by_contra hno
    obtain ⟨hbad, hserve⟩ := not_or.mp hno
    have hα5 : α < 5 := mem_range.mp hα
    have hc1 : ∀ v, Function.update c₀ w α v < 5 := by
      intro x
      by_cases h : x = w
      · subst h
        rw [Function.update_self]
        exact hα5
      · rw [Function.update_of_ne h]
        exact h01 x
    have hc2 : ∀ e ∈ E, Disjoint e Q →
        ∃ x ∈ e, ∃ y ∈ e, Function.update c₀ w α x ≠ Function.update c₀ w α y := by
      intro e he hd
      by_cases hwe : w ∈ e
      · obtain ⟨h1, h2⟩ := pick_spec (hM.wf e he) hwe
        refine ⟨pick w e, h1, w, hwe, ?_⟩
        rw [Function.update_of_ne h2, Function.update_self]
        exact fun h => hbad (mem_image.mpr
          ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, hwe⟩, hd⟩, h⟩)
      · obtain ⟨x, hx, y, hy, hxy⟩ := h02 e he hd
        refine ⟨x, hx, y, hy, ?_⟩
        rw [Function.update_of_ne (fun h : x = w => hwe (h ▸ hx)),
          Function.update_of_ne (fun h : y = w => hwe (h ▸ hy))]
        exact hxy
    obtain ⟨d, -, hd1, hd2⟩ := tails_mono hM hQc (hM.patch hQ hQr (by omega)) hQr hc1 hc2
    have hdα : α = d := by
      rw [← hd1 w hwT, Function.update_self]
    obtain ⟨g, hg, hgQ, hall⟩ := hd2 a ha
    obtain ⟨h1, h2, h3⟩ := b2_pick2_spec hM.wf hg (mem_of_inter_eq hgQ) haw'
      (fun h => haw (h ▸ hg))
    have hcol := hall (b2_pick2 a w g) h1 h2
    rw [Function.update_of_ne h3, ← hdα] at hcol
    exact hserve (mem_image.mpr ⟨g, mem_filter.mpr ⟨hg, hgQ⟩, hcol⟩)
  have h1 := card_le_card hsub
  rw [card_range] at h1
  have h2 := card_union_le
    (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image fun g => c₀ (pick w g))
    ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g))
  have h3 : (((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).image
      fun g => c₀ (pick w g)).card ≤
      ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card := card_image_le
  have h4 : ((E.filter fun e => e ∩ Q = {a}).image fun g => c₀ (b2_pick2 a w g)).card ≤
      (E.filter fun e => e ∩ Q = {a}).card := card_image_le
  omega

/-- What Part B needs about a vertex `a ∈ Q`. -/
structure b2_Cfg (E : Finset (Finset V)) (Q : Finset V) (w a : V) : Prop where
  hM : Hyp E
  hQc : Q.card = 5
  hQ : OClique E Q
  hQr : ∀ u ∈ Q, Rem E 5 u
  hwQ : w ∉ Q
  haQ : a ∈ Q
  low : ∃ u ∈ Q, ∀ g ∈ E, g ∩ Q = {u} → g = {u, w}
  high : ∀ g ∈ E, g ∩ Q = {a} → w ∉ g
  wh : High E w
  ah : High E a
  Dw3 : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card = 3

/-- **Part A.** -/
theorem b2_partA (hM : Hyp E) (hK6 : ¬ HasK6 E) {Q : Finset V}
    (hQc : Q.card = 5) (hQ : OClique E Q) (hQr : ∀ u ∈ Q, Rem E 5 u) {w : V}
    (hS : tails E Q = {w}) :
    Rem E 5 w ∧ hdeg E w = 6 ∧ ∃ a b, a ≠ b ∧ hdeg E a = 6 ∧ hdeg E b = 6 ∧
      b2_Cfg E Q w a ∧ b2_Cfg E Q w b := by
  have hwT : w ∈ tails E Q := by
    rw [hS]
    exact mem_singleton_self w
  have hwQ : w ∉ Q := tails_notMem hwT
  have hwr : Rem E 5 w := tails_rem hM hQr hwT
  have hw6 : (E.filter fun e => w ∈ e).card ≤ 6 := hM.deg6 w hwr
  have h3 := clique_three_low hM hQc (hM.patch hQ hQr (by omega)) hQr
  -- the pairs from the low vertices to `w`
  have hLsub : ((Q.filter fun u => hdeg E u = 5).image fun u => ({u, w} : Finset V)) ⊆
      (E.filter fun e => w ∈ e).filter fun e => ¬ Disjoint e Q := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hg
    obtain ⟨huQ, hu5⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(b2_low hM hQc (hM.patch hQ hQr (by omega)) hQr hS huQ hu5).1, by simp⟩, ?_⟩
    rw [not_disjoint_iff]
    exact ⟨u, by simp, huQ⟩
  have hLcard : ((Q.filter fun u => hdeg E u = 5).image fun u => ({u, w} : Finset V)).card
      = (Q.filter fun u => hdeg E u = 5).card := by
    apply card_image_of_injOn
    intro u hu u' _ h
    have huQ : u ∈ Q := (mem_filter.mp (mem_coe.mp hu)).1
    have h' : ({w, u} : Finset V) = {w, u'} := by
      rw [pair_comm w u, pair_comm w u']
      exact h
    exact b2_pair_inj (fun h'' : u = w => hwQ (h'' ▸ huQ)) h'
  have hsplit := card_filter_add_card_filter_not (s := E.filter fun e => w ∈ e)
    (fun e => Disjoint e Q)
  -- a vertex of `Q` not joined to `w`
  have hex : ∃ a ∈ Q, ({a, w} : Finset V) ∉ E := by
    by_contra hno
    have hall : ∀ u ∈ Q, ({u, w} : Finset V) ∈ E := by
      intro u hu
      by_contra hn
      exact hno ⟨u, hu, hn⟩
    refine hK6 ⟨insert w Q, ?_, ?_⟩
    · rw [card_insert_of_notMem hwQ, hQc]
    · intro u hu v hv huv
      rcases mem_insert.mp hu with hu | hu
      · rcases mem_insert.mp hv with hv | hv
        · exact absurd (hu.trans hv.symm) huv
        · rw [hu, pair_comm]
          exact hall v hv
      · rcases mem_insert.mp hv with hv | hv
        · rw [hv]
          exact hall u hu
        · exact hQ u hu v hv huv
  obtain ⟨a₀, ha₀, ha₀w⟩ := hex
  have hopt := b2_opts hM hQc hQ hQr hS ha₀ ha₀w
  have hG := b2_inter_card hM hQc hQ hQr ha₀
  have h4 := card_le_card hLsub
  rw [hLcard] at h4
  have hDw : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).card = 3 := by omega
  have hL3 : (Q.filter fun u => hdeg E u = 5).card = 3 := by omega
  have hw6' : hdeg E w = 6 := by
    show (E.filter fun e => w ∈ e).card = 6
    omega
  have hMeq := eq_of_subset_of_card_le hLsub (by
    rw [hLcard]
    omega)
  obtain ⟨u₀, hu₀⟩ : (Q.filter fun u => hdeg E u = 5).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨hu₀Q, hu₀5⟩ := mem_filter.mp hu₀
  have hcfg : ∀ h ∈ Q, ¬ hdeg E h = 5 → b2_Cfg E Q w h := by
    intro h hh hh5
    refine ⟨hM, hQc, hQ, hQr, hwQ, hh, ⟨u₀, hu₀Q, (b2_low hM hQc (hM.patch hQ hQr (by omega)) hQr hS hu₀Q hu₀5).2⟩,
      ?_, ⟨hwr,hw6'⟩, ⟨hQr h hh,(rem_deg hM (hQr h hh)).resolve_left hh5⟩, hDw⟩
    intro g hg hgQ hwg
    have hhg := mem_of_inter_eq hgQ
    have hgM : g ∈ (E.filter fun e => w ∈ e).filter fun e => ¬ Disjoint e Q :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hg, hwg⟩, not_disjoint_iff.mpr ⟨h, hhg, hh⟩⟩
    rw [← hMeq] at hgM
    obtain ⟨u', hu', hgeq⟩ := mem_image.mp hgM
    obtain ⟨-, hu'5⟩ := mem_filter.mp hu'
    rw [← hgeq, mem_insert, mem_singleton] at hhg
    rcases hhg with h1 | h1
    · exact hh5 (h1 ▸ hu'5)
    · exact hwQ (h1 ▸ hh)
  have hHc : (Q.filter fun u => ¬ hdeg E u = 5).card = 2 := by
    have := card_filter_add_card_filter_not (s := Q) (fun u => hdeg E u = 5)
    omega
  obtain ⟨a, b, hab, hH⟩ := card_eq_two.mp hHc
  have haH : a ∈ Q.filter fun u => ¬ hdeg E u = 5 := by
    rw [hH]
    simp
  have hbH : b ∈ Q.filter fun u => ¬ hdeg E u = 5 := by
    rw [hH]
    simp
  obtain ⟨haQ, ha5⟩ := mem_filter.mp haH
  obtain ⟨hbQ, hb5⟩ := mem_filter.mp hbH
  exact ⟨hwr, hw6', a, b, hab, (rem_deg hM (hQr a haQ)).resolve_left ha5,
    (rem_deg hM (hQr b hbQ)).resolve_left hb5, hcfg a haQ ha5, hcfg b hbQ hb5⟩

section Reduce

variable {Q : Finset V} {w a : V}

theorem b2_J_disj (cfg : b2_Cfg E Q w a) {g : Finset V} (hg : g ∈ b2_J E Q w a) :
    Disjoint g Q := by
  rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
  · exact h.2
  · rw [disjoint_left]
    intro x hx hxQ
    rw [hge] at hx
    rcases mem_insert.mp hx with hx | hx
    · exact cfg.hwQ (hx ▸ hxQ)
    · have hmem : x ∈ e ∩ Q := mem_inter.mpr ⟨(mem_erase.mp hx).2, hxQ⟩
      rw [heQ, mem_singleton] at hmem
      exact (mem_erase.mp hx).1 hmem

theorem b2_J_wf (cfg : b2_Cfg E Q w a) : WF (b2_J E Q w a) := by
  intro g hg
  rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
  · exact cfg.hM.wf g h.1
  · have hwe := cfg.high e he heQ
    rw [hge, card_insert_of_notMem (fun h => hwe (mem_erase.mp h).2),
      card_erase_of_mem (mem_of_inter_eq heQ)]
    have := cfg.hM.wf e he
    omega

/-- **Lifting.**  A 5-colouring of the edges of the reduced family avoiding `X ∌ w` gives a
5-colouring of the edges of `E` avoiding `X`. -/
theorem b2_lift (cfg : b2_Cfg E Q w a) {X : Finset V} (hwX : w ∉ X) {c : V → ℕ}
    (hc1 : ∀ v, c v < 5)
    (hc2 : ∀ g ∈ b2_J E Q w a, Disjoint g X → ∃ x ∈ g, ∃ y ∈ g, c x ≠ c y) :
    HCol (E.filter fun e => Disjoint e X) 5 := by
  refine clique_extend cfg.hM cfg.hQc (cfg.hM.patch cfg.hQ cfg.hQr (by rw [cfg.hQc])) cfg.hQr (filter_subset _ _) hc1 ?_ ?_
  · intro e he hd
    obtain ⟨heE, heX⟩ := mem_filter.mp he
    exact hc2 e (b2_mem_J.mpr (Or.inl ⟨heE, hd⟩)) heX
  · rintro ⟨d, -, hall⟩
    obtain ⟨u, hu, hlow⟩ := cfg.low
    obtain ⟨e, he, heQ, hcol⟩ := hall u hu
    have heq := hlow e (mem_filter.mp he).1 heQ
    have hwu : w ≠ u := fun h => cfg.hwQ (h ▸ hu)
    have hcw : c w = d := hcol w (by rw [heq]; simp) hwu
    obtain ⟨g, hg, hgQ, hgcol⟩ := hall a cfg.haQ
    obtain ⟨hgE, hgX⟩ := mem_filter.mp hg
    have hJ : insert w (g.erase a) ∈ b2_J E Q w a :=
      b2_mem_J.mpr (Or.inr ⟨g, hgE, hgQ, rfl⟩)
    have hdis : Disjoint (insert w (g.erase a)) X := by
      rw [disjoint_left]
      intro x hx hxX
      rcases mem_insert.mp hx with hx | hx
      · exact hwX (hx ▸ hxX)
      · exact disjoint_left.mp hgX (mem_erase.mp hx).2 hxX
    obtain ⟨x, hx, y, hy, hxy⟩ := hc2 _ hJ hdis
    have hall' : ∀ p ∈ insert w (g.erase a), c p = d := by
      intro p hp
      rcases mem_insert.mp hp with hp | hp
      · rw [hp]
        exact hcw
      · exact hgcol p (mem_erase.mp hp).2 (mem_erase.mp hp).1
    exact hxy ((hall' x hx).trans (hall' y hy).symm)

theorem b2_J_ncol (cfg : b2_Cfg E Q w a) : ¬ HCol (b2_J E Q w a) 5 := by
  rintro ⟨c, hc1, hc2⟩
  have h := b2_lift cfg (X := ∅) (notMem_empty w) hc1 (fun g hg _ => hc2 g hg)
  refine cfg.hM.ncol (h.mono ?_)
  intro e he
  exact mem_filter.mpr ⟨he, disjoint_empty_right e⟩

theorem b2_J_rem (cfg : b2_Cfg E Q w a) {v : V} (hv : v ≠ w)
    (hr : Rem (b2_J E Q w a) 5 v) : Rem E 5 v := by
  obtain ⟨c, hc1, hc2⟩ := hr
  have h := b2_lift cfg (X := {v}) (fun h => hv (mem_singleton.mp h).symm) hc1
    (fun g hg hd => hc2 g (mem_del.mpr ⟨hg, disjoint_singleton_right.mp hd⟩))
  show HCol (del E v) 5
  refine h.mono ?_
  intro e he
  obtain ⟨heE, hve⟩ := mem_del.mp he
  exact mem_filter.mpr ⟨heE, disjoint_singleton_right.mpr hve⟩

theorem b2_J_rem_w (cfg : b2_Cfg E Q w a) : Rem (b2_J E Q w a) 5 w := by
  obtain ⟨c, hc1, hc2⟩ := clique_exists_col cfg.hM cfg.hQc cfg.hQr
  refine ⟨c, hc1, fun g hg => ?_⟩
  obtain ⟨hgJ, hwg⟩ := mem_del.mp hg
  obtain ⟨hgE, hgd⟩ := b2_J_now hgJ hwg
  exact hc2 g hgE hgd

theorem b2_J_deg_w (cfg : b2_Cfg E Q w a) : hdeg (b2_J E Q w a) w = 5 := by
  have h1 : 5 ≤ ((b2_J E Q w a).filter fun e => w ∈ e).card :=
    le_hdeg_of_rem (b2_J_wf cfg) (b2_J_ncol cfg) (b2_J_rem_w cfg)
  have hsub : ((b2_J E Q w a).filter fun e => w ∈ e) ⊆
      ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q) ∪
        (E.filter fun e => e ∩ Q = {a}).image fun e => insert w (e.erase a) := by
    intro g hg
    obtain ⟨hgJ, hwg⟩ := mem_filter.mp hg
    rcases b2_mem_J.mp hgJ with h | ⟨e, he, heQ, hge⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨h.1, hwg⟩, h.2⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, heQ⟩, hge.symm⟩)
  have h2 := card_le_card hsub
  have h3 := card_union_le ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q)
    ((E.filter fun e => e ∩ Q = {a}).image fun e => insert w (e.erase a))
  have h4 : ((E.filter fun e => e ∩ Q = {a}).image fun e => insert w (e.erase a)).card ≤
      (E.filter fun e => e ∩ Q = {a}).card := card_image_le
  have h5 := b2_inter_card cfg.hM cfg.hQc cfg.hQ cfg.hQr cfg.haQ
  have h6 := cfg.Dw3
  show ((b2_J E Q w a).filter fun e => w ∈ e).card = 5
  omega

theorem b2_J_deg_le (cfg : b2_Cfg E Q w a) {v : V} (hv : v ≠ w) :
    hdeg (b2_J E Q w a) v ≤ hdeg E v := by
  have hsub : ((b2_J E Q w a).filter fun e => v ∈ e) ⊆
      ((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e) ∪
        ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).image
          fun e => insert w (e.erase a) := by
    intro g hg
    obtain ⟨hgJ, hvg⟩ := mem_filter.mp hg
    rcases b2_mem_J.mp hgJ with h | ⟨e, he, heQ, hge⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr h, hvg⟩)
    · refine mem_union_right _ (mem_image.mpr
        ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, heQ⟩, ?_⟩, hge.symm⟩)
      rw [hge] at hvg
      exact (mem_erase.mp ((mem_insert.mp hvg).resolve_left hv)).2
  have h2 := card_le_card hsub
  have h3 := card_union_le ((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e)
    (((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).image
      fun e => insert w (e.erase a))
  have h4 : (((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).image
      fun e => insert w (e.erase a)).card ≤
      ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e).card := card_image_le
  have hdisj : Disjoint ((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e)
      ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e) := by
    rw [disjoint_left]
    intro e h1 h2
    have hd := (mem_filter.mp (mem_filter.mp h1).1).2
    have hQa := (mem_filter.mp (mem_filter.mp h2).1).2
    exact disjoint_left.mp hd (mem_of_inter_eq hQa) cfg.haQ
  have h5 : (((E.filter fun e => Disjoint e Q).filter fun e => v ∈ e) ∪
      ((E.filter fun e => e ∩ Q = {a}).filter fun e => v ∈ e)).card ≤
      (E.filter fun e => v ∈ e).card := by
    apply card_le_card
    intro e he
    rcases mem_union.mp he with h | h
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
  rw [card_union_of_disjoint hdisj] at h5
  show ((b2_J E Q w a).filter fun e => v ∈ e).card ≤ (E.filter fun e => v ∈ e).card
  omega

theorem b2_source (cfg : b2_Cfg E Q w a) {k : V} (hkw : k ≠ w)
    (ed : ({w,k} : Finset V) ∈ b2_J E Q w a) :
    ({w,k} : Finset V) ∈ E ∨ ({a,k} : Finset V) ∈ E := by
  rcases b2_mem_J.mp ed with h | ⟨e, he, heQ, heq⟩
  · exact Or.inl h.1
  · right
    have hwe := cfg.high e he heQ
    have hL : ({w, k} : Finset V).erase w = {k} :=
      erase_insert (fun h => hkw (mem_singleton.mp h).symm)
    have hR : (insert w (e.erase a)).erase w = e.erase a :=
      erase_insert (fun h => hwe (mem_erase.mp h).2)
    have h1 : e.erase a = {k} := by
      rw [← hR, ← heq, hL]
    have h2 : insert a (e.erase a) = e := insert_erase (mem_of_inter_eq heQ)
    rw [h1] at h2
    rw [h2]
    exact he

theorem b2_J_mhyp (cfg : b2_Cfg E Q w a) : Hyp (b2_J E Q w a) ∧ Survives E (b2_J E Q w a) := by
  have hw5 := b2_J_deg_w cfg
  have key : ∀ v, Rem (b2_J E Q w a) 5 v → hdeg (b2_J E Q w a) v = 6 →
      v ≠ w ∧ Rem E 5 v ∧ hdeg E v = 6 := by
    intro v hr h6
    have hvw : v ≠ w := by
      intro h
      rw [h] at h6
      omega
    have hrE := b2_J_rem cfg hvw hr
    have h1 := b2_J_deg_le cfg hvw
    have h2 := cfg.hM.deg6 v hrE
    exact ⟨hvw, hrE, by omega⟩
  have bd : Branch.Bound (b2_J E Q w a) := by
    refine ⟨b2_J_wf cfg, b2_J_ncol cfg, ⟨w, b2_J_rem_w cfg⟩, ?_⟩
    · intro v hr
      by_cases hvw : v = w
      · rw [hvw, hw5]
        norm_num
      · have h1 := b2_J_deg_le cfg hvw
        have h2 := cfg.hM.deg6 v (b2_J_rem cfg hvw hr)
        omega
  · let J := b2_J E Q w a
    have hi (x : V) (h : High J x) : High E x := (key x h.1 h.2).2
    have nw (x : V) (h : High J x) : x ≠ w := (key x h.1 h.2).1
    have old (x y : V) (h : High J x) (k : High J y) (e : OAdj J x y) : OAdj E x y :=
      ⟨e.1,b2_J_pair e.2 (nw _ h) (nw _ k)⟩
    have sv : Survives E J := by
      intro x y z t h
      obtain ⟨hx,hy,hz,p,q,r,s,u,v,rt⟩ := h
      have i := old _ _ hx hy p
      have j := old _ _ hx hz q
      have k := old _ _ hy hz r
      by_cases htw : t = w
      · subst t
        have na (b : V) (hb : OAdj J w b) : b ≠ a := by
          rintro rfl
          exact disjoint_left.mp (b2_J_disj cfg hb.2) (by simp) cfg.haQ
        rcases b2_source cfg (nw _ hx) s.2 with e|e
        · exact False.elim <| cfg.hM.chain.two (hi _ hx) (hi _ hy) (hi _ hz) cfg.wh i j
            (OAdj.symm ⟨s.1,e⟩) r.1 (nw _ hy) (nw _ hz)
        · exact False.elim <| cfg.hM.chain.two (hi _ hx) (hi _ hy) (hi _ hz) cfg.ah i j
            (OAdj.symm ⟨(na x s).symm,e⟩) r.1 (na _ u) (na _ v)
      exact ⟨hi _ hx,hi _ hy,hi _ hz,i,j,k,
        ⟨s.1,b2_J_pair s.2 htw (nw _ hx)⟩,⟨u.1,b2_J_pair u.2 htw (nw _ hy)⟩,
        ⟨v.1,b2_J_pair v.2 htw (nw _ hz)⟩,b2_J_rem cfg htw rt⟩
    exact ⟨⟨bd,cfg.hM.chain.transfer hi old,sv.one cfg.hM⟩,sv⟩

theorem b2_J_verts (cfg : b2_Cfg E Q w a) :
    (verts (b2_J E Q w a)).card < (verts E).card := by
  have haV : a ∈ verts E := by
    apply hdeg_pos_iff.mp
    have := le_hdeg_of_rem cfg.hM.wf cfg.hM.ncol (cfg.hQr a cfg.haQ)
    omega
  have hwV : w ∈ verts E := by
    obtain ⟨g, hg⟩ : ((E.filter fun e => w ∈ e).filter fun e => Disjoint e Q).Nonempty := by
      rw [← card_pos, cfg.Dw3]
      norm_num
    obtain ⟨hg1, -⟩ := mem_filter.mp hg
    exact mem_verts.mpr ⟨g, (mem_filter.mp hg1).1, (mem_filter.mp hg1).2⟩
  have hsub : verts (b2_J E Q w a) ⊆ (verts E).erase a := by
    intro x hx
    obtain ⟨g, hg, hxg⟩ := mem_verts.mp hx
    refine mem_erase.mpr
      ⟨fun h : x = a => disjoint_left.mp (b2_J_disj cfg hg) hxg (h ▸ cfg.haQ), ?_⟩
    rcases b2_mem_J.mp hg with h | ⟨e, he, heQ, hge⟩
    · exact mem_verts.mpr ⟨g, h.1, hxg⟩
    · rw [hge] at hxg
      rcases mem_insert.mp hxg with hxw | hxe
      · rw [hxw]
        exact hwV
      · exact mem_verts.mpr ⟨e, he, (mem_erase.mp hxe).2⟩
  exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem haV)

/-- **Part B.** -/
theorem b2_reduce (cfg : b2_Cfg E Q w a) (hK6 : ¬ HasK6 E) (IH : HasK6 (b2_J E Q w a)) :
    ∃ K : Finset V, K.card = 5 ∧ OClique E K ∧ (∀ k ∈ K, Rem E 5 k ∧ k ∉ Q ∧ k ≠ w) ∧
      (∀ y, y ∉ Q → ({w, y} : Finset V) ∈ E → y ∈ K) ∧
      ((K.filter fun y => ({w,y} : Finset V) ∈ E).card = 3) ∧
      ∀ k ∈ K, ({w, k} : Finset V) ∈ E ∨ ({a, k} : Finset V) ∈ E := by
  obtain ⟨K, hKc, hK⟩ := IH
  have hwK : w ∈ K := by
    by_contra hwK
    exact hK6 ⟨K, hKc, fun u hu v hv huv => b2_J_pair (hK u hu v hv huv)
      (fun h : u = w => hwK (h ▸ hu)) (fun h : v = w => hwK (h ▸ hv))⟩
  have hK'c : (K.erase w).card = 5 := by
    rw [card_erase_of_mem hwK, hKc]
  have hwK' : w ∉ K.erase w := notMem_erase w K
  have hstar : ∀ k ∈ K.erase w, ({w, k} : Finset V) ∈ b2_J E Q w a := fun k hk =>
    hK w hwK k (mem_erase.mp hk).2 (mem_erase.mp hk).1.symm
  have hall : ∀ g ∈ b2_J E Q w a, w ∈ g → ∃ k ∈ K.erase w, g = {w, k} := fun g hg hwg =>
    b2_star_eq hwK' hstar (by rw [b2_J_deg_w cfg, hK'c]) hg hwg
  have hDw : ∀ g ∈ (E.filter fun e => w ∈ e).filter fun e => Disjoint e Q,
      ∃ k ∈ K.erase w, g = {w, k} := by
    intro g hg
    obtain ⟨hg1, hgd⟩ := mem_filter.mp hg
    obtain ⟨hgE, hwg⟩ := mem_filter.mp hg1
    exact hall g (b2_mem_J.mpr (Or.inl ⟨hgE, hgd⟩)) hwg
  let Y := (K.erase w).filter fun y => ({w,y} : Finset V) ∈ E
  have hY : (Y.image fun k => ({w,k} : Finset V)) =
      (E.filter fun e => w ∈ e).filter fun e => Disjoint e Q := by
    ext g
    constructor
    · intro hg
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
      obtain ⟨hk,ed⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ed,by simp⟩,b2_J_disj cfg (hstar k hk)⟩
    · intro hg
      obtain ⟨k,hk,e⟩ := hDw g hg
      subst g
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,(mem_filter.mp (mem_filter.mp hg).1).1⟩,rfl⟩
  have wy : w ∉ Y := fun h => hwK' (mem_filter.mp h).1
  have eq := congrArg card hY
  rw [b2_star_card wy,cfg.Dw3] at eq
  refine ⟨K.erase w, hK'c, ?_, ?_, ?_, eq, ?_⟩
  · intro u hu v hv huv
    exact b2_J_pair (hK u (mem_erase.mp hu).2 v (mem_erase.mp hv).2 huv) (mem_erase.mp hu).1
      (mem_erase.mp hv).1
  · intro k hk
    have hkw := (mem_erase.mp hk).1
    refine ⟨b2_J_rem cfg hkw (rem_of_edge (b2_J_wf cfg) (b2_J_ncol cfg) (b2_J_rem_w cfg)
      (b2_J_deg_w cfg).le (hstar k hk) (by simp) (by simp) hkw), ?_, hkw⟩
    intro hkQ
    exact disjoint_left.mp (b2_J_disj cfg (hstar k hk)) (by simp) hkQ
  · intro y hyQ hy
    have hd : Disjoint ({w, y} : Finset V) Q := by
      rw [disjoint_left]
      intro x hx hxQ
      rw [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx
      · exact cfg.hwQ (hx ▸ hxQ)
      · exact hyQ (hx ▸ hxQ)
    obtain ⟨k, hk, hkeq⟩ := hDw _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hy, by simp⟩, hd⟩)
    have hyw : y ≠ w := by
      intro h
      have h2 := cfg.hM.wf _ hy
      rw [h] at h2
      simp at h2
    rw [b2_pair_inj hyw hkeq]
    exact hk
  · exact fun k hk => b2_source cfg (mem_erase.mp hk).1 (hstar k hk)

end Reduce

end BK9.F.Inner

end
