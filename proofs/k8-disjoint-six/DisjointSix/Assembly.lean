import DisjointSix.NestedPaths
import DisjointSix.LastReturn

/-! ## MoonEnd.Immediate -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {K L D F M Z : Finset V} {u v d : V}
variable [Fintype V]

variable {i₀ i₁ : Fin 2}

/-- Exchange the first pin. Preserve the other pin and the common high
neighbour. This builds a second opening even after a long excursion. -/
theorem Landing.reopen (s : Landing E Q N P T U B w r d C D)
    (p : Board E Q N P T U B)
    (a : Tip E N P U B i₀ w r h) (e : Tip E N P U B i₁ x t h) (n : i₀ ≠ i₁)
    (rh : OAdj E r h) (wc : w ∈ C) :
    Board E Q N P T (insert r D) ((insert d C).erase r) ∧
    Tip E N P (insert r D) ((insert d C).erase r) i₀ r w h ∧
    Tip E N P (insert r D) ((insert d C).erase r) i₁ x t h := by
  have eq (z : V) (l : z ∈ N (P i₀)) (k : z ∈ N (P i₁)) : False :=
    n (P.injective (p.mn.1.rows.sep _ (p.start.pair.fst _) _ (p.start.pair.fst _) z l k))
  have xw : x ≠ w := fun g => eq _ (by simp [a.slots,g]) (by simp [e.slots] : x ∈ _)
  have tr : t ≠ r := fun g => eq _ (by simp [a.slots,g]) (by simp [e.slots] : t ∈ _)
  have wr : w ≠ r := fun g => (p.start.out r).mpr a.out (g ▸ a.marked.1)
  have hd := s.keep (mem_erase.mpr ⟨a.edge.1.symm,mem_mark.mpr a.inner⟩)
  have xd := s.keep (mem_erase.mpr ⟨xw,mem_mark.mpr e.marked⟩)
  have nw := s.last.pos.send s.last.go.1 s.low
  have mh := hit_pair nw.tight nw.best.first (mem_insert_of_mem hd) rh
  have mx := hit_pair nw.tight mh (mem_insert_of_mem xd) e.edge.symm
  have wb : w ∈ (insert d C).erase r := mem_erase.mpr ⟨wr,mem_insert_of_mem wc⟩
  have tb : t ∈ (insert d C).erase r := mem_erase.mpr ⟨tr,mem_insert_of_mem
    (s.left _ e.out (.inr (onPins_iff.mpr ⟨i₁,by simp [e.slots]⟩)))⟩
  have slots : N (P i₀) = {r,w} := by rw [a.slots,pair_comm]
  refine ⟨board p.mn p.tri nw ?_,⟨slots,nw.best.first,wb,mh,a.free,rh⟩,
    ⟨e.slots,mx,tb,mh,e.free,e.edge⟩⟩
  apply make_opening p.mn.1 nw.best.pair nw.best.cov nw.best.dis nw.best.snd nw.tight
  intro i
  rcases (show i = i₀ ∨ i = i₁ by omega) with rfl|rfl
  · exact ⟨r,mem_mark.mpr nw.best.first,w,wb,slots⟩
  exact ⟨x,mem_mark.mpr mx,t,tb,e.slots⟩

theorem Landing.immediate (s : Landing E Q N P T U B w r d C D)
    (m : Moves E Q N P T) (p : Board E Q N P T U B)
    (a : Tip E N P U B i₀ w r h) (e : Tip E N P U B i₁ x t h) (n : i₀ ≠ i₁)
    (rh : OAdj E r h) (th : OAdj E t h) (hi : Tall E Q N h)
    (st : Strike E Q N T r d C v) (edge : ({h,v,u} : Finset V) ∈ E)
    (hu : h ≠ u) (vu : v ≠ u) : d = w := by
  rcases s.back with l|⟨wc,free⟩
  · exact l.1
  obtain ⟨p',a',e'⟩ := s.reopen p a e n rh wc
  obtain ⟨_,f,I,J,s₁⟩ := m.tip p' a'
  obtain ⟨_,g,K,L,s₂⟩ := m.tip p' e'
  have wt : w ≠ t := fun g => (p.start.out t).mpr e.out (g ▸ a.marked.1)
  have hs := (p'.best _ a'.inner).toState
  have hit := two_flip p.mn.1 hs hi s₁.stripe s₁.low s₁.last.ym a.edge.symm
    s₂.stripe s₂.low s₂.last.ym th.symm wt
  have vb : v ∈ (insert d C).erase r :=
    mem_erase.mpr ⟨st.rv.1.symm,mem_insert_of_mem (path_in st.mem)⟩
  have hv : h ≠ v := fun g => (p'.start.out v).mpr vb (g ▸ a'.inner.1)
  have l := hs.hitAgain p.mn.1 hi a.edge.symm th.symm wt a'.out e'.out edge vb hv hu vu
    (s₁.stripe.union s₂.stripe).sub hit
  rcases mem_union.mp l with z|z
  · exact (s.avoids st free s₁ (onPins_iff.mpr ⟨i₀,by simp [a.slots]⟩) z).elim
  exact (s.avoids st free s₂ (onPins_iff.mpr ⟨i₁,by simp [e.slots]⟩) z).elim
end Moon.InnerProof.Walk

end

/-! ## MoonInner.Deficit -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

variable {d g : V} {m n : Fin 2}

variable {e : Finset V}

theorem Opening.somePin (o : Opening E Q N P T U B) (x : V) :
    ¬Disjoint (gap E N P U x) (onPins N P) := by
  obtain ⟨w,m,r,_,l⟩ := o.pins 0
  obtain ⟨v,n,t,_,k⟩ := o.pins 1
  intro h
  have wp : w ∈ N (P 0) := by simp [l]
  have vp : v ∈ N (P 1) := by simp [k]
  have eq (a) (ma : a ∈ mark E N P U) (pa : a ∈ onPins N P) : a = x :=
    by_contra fun ne => disjoint_left.mp h (mem_erase.mpr ⟨ne,ma⟩) pa
  have wv := (eq _ m (onPins_iff.mpr ⟨0,wp⟩)).trans (eq _ n (onPins_iff.mpr ⟨1,vp⟩)).symm
  exact absurd (P.injective (o.tight.rows.sep _ (o.pair.fst 0) _ (o.pair.fst 1) w wp
    (wv.symm ▸ vp))) (by decide)

theorem Opening.gapFew (o : Opening E Q N P T U B) (x : V) :
    (gap E N P U x ∩ onPins N P).card ≤ 2 :=
  (card_le_card (inter_subset_inter_right (erase_subset _ _))).trans o.few

theorem Opening.block (o : Opening E Q N P T U B) (ex : Exit E Q N P x (gap E N P U x) h) :
    ¬ Side E N P (insert h (gap E N P U x)) ∧ h ∉ gap E N P U x ∧
    2 ≤ rank E N P (insert h (gap E N P U x)) h ∧
    (∀ e ∈ inside E (insert h (gap E N P U x)), h ∈ e →
      ∀ v ∈ e, v ≠ h → OAdj E x v) := by
  obtain ⟨_,C,ar,_,sub,sh,hh,hit⟩ := ex
  have pins := hh.resolve_left (o.somePin x)
  refine ⟨ar.confine sub sh pins (o.gapFew x) hit,fun m => ar.miss (sub m),
    ar.localRank sub sh pins (o.gapFew x) hit,?_⟩
  intro e he hm v hv ne
  exact deficit o.tight o.few ar sub (mem_inside.mpr
    ⟨(mem_inside.mp he).1,(mem_inside.mp he).2.trans (insert_subset_insert _ sub)⟩)
    hm hv ((mem_insert.mp ((mem_inside.mp he).2 hv)).resolve_left ne)

theorem Opening.outside (o : Opening E Q N P T U B) (ex : Exit E Q N P x (gap E N P U x) h) :
    h ∈ B := by
  obtain ⟨_,n,rank',_⟩ := o.block ex
  apply (o.out h).mp
  intro u
  have pos : 0 < hdeg (inside E (insert h (gap E N P U x))) h := by
    unfold rank pin at rank'
    split at rank' <;> omega
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨he,hh⟩ := mem_filter.mp he
  obtain ⟨hv,ne⟩ := pick_spec (o.tight.wf _ (mem_inside.mp he).1) hh
  have vg := (mem_insert.mp ((mem_inside.mp he).2 hv)).resolve_left ne
  have sub : gap E N P U x ⊆ U := fun _ m => (mem_mark.mp (mem_erase.mp m).2).1
  exact n (mem_erase.mpr ⟨ex.1,o.tight.closed (mem_inside.mpr
    ⟨(mem_inside.mp he).1,(mem_inside.mp he).2.trans (insert_subset u sub)⟩)
    hv (mem_mark.mp (mem_erase.mp vg).2) hh⟩)

theorem Opening.must (o : Opening E Q N P T U B) (ex : Exit E Q N P x (gap E N P U x) h)
    {c : V → ℕ} (bd : ∀ v, c v < 2) (good : Proper (inside E (U.erase x)) c)
    (pins : ∀ i, ∀ v ∈ U.erase x, v ∈ N (P i) → c v ≠ i.val)
    (a : ℕ) (lt : a < 2) (ok : ∀ i, h ∈ N (P i) → a ≠ i.val) :
    ∃ e ∈ inside E (insert h (gap E N P U x)), h ∈ e ∧ ∀ v ∈ e, v ≠ h → c v = a := by
  by_contra no
  have sub : gap E N P U x ⊆ U.erase x := fun v hv =>
    mem_erase.mpr ⟨(mem_erase.mp hv).1,(mem_mark.mp (mem_erase.mp hv).2).1⟩
  apply (o.block ex).1
  refine ⟨Function.update c h a,fun v => ?_,?_,?_⟩
  · by_cases e : v = h
    · simpa [e] using lt
    rw [Function.update_of_ne e]; exact bd _
  · intro e he
    by_cases hh : h ∈ e
    · have fail : ¬∀ v ∈ e, v ≠ h → c v = a := fun m => no ⟨_,he,hh,m⟩
      push Not at fail
      obtain ⟨v,hv,ne,n⟩ := fail
      exact ⟨v,hv,h,hh,by rwa [Function.update_of_ne ne,Function.update_self]⟩
    have es : e ⊆ U.erase x := fun v hv => sub
      ((mem_insert.mp ((mem_inside.mp he).2 hv)).resolve_left (fun eq => hh (eq ▸ hv)))
    obtain ⟨v,hv,w,hw,ne⟩ := good _ (mem_inside.mpr ⟨(mem_inside.mp he).1,es⟩)
    exact ⟨v,hv,w,hw,by rwa [Function.update_of_ne (show v ≠ h from fun eq => hh (eq ▸ hv)),
      Function.update_of_ne (show w ≠ h from fun eq => hh (eq ▸ hw))]⟩
  intro i v hv p
  by_cases e : v = h
  · subst v
    rw [Function.update_self]
    exact ok i p
  rw [Function.update_of_ne e]
  exact pins i v (sub ((mem_insert.mp hv).resolve_left e)) p

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Endpoint -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

variable {d g : V} {m n : Fin 2}

omit [Fintype V] in
theorem Proper.edge {c : V → ℕ} (p : Proper (inside E U) c) (vx : x ∈ U) (vy : y ∈ U)
    (e : OAdj E x y) : c x ≠ c y := by
  obtain ⟨a,ha,b,hb,n⟩ := p _ (mem_inside.mpr ⟨e.2,pair_subset_of_mem vx vy⟩)
  simp only [mem_insert,mem_singleton] at ha hb
  grind

theorem Tip.returnTo (t : Tip E N P U B m w r y) (o : Opening E Q N P T U B)
    (e : Exit E Q N P w (gap E N P U w) h) : h = r := by
  by_contra ne
  have ok (i) (p : h ∈ N (P i)) : m.val ≠ i.val := by
    intro eq
    have : m = i := Fin.ext eq
    rw [← this,t.slots] at p
    exact ne (mem_singleton.mp ((mem_insert.mp p).resolve_left e.1))
  obtain ⟨c,bc,gc,pc⟩ := o.tones
  let d (v : V) := if c v = 0 then m.val else 1 - m.val
  have bd (v) : d v < 2 := by unfold d; split <;> omega
  have gd : Proper (inside E (U.erase w)) d := by
    intro a ha
    obtain ⟨u,hu,v,hv,n⟩ := gc a (mem_inside.mpr
      ⟨(mem_inside.mp ha).1,(mem_inside.mp ha).2.trans (erase_subset _ _)⟩)
    have := bc u
    have := bc v
    exact ⟨u,hu,v,hv,by unfold d; split_ifs <;> omega⟩
  have pd (i) (v) (hv : v ∈ U.erase w) (p : v ∈ N (P i)) : d v ≠ i.val := by
    obtain ⟨n,u⟩ := mem_erase.mp hv
    rw [show d v = m.val from ite_eq_left (pc i v u p).2]
    intro eq
    exact n (o.sole t.slots t.out u ((Fin.ext eq : m = i).symm ▸ p))
  obtain ⟨a,ha,hw,z⟩ := o.must e bd gd pd _ m.isLt ok
  obtain ⟨hv,n⟩ := pick_spec (o.tight.wf _ (mem_inside.mp ha).1) hw
  have vm := (mem_insert.mp ((mem_inside.mp ha).2 hv)).resolve_left n
  have vu := (mem_mark.mp (mem_erase.mp vm).2).1
  have wv := (o.block e).2.2.2 a ha hw _ hv n
  have cw := (pc m w t.marked.1 (by simp [t.slots])).2
  have cv := gc.edge t.marked.1 vu wv
  have := z _ hv n
  unfold d at this
  split at this <;> omega

theorem Tip.low (t : Tip E N P U B m w r y) (s : Board E Q N P T U B) : Low4 E Q N w :=
  pinnedLow s.mn.1 s.start.pair.fst (s.best _ t.marked).can t.pin

theorem Board.tip (s : Board E Q N P T U B) (t : Tip E N P U B m w r y) :
    OAdj E r y ∧ ∃ d C D, Landing E Q N P T U B w r d C D := by
  obtain ⟨d,h,C,D,K,L,q⟩ := s.route t.marked (t.low s)
  have eq := t.returnTo s.start q.hit
  subst h
  have land := s.land q (fun _ => t.returnTo s.start)
  refine ⟨?_,d,C,D,land⟩
  obtain ⟨_,n,rk,df⟩ := s.start.block q.hit
  have pos : 0 < hdeg (inside E (insert r (gap E N P U w))) r := by
    unfold rank pin at rk; split at rk <;> omega
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨he,hr⟩ := mem_filter.mp he
  have all (v) (hv : v ∈ e) (ne : v ≠ r) : v = y := by
    have vm := (mem_insert.mp ((mem_inside.mp he).2 hv)).resolve_left ne
    exact t.unique s.start (mem_mark.mp (mem_erase.mp vm).2).1 (df _ he hr _ hv ne)
  have sub : e ⊆ {r,y} := by
    intro v hv
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne => mem_singleton.mpr (all _ hv ne))
  have ay : y ∈ e := by
    obtain ⟨hv,ne⟩ := pick_spec (s.mn.1.wf _ (mem_inside.mp he).1) hr
    exact all _ hv ne ▸ hv
  exact ⟨fun e => s.start.out r |>.mpr t.out <| e.symm ▸ t.inner.1,
    (Subset.antisymm sub (pair_subset_of_mem hr ay)) ▸ (mem_inside.mp he).1⟩

theorem Tip.ordinary (t : Tip E N P U B m w r y) (s : Board E Q N P T U B)
    {e : Finset V} (he : e ∈ E) (hr : r ∈ e) :
    ∃ v, e = {r,v} ∧ v ≠ r ∧ (v ∈ mark E N P U → v = w ∨ v = y) := by
  obtain ⟨ry,d,C,D,l⟩ := s.tip t
  obtain ⟨a,b,ab,ar,br,ma,mb,ea,eb,_⟩ := l.last.ring.pairs l.last.go.1
  have no (v) (mv : Near E N T (insert d C) v) (vm : v ∈ mark E N P U) : v = w := by
    by_contra n
    exact l.last.pos.dis (l.keep (mem_erase.mpr ⟨n,vm⟩)) mv.1
  have ay : a ≠ y := fun h => l.last.pos.dis
    (l.keep (mem_erase.mpr ⟨t.edge.1.symm,mem_mark.mpr t.inner⟩)) (h ▸ ma.1)
  have by' : b ≠ y := fun h => l.last.pos.dis
    (l.keep (mem_erase.mpr ⟨t.edge.1.symm,mem_mark.mpr t.inner⟩)) (h ▸ mb.1)
  have deg' := l.last.go.2.1.2
  have pin : r ∈ Q.biUnion N := mem_biUnion.mpr ⟨_,s.start.pair.fst m,by simp [t.slots]⟩
  rw [deg,ite_eq_left pin] at deg'
  let S : Finset V := {a,b,y}
  have sz : S.card = 3 := by simp [S,ab,ay,by']
  have out : r ∉ S := by simp [S,ar.symm,br.symm,ry.1]
  have edge (v) (m : v ∈ S) : ({r,v} : Finset V) ∈ E := by
    simp only [S,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [(mem_inside.mp ea).1,(mem_inside.mp eb).1,ry.2]
  obtain ⟨v,hv,eq⟩ := b2_star_eq out edge (by omega) he hr
  refine ⟨v,eq,fun e => out (e ▸ hv),fun m => ?_⟩
  simp only [S,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  exacts [Or.inl (no _ ma m),Or.inl (no _ mb m),Or.inr rfl]

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Interior -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

variable {d g : V} {m n : Fin 2}

theorem Board.pinnedExit (s : Board E Q N P T U B) (mx : Near E N P U x)
    (nx : x ∉ onPins N P) (ex : Exit E Q N P x (gap E N P U x) h) (ph : h ∈ onPins N P) :
    ∃ i w, Tip E N P U B i w h x ∧ OAdj E w h := by
  have o := s.start
  obtain ⟨i,hi⟩ := onPins_iff.mp ph
  obtain ⟨w,r,y,t⟩ := o.tip i
  have hr : h = r := mem_singleton.mp ((mem_insert.mp (show h ∈ ({w,r} : Finset V) by
    rwa [← t.slots])).resolve_left (fun e => (o.out h).mpr (o.outside ex) (e.symm ▸ t.marked.1)))
  subst r
  obtain ⟨c,bc,gc,pc⟩ := mx.2
  have wm : w ∈ U.erase x := mem_erase.mpr ⟨fun e => nx (e ▸ t.pin),t.marked.1⟩
  have cw := pc i w wm (by simp [t.slots])
  have ok (j) (p : h ∈ N (P j)) : c w ≠ j.val := by
    rw [P.injective (s.mn.1.rows.sep _ (o.pair.fst _) _ (o.pair.fst _) _ p hi)]
    exact cw
  obtain ⟨e,he,hh,col⟩ := o.must ex bc gc pc _ (bc w) ok
  obtain ⟨v,eq,ne,opts⟩ := t.ordinary s (mem_inside.mp he).1 hh
  have hv : v ∈ e := by rw [eq]; simp
  have mv := (mem_insert.mp ((mem_inside.mp he).2 hv)).resolve_left ne
  have vx := (mem_erase.mp mv).1
  have vw : v = w := by
    refine (opts (mem_erase.mp mv).2).resolve_right fun e => ?_
    subst v
    exact (show Proper (inside E (U.erase x)) c from gc).edge wm (mem_erase.mpr ⟨vx,t.inner.1⟩)
      t.edge (col _ hv ne).symm
  subst v
  have xy := t.unique o mx.1 ((o.block ex).2.2.2 _ he hh _ hv ne).symm
  exact ⟨i,w,xy.symm ▸ t,(show OAdj E h w from
    ⟨ne.symm,by rw [← eq]; exact (mem_inside.mp he).1⟩).symm⟩

theorem Opening.other (o : Opening E Q N P T U B) (mx : Near E N P U x) (nx : x ∉ onPins N P)
    (_my : Near E N P U y) (_xy : OAdj E x y) :
    ∃ z, z ≠ y ∧ Near E N P U z ∧ OAdj E x z := by
  have n := o.tight.eq _ mx
  rw [rank,pin,ite_eq_right nx,Nat.add_zero] at n
  obtain ⟨e,u,k⟩ := exists_mem_notMem_of_card_lt_card
    (show ({({x,y} : Finset V)} : Finset (Finset V)).card <
      ((inside E U).filter fun e => x ∈ e).card by rw [card_singleton]; exact n.ge)
  obtain ⟨p,q⟩ := mem_filter.mp u
  obtain ⟨v,vx,l⟩ := o.tight.pairAt mx o.few p q
  subst e
  exact ⟨v,fun eq => k (mem_singleton.mpr (by rw [eq])),
    mem_mark.mp (o.tight.closed p q mx (mem_insert_of_mem (mem_singleton_self _))),
    vx.symm,(mem_inside.mp p).1⟩

theorem Opening.freeExit (o : Opening E Q N P T U B) (mx : Near E N P U x)
    (ex : Exit E Q N P x (gap E N P U x) h) (nh : h ∉ onPins N P) :
    Low4 E Q N h ∧ h ∉ Q.biUnion N ∧
    ∀ v, Near E N P U v → v ≠ x → (OAdj E h v ↔ OAdj E x v) := by
  obtain ⟨_,_,rk,df⟩ := o.block ex
  rw [rank,pin,ite_eq_right nh,Nat.add_zero] at rk
  obtain ⟨_,C,ar,cl,sub,_,p,_⟩ := ex
  have pins := p.resolve_left (o.somePin x)
  have few : (markedPins E N P (insert h C)).card ≤ 2 := by
    apply le_trans _ (o.gapFew x)
    apply card_le_card
    intro v hv
    obtain ⟨m,p⟩ := mem_inter.mp hv
    have vc := (mem_insert.mp (mem_mark.mp m).1).resolve_left (fun e => nh (e ▸ p))
    exact mem_inter.mpr ⟨pins (mem_inter.mpr ⟨vc,p⟩),p⟩
  let M := gap E N P U x
  let F := inside E (insert h M)
  have pair (e) (he : e ∈ F) (hh : h ∈ e) :
      ∃ a, a ≠ h ∧ e = {h,a} ∧ a ∈ U ∧ OAdj E x a := by
    obtain ⟨a,n,eq⟩ := ar.tight.pairAt ar.first few (mem_inside.mpr
      ⟨(mem_inside.mp he).1,(mem_inside.mp he).2.trans (insert_subset_insert _ sub)⟩) hh
    have ae : a ∈ e := by rw [eq]; simp
    have ma := (mem_insert.mp ((mem_inside.mp he).2 ae)).resolve_left n
    exact ⟨a,n,eq,(mem_mark.mp (mem_erase.mp ma).2).1,df _ he hh _ ae n⟩
  refine ⟨ar.low,fun h => nh (cl h),fun v mv vx => ⟨fun e => ?_,fun e => ?_⟩⟩
  · exact df _ (mem_inside.mpr ⟨e.2,pair_subset_of_mem (mem_insert_self _ _)
      (mem_insert_of_mem (mem_erase.mpr ⟨vx,mem_mark.mpr mv⟩))⟩)
      (mem_insert_self _ _) _ (mem_insert_of_mem (mem_singleton_self _)) e.1.symm
  obtain ⟨a,ma,b,mb,n⟩ := one_lt_card.mp (show 1 < (F.filter fun e => h ∈ e).card from rk)
  obtain ⟨ha,ua⟩ := mem_filter.mp ma
  obtain ⟨hb,ub⟩ := mem_filter.mp mb
  obtain ⟨p,ph,rfl,pu,xp⟩ := pair a ha ua
  obtain ⟨q,qh,rfl,qu,xq⟩ := pair b hb ub
  have hd := o.tight.eq _ mx
  unfold rank at hd
  rcases three_edges (show hdeg (inside E U) x ≤ 2 by omega)
    (mem_inside.mpr ⟨e.2,pair_subset_of_mem mx.1 mv.1⟩)
    (mem_inside.mpr ⟨xp.2,pair_subset_of_mem mx.1 pu⟩)
    (mem_inside.mpr ⟨xq.2,pair_subset_of_mem mx.1 qu⟩)
    (mem_insert_self _ _) (mem_insert_self _ _) (mem_insert_self _ _) with a|b|c
  · rw [pair_right_eq a vx]
    exact ⟨ph.symm,(mem_inside.mp ha).1⟩
  · rw [pair_right_eq b vx]
    exact ⟨qh.symm,(mem_inside.mp hb).1⟩
  exact (n (by rw [pair_right_eq c xp.1.symm])).elim

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Neighbours -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

variable {d g : V} {m n : Fin 2}

theorem Board.mid (s : Board E Q N P T U B) (mj : Near E N P U j) (lj : Low4 E Q N j)
    (ma : Near E N P U a) (mb : Near E N P U b) (ab : a ≠ b)
    (ha : Tall E Q N a) (hb : Tall E Q N b) (ja : OAdj E j a) (jb : OAdj E j b)
    (nj : j ∉ onPins N P) :
    ∃ r d C D, Landing E Q N P T U B j r d C D ∧ r ∉ Q.biUnion N ∧
      OAdj E r a ∧ OAdj E r b ∧ ∀ v, Near E N P U v → v ≠ j → OAdj E r v → OAdj E j v := by
  have initial : Common E Q N j a b :=
    ⟨lj,fun p => nj (s.start.mark_clear mj p),ja,jb⟩
  have clear (h) (e : Exit E Q N P j (gap E N P U j) h) : h ∉ onPins N P := by
    intro pin
    obtain ⟨i,w,t,_⟩ := s.pinnedExit mj nj e pin
    have low := t.low s
    have d := s.start.tight.eq j mj
    unfold rank at d
    rcases three_edges (show hdeg (inside E U) j ≤ 2 by omega)
      (mem_inside.mpr ⟨ja.2,pair_subset_of_mem mj.1 ma.1⟩)
      (mem_inside.mpr ⟨jb.2,pair_subset_of_mem mj.1 mb.1⟩)
      (mem_inside.mpr ⟨t.edge.symm.2,pair_subset_of_mem mj.1 t.marked.1⟩)
      (mem_insert_self _ _) (mem_insert_self _ _) (mem_insert_self _ _) with f|f|f
    · exact ab (pair_right_eq f ja.1.symm)
    · exact tall_ne_low ha low (pair_right_eq f ja.1.symm)
    exact tall_ne_low hb low (pair_right_eq f jb.1.symm)
  have common (h) (e : Exit E Q N P j (gap E N P U j) h) : Common E Q N h a b := by
    obtain ⟨l,n,p⟩ := s.start.freeExit mj e (clear h e)
    exact ⟨l,n,(p a ma ja.1.symm).mpr ja,(p b mb jb.1.symm).mpr jb⟩
  obtain ⟨d,r,C,D,K,L,f⟩ := s.route mj lj
  have cr := common r f.hit
  have only (z) (e : Exit E Q N P j (gap E N P U j) z) : z = r :=
    uniqueCommon s.mn.1 s.tri ab ha hb initial (common z e) cr e.1 f.hit.1
  exact ⟨r,d,C,D,s.land f only,cr.2.1,cr.2.2.1,cr.2.2.2,fun v m n =>
    ((s.start.freeExit mj f.hit (clear r f.hit)).2.2 v m n).mp⟩

theorem Board.lowExit (s : Board E Q N P T U B) (mx : Near E N P U x)
    (lx : Low4 E Q N x) (nx : x ∉ onPins N P) (mq : Near E N P U q)
    (lq : Low4 E Q N q) (xq : OAdj E x q) :
    ∃ i w r, Tip E N P U B i w r x ∧ Last E Q N T P w r B (U.erase w) := by
  obtain ⟨_,h,_,_,_,_,f⟩ := s.route mx lx
  have o := s.start
  have pin : h ∈ onPins N P := by
    by_contra free
    obtain ⟨lh,_,link⟩ := o.freeExit mx f.hit free
    obtain ⟨z,zq,mz,xz⟩ := o.other mx nx mq xq
    have hq := (link q mq xq.1.symm).mpr xq
    have hz := (link z mz xz.1.symm).mpr xz
    have p := (s.begin mq lq).pos
    have ph := p.sendVia (o.outside f.hit) hq.symm lh
    have sub : (mark E N P U).erase q ⊆ U.erase q :=
      fun _ m => mem_erase.mpr ⟨(mem_erase.mp m).1,(mem_mark.mp (mem_erase.mp m).2).1⟩
    have qz := deficit o.tight o.few ph.arrival sub (mem_inside.mpr
      ⟨hz.2,pair_subset_of_mem (mem_insert_self _ _) (mem_insert_of_mem (mem_erase.mpr ⟨zq,mz.1⟩))⟩)
      (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
      (mem_erase.mpr ⟨zq,mem_mark.mpr mz⟩)
    obtain ⟨c,bc,gc,_⟩ := o.tones
    have := gc.edge mx.1 mq.1 xq
    have := gc.edge mx.1 mz.1 xz
    have := gc.edge mq.1 mz.1 qz
    have := bc x
    have := bc q
    have := bc z
    omega
  obtain ⟨i,w,t,wh⟩ := s.pinnedExit mx nx f.hit pin
  obtain ⟨d,r,C,D,K,L,rt⟩ := s.route t.marked (t.low s)
  have eq := t.returnTo o rt.hit
  subst r
  have last := (rt.active s.mn s.tri (fun _ => t.returnTo o)).last
  obtain ⟨rfl,rfl,rfl⟩ := rt.immediate wh
  exact ⟨i,_,h,t,last⟩

theorem Board.no (s : Board E Q N P T U B) : NoConsecutive E Q N P U := by
  intro v u mv mu nv nu lv lu vu
  obtain ⟨i,w,r,t,_⟩ := s.lowExit mv lv nv mu lu vu
  obtain ⟨j,x,q,p,_⟩ := s.lowExit mu lu nu mv lv vu.symm
  obtain ⟨c,bc,gc,pc⟩ := s.start.tones
  have := (pc i w t.marked.1 (by simp [t.slots])).2
  have := (pc j x p.marked.1 (by simp [p.slots])).2
  have := gc.edge t.marked.1 mv.1 t.edge
  have := gc.edge p.marked.1 mu.1 p.edge
  have := gc.edge mv.1 mu.1 vu
  have := bc v
  have := bc u
  omega

end Moon.InnerProof.Walk

end

/-! ## MoonInner.Moves -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

variable {d g : V} {m n : Fin 2}

theorem moves (_mn : Minimal4 E Q N) (_tri : NoTriple E Q N) (P T : Fin 2 ↪ V) :
    Moves E Q N P T :=
  ⟨fun s => s.no,fun {_ _} s {_ _ _ _} t => s.tip t,fun {_ _} s {_ _ _} => s.mid⟩

theorem Tip.sameLow (a : Tip E N P U B m w r y) (s : Board E Q N P T U B)
    (hy : Low4 E Q N y) (e : Last E Q N T P w r B (U.erase w))
    (c : Tip E N P U B n x t y) : x = w ∧ t = r := by
  have o := s.start
  have ident : m = n := by
    by_contra mn
    have wx : w ≠ x := by
      intro eq
      exact mn (P.injective (s.mn.1.rows.sep _ (o.pair.fst m) _ (o.pair.fst n) w
        (by simp [a.slots]) (by simp [c.slots,eq])))
    have rt : r ≠ t := by
      intro eq
      exact mn (P.injective (s.mn.1.rows.sep _ (o.pair.fst m) _ (o.pair.fst n) r
        (by simp [a.slots]) (by simp [c.slots,eq])))
    have ry := (s.tip a).1
    obtain ⟨ty,_,_,_,d⟩ := s.tip c
    have wr := e.adj
    obtain ⟨b,br,bw,bm,z⟩ := e.ring.other e.pos.best.first
      (mem_inside.mpr ⟨wr.2,pair_subset_of_mem e.pos.best.first.1 e.go.1.1⟩) e.ne
    have wb : OAdj E w b := ⟨bw.symm,(mem_inside.mp z).1⟩
    have bh := (e.types bm).resolve_left (fun l =>
      br (e.only b ⟨bm,l,w,e.pos.best.first,e.pos.low,wb.symm⟩ bw))
    have ya : y ∈ U.erase w := mem_erase.mpr ⟨a.edge.1.symm,a.inner.1⟩
    have ym := hit_pair e.pos.swap.tight e.pos.swap.best.first (mem_insert_of_mem ya) a.edge
    have yb := (e.pos.alt e.ring e.go.1 e.ne ya ym hy ry.symm).2 b bm wb
    have wt : w ≠ t := fun h => (o.out t).mpr c.out (h ▸ a.marked.1)
    have xr : x ≠ r := fun h => (o.out r).mpr a.out (h ▸ c.marked.1)
    have xt : x ≠ t := fun h => (o.out t).mpr c.out (h ▸ c.marked.1)
    rcases (four_seen hy wx wr.1 wt xr xt rt a.edge.symm c.edge.symm ry.symm ty.symm).2 b yb with
      h|h|h|h
    · exact bw h
    · exact tall_ne_low bh (c.low s) h
    · exact br h
    exact tall_ne_low bh d.last.go.2.1 h
  subst n
  have xw := o.sole a.slots a.out c.marked.1 (by simp [c.slots])
  have tn : t ≠ w := fun h => (o.out t).mpr c.out (h.symm ▸ a.marked.1)
  have pt : t ∈ N (P m) := by simp [c.slots]
  rw [a.slots] at pt
  exact ⟨xw,mem_singleton.mp ((mem_insert.mp pt).resolve_left tn)⟩

theorem Tip.lowLast (a : Tip E N P U B m w r y) (s : Board E Q N P T U B)
    (hy : Low4 E Q N y) : Last E Q N T P w r B (U.erase w) := by
  obtain ⟨i,x,t,c,l⟩ := s.lowExit a.inner hy a.free a.marked (a.low s) a.edge.symm
  obtain ⟨rfl,rfl⟩ := c.sameLow s hy l a
  exact l

theorem Tip.wing (a : Tip E N P U B m w r y) (s : Board E Q N P T U B)
    (hy : Low4 E Q N y) :
    ∃ b g, Wing E Q N (P m) y b g ∧ Near E N P U g := by
  have o := s.start
  have l := a.lowLast s hy
  obtain ⟨g,gw,mg,yg⟩ := o.other a.inner a.free a.marked a.edge.symm
  have free : g ∉ onPins N P := by
    intro hp
    obtain ⟨i,p⟩ := onPins_iff.mp hp
    obtain ⟨x,t,z,c⟩ := o.tip i
    have gx := o.sole c.slots c.out mg.1 p
    subst x
    have yz := c.unique o a.inner.1 yg.symm
    subst z
    exact gw (a.sameLow s hy l c).1
  have tall := (o.type s.mn.1 mg).resolve_left
    (fun h => s.no y g a.inner mg a.free free hy h yg)
  obtain ⟨b,e⟩ := l.wing (o.pair.fst m) a.slots (mem_erase.mpr ⟨a.edge.1.symm,a.inner.1⟩)
    hy a.edge (s.tip a).1 (mem_erase.mpr ⟨gw,mg.1⟩) yg tall
  exact ⟨b,g,e,mg⟩

theorem low_wings (_m : Moves E Q N P T) (s : Board E Q N P T U B)
    (a : Tip E N P U B 0 w r y) (d : Tip E N P U B 1 x t z)
    (hy : Low4 E Q N y) (hz : Low4 E Q N z) :
    ∃ b g l k, Wing E Q N (P 0) y b g ∧ Wing E Q N (P 1) z l k ∧
      Near E N P U g ∧ Near E N P U k := by
  obtain ⟨b,g,c,mg⟩ := a.wing s hy
  obtain ⟨l,k,e,mk⟩ := d.wing s hz
  exact ⟨b,g,l,k,c,e,mg,mk⟩

end Moon.InnerProof.Walk

end

/-! ## MoonEnd.PeakCases -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {K L D F M Z : Finset V} {u v d : V}
variable [Fintype V]

theorem Landing.twins {i₀ : Fin 2} (s : Landing E Q N P T U B w r w C D)
    (p : Board E Q N P T U B) (a : Tip E N P U B i₀ w r h)
    (rh : OAdj E r h) (st : Strike E Q N T r w C v) : Twins E Q N (P i₀) h v := by
  have hv : h ≠ v := fun g => (p.start.out v).mpr (s.stripe.sub st.mem) (g ▸ a.inner.1)
  refine ⟨p.start.pair.fst i₀,hv,⟨w,r,s.last.adj.1,a.slots,s.last.adj⟩,?_⟩
  intro z m
  simp only [a.slots,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl
  · exact ⟨s.last.pos.low.1,a.edge,st.dv⟩
  exact ⟨s.low.1,rh,st.rv⟩

theorem Moves.peak (m : Moves E Q N P T) (s : Board E Q N P T U B)
    (a : Tip E N P U B 0 w r y) (e : Tip E N P U B 1 x t z)
    (hy : Tall E Q N y) (hz : Tall E Q N z) : Peak E Q N P := by
  have eq := s.start.single s.mn.1 a e hy hz (m.noMid s a e hy hz)
  subst z
  obtain ⟨ry,d,C,D,L₁⟩ := m.tip s a
  obtain ⟨ty,f,I,J,L₂⟩ := m.tip s e
  have rt : r ≠ t := by
    intro n
    have h := P.injective (s.mn.1.rows.sep _ (s.start.pair.fst 0) _ (s.start.pair.fst 1) r
      (by simp [a.slots]) (by simp [e.slots,n]))
    contradiction
  obtain ⟨v,u,ne,g,y₁,y₂⟩ := L₁.triple L₂ a.inner hy a.edge.1.symm e.edge.1.symm s ry.symm ty.symm rt
  have yv : y ≠ v := fun n => (s.start.out v).mpr (L₁.stripe.sub y₁.mem) (n ▸ a.inner.1)
  have yu : y ≠ u := fun n => (s.start.out u).mpr (L₂.stripe.sub y₂.mem) (n ▸ a.inner.1)
  have left := L₁.immediate m s a e (by decide) ry ty hy y₁ g yu ne
  have right := L₂.immediate m s e a (by decide) ty ry hy y₂ (by rw [pair_comm u v]; exact g)
    yv ne.symm
  subst d f
  exact ⟨y,v,u,hy,y₁.hi,y₂.hi,L₁.twins s a ry y₁,L₂.twins s e ty y₂,ne,g⟩

theorem classify (s : Board E Q N P T U B) : Peak E Q N P ∨ Situated E Q N P U B := by
  have m := moves s.mn s.tri P T
  obtain ⟨w,r,y,a⟩ := s.start.tip 0
  obtain ⟨x,t,z,e⟩ := s.start.tip 1
  have same := s.start.same s.mn.1 a e (m.no s)
  rcases s.start.type s.mn.1 a.inner with hy|hy
  · obtain ⟨b,g,l,k,c,d,p,q⟩ := low_wings m s a e hy (same.mp hy)
    exact .inr (m.situated s a e c d p q)
  have hz := (s.start.type s.mn.1 e.inner).resolve_left
    (fun h => tall_ne_low hy (same.mpr h) rfl)
  exact .inl (m.peak s a e hy hz)
end Moon.InnerProof.Walk

end

/-! ## Proof -/

section
open Finset BK9 BK9.Reverse
namespace Moon
open InnerProof.Walk

theorem positions : Positions := by
  intro V _ _ E Q N P T x A B mn tri s _ _ o
  exact classify (board mn tri s o)

theorem four : InnerProof.FourStatement := four_of_positions positions

theorem inner : Inner := InnerProof.inner_of_four four

/-- In a counterexample of globally minimum order, each eight-clique
has a vertex-disjoint six-clique. No edge maximality is assumed. -/
theorem disjoint_six
    {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (g : Minimum G) {Q : Finset V} (h : G.IsNClique 8 Q) :
    ∃ K, G.IsNClique 6 K ∧ Disjoint Q K :=
  disjoint_of_inner inner g h

end Moon

end
