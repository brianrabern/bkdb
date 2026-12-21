import DisjointSix.LastReturn
import DisjointSix.Regularity

/-! ## MoonInner.Activate -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

variable {R : V → Prop} {M : Finset V}

theorem Frame.options (f : Frame E Q N P T x A B I J (never V) R)
    (mn : Minimal4 E Q N) (tri : NoTriple E Q N) (ne : y ≠ x)
    (go : Eligible E Q N P (insert x A) y) (ng : ¬ R y) :
    ∃ z ∈ A \ I, R z ∧ z ∉ path E N P x A := by
  have fy := f.next mn tri ne go ng
  obtain ⟨k,nk,gk⟩ := fy.pos.best.depart fy.pos.b fy.ring
  have fk := fy.next mn tri nk gk id
  obtain ⟨u,z,C,D,K,L,r⟩ := journey mn tri fk
  refine ⟨z,(f.pass ne go fy.ring).rest r.fromA,r.hit,fun h => ?_⟩
  have zy := (mem_erase.mp (mem_sdiff.mp r.fromA).1).1
  exact (mem_sdiff.mp r.fromA).2 (mem_union_right _ (mem_erase.mpr ⟨zy,(mem_erase.mp h).2⟩))

structure Active (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (x y : V) (A B I J : Finset V) : Prop where
  frame : Frame E Q N P T x A B I J (never V) (· = y)
  last : Last E Q N P T x y A B

theorem Route.active (s : Route E Q N P T x A B I J R u y C D K L)
    (mn : Minimal4 E Q N) (tri : NoTriple E Q N) (only : ∀ z, R z → z = y) :
    Active E Q N P T u y C D K L := by
  have f := s.frame
  refine ⟨{f with jw := f.jw.relax (fun z => Or.imp_right (only z))},
    f.pos,f.ring,s.ne,s.go,fun z go ne => ?_⟩
  by_cases m : R z
  · exact only z m
  obtain ⟨v,_,hv,n⟩ := f.options mn tri ne go m
  exact (n ((only v hv).symm ▸ mem_erase.mpr ⟨s.ne,mem_mark.mpr s.go.1⟩)).elim

theorem Route.stripe (s : Route E Q N P T x A B I J R u y C D K L)
    (l : Last E Q N P T u y C D) : Stripe E Q N P A (path E N P u C) := by
  have sub := s.frame.fresh
  exact {l.stripe with
    sub := sub.trans (s.left.rest.trans sdiff_subset)
    shut := s.left.shut.trans l.stripe.shut sdiff_subset sub}

theorem Route.immediate (s : Route E Q N P T x A B I J R u y C D K L)
    (xy : OAdj E x y) : u = x ∧ C = A ∧ D = B := by
  refine s.back.resolve_right fun h => ?_
  have ym := path_in (mem_erase.mpr ⟨s.ne,mem_mark.mpr s.go.1⟩ : y ∈ path E N P u C)
  have e := mem_inside.mpr ⟨xy.2,pair_subset_of_mem (s.frame.ia h) ym⟩
  exact disjoint_left.mp s.frame.dis (s.frame.ish _ e ⟨_,mem_insert_self _ _,h⟩
    (mem_insert_of_mem (mem_singleton_self _))) (mem_mark.mpr s.go.1)

def Exit (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P : Fin 2 ↪ V) (x : V) (M : Finset V) (h : V) : Prop :=
  h ≠ x ∧ ∃ C, Arrival E Q N P h C ∧ Clear Q N P h ∧ M ⊆ C ∧ Shut E C M ∧
    (Disjoint M (onPins N P) ∨ C ∩ onPins N P ⊆ M) ∧
    ∃ v ∈ M, Near E N P (insert h C) v

theorem openFrame (s : Pos E Q N P T x A B)
    (ia : I ⊆ A) (jb : J ⊆ B) (si : Shut E A I) (sj : Shut E B J)
    (pi : A ∩ onPins N P ⊆ I ∪ path E N P x A) (pj : B ∩ onPins N T ⊆ J)
    (wi : Wall E Q N P I J (never V)) (wj : Wall E Q N T J (I ∪ path E N P x A) (never V))
    (only : I = ∅ ∨ Disjoint (path E N P x A) (onPins N P))
    (cl : Clear Q N T x ∨ J = ∅) :
    Frame E Q N T P x B A J (I ∪ path E N P x A) (never V) (Exit E Q N P x (path E N P x A)) := by
  let M := path E N P x A
  have ma : M ⊆ A := path_in
  have sm : Shut E A M := path_closed s.tight s.best.miss
  obtain ⟨r,d⟩ := wj.ring s.swap.arrival cl jb sj pj
    (fun h => s.best.miss (union_subset ia ma h)) id
  refine ⟨s.swap,r,jb,union_subset ia ma,sj,si.union sm,pj,pi,wj,?_,d⟩
  rintro h C ar free sub sh p ⟨v,hv,hm⟩
  rcases mem_union.mp hv with i|m
  · have cut : C ∩ onPins N P ⊆ I := by
      have dis := only.resolve_left (fun eq => notMem_empty v (eq ▸ i))
      exact fun v hv => (mem_union.mp (p hv)).resolve_right
        (fun a => disjoint_left.mp dis a (mem_inter.mp hv).2)
    have ent := wi _ _ ar free (subset_union_left.trans sub)
      (si.inside sh subset_union_left (union_subset ia ma)) cut ⟨_,i,hm⟩
    exact Or.inl (mem_insert_of_mem (ent.resolve_right id))
  by_cases eq : h = x
  · exact Or.inl (mem_insert.mpr (Or.inl eq))
  exact Or.inr ⟨eq,C,ar,free,subset_union_right.trans sub,
    sm.inside sh subset_union_right (union_subset ia ma),
    only.symm.imp_right (fun e => by rwa [e,empty_union] at p),_,m,hm⟩

end Moon.InnerProof.Walk

end

/-! ## MoonEnd.LowEnd -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable [Fintype V]

theorem Last.wing (s : Last E Q N T P w r B A) (hi : i ∈ Q) (n : N i = {w,r})
    (ya : y ∈ A) (low : Low4 E Q N y) (wy : OAdj E w y) (ry : OAdj E r y)
    (ga : g ∈ A) (yg : OAdj E y g) (tall : Tall E Q N g) :
    ∃ b, Wing E Q N i y b g := by
  have rw' := s.adj
  have wk := s.pos.best.first
  have rm := s.go.1
  have rl := s.go.2.1
  have ym := hit_pair s.pos.swap.tight s.pos.swap.best.first (mem_insert_of_mem ya) wy
  obtain ⟨b,br,bw,bm,e⟩ := s.ring.other wk
    (mem_inside.mpr ⟨rw'.2,pair_subset_of_mem wk.1 rm.1⟩) s.ne
  have wb : OAdj E w b := ⟨bw.symm,(mem_inside.mp e).1⟩
  have bm' : b ∈ path E N T w B := mem_erase.mpr ⟨bw,mem_mark.mpr bm⟩
  have bh := (s.types bm).resolve_left (fun l =>
    br (s.only b ⟨bm,l,w,wk,s.pos.low,wb.symm⟩ bw))
  have yb := (s.pos.alt s.ring rm s.ne ya ym low ry.symm).2 b bm wb
  have sy := (s.pos.send rm rl).sendVia ya ry low
  have hit := hit_pair sy.tight sy.best.first
    (mem_insert_of_mem (mem_erase.mpr ⟨rw'.1,wk.1⟩)) wy.symm
  obtain ⟨_,link⟩ := s.ring.reclose rm sy.tight (s.pos.dis ya) sy.best.first wk rw'.1 hit
  obtain ⟨c,cw,cr,cm,z⟩ := s.ring.other rm
    (mem_inside.mpr ⟨rw'.symm.2,pair_subset_of_mem rm.1 wk.1⟩) rw'.1
  have rc : OAdj E r c := ⟨cr.symm,(mem_inside.mp z).1⟩
  have yc := link c cm rc
  have wg : w ≠ g := by rintro rfl; exact s.pos.swap.best.miss ga
  have rg : r ≠ g := fun a => s.pos.dis ga (a ▸ rm.1)
  have bg : b ≠ g := fun a => s.pos.dis ga (a ▸ bm.1)
  have cg : c ≠ g := fun a => s.pos.dis ga (a ▸ cm.1)
  have opts := (four_seen low rw'.1 wg bw.symm rg br.symm bg.symm wy.symm ry.symm yg yb).2 c yc
  have cb := ((opts.resolve_left cw).resolve_left cr).resolve_left cg
  have rb : OAdj E r b := cb ▸ rc
  refine ⟨b,⟨⟨hi,yb.1,⟨w,r,rw'.1,n,rw'⟩,?_⟩,low,bh,tall,bg,yb,yg⟩⟩
  intro v m
  rw [n] at m
  rcases mem_insert.mp m with rfl|t
  · exact ⟨s.pos.low.1,wy,wb⟩
  rw [mem_singleton.mp t]
  exact ⟨rl.1,ry,rb⟩
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Tip -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

structure Tip (E : Finset (Finset V)) (N : V → Finset V) (P : Fin 2 ↪ V)
    (U B : Finset V) (i : Fin 2) (w r y : V) : Prop where
  slots : N (P i) = {w,r}
  marked : Near E N P U w
  out : r ∈ B
  inner : Near E N P U y
  free : y ∉ onPins N P
  edge : OAdj E w y

def NoConsecutive (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (P : Fin 2 ↪ V)
    (U : Finset V) : Prop :=
  ∀ v u, Near E N P U v → Near E N P U u → v ∉ onPins N P → u ∉ onPins N P →
    Low4 E Q N v → Low4 E Q N u → OAdj E v u → False

end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Few -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {u v : V} {j' : Fin 2}

theorem Tip.pin (a : Tip E N P U B j' w r y) : w ∈ onPins N P :=
  onPins_iff.mpr ⟨j',by simp [a.slots]⟩

variable [Fintype V]
theorem Opening.sole (o : Opening E Q N P T U B) (eq : N (P j') = {w,r})
    (m : r ∈ B) (n : v ∈ U) (k : v ∈ N (P j')) : v = w := by
  rw [eq] at k
  exact (mem_insert.mp k).resolve_right (fun l => disjoint_left.mp o.dis n
    ((mem_singleton.mp l).symm ▸ m))

theorem Opening.few (o : Opening E Q N P T U B) : (markedPins E N P U).card ≤ 2 := by
  obtain ⟨w,_,r,m,n⟩ := o.pins 0
  obtain ⟨x,_,t,p,q⟩ := o.pins 1
  have sub : markedPins E N P U ⊆ {w,x} := by
    intro v h
    obtain ⟨l,k⟩ := mem_inter.mp h
    obtain ⟨j,s⟩ := onPins_iff.mp k
    have u := (mem_mark.mp l).1
    fin_cases j
    · exact mem_insert.mpr (.inl (o.sole n m u s))
    exact mem_insert_of_mem (mem_singleton.mpr (o.sole q p u s))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem Opening.tip (o : Opening E Q N P T U B) (i : Fin 2) :
    ∃ w r y, Tip E N P U B i w r y := by
  obtain ⟨w,wm,r,rb,s⟩ := o.pins i
  have m := mem_mark.mp wm
  have n : w ∈ N (P i) := by simp [s]
  obtain ⟨e,k,u,_⟩ := o.tight.one_pin_edge m (onPins_iff.mpr ⟨i,n⟩)
  obtain ⟨y,yw,rfl⟩ := o.tight.pairAt m o.few k u
  have t := mem_mark.mp (o.tight.closed k u m (mem_insert_of_mem (mem_singleton_self y)))
  have edge : OAdj E w y := ⟨yw.symm,(mem_inside.mp k).1⟩
  refine ⟨w,r,y,s,m,rb,t,?_,edge⟩
  intro p
  obtain ⟨j,l⟩ := onPins_iff.mp p
  rw [← o.tight.pin_pair m t edge n l] at l
  exact yw (o.sole s rb t.1 l)

theorem Opening.tips (o : Opening E Q N P T U B)
    (a : Tip E N P U B 0 w r y) (d : Tip E N P U B 1 x t z)
    (n : v ∈ U) (p : v ∈ onPins N P) : v = w ∨ v = x := by
  obtain ⟨j,l⟩ := onPins_iff.mp p
  fin_cases j
  · exact .inl (o.sole a.slots a.out n l)
  exact .inr (o.sole d.slots d.out n l)

theorem Tip.unique (a : Tip E N P U B j' w r y) (o : Opening E Q N P T U B)
    (m : v ∈ U) (e : OAdj E w v) : v = y := by
  obtain ⟨_,_,_,p⟩ := o.tight.one_pin_edge a.marked a.pin
  have l := p _ (mem_inside.mpr ⟨e.2,pair_subset_of_mem a.marked.1 m⟩) (mem_insert_self _ _)
  have k := p _ (mem_inside.mpr ⟨a.edge.2,pair_subset_of_mem a.marked.1 a.inner.1⟩) (mem_insert_self _ _)
  exact pair_right_inj (l.trans k.symm) e.1.symm

theorem Opening.type (o : Opening E Q N P T U B) (b : Four E Q N)
    (m : Near E N P U v) : Low4 E Q N v ∨ Tall E Q N v := by
  have c := (stateAt o.pair o.cover o.dis o.side (mem_mark.mpr m)).can
  have := lower b.wf b.rows b.fail c
  have := b.degree _ c
  by_cases k : deg E Q N v = 4
  · exact .inl ⟨c,k⟩
  exact .inr ⟨c,by omega⟩

theorem Opening.single (o : Opening E Q N P T U B) (b : Four E Q N)
    (a : Tip E N P U B 0 w r y) (d : Tip E N P U B 1 x t z)
    (hy : Tall E Q N y) (_hz : Tall E Q N z)
    (no : ∀ j, Near E N P U j → j ∉ onPins N P → Low4 E Q N j → False) : y = z := by
  have n := o.tight.eq y a.inner
  rw [rank,pin,ite_eq_right a.free,Nat.add_zero] at n
  obtain ⟨e,u,k⟩ := exists_mem_notMem_of_card_lt_card
    (show ({({w,y} : Finset V)} : Finset (Finset V)).card <
      ((inside E U).filter fun e => y ∈ e).card by rw [card_singleton]; exact n.ge)
  obtain ⟨p,q⟩ := mem_filter.mp u
  obtain ⟨v,vy,l⟩ := o.tight.pairAt a.inner o.few p q
  subst e
  have edge : OAdj E y v := ⟨vy.symm,(mem_inside.mp p).1⟩
  have m := mem_mark.mp (o.tight.closed p q a.inner (mem_insert_of_mem (mem_singleton_self v)))
  have low := (o.type b m).resolve_right (fun h => b.indep _ _ hy.1 h.1 hy.2 h.2 edge)
  have vp : v ∈ onPins N P := by_contra fun t => no _ m t low
  rcases o.tips a d m.1 vp with e|e
  · exact (k (mem_singleton.mpr (by rw [e,pair_comm]))).elim
  exact d.unique o a.inner.1 (e ▸ edge.symm)
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Line -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable [Fintype V]

theorem Opening.same (o : Opening E Q N P T U B) (b : Four E Q N)
    (a : Tip E N P U B 0 w r y) (d : Tip E N P U B 1 x t z)
    (n : NoConsecutive E Q N P U) : (Low4 E Q N y ↔ Low4 E Q N z) := by
  classical
  by_contra bad
  let J := mark E N P U
  have wx : w ≠ x := by
    intro eq
    have h := b.rows.sep _ (o.pair.fst 0) _ (o.pair.fst 1) w
      (by simp [a.slots]) (by simp [d.slots,eq])
    exact absurd (P.injective h) (by decide)
  let val := fun v => if v = w then 1 else if v = x then 0 else
    if Low4 E Q N v ↔ Low4 E Q N y then 0 else 1
  have vw : val w = 1 := by simp [val]
  have vx : val x = 0 := by simp [val,wx.symm]
  have other (v) (p : v ∉ onPins N P) :
      val v = if Low4 E Q N v ↔ Low4 E Q N y then 0 else 1 := by
    have k := a.pin
    have l := d.pin
    simp [val,show v ≠ w by grind,show v ≠ x by grind]
  have vy : val y = 0 := by simp [other y a.free]
  have vz : val z = 1 := by
    rw [other z d.free,ite_eq_right (fun t => bad t.symm)]
  have diff (u v) (m : Near E N P U u) (l : Near E N P U v) (e : OAdj E u v) :
      val u ≠ val v := by
    by_cases p : u ∈ onPins N P
    · rcases o.tips a d m.1 p with rfl|rfl
      · rw [a.unique o l.1 e,vw,vy]; decide
      rw [d.unique o l.1 e,vx,vz]; decide
    by_cases q : v ∈ onPins N P
    · rcases o.tips a d l.1 q with rfl|rfl
      · rw [a.unique o m.1 e.symm,vw,vy]; decide
      rw [d.unique o m.1 e.symm,vx,vz]; decide
    have both := n _ _ m l p q
    have one : Low4 E Q N u ∨ Low4 E Q N v := by
      rcases o.type b m with r|r
      · exact .inl r
      exact .inr ((o.type b l).resolve_right fun s => b.indep u v r.1 s.1 r.2 s.2 e)
    rw [other _ p,other _ q]
    split_ifs <;> grind
  obtain ⟨c,l,k,_⟩ := o.tones
  let f := fun v => if v ∈ J then val v else c v
  have eq (v) (m : v ∈ J) : f v = val v := ite_eq_left m
  apply o.tight.fail
  refine ⟨f,?_,?_,?_⟩
  · intro v
    have := l v
    unfold f val
    split_ifs <;> omega
  · intro e h
    by_cases m : Disjoint e J
    · obtain ⟨u,p,v,q,r⟩ := k _ h
      exact ⟨u,p,v,q,by simp [f,disjoint_left.mp m p,disjoint_left.mp m q,r]⟩
    obtain ⟨u,p,q⟩ := not_disjoint_iff.mp m
    obtain ⟨v,ne,rfl⟩ := o.tight.pairAt (mem_mark.mp q) o.few h p
    have z : v ∈ J := o.tight.closed h p (mem_mark.mp q) (by simp)
    exact ⟨u,by simp,v,by simp,by rw [eq _ q,eq _ z]; exact diff _ _ (mem_mark.mp q) (mem_mark.mp z) ⟨ne.symm,(mem_inside.mp h).1⟩⟩
  intro j v m p
  fin_cases j
  · rw [o.sole a.slots a.out m p,eq _ (mem_mark.mpr a.marked),vw]; decide
  rw [o.sole d.slots d.out m p,eq _ (mem_mark.mpr d.marked),vx]; decide
end Moon.InnerProof.Walk

end

/-! ## MoonInner.Board -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

structure Board (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (U B : Finset V) : Prop where
  mn : Minimal4 E Q N
  tri : NoTriple E Q N
  start : Opening E Q N P T U B
  best : ∀ v, Near E N P U v → Best E Q N P T v (U.erase v) B

structure Landing (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (U B : Finset V) (w r d : V) (C D : Finset V) : Prop where
  last : Last E Q N T P d r C D
  stripe : Stripe E Q N T B (path E N T d C)
  keep : (mark E N P U).erase w ⊆ D
  left : ∀ v ∈ B, Tall E Q N v ∨ v ∈ onPins N P → v ∈ C
  right : ∀ v ∈ U.erase w, Tall E Q N v ∨ v ∈ onPins N T → v ∈ D
  back : (d = w ∧ C = B ∧ D = U.erase w) ∨ (w ∈ C ∧ d ∉ onPins N P)
  tame : ∀ v ∈ path E N T d C, Tall E Q N v → ∀ u ∈ path E N T d C, Tall E Q N u →
    v ≠ u → ∀ f ∈ E, v ∈ f → (∃ a ∈ f, a ∈ C ∧ a ≠ v ∧ Tall E Q N a) → (∃ b ∈ f, b ∈ D ∧ Tall E Q N b) → False

structure Moves (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) : Prop where
  no : ∀ {U B}, Board E Q N P T U B → NoConsecutive E Q N P U
  tip : ∀ {U B}, Board E Q N P T U B → ∀ {i w r y}, Tip E N P U B i w r y →
    OAdj E r y ∧ ∃ d C D, Landing E Q N P T U B w r d C D
  mid : ∀ {U B}, Board E Q N P T U B → ∀ {j a b}, Near E N P U j → Low4 E Q N j →
    Near E N P U a → Near E N P U b → a ≠ b → Tall E Q N a → Tall E Q N b →
    OAdj E j a → OAdj E j b → j ∉ onPins N P →
    ∃ r d C D, Landing E Q N P T U B j r d C D ∧ r ∉ Q.biUnion N ∧
      OAdj E r a ∧ OAdj E r b ∧ ∀ v, Near E N P U v → v ≠ j → OAdj E r v → OAdj E j v

end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Pool -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {K L D F : Finset V}

theorem Stripe.union (s : Stripe E Q N T B K) (t : Stripe E Q N T B L) :
    Stripe E Q N T B (K ∪ L) := by
  refine ⟨union_subset s.sub t.sub,s.shut.union t.shut,disjoint_union_left.mpr ⟨s.free,t.free⟩,?_,?_⟩
  · intro v m; exact (mem_union.mp m).elim (s.typeOf v) (t.typeOf v)
  intro e m
  obtain ⟨u,d⟩ := mem_inside.mp m
  have a : e ∈ inside E B := mem_inside.mpr ⟨u,d.trans (union_subset s.sub t.sub)⟩
  by_cases sub : e ⊆ K
  · exact s.alt _ (mem_inside.mpr ⟨u,sub⟩)
  obtain ⟨v,b,n⟩ := not_subset.mp sub
  exact t.alt _ (mem_inside.mpr ⟨u,t.shut _ a ⟨v,b,(mem_union.mp (d b)).resolve_left n⟩⟩)

def pool (E : Finset (Finset V)) (h : V) (B : Finset V) :=
  E.filter fun e => h ∈ e ∧ ∃ x ∈ e, x ∈ B

theorem Tall.no_pin (f : Four E Q N) (t : Tall E Q N h) (q : ∀ a, P a ∈ Q) :
    h ∉ onPins N P := by
  intro m
  obtain ⟨a,z⟩ := onPins_iff.mp m
  exact t.free f (mem_biUnion.mpr ⟨_,q a,z⟩)

variable [Fintype V]
theorem State.minDegree (s : State E Q N P T h A B) (f : Four E Q N) (t : Tall E Q N h) :
    2 ≤ hdeg (inside E (insert h A)) h := by
  have k := s.min f s.first
  rwa [rank,pin,ite_eq_right (t.no_pin f s.pair.fst),Nat.add_zero] at k

theorem State.poolSmall (s : State E Q N P T h A B) (f : Four E Q N) (t : Tall E Q N h) :
    (pool E h B).card ≤ 3 := by
  let J := (inside E (insert h A)).filter fun e => h ∈ e
  have dis : Disjoint J (pool E h B) := by
    rw [disjoint_left]
    intro e m l
    obtain ⟨_,_,x,xe,xb⟩ := mem_filter.mp l
    have d := (mem_inside.mp (mem_filter.mp m).1).2 xe
    exact disjoint_left.mp (disjoint_insert_left.mpr ⟨s.swap.miss,s.sep⟩) d xb
  have sub : J ∪ pool E h B ⊆ E.filter fun e => h ∈ e := by
    intro e m
    rcases mem_union.mp m with w|w
    · exact mem_filter.mpr ⟨(mem_inside.mp (mem_filter.mp w).1).1,(mem_filter.mp w).2⟩
    exact mem_filter.mpr ⟨(mem_filter.mp w).1,(mem_filter.mp w).2.1⟩
  have a : 2 ≤ J.card := s.minDegree f t
  have b := (card_le_card sub).trans ((base_le _ _ _ _).trans t.2.le)
  rw [card_union_of_disjoint dis] at b
  omega

theorem State.inPool (_s : State E Q N P T h A B) (f : Four E Q N)
    (m : D ∈ inside E (insert h B)) (k : h ∈ D) : D ∈ pool E h B := by
  obtain ⟨a,u⟩ := mem_inside.mp m
  obtain ⟨x,l,ne⟩ := exists_mem_ne (f.wf D a) h
  exact mem_filter.mpr ⟨a,k,x,l,(mem_insert.mp (u l)).resolve_left ne⟩

theorem no_two_mixed (b : Four E Q N) (s : State E Q N P T h A B) (hi : Tall E Q N h)
    {f : Finset V} (fe : f ∈ E) (hf : h ∈ f) (fa : ∃ a ∈ f, a ∈ A) (fb : ∃ a ∈ f, a ∈ B)
    {g : Finset V} (ge : g ∈ E) (hg : h ∈ g) (ga : ∃ a ∈ g, a ∈ A) (gb : ∃ a ∈ g, a ∈ B) :
    f = g := by
  let I := (inside E (insert h B)).filter fun e => h ∈ e
  have k : 2 ≤ I.card := s.swap.minDegree b hi
  have l : I ⊆ pool E h B := fun _ m => s.inPool b (mem_filter.mp m).1 (mem_filter.mp m).2
  have a := card_sdiff_of_subset l
  have z := s.poolSmall b hi
  have m (e) (t : e ∈ E) (w : h ∈ e) (x : ∃ a ∈ e, a ∈ A) (y : ∃ a ∈ e, a ∈ B) :
      e ∈ pool E h B \ I := by
    obtain ⟨v,d,p⟩ := x
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨t,w,y⟩,fun n => ?_⟩
    have u := (mem_inside.mp (mem_filter.mp n).1).2 d
    exact disjoint_left.mp (disjoint_insert_left.mpr ⟨s.miss,s.sep.symm⟩) u p
  exact card_le_one.mp (by omega : (pool E h B \ I).card ≤ 1)
    _ (m _ fe hf fa fb) _ (m _ ge hg ga gb)
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Flip -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {K L D F : Finset V}
variable [Fintype V]

theorem Stripe.block (sk : Stripe E Q N T B K) (b : Four E Q N)
    (s : State E Q N P T h A B) (hi : Tall E Q N h) {c : V → ℕ}
    (bd : ∀ x, c x < 2) (co : Proper (inside E B) c)
    (fit : ∀ i, ∀ v ∈ B, v ∈ N (T i) → c v ≠ i.val)
    (a : ℕ) (lt : a < 2) :
    ∃ e ∈ pool E h B, e ⊆ insert h B ∧
      ∀ x ∈ e.erase h, (x ∈ K ∧ Tall E Q N x) ∨ (x ∉ K ∧ c x = a) := by
  classical
  let d := fun v => if v = h then a else if v ∈ K then
    if Tall E Q N v then a else 1 - a else c v
  have dh : d h = a := by simp [d]
  have off (x) (u : x ∈ B) (n : x ∉ K) : d x = c x := by
    have ne : x ≠ h := by rintro rfl; exact s.swap.miss u
    simp [d,ne,n]
  have same (x) (m : x ∈ K) : d x = a ↔ Tall E Q N x := by
    have ne : x ≠ h := fun e => s.swap.miss (e ▸ sk.sub m)
    simp only [d,ite_eq_right ne,ite_eq_left m]; by_cases v : Tall E Q N x <;> simp [v]; omega
  by_contra no
  apply s.swap.fail b
  refine ⟨d,fun v => ?_,?_,?_⟩
  · have := bd v; unfold d; split_ifs <;> omega
  · intro e m
    obtain ⟨k,l⟩ := mem_inside.mp m
    by_cases he : h ∈ e
    · by_contra fail
      refine no ⟨e,s.inPool b m he,l,?_⟩
      intro x t
      obtain ⟨n,z⟩ := mem_erase.mp t
      have eq : d x = a := by_contra fun u => fail ⟨x,z,h,he,by rwa [dh]⟩
      by_cases y : x ∈ K
      · exact .inl ⟨y,(same _ y).mp eq⟩
      exact .inr ⟨y,(off _ ((mem_insert.mp (l z)).resolve_left n) y).symm.trans eq⟩
    have sub : e ⊆ B := fun x t => (mem_insert.mp (l t)).resolve_left (by grind)
    have em := mem_inside.mpr ⟨k,sub⟩
    by_cases p : ∃ v ∈ e, v ∈ K
    · have u := sk.shut _ em p
      obtain ⟨x,hx,y,hy,z,v⟩ := sk.alt _ (mem_inside.mpr ⟨k,u⟩)
      refine ⟨x,hx,y,hy,fun eq => ?_⟩
      have g := (same _ (u hx)).mp (eq.trans ((same _ (u hy)).mpr v))
      have := z.2; have := g.2; omega
    obtain ⟨x,hx,y,hy,ne⟩ := co e em
    exact ⟨x,hx,y,hy,by rw [off _ (sub hx) (fun t => p ⟨x,hx,t⟩),
      off _ (sub hy) (fun t => p ⟨y,hy,t⟩)]; exact ne⟩
  intro i x m w
  have p : x ∈ onPins N T := onPins_iff.mpr ⟨i,w⟩
  have u := (mem_insert.mp m).resolve_left (fun e => hi.no_pin b s.pair.snd (e ▸ p))
  rw [off _ u (disjoint_right.mp sk.free p)]
  exact fit _ _ u w

def Dead (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (h : V) (B K e : Finset V) : Prop :=
  e ∈ pool E h B ∧ (¬ e ⊆ insert h B ∨ ∃ x ∈ e.erase h, x ∈ K ∧ Low4 E Q N x)

theorem Stripe.hits (sk : Stripe E Q N T B K) (b : Four E Q N)
    (s : State E Q N P T h A B) (hi : Tall E Q N h)
    (d : Dead E Q N h B K D) (g : Dead E Q N h B K F) (ne : D ≠ F) :
    HitsHigh E Q N h K := by
  have sub : ({D,F} : Finset (Finset V)) ⊆ pool E h B :=
    insert_subset d.1 (singleton_subset_iff.mpr g.1)
  have one : (pool E h B \ {D,F}).card ≤ 1 := by
    rw [card_sdiff_of_subset sub,card_pair ne]
    have := s.poolSmall b hi; omega
  obtain ⟨c,l,r,p⟩ := s.snd
  have all (a : ℕ) (ha : a < 2) :
      ∃ e ∈ pool E h B \ {D,F}, ∀ x ∈ e.erase h, (x ∈ K ∧ Tall E Q N x) ∨ (x ∉ K ∧ c x = a) := by
    obtain ⟨e,m,u,t⟩ := sk.block b s hi l r p a ha
    have n : ¬ Dead E Q N h B K e := by
      intro h
      obtain ⟨x,l,v,k⟩ := h.2.resolve_left (not_not.mpr u)
      have := ((t x l).resolve_right (fun q => q.1 v)).2.2
      have := k.2; omega
    exact ⟨e,mem_sdiff.mpr ⟨m,by simp; grind⟩,t⟩
  obtain ⟨e,m,v⟩ := all 0 (by decide)
  obtain ⟨z,n,w⟩ := all 1 (by decide)
  obtain rfl := card_le_one.mp one e m z n
  have t (x) (l : x ∈ e.erase h) : x ∈ K ∧ Tall E Q N x := by
    have := v _ l
    have := w _ l
    grind
  obtain ⟨k,y,j⟩ := mem_filter.mp (mem_sdiff.mp m).1
  refine ⟨e,k,y,?_,t⟩
  by_contra! a
  have eq : (e.erase h).card = 1 := by
    have := b.wf e k; have := card_erase_add_one y; omega
  obtain ⟨x,n⟩ := card_eq_one.mp eq
  have u : x ∈ e.erase h := by simp [n]
  have v := (t x u).2
  have z := insert_erase y
  rw [n] at z
  exact b.indep h x hi.1 v.1 hi.2 v.2 ⟨(mem_erase.mp u).1.symm,z.symm ▸ k⟩

omit [Fintype V] in
theorem Stripe.dead (sk : Stripe E Q N T B K) (lk : Low4 E Q N k) (km : k ∈ K)
    (hk : OAdj E h k) : Dead E Q N h B K {h,k} :=
  ⟨mem_filter.mpr ⟨hk.2,by simp,k,by simp,sk.sub km⟩,.inr ⟨k,by simp [hk.1.symm],km,lk⟩⟩

theorem one_flip (b : Four E Q N) (s : State E Q N P T h A B)
    (hi : Tall E Q N h) (sk : Stripe E Q N T B K) (lk : Low4 E Q N k) (km : k ∈ K)
    (hk : OAdj E h k) {f : Finset V} (fe : f ∈ E) (hf : h ∈ f)
    (fa : ∃ a ∈ f, a ∈ A) (fb : ∃ a ∈ f, a ∈ B) : HitsHigh E Q N h K := by
  obtain ⟨x,m,n⟩ := fa
  have no : ¬ f ⊆ insert h B := fun t => disjoint_left.mp
    (disjoint_insert_left.mpr ⟨s.miss,s.sep.symm⟩) (t m) n
  apply sk.hits b s hi (sk.dead lk km hk) ⟨mem_filter.mpr ⟨fe,hf,fb⟩,.inl no⟩
  intro e
  apply no
  rw [← e]
  exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem (sk.sub km)))

theorem two_flip (b : Four E Q N) (s : State E Q N P T h A B)
    (hi : Tall E Q N h) (sk : Stripe E Q N T B K) (lk : Low4 E Q N k) (km : k ∈ K)
    (hk : OAdj E h k) (sl : Stripe E Q N T B L) (ll : Low4 E Q N l) (lm : l ∈ L)
    (hl : OAdj E h l) (ne : k ≠ l) : HitsHigh E Q N h (K ∪ L) := by
  have a := sk.union sl
  exact a.hits b s hi (a.dead lk (mem_union_left _ km) hk)
    (a.dead ll (mem_union_right _ lm) hl) (fun m => ne (pair_right_inj m hk.1.symm))
end Moon.InnerProof.Walk

end

/-! ## MoonInner.Nested -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

variable {M : Finset V}

def Common (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (x a b : V) : Prop :=
  Low4 E Q N x ∧ x ∉ Q.biUnion N ∧ OAdj E x a ∧ OAdj E x b

omit [Fintype V] in
theorem uniqueCommon (f : Four E Q N) (tri : NoTriple E Q N) (ab : a ≠ b)
    (ha : Tall E Q N a) (hb : Tall E Q N b)
    (p : Common E Q N x a b) (q : Common E Q N y a b) (r : Common E Q N z a b)
    (yx : y ≠ x) (zx : z ≠ x) : y = z := by
  by_contra no
  apply tri x y z a b yx.symm zx.symm no ab (f.indep _ _ ha.1 hb.1 ha.2 hb.2)
  intro v hv
  have h : Common E Q N v a b := by
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  exact ⟨h.1,h.2.1,h.2.2.1.symm,h.2.2.2.symm⟩

omit [Fintype V] in
theorem ringReturn (r : Ring E Q N P U) (m : Near E N P U x)
    (ma : Near E N P U a) (mb : Near E N P U b) (xa : OAdj E x a) (xb : OAdj E x b)
    (e : Exit E Q N P x ((mark E N P U).erase x) h) : Common E Q N h a b := by
  obtain ⟨_,C,ar,cl,sub,sh,_,hit⟩ := e
  have eq : (mark E N P U).erase x = path E N P x (U.erase x) := by rw [path,insert_erase m.1]
  rw [eq] at sub sh hit
  have w : Waiting E Q N P x (U.erase x) C := ⟨(r.waitAt m).ring,(r.waitAt m).root,sub,sh⟩
  have hr := (w.close ar.tight ar.miss ar.first hit).1
  exact ⟨ar.low,fun p => disjoint_left.mp hr.empty (mem_mark.mpr ar.first) (cl p),
    w.reconnect ar.tight ar.miss ar.first hit (r.next m ma xa.1.symm)
      (by rw [insert_erase m.1]; exact mem_inside.mpr ⟨xa.2,pair_subset_of_mem m.1 ma.1⟩),
    w.reconnect ar.tight ar.miss ar.first hit (r.next m mb xb.1.symm)
      (by rw [insert_erase m.1]; exact mem_inside.mpr ⟨xb.2,pair_subset_of_mem m.1 mb.1⟩)⟩

theorem Active.enter (s : Active E Q N P T x y A B I J)
    (jx : j ≠ x) (jy : j ≠ y) (mj : Near E N P (insert x A) j) (lj : Low4 E Q N j) :
    Frame E Q N T P j B ((insert x A).erase j) J (I ∪ trail E N P x A j)
      (never V) (Exit E Q N P j (trail E N P x A j)) := by
  have f := s.frame
  have r := f.ring
  have p := (f.pos.send mj lj).swap
  have sub : I ⊆ (insert x A).erase j := fun v hv => mem_erase.mpr ⟨fun eq =>
    disjoint_left.mp f.dis hv (eq.symm ▸ mem_mark.mpr mj),mem_insert_of_mem (f.ia hv)⟩
  have si := (f.ish.extend f.pos.tight f.pos.best.first f.dis).restrict sub (erase_subset _ _)
  rw [trail_eq mj]
  refine openFrame p sub f.jb si f.jsh ?_ f.jp f.iw ?_ (Or.inr ?_) (Or.inl ?_)
  · intro v hv
    obtain ⟨m,pin⟩ := mem_inter.mp hv
    have va := (mem_insert.mp (mem_erase.mp m).2).resolve_left fun e =>
      disjoint_left.mp r.empty (mem_mark.mpr f.pos.best.first) (e ▸ pin)
    exact mem_union_left _ (f.ip (mem_inter.mpr ⟨va,pin⟩))
  · rw [← trail_eq mj]
    refine f.jw.relax (fun v hv => Or.inl ?_)
    rcases hv with m|e
    · rcases mem_insert.mp m with rfl|h
      · exact mem_union_right _ (mem_erase.mpr ⟨jx.symm,mem_mark.mpr f.pos.best.first⟩)
      exact mem_union_left _ h
    subst v
    exact mem_union_right _ (mem_erase.mpr ⟨jy.symm,mem_mark.mpr s.last.go.1⟩)
  · rw [← trail_eq mj]
    exact r.empty.mono_left (erase_subset _ _)
  exact fun h => (p.best.hole_pin p.b h).resolve_left (disjoint_left.mp r.empty (mem_mark.mpr mj))

omit [Fintype V] in
theorem tall_ne_low (hi : Tall E Q N a) (lo : Low4 E Q N j) : a ≠ j := by
  rintro rfl
  have := hi.2
  have := lo.2
  omega

theorem Active.descend (s : Active E Q N P T x y A B I J)
    (mn : Minimal4 E Q N) (tri : NoTriple E Q N)
    (jx : j ≠ x) (jy : j ≠ y) (ab : a ≠ b)
    (mj : Near E N P (insert x A) j) (ma : Near E N P (insert x A) a)
    (mb : Near E N P (insert x A) b) (lj : Low4 E Q N j)
    (ha : Tall E Q N a) (hb : Tall E Q N b)
    (ja : OAdj E j a) (jb : OAdj E j b) :
    ∃ d r C D K L, Active E Q N T P d r C D K L ∧
      I.card + J.card < K.card + L.card ∧ Stripe E Q N T B (path E N T d C) ∧
      OAdj E r a ∧ a ∈ D ∧ ∀ v ∈ B, Tall E Q N v → v ∈ C := by
  have st := s.enter jx jy mj lj
  obtain ⟨d,r,C,D,K,L,u⟩ := journey mn tri st
  have common (h) (e : Exit E Q N P j (trail E N P x A j) h) : Common E Q N h a b :=
    ringReturn s.last.ring mj ma mb ja jb e
  have clear : j ∉ Q.biUnion N := fun p => (st.pos.best.hole_pin mn.1 p).elim
    (disjoint_left.mp st.ring.empty (mem_mark.mpr st.pos.best.first))
    (disjoint_left.mp s.last.ring.empty (mem_mark.mpr mj))
  have ca := common r u.hit
  have active := u.active mn tri (fun z hz => uniqueCommon mn.1 tri ab ha hb
    ⟨lj,clear,ja,jb⟩ ca (common _ hz) u.hit.1 hz.1 |>.symm)
  have inc : I ⊂ I ∪ trail E N P x A j := (ssubset_iff_of_subset subset_union_left).mpr
    ⟨x,mem_union_right _ (mem_erase.mpr ⟨jx.symm,mem_mark.mpr s.last.pos.best.first⟩),
      fun h => s.last.pos.best.miss (s.frame.ia h)⟩
  exact ⟨d,r,C,D,K,L,active,by
      have := lt_of_lt_of_le (card_lt_card inc) (card_le_card u.right.more)
      have := card_le_card u.left.more
      omega,
    u.stripe active.last,ca.2.2.1,
    u.right.fixed _ (mem_erase.mpr ⟨ja.1.symm,ma.1⟩) (Or.inl ha),
    fun v m hv => u.left.fixed v m (Or.inl hv)⟩

def Stressed (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (I J : Finset V) : Prop :=
  ∃ P T x y A B v u, Active E Q N P T x y A B I J ∧
    v ∈ path E N P x A ∧ Tall E Q N v ∧ u ∈ path E N P x A ∧ Tall E Q N u ∧
    v ≠ u ∧ ∃ f ∈ E, v ∈ f ∧ (∃ a ∈ f, a ∈ A ∧ a ≠ v ∧ Tall E Q N a) ∧
      ∃ b ∈ f, b ∈ B ∧ Tall E Q N b

theorem Stressed.grow (s : Stressed E Q N I J) (mn : Minimal4 E Q N) (tri : NoTriple E Q N) :
    ∃ K L, Stressed E Q N K L ∧ I.card + J.card < K.card + L.card := by
  obtain ⟨P,T,x,y,A,B,v,u,act,vm,hv,um,hu,ne,f,fe,vf,⟨a,af,am,av,ha⟩,b,bf,bm,hb⟩ := s
  obtain ⟨j,w,jx,jy,vw,mj,mw,lj,hw,jv,jw⟩ := act.last.long vm hv um hu ne
  have mv := mem_mark.mp (mem_erase.mp vm).2
  obtain ⟨d,r,C,D,K,L,act',lt,sk,rv,vd,stay⟩ :=
    act.descend mn tri jx jy vw mj mv mw lj hv hw jv jw
  have st := act.last.pos.best.toState.move mv
  obtain ⟨g,ge,vg,sz,high⟩ := one_flip mn.1 st hv sk act'.last.go.2.1 act'.last.ym rv.symm
    fe vf ⟨a,af,mem_erase.mpr ⟨av,mem_insert_of_mem am⟩⟩ ⟨b,bf,bm⟩
  obtain ⟨p,pm,q,qm,pq⟩ := one_lt_card.mp sz
  obtain ⟨mp,hp⟩ := high _ pm
  obtain ⟨mq,hq⟩ := high _ qm
  exact ⟨K,L,⟨T,P,d,r,C,D,p,q,act',mp,hp,mq,hq,pq,g,ge,(mem_erase.mp pm).2,
    ⟨q,(mem_erase.mp qm).2,stay _ (sk.sub mq) hq,pq.symm,hq⟩,v,vg,vd,hv⟩,lt⟩

theorem no_stress (mn : Minimal4 E Q N) (tri : NoTriple E Q N) (s : Stressed E Q N I J) : False := by
  suffices ∀ n : ℕ, ∀ {I J : Finset V}, Fintype.card V * 2 < n + (I.card + J.card) →
      Stressed E Q N I J → False from this (Fintype.card V * 2 + 1) (by omega) s
  intro n
  induction n with
  | zero =>
    intro I J h
    have := card_le_univ I
    have := card_le_univ J
    omega
  | succ n ih =>
    intro I J h s
    obtain ⟨K,L,t,lt⟩ := s.grow mn tri
    exact ih (by omega) t

end Moon.InnerProof.Walk

end

/-! ## MoonEnd.InnerPath -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {K L D F M Z : Finset V} {u v d : V}
variable [Fintype V]

theorem Opening.innerPair (o : Opening E Q N P T U B) (m : Near E N P U h) (n : h ∉ onPins N P) :
    ∃ a b, a ≠ b ∧ Near E N P U a ∧ Near E N P U b ∧ OAdj E h a ∧ OAdj E h b ∧
      ∀ v, Near E N P U v → OAdj E h v → v = a ∨ v = b := by
  have t := o.tight.eq _ m
  rw [rank,pin,ite_eq_right n,Nat.add_zero] at t
  obtain ⟨e,f,ne,eq⟩ := card_eq_two.mp t
  have get (z) (s : z = e ∨ z = f) : ∃ a, Near E N P U a ∧ OAdj E h a ∧ z = {h,a} := by
    have k : z ∈ (inside E U).filter fun w => h ∈ w := by rw [eq]; simpa using s
    obtain ⟨l,r⟩ := mem_filter.mp k
    obtain ⟨a,n,rfl⟩ := o.tight.pairAt m o.few l r
    exact ⟨a,mem_mark.mp (o.tight.closed l r m (by simp)),⟨n.symm,(mem_inside.mp l).1⟩,rfl⟩
  obtain ⟨a,l,g,rfl⟩ := get e (.inl rfl)
  obtain ⟨b,k,p,rfl⟩ := get f (.inr rfl)
  refine ⟨a,b,by grind,l,k,g,p,?_⟩
  intro v u w
  have r : ({h,v} : Finset V) ∈ (inside E U).filter fun e => h ∈ e :=
    mem_filter.mpr ⟨mem_inside.mpr ⟨w.2,pair_subset_of_mem m.1 u.1⟩,mem_insert_self _ _⟩
  rw [eq,mem_insert,mem_singleton] at r
  exact r.imp (fun e => pair_right_inj e w.1.symm) (fun e => pair_right_inj e w.1.symm)

theorem Board.around (s : Board E Q N P T U B) (m : Near E N P U h) (t : Tall E Q N h) :
    ∃ a b, a ≠ b ∧ Near E N P U a ∧ Near E N P U b ∧ OAdj E h a ∧ OAdj E h b ∧
      Low4 E Q N a ∧ Low4 E Q N b := by
  obtain ⟨a,b,n,l,k,u,v,_⟩ := s.start.innerPair m (t.no_pin s.mn.1 s.start.pair.fst)
  have low (x) (m : Near E N P U x) (a : OAdj E h x) :=
    (s.start.type s.mn.1 m).resolve_right fun p => s.mn.1.indep _ _ t.1 p.1 t.2 p.2 a
  exact ⟨a,b,n,l,k,u,v,low _ l u,low _ k v⟩

def Interior (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (P : Fin 2 ↪ V)
    (U : Finset V) (j : V) := Near E N P U j ∧ Low4 E Q N j ∧ j ∉ onPins N P ∧
    ∀ x, Near E N P U x → OAdj E j x → Tall E Q N x

theorem Moves.interior (m : Moves E Q N P T) (s : Board E Q N P T U B)
    (a : Tip E N P U B 0 w r y) (d : Tip E N P U B 1 x t z)
    (l : Near E N P U j) (p : Low4 E Q N j) (f : j ∉ onPins N P)
    (jy : j ≠ y) (jz : j ≠ z) : Interior E Q N P U j := by
  refine ⟨l,p,f,?_⟩
  intro v h e
  refine (s.start.type s.mn.1 h).resolve_left fun low => ?_
  by_cases vp : v ∈ onPins N P
  · rcases s.start.tips a d h.1 vp with eq|eq
    · subst v; exact jy (a.unique s.start l.1 e.symm)
    subst v; exact jz (d.unique s.start l.1 e.symm)
  exact m.no s _ _ l h f vp p low e

theorem Interior.next (u : Interior E Q N P U j) (s : Board E Q N P T U B)
    (_m : Near E N P U h) (_e : OAdj E j h) :
    ∃ v, Near E N P U v ∧ v ≠ h ∧ Tall E Q N v ∧ OAdj E j v := by
  obtain ⟨a,b,n,l,k,x,y,_⟩ := s.start.innerPair u.1 u.2.2.1
  by_cases ah : a = h
  · exact ⟨b,k,by grind,u.2.2.2 _ k y,y⟩
  exact ⟨a,l,ah,u.2.2.2 _ l x,x⟩
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Replacements -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {K L D F M Z : Finset V} {u v d : V}
variable [Fintype V]

structure Substitute (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V)
    (P T : Fin 2 ↪ V) (U B : Finset V) (j r d : V) (C D : Finset V) : Prop where
  move : Landing E Q N P T U B j r d C D
  mid : Interior E Q N P U j
  free : r ∉ Q.biUnion N
  same : ∀ v, Near E N P U v → OAdj E j v → OAdj E r v
  only : ∀ v, Near E N P U v → v ≠ j → OAdj E r v → OAdj E j v

theorem Landing.low (s : Landing E Q N P T U B j r d C D) : Low4 E Q N r := s.last.go.2.1
theorem Landing.out (s : Landing E Q N P T U B j r d C D) : r ∈ B :=
  s.stripe.sub s.last.ym

theorem Moves.substitute (m : Moves E Q N P T) (s : Board E Q N P T U B)
    (u : Interior E Q N P U j) :
    ∃ r d C D, Substitute E Q N P T U B j r d C D := by
  obtain ⟨a,b,n,l,k,x,y,only⟩ := s.start.innerPair u.1 u.2.2.1
  obtain ⟨r,d,C,D,L,p,q,t,o⟩ := m.mid s u.1 u.2.1 l k n (u.2.2.2 _ l x) (u.2.2.2 _ k y)
    x y u.2.2.1
  refine ⟨r,d,C,D,L,u,p,?_,o⟩
  intro v z w
  rcases only _ z w with rfl|rfl <;> assumption

theorem Substitute.distinct {e : V} (p : Substitute E Q N P T U B j r d C D)
    (q : Substitute E Q N P T U B k t e K L) (s : Board E Q N P T U B)
    (ne : j ≠ k) : r ≠ t := by
  rintro rfl
  have a := p.mid
  have b := q.mid
  obtain ⟨x,y,n,l,m,f,g,_⟩ := s.start.innerPair a.1 a.2.2.1
  have hx := a.2.2.2 _ l f
  have hy := a.2.2.2 _ m g
  have rx := p.same _ l f
  have ry := p.same _ m g
  have kx := q.only _ l (tall_ne_low hx b.2.1) rx
  have ky := q.only _ m (tall_ne_low hy b.2.1) ry
  have jr : j ≠ r := fun h => disjoint_left.mp s.start.dis a.1.1 (h.symm ▸ p.move.out)
  have kr : k ≠ r := fun h => disjoint_left.mp s.start.dis b.1.1 (h.symm ▸ p.move.out)
  have un (v) (l : Near E N P U v) (_m : Low4 E Q N v) (p : v ∉ onPins N P) :
      v ∉ Q.biUnion N := by
    intro t
    have vt := ((s.best _ l).hole_pin s.mn.1 t).resolve_left p
    obtain ⟨i,n⟩ := onPins_iff.mp vt
    have q := s.start.pair
    have o := (s.start.regular _ (q.snd i) (disjoint_right.mp q.dis (end_mem T i))).1 n
    exact (mem_sdiff.mp o).2 (mem_mark.mpr l)
  apply s.tri j k r x y ne jr kr n (s.mn.1.indep _ _ hx.1 hy.1 hx.2 hy.2)
  intro v h
  simp at h
  rcases h with rfl|rfl|rfl
  · exact ⟨a.2.1,un _ a.1 a.2.1 a.2.2.1,f.symm,g.symm⟩
  · exact ⟨b.2.1,un _ b.1 b.2.1 b.2.2.1,kx.symm,ky.symm⟩
  exact ⟨p.move.low,p.free,rx.symm,ry.symm⟩
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Targets -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {K L D F M Z : Finset V} {u v d : V}
variable [Fintype V]

def Shot (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (h : V)
    (B F : Finset V) : Prop :=
  F ∈ E ∧ h ∈ F ∧ 2 ≤ (F.erase h).card ∧ ∀ z ∈ F.erase h, z ∈ B ∧ Tall E Q N z

theorem Landing.target (s : Landing E Q N P T U B j r d C D)
    (m : h ∈ U) (hi : Tall E Q N h) (n : h ≠ j)
    (p : Shot E Q N h B F) (l : v ∈ F.erase h) (k : v ∈ path E N T d C) :
    ∀ u ∈ path E N T d C, Tall E Q N u → u = v := by
  intro u g a
  by_contra un
  obtain ⟨z,zm,ne⟩ := exists_mem_ne p.2.2.1 v
  obtain ⟨bz,hz⟩ := p.2.2.2 z zm
  exact s.tame v k (p.2.2.2 v l).2 u g a (Ne.symm un) _ p.1 (mem_erase.mp l).2
    ⟨z,(mem_erase.mp zm).2,s.left _ bz (.inl hz),ne,hz⟩
    ⟨h,p.2.1,s.right _ (mem_erase.mpr ⟨n,m⟩) (.inl hi),hi⟩

theorem Landing.singleton (s : Landing E Q N P T U B j r d C D)
    (m : h ∈ U) (hi : Tall E Q N h) (n : h ≠ j)
    (p : Shot E Q N h B F) :
    (F.erase h ∩ path E N T d C).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨i,l⟩ := mem_inter.mp hx
  obtain ⟨z,u⟩ := mem_inter.mp hy
  exact (s.target m hi n p i l _ u (p.2.2.2 y z).2).symm

structure Strike (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (T : Fin 2 ↪ V)
    (r d : V) (C : Finset V) (v : V) : Prop where
  hi : Tall E Q N v
  pathEq : path E N T d C = {r,v}
  dv : OAdj E d v
  rv : OAdj E r v

theorem Landing.strike (s : Landing E Q N P T U B j r d C D)
    (m : h ∈ U) (hi : Tall E Q N h) (n : h ≠ j)
    (p : Shot E Q N h B F) (l : v ∈ F.erase h) (k : v ∈ path E N T d C) :
    Strike E Q N T r d C v := by
  have a := (p.2.2.2 v l).2
  obtain ⟨eq,y,z⟩ := s.last.short k a (s.target m hi n p l k)
  exact ⟨a,eq,y,z⟩

theorem Landing.triple {e : V} (s : Landing E Q N P T U B j r d C D)
    (t : Landing E Q N P T U B k l e K L)
    (m : Near E N P U h) (hi : Tall E Q N h) (n : h ≠ j) (q : h ≠ k)
    (p : Board E Q N P T U B) (hr : OAdj E h r) (hl : OAdj E h l) (ne : r ≠ l) :
    ∃ v u, v ≠ u ∧ ({h,v,u} : Finset V) ∈ E ∧
      Strike E Q N T r d C v ∧ Strike E Q N T l e K u := by
  obtain ⟨F,a,b,z,w⟩ := two_flip p.mn.1 (p.best _ m).toState hi s.stripe s.low s.last.ym hr
    t.stripe t.low t.last.ym hl ne
  have shot : Shot E Q N h B F := ⟨a,b,z,fun u l =>
    ⟨(s.stripe.union t.stripe).sub (w u l).1,(w u l).2⟩⟩
  have fs := s.singleton m.1 hi n shot
  have ft := t.singleton m.1 hi q shot
  obtain ⟨v,mv,nv⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt ft z)
  obtain ⟨u,mu,nu⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt fs z)
  have vl := (mem_union.mp (w v mv).1).resolve_right fun e => nv (mem_inter.mpr ⟨mv,e⟩)
  have ur := (mem_union.mp (w u mu).1).resolve_left fun e => nu (mem_inter.mpr ⟨mu,e⟩)
  have vu : v ≠ u := fun h => nu (mem_inter.mpr ⟨mu,h ▸ vl⟩)
  refine ⟨v,u,vu,?_,s.strike m.1 hi n shot mv vl,t.strike m.1 hi q shot mu ur⟩
  have eq : F.erase h = {v,u} := by
    ext x
    constructor
    · intro l
      rcases mem_union.mp (w x l).1 with m|m
      · exact mem_insert.mpr (.inl (card_le_one.mp fs _ (mem_inter.mpr ⟨l,m⟩) _ (mem_inter.mpr ⟨mv,vl⟩)))
      exact mem_insert_of_mem (mem_singleton.mpr
        (card_le_one.mp ft _ (mem_inter.mpr ⟨l,m⟩) _ (mem_inter.mpr ⟨mu,ur⟩)))
    intro r
    simp at r; grind
  rw [← eq,insert_erase b]
  exact a

omit [Fintype V] in
theorem Strike.mem (v' : Strike E Q N T r d C v) : v ∈ path E N T d C := by
  rw [v'.pathEq]; simp
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.Locate -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {K L D F M Z : Finset V} {u v d : V}
variable [Fintype V]

theorem State.noThird (s : State E Q N P T h A B) (f : Four E Q N) (high : Tall E Q N h)
    (hr : OAdj E h r) (ht : OAdj E h t) (hy : OAdj E h y)
    (rb : r ∈ B) (tb : t ∈ B) (yb : y ∈ B) (rt : r ≠ t) (ry : r ≠ y) (ty : t ≠ y)
    (big : F ∈ E) (hf : h ∈ F) (size : 2 ≤ (F.erase h).card) (sub : F.erase h ⊆ B) : False := by
  have inP (v) (hv : OAdj E h v) (bv : v ∈ B) : ({h,v} : Finset V) ∈ pool E h B :=
    mem_filter.mpr ⟨hv.2,by simp,v,by simp,bv⟩
  let R := fun v => ({h,v} : Finset V)
  have all : ({R r,R t,R y} : Finset (Finset V)) = pool E h B := by
    have r1 : R r ≠ R t := fun e => rt (pair_right_inj e hr.1.symm)
    have r2 : R r ≠ R y := fun e => ry (pair_right_inj e hr.1.symm)
    have r3 : R t ≠ R y := fun e => ty (pair_right_inj e ht.1.symm)
    exact eq_of_subset_of_card_le (insert_subset (inP _ hr rb)
      (insert_subset (inP _ ht tb) (singleton_subset_iff.mpr (inP _ hy yb))))
      (by rw [card_insert_of_notMem (by simp [r1,r2]),card_pair r3]; exact s.poolSmall f high)
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < (F.erase h).card by omega)
  have k : F ∈ pool E h B := mem_filter.mpr ⟨big,hf,x,(mem_erase.mp m).2,sub m⟩
  rw [← all,mem_insert,mem_insert,mem_singleton] at k
  have two : 3 ≤ F.card := by have := card_erase_add_one hf; omega
  have lim (z) : (R z).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  rcases k with e|e|e <;> rw [e] at two <;> exact (lim _).not_gt two

theorem Opening.excludes (o : Opening E Q N P T U B)
    (m : Near E N P U y) (free : y ∉ onPins N P)
    (a : Near E N P U w) (b : Near E N P U g) (wy : OAdj E w y) (yg : OAdj E y g)
    (wg : w ≠ g) (hc : Near E N P U h) (hy : OAdj E h y) : h = w ∨ h = g := by
  obtain ⟨x,z,_,_,_,_,_,u⟩ := o.innerPair m free
  have l := u _ a wy.symm
  have r := u _ b yg
  have t := u _ hc hy.symm
  grind

theorem Substitute.notWing (v : Substitute E Q N P T U B j r d C D)
    (s : Board E Q N P T U B) (c : Wing E Q N i y b h)
    (bb : b ∈ B) (m : Near E N P U h) (e : OAdj E h j) : r ≠ y := by
  rintro rfl
  obtain ⟨a,l,n,t,k⟩ := v.mid.next s m e.symm
  have z := (c.neigh s.mn.1).2 _ (v.same _ l k)
  rcases z with p|p|p
  · exact t.free s.mn.1 (mem_biUnion.mpr ⟨_,c.row,p⟩)
  · exact disjoint_left.mp s.start.dis l.1 (p.symm ▸ bb)
  exact n p

theorem Moves.situated (m : Moves E Q N P T) (s : Board E Q N P T U B)
    (a : Tip E N P U B 0 w r y) (d : Tip E N P U B 1 x t z)
    (c : Wing E Q N (P 0) y b g) (e : Wing E Q N (P 1) z l k)
    (mg : Near E N P U g) (mk : Near E N P U k) : Situated E Q N P U B := by
  refine ⟨g,k,⟨_,_,c⟩,⟨_,_,e⟩,?_⟩
  intro i _ _ Y Z H p yb zb mh
  by_contra bad
  have hm := mem_mark.mp mh
  have f := s.mn.1
  have hp := p.fourth.no_pin f s.start.pair.fst
  have hw : H ≠ w := fun eq => hp (eq.symm ▸ a.pin)
  have hx : H ≠ x := fun eq => hp (eq.symm ▸ d.pin)
  have reg (j) (l : Near E N P U j) (ll : Low4 E Q N j) (q : OAdj E H j) :
      Interior E Q N P U j := by
    have off : j ∉ onPins N P := by
      intro v
      rcases s.start.tips a d l.1 v with t|t
      · subst j; exact tall_ne_low p.fourth c.low (a.unique s.start hm.1 q.symm)
      subst j; exact tall_ne_low p.fourth e.low (d.unique s.start hm.1 q.symm)
    refine m.interior s a d l ll off ?_ ?_
    · rintro rfl
      have wg := c.notG f
      have o := s.start.excludes a.inner a.free a.marked mg a.edge c.yg
        (by intro v; apply wg; simp [a.slots,v]) hm q
      exact bad (.inl (o.resolve_left hw))
    rintro rfl
    have xk := e.notG f
    have o := s.start.excludes d.inner d.free d.marked mk d.edge e.yg
      (by intro v; apply xk; simp [d.slots,v]) hm q
    exact bad (.inr (o.resolve_left hx))
  obtain ⟨u,v,n,q1,q2,k1,k2,l1,l2⟩ := s.around hm p.fourth
  obtain ⟨r1,d1,C1,D1,A1⟩ := m.substitute s (reg u q1 l1 k1)
  obtain ⟨r2,d2,C2,D2,A2⟩ := m.substitute s (reg v q2 l2 k2)
  have rH := (A1.same _ hm k1.symm).symm
  have tH := (A2.same _ hm k2.symm).symm
  have neq := A1.distinct A2 s n
  have st := (s.best _ hm).toState
  obtain ⟨F,g,j,y,z⟩ := two_flip f st p.fourth A1.move.stripe A1.move.low A1.move.last.ym rH
    A2.move.stripe A2.move.low A2.move.last.ym tH neq
  exact st.noThird f p.fourth rH tH p.yg.symm A1.move.out A2.move.out yb neq
    (A1.notWing s p zb hm k1) (A2.notWing s p zb hm k2) g j y
    (fun _ l => (A1.move.stripe.union A2.move.stripe).sub (z _ l).1)
end Moon.InnerProof.Walk

end

/-! ## MoonEnd.NoMiddle -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {K L D F M Z : Finset V} {u v d : V}
variable [Fintype V]

theorem Moves.mate (m : Moves E Q N P T) (s : Board E Q N P T U B)
    (a : Tip E N P U B 0 w r y) (e : Tip E N P U B 1 x t z)
    (hy : Tall E Q N y) (hz : Tall E Q N z)
    (p : Substitute E Q N P T U B j l d C D)
    (hm : Near E N P U h) (hi : Tall E Q N h) (_hj : OAdj E h j) :
    ∃ k q u K L, Landing E Q N P T U B k q u K L ∧ h ≠ k ∧ OAdj E h q ∧ l ≠ q := by
  obtain ⟨b,c,n,mb,mc,hb,hc,lb,lc⟩ := s.around hm hi
  obtain ⟨k,mk,hk,lk,nk⟩ : ∃ k, Near E N P U k ∧ OAdj E h k ∧ Low4 E Q N k ∧ j ≠ k := by
    by_cases bj : j = b
    · exact ⟨c,mc,hc,lc,bj.symm ▸ n⟩
    exact ⟨b,mb,hb,lb,bj⟩
  by_cases pk : k ∈ onPins N P
  · have endcase {i : Fin 2} {q v} (tip : Tip E N P U B i k q v) :
        ∃ u K L, Landing E Q N P T U B k q u K L ∧ OAdj E h q ∧ l ≠ q := by
      obtain ⟨qv,u,K,L,land⟩ := m.tip s tip
      have hu := tip.unique s.start hm.1 hk.symm
      have mem : q ∈ Q.biUnion N := mem_biUnion.mpr
        ⟨_,s.start.pair.fst i,by simp [tip.slots]⟩
      exact ⟨u,K,L,land,by rw [hu]; exact qv.symm,fun n => p.free (n.symm ▸ mem)⟩
    rcases s.start.tips a e mk.1 pk with eq|eq
    · subst k; obtain ⟨u,K,L,r1,r2,r3⟩ := endcase a
      exact ⟨w,r,u,K,L,r1,hk.1,r2,r3⟩
    subst k; obtain ⟨u,K,L,r1,r2,r3⟩ := endcase e
    exact ⟨x,t,u,K,L,r1,hk.1,r2,r3⟩
  have i := m.interior s a e mk lk pk (tall_ne_low hy lk).symm (tall_ne_low hz lk).symm
  obtain ⟨q,u,K,L,f⟩ := m.substitute s i
  exact ⟨k,q,u,K,L,f.move,hk.1,(f.same _ hm hk.symm).symm,p.distinct f s nk⟩

theorem Moves.mixedAt (m : Moves E Q N P T) (s : Board E Q N P T U B)
    (a : Tip E N P U B 0 w r y) (e : Tip E N P U B 1 x t z)
    (hy : Tall E Q N y) (hz : Tall E Q N z)
    (p : Substitute E Q N P T U B j l d C D)
    (hm : Near E N P U h) (hi : Tall E Q N h) (hj : OAdj E h j) :
    ∃ v u, Strike E Q N T l d C v ∧ u ∈ C ∧ u ≠ v ∧ h ∈ D ∧
      ({h,v,u} : Finset V) ∈ E := by
  obtain ⟨k,q,b,K,L,f,n,hq,lq⟩ := m.mate s a e hy hz p hm hi hj
  have hl := (p.same _ hm hj.symm).symm
  obtain ⟨v,u,ne,k,j1,j2⟩ := p.move.triple f hm hi hj.1 n s hl hq lq
  exact ⟨v,u,j1,p.move.left u (f.stripe.sub j2.mem) (.inl j2.hi),ne.symm,
    p.move.keep (mem_erase.mpr ⟨hj.1,mem_mark.mpr hm⟩),k⟩

theorem Moves.noMid (m : Moves E Q N P T) (s : Board E Q N P T U B)
    (a : Tip E N P U B 0 w r y) (e : Tip E N P U B 1 x t z)
    (hy : Tall E Q N y) (hz : Tall E Q N z)
    (j : V) (mj : Near E N P U j) (nj : j ∉ onPins N P) (lj : Low4 E Q N j) : False := by
  have i := m.interior s a e mj lj nj (tall_ne_low hy lj).symm (tall_ne_low hz lj).symm
  obtain ⟨l,d,C,D,p⟩ := m.substitute s i
  obtain ⟨h,k,n,mh,mk,jh,jk,_⟩ := s.start.innerPair mj nj
  obtain ⟨v,u,f,b,c,hD,ed⟩ := m.mixedAt s a e hy hz p mh (i.2.2.2 _ mh jh) jh.symm
  obtain ⟨v',u',f',b',c',kD,ed'⟩ := m.mixedAt s a e hy hz p mk (i.2.2.2 _ mk jk) jk.symm
  have veq : v' = v := by
    have g := f'.mem
    rw [f.pathEq,mem_insert,mem_singleton] at g
    exact g.resolve_left (tall_ne_low f'.hi p.move.low)
  subst v'
  have r := p.move.last.pos.best.toState.move (mem_mark.mp (mem_erase.mp f.mem).2)
  have eq := no_two_mixed s.mn.1 r f.hi ed (by simp)
    ⟨u,by simp,mem_erase.mpr ⟨c,mem_insert_of_mem b⟩⟩ ⟨h,by simp,hD⟩
    ed' (by simp) ⟨u',by simp,mem_erase.mpr ⟨c',mem_insert_of_mem b'⟩⟩ ⟨k,by simp,kD⟩
  have sub : h ∈ ({k,v,u'} : Finset V) := by rw [← eq]; simp
  have hv : h ≠ v := fun l => disjoint_right.mp p.move.last.pos.best.sep hD (l.symm ▸ path_in f.mem)
  have hu : h ≠ u' := fun l => disjoint_right.mp p.move.last.pos.best.sep hD (l.symm ▸ b')
  simp [n,hv,hu] at sub
end Moon.InnerProof.Walk

end

/-! ## MoonInner.Begin -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q A B C I : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z h : V} {P T : Fin 2 ↪ V}

variable {J K L U D : Finset V} {i j k l p q r t a b w u v : V}
variable [Fintype V]

variable {d g : V} {m n : Fin 2}

theorem board (mn : Minimal4 E Q N) (tri : NoTriple E Q N) (s : Pos E Q N P T x A B)
    (o : Opening E Q N P T (insert x A) B) : Board E Q N P T (insert x A) B :=
  ⟨mn,tri,o,fun _ h => s.best.shift h ((s.tight.eq _ h).trans (s.tight.eq _ s.best.first).symm)⟩

theorem Opening.mark_pin (o : Opening E Q N P T U B) (h : v ∈ U) (p : v ∈ onPins N P) :
    v ∈ mark E N P U := by
  obtain ⟨_,_,_,t⟩ := o.tones
  obtain ⟨i,m⟩ := onPins_iff.mp p
  exact (t i v h m).1

theorem Opening.mark_clear (o : Opening E Q N P T U B) (m : Near E N P U v) :
    Clear Q N P v := by
  intro h
  obtain ⟨i,hi,p⟩ := mem_biUnion.mp h
  by_cases l : i ∈ ends P
  · rcases mem_insert.mp l with e|e
    · exact onPins_iff.mpr ⟨0,e ▸ p⟩
    exact onPins_iff.mpr ⟨1,(mem_singleton.mp e) ▸ p⟩
  exact ((mem_sdiff.mp ((o.regular i hi l).1 p)).2 (mem_mark.mpr m)).elim

noncomputable def gap (E : Finset (Finset V)) (N : V → Finset V)
    (P : Fin 2 ↪ V) (U : Finset V) (x : V) := (mark E N P U).erase x

theorem Board.begin (o : Board E Q N P T U B) (mx : Near E N P U x)
    (lx : Low4 E Q N x) :
    Frame E Q N T P x B (U.erase x) ∅ (gap E N P U x) (never V)
      (Exit E Q N P x (gap E N P U x)) := by
  have s : Pos E Q N P T x (U.erase x) B := ⟨o.mn.1,o.best _ mx,lx⟩
  have jp : B ∩ onPins N T ⊆ ∅ := by
    intro u h
    obtain ⟨ub,p⟩ := mem_inter.mp h
    obtain ⟨i,hi⟩ := onPins_iff.mp p
    have n : T i ∉ ends P := by
      simp only [ends,mem_insert,mem_singleton]
      exact not_or.mpr ⟨(s.best.pair.diff 0 i).symm,(s.best.pair.diff 1 i).symm⟩
    exact (disjoint_left.mp o.start.dis (mem_sdiff.mp ((o.start.regular _ (s.best.pair.snd i) n).1 hi)).1 ub).elim
  have eq : gap E N P U x = path E N P x (U.erase x) := by rw [gap,path,insert_erase mx.1]
  rw [eq,← empty_union (path E N P x (U.erase x))] -- simplify the request source separately
  nth_rw 2 [empty_union]
  refine openFrame s (empty_subset _) (empty_subset _) emptyShut emptyShut ?_ jp
    emptyWall emptyWall (Or.inl rfl) (Or.inr rfl)
  rw [empty_union,← eq]
  intro v h
  obtain ⟨e,p⟩ := mem_inter.mp h
  exact mem_erase.mpr ⟨(mem_erase.mp e).1,o.start.mark_pin (mem_erase.mp e).2 p⟩

theorem Board.route (o : Board E Q N P T U B) (mx : Near E N P U x)
    (lx : Low4 E Q N x) :
    ∃ d r C D K L, Route E Q N T P x B (U.erase x) ∅ (gap E N P U x)
      (Exit E Q N P x (gap E N P U x)) d r C D K L := journey o.mn o.tri (o.begin mx lx)

theorem Board.land (o : Board E Q N P T U B)
    (s : Route E Q N T P x B (U.erase x) ∅ (gap E N P U x)
      (Exit E Q N P x (gap E N P U x)) d r C D K L)
    (only : ∀ z, Exit E Q N P x (gap E N P U x) z → z = r) :
    Landing E Q N P T U B x r d C D := by
  have act := s.active o.mn o.tri only
  have keep := s.right.more.trans s.frame.jb
  refine ⟨act.last,s.stripe act.last,keep,s.left.fixed,s.right.fixed,?_,?_⟩
  · rcases s.back with h|h
    · exact Or.inl h
    have xc := s.frame.ia h
    refine Or.inr ⟨xc,fun p => ?_⟩
    by_cases du : d ∈ U
    · exact s.frame.pos.swap.best.miss (keep (mem_erase.mpr
        ⟨fun e => s.frame.pos.best.miss (e.symm ▸ xc),o.start.mark_pin du p⟩))
    exact s.frame.pos.best.miss (s.left.fixed _ ((o.start.out _).mp du) (Or.inr p))
  intro v m hv u k hu n f fe vf a b
  exact no_stress o.mn o.tri ⟨_,_,_,_,_,_,_,_,act,m,hv,k,hu,n,f,fe,vf,a,b⟩

end Moon.InnerProof.Walk

end

/-! ## MoonEnd.OnlyShot -/

section
open Finset BK9.Hyper
namespace Moon.InnerProof.Walk
variable {V : Type} [DecidableEq V] {Q U A B C I J : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {x y z w h i j k l p q r t a b g : V} {P T : Fin 2 ↪ V}

variable {K L D F M Z : Finset V} {u v d : V}
variable [Fintype V]

/-- With two specified ordinary neighbours across the partition, only one
other edge can meet that side. A second application of the flip therefore
has to find the same triple. -/
theorem State.hitAgain (s : State E Q N P T h A B) (b : Four E Q N)
    (hi : Tall E Q N h) (hw : OAdj E h w) (ht : OAdj E h t) (ne : w ≠ t)
    (wb : w ∈ B) (tb : t ∈ B)
    (g : ({h,v,u} : Finset V) ∈ E) (vb : v ∈ B)
    (hv : h ≠ v) (hu : h ≠ u) (vu : v ≠ u)
    (sub : K ⊆ B) (found : HitsHigh E Q N h K) : v ∈ K := by
  obtain ⟨F,f,l,size,z⟩ := found
  have mem (x) (e : OAdj E h x) (a : x ∈ B) : ({h,x} : Finset V) ∈ pool E h B :=
    mem_filter.mpr ⟨e.2,by simp,x,by simp,a⟩
  let R : Finset (Finset V) := {{h,w},{h,t}}
  have r : R ⊆ pool E h B := insert_subset (mem _ hw wb) (singleton_subset_iff.mpr (mem _ ht tb))
  have n : R.card = 2 := card_pair (fun e => ne (pair_right_inj e hw.1.symm))
  have small : (pool E h B \ R).card ≤ 1 := by
    rw [card_sdiff_of_subset r,n]
    have := s.poolSmall b hi; omega
  have other (e : Finset V) (m : e ∈ pool E h B) (big : 3 ≤ e.card) :
      e ∈ pool E h B \ R := by
    refine mem_sdiff.mpr ⟨m,fun k => ?_⟩
    have lim (x : V) : ({h,x} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    rcases mem_insert.mp k with i|i
    · rw [i] at big; exact (lim _).not_gt big
    rw [mem_singleton] at i; rw [i] at big; exact (lim _).not_gt big
  obtain ⟨x,p⟩ := card_pos.mp (show 0 < (F.erase h).card by omega)
  have eq := card_le_one.mp small F
    (other _ (mem_filter.mpr ⟨f,l,x,(mem_erase.mp p).2,sub (z x p).1⟩)
      (by have := card_erase_add_one l; omega))
    _ (other _ (mem_filter.mpr ⟨g,by simp,v,by simp,vb⟩)
      (by rw [card_insert_of_notMem (by simp [hv,hu]),card_pair vu]))
  exact (z v (by rw [eq]; simp [hv.symm])).1

/-- A delayed return leaves d with just one ordinary neighbour after
the exchange. Any later path through v would have to end at d. -/
theorem Landing.avoids (s : Landing E Q N P T U B w r d C D)
    (st : Strike E Q N T r d C v) (free : d ∉ onPins N P)
    (k : Landing E Q N P T (insert r D) ((insert d C).erase r) x t y I J)
    (pin : t ∈ onPins N P) : v ∉ path E N T y I := by
  intro l
  have dm : d ∈ (insert d C).erase r := mem_erase.mpr ⟨s.last.adj.1,mem_insert_self _ _⟩
  have e : ({d,v} : Finset V) ∈ inside E ((insert d C).erase r) :=
    mem_inside.mpr ⟨st.dv.2,pair_subset_of_mem dm (k.stripe.sub l)⟩
  have dp : d ∈ path E N T y I := k.stripe.shut _ e ⟨v,by simp,l⟩ (by simp)
  apply free
  suffices d = t by rwa [this]
  apply k.last.onlyEnd (w := v) dp s.last.pos.low
  intro z p dz
  obtain ⟨zr,zc⟩ := mem_erase.mp (k.stripe.sub p)
  exact s.last.ring.two s.last.pos.best.first s.last.go.1.1 zc (mem_insert_of_mem (path_in st.mem))
    s.last.adj dz st.dv zr.symm st.rv.1
end Moon.InnerProof.Walk

end
