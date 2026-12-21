import HighSeven.Menus
import HighSeven.Foundations
import HighSeven.Labels
import HighSeven.InnerReduction

/-! ## Allowance -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

theorem Walk.start_ready (w : Walk G a i b) : Ready G a := by
  induction w with
  | start r => exact r
  | next _ _ ih => exact ih

theorem Entry.bound (e : Entry G a p i b L) (g : Minimum G)
    (h : Group G a.X P) (m : p ∈ P) (t : Disjoint T L) (s : Disjoint T P) : degIn G T p ≤ 1 := by
  have f := ((e.walk.agree.groups P).mp h).five g e.walk.ready.focus.stable e.rem m
  have k := e.min_deg
  have d : Disjoint (P ∩ b.D) L :=
    (show Disjoint b.D b.H from disjoint_compl_right).mono inter_subset_right e.sub
  have n := disjoint_union_right.mpr ⟨s.mono_right (inter_subset_left (s₂ := b.D)),t⟩
  have cap := (degIn_le_degree (G := G) (T ∪ (P ∩ b.D ∪ L)) p).trans (g.degree_le p)
  rw [degIn_union n,degIn_union d,f] at cap
  omega

theorem Waiver.sole (w : Waiver G a T x p) (g : Minimum G) :
    anchors G T p = {x} := by
  obtain ⟨i,b,k⟩ := w.circ.first
  have r := k.walk.group_adj g (w.circ.ref _ w.point) (w.circ.all g k w.point) w.pos.2 w.link
  obtain ⟨_,_,_,e,_⟩ := earliest g w.pos k.walk (mem_removable.mp r).1
  obtain ⟨P,h,m⟩ := w.pos.2
  have d : Disjoint T P := disjoint_left.mpr fun v j vP => (w.circ.ref v j).2.1 ⟨P,h,vP⟩
  symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_anchors.mpr ⟨w.point,w.link.symm⟩))
    (by rw [card_singleton];exact e.bound g h m (w.disjoint g e) d)

theorem Waiver.four (w : Waiver G a T x p) (g : Minimum G) : 4 ≤ degIn G a.H p := by
  obtain ⟨i,b,k⟩ := w.circ.first
  have f := k.walk.start_ready.focus
  have bad := f.stable.split.cannot_add f.rem w.pos.1
  obtain ⟨K,s,c⟩ := exists_crit _ bad
  have pm : p ∈ K := by
    by_contra no
    exact c.1 ((mem_removable.mp f.rem).2.mono fun v m =>
      (mem_insert.mp (s m)).resolve_left (fun e => no (e ▸ m)))
  have avoid : x ∉ K := by
    intro xk
    have sub : anchors G K x ⊆ insert p (anchors G T x) := by
      intro y m
      obtain ⟨n,e⟩ := mem_anchors.mp m
      rcases mem_insert.mp (s n) with rfl | l
      · exact mem_insert_self ..
      exact mem_insert_of_mem (mem_anchors.mpr
        ⟨w.circ.isolated g w.point (mem_erase.mp l).2 e,e⟩)
    have eq := eq_of_subset_of_card_le sub
      ((card_insert_le ..).trans ((Nat.succ_le_succ (w.circ.twice g w.point).le).trans (c.le_degIn xk)))
    obtain ⟨y,m,e⟩ := degIn_pos_iff.mp (show 0 < degIn G T x by rw [w.circ.twice g w.point];decide)
    have yk := (mem_anchors.mp (show y ∈ anchors G K x by
      rw [eq]; exact mem_insert_of_mem (mem_anchors.mpr ⟨m,e⟩))).1
    have u : anchors G K y ⊆ anchors G T y := by
      intro z n
      obtain ⟨j,h⟩ := mem_anchors.mp n
      rcases mem_insert.mp (s j) with rfl|l
      · have o : y ∈ anchors G T z := mem_anchors.mpr ⟨m,h.symm⟩
        rw [w.sole g] at o
        exact (e.ne (mem_singleton.mp o).symm).elim
      exact mem_anchors.mpr ⟨w.circ.isolated g m (mem_erase.mp l).2 h,h⟩
    have t := (c.le_degIn yk).trans (card_le_card u)
    exact (show ¬ 3 ≤ 2 by decide) (t.trans (w.circ.twice g m).le)
  have sub : insert x (anchors G K p) ⊆ anchors G a.H p := by
    intro y m
    rcases mem_insert.mp m with rfl|l
    · exact mem_anchors.mpr ⟨(w.circ.ref _ w.point).1,w.link.symm⟩
    obtain ⟨n,u⟩ := mem_anchors.mp l
    exact mem_anchors.mpr ⟨(mem_erase.mp ((mem_insert.mp (s n)).resolve_left u.ne.symm)).2,u⟩
  have h := card_le_card sub
  rw [card_insert_of_notMem (fun t => avoid (mem_anchors.mp t).1)] at h
  exact (Nat.succ_le_succ (c.le_degIn pm)).trans h

theorem Waiver.five (w : Waiver G a T x p) (g : Minimum G) : degIn G a.D p ≤ 5 := by
  have l := (degIn_le_degree (G := G) (a.D ∪ a.H) p).trans (g.degree_le _)
  rw [degIn_union (show Disjoint a.D a.H from disjoint_compl_right)] at l
  have := w.four g
  omega
end BK9.F.Credit

end

/-! ## ForestF -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

/-- The ordinary positions in the C035 bound. -/
def Extra (G : SimpleGraph V) [DecidableRel G.Adj] (a : Board V) (x : V) :=
  ¬ Belongs G a.X x ∧ (x ∈ a.D ∨ Exempt G a x)

theorem Extra.off (h : Extra G a x) (p : Group G a.X P) : x ∉ P :=
  fun m => h.1 ⟨P,p,m⟩

theorem Extra.avoid (h : Extra G a x) (e : Entry G a p i b L) (m : Minimum G)
    (f : G.Adj p x) : x ∉ L := by
  rcases h.2 with t|t
  · exact fun k => e.no_original m e.start t h.1 f.symm (e.sub k)
  obtain ⟨_,w⟩ := t.witness m e.start.2 f
  exact disjoint_left.mp (w.disjoint m e) w.point

theorem New.enter (h : New G a p) (g : Minimum G) : ∃ i b L, Entry G a p i b L := by
  obtain ⟨s,_,_,w,r⟩ := h
  obtain ⟨_,_,_,k,_⟩ := earliest g s w r
  exact ⟨_,_,_,k⟩

theorem New.one (h : New G a p) (g : Minimum G) (u : ∀ x ∈ T, Extra G a x) :
    degIn G T p ≤ 1 := by
  obtain ⟨_,_,L',e⟩ := h.enter g
  obtain ⟨P,s,n⟩ := h.1.2
  have d : Disjoint (anchors G T p) L' := by
    apply disjoint_left.mpr
    intro x m
    obtain ⟨t,f⟩ := mem_anchors.mp m
    exact (u _ t).avoid e g f
  have off : Disjoint (anchors G T p) P :=
    disjoint_left.mpr fun _ k => (u _ (mem_anchors.mp k).1).off s
  have z := e.bound g s n d off
  simpa [degIn,anchors,filter_filter] using z

theorem New.two (h : New G a p) (g : Minimum G) (r : Group G a.X P) (m : p ∈ P)
    (s : S ⊆ a.D) (d : Disjoint S P) (u : ∀ x ∈ T, Extra G a x) (dis : Disjoint S T) :
    degIn G S p + degIn G T p ≤ 2 := by
  obtain ⟨_,_,_,e⟩ := h.enter g
  have st := e.walk.start_ready.focus.stable
  have k := (st.marks.nodes _ (r.trace g st.marks.nodes)).2.1
  have four := clique_deg k (mem_inter.mpr ⟨m,h.1.1⟩)
  by_cases w : ∃ x ∈ T, G.Adj p x ∧ Exempt G a x
  · obtain ⟨x,_,f,v⟩ := w
    obtain ⟨_,j⟩ := v.witness g h.1.2 f
    have l := (degIn_mono (G := G) (union_subset s (inter_subset_right (s₁ := P))) p).trans (j.five g)
    rw [degIn_union (d.mono_right inter_subset_left)] at l
    have := h.one g u
    omega
  have t : anchors G T p ⊆ a.D := by
    intro x b
    obtain ⟨j,f⟩ := mem_anchors.mp b
    exact (u x j).2.resolve_right (fun l => w ⟨x,j,f,l⟩)
  have n : Disjoint (S ∪ anchors G T p) P :=
    disjoint_union_left.mpr ⟨d,disjoint_left.mpr fun _ j => (u _ (mem_anchors.mp j).1).off r⟩
  have l := (degIn_mono (G := G)
    (union_subset (union_subset s t) (inter_subset_right (s₁ := P))) p).trans (st.split.delta_D g h.1.1)
  rw [degIn_union (n.mono_right inter_subset_left),
    degIn_union (dis.mono_right (show anchors G T p ⊆ T from filter_subset ..))] at l
  have eq : degIn G (anchors G T p) p = degIn G T p := by simp [degIn,anchors,filter_filter]
  omega
end BK9.F.Credit

end

/-! ## PathsF -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

def across (G : SimpleGraph V) (a : Board V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ ∀ P, Group G a.X P → i ∈ P → j ∉ P
  symm := ⟨fun _ _ e => ⟨e.1.symm,fun _ p i j => e.2 _ p j i⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

noncomputable instance (a : Board V) : DecidableRel (across G a).Adj :=
  fun _ _ => Classical.propDecidable _

theorem across_anchors (g : Minimum G) (k : Group G a.X P) (m : p ∈ P) (S : Finset V) :
    anchors (across G a) S p = anchors G (S \ P) p := by
  ext v
  simp only [mem_anchors,mem_sdiff]
  constructor
  · rintro ⟨s,e,r⟩
    exact ⟨⟨s,r _ k m⟩,e⟩
  rintro ⟨⟨s,n⟩,e⟩
  refine ⟨s,e,fun Q q j vq => n ?_⟩
  exact q.1.same k.1 g (fun d => disjoint_left.mp d j m) ▸ vq

theorem first_in (g : Minimum G) (u : ∀ p ∈ S, New G a p) (n : S.Nonempty) :
    ∃ p ∈ S, ∃ i b L, Entry G a p i b L ∧ Disjoint (S.erase p) b.H := by
  classical
  let F := fun i => ∃ p ∈ S, ∃ b, Walk G a i b ∧ p ∈ b.H
  obtain ⟨p,k⟩ := n
  obtain ⟨_,i,b,w,m⟩ := u p k
  have ex : ∃ i, F i := ⟨i,p,k,b,w,m⟩
  obtain ⟨q,t,c,r,h⟩ := Nat.find_spec ex
  obtain ⟨L,s,v⟩ := exists_crit c.H (r.ready.focus.stable.split.1.not_three g)
  have e : Entry G a q (Nat.find ex) c L :=
    ⟨r,h,fun _ _ w m => Nat.find_min' ex ⟨q,t,_,w,m⟩,s,v,(u _ t).1⟩
  refine ⟨q,t,_,c,L,e,disjoint_left.mpr ?_⟩
  intro x k j
  obtain ⟨ne,z⟩ := mem_erase.mp k
  obtain ⟨_,_,lt,l,d⟩ := e.earlier (.inl (u _ z).1.2) j ne
  exact lt.not_ge (Nat.find_min' ex ⟨x,z,_,l,d⟩)

theorem Entry.outgoing (e : Entry G a p i b L) (g : Minimum G)
    (r : Disjoint (S.erase p) b.H) (u : ∀ x ∈ T, Extra G a x) (d : Disjoint S T) :
    degIn (across G a) S p + degIn G T p ≤ 1 := by
  obtain ⟨P,k,m⟩ := e.start.2
  have off : Disjoint ((S \ P) ∪ anchors G T p) L := by
    apply disjoint_union_left.mpr
    refine ⟨r.mono (fun x h => ?_) e.sub,disjoint_left.mpr fun x j => ?_⟩
    · obtain ⟨s,n⟩ := mem_sdiff.mp h
      exact mem_erase.mpr ⟨fun eq => n (eq ▸ m),s⟩
    exact (u _ (mem_anchors.mp j).1).avoid e g (mem_anchors.mp j).2
  have z : Disjoint ((S \ P) ∪ anchors G T p) P :=
    disjoint_union_left.mpr ⟨sdiff_disjoint,disjoint_left.mpr fun _ h =>
      (u _ (mem_anchors.mp h).1).off k⟩
  have h := e.bound g k m off z
  rw [degIn_union (d.mono sdiff_subset (show anchors G T p ⊆ T from filter_subset ..))] at h
  unfold degIn
  rw [across_anchors g k m]
  simpa [degIn,anchors,filter_filter] using h

theorem New.cross_cap (h : New G a p) (g : Minimum G)
    (s : ∀ q ∈ S, New G a q) (u : ∀ x ∈ T, Extra G a x) :
    degIn (across G a) S p + degIn G T p ≤ 2 := by
  obtain ⟨P,k,m⟩ := h.1.2
  unfold degIn
  rw [across_anchors g k m]
  exact h.two g k m (fun _ j => (s _ (sdiff_subset j)).1.1) sdiff_disjoint u
    (disjoint_left.mpr fun _ j y => (u _ y).1 (s _ (sdiff_subset j)).1.2)

theorem new_paths (g : Minimum G) (s : ∀ q ∈ S, New G a q) : Paths (across G a) S := by
  constructor
  · intro p m
    have h := (s _ m).cross_cap g s (T := ∅) (by simp)
    omega
  intro U t n
  obtain ⟨p,m,_,_,_,e,r⟩ := first_in g (fun x j => s x (t j)) n
  have h := e.outgoing g r (T := ∅) (by simp) (by simp)
  exact ⟨p,m,by omega⟩
end BK9.F.Credit

end

/-! ## RateF -/

section
/- Adapt the three priorities in Reverse.Priorities to simultaneous
switches. Only watched vertices occur in these counts. -/
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

def Fresh (G : SimpleGraph V) (a : Board V) (x : V) : Prop :=
  x ∈ a.D ∧ ¬ Belongs G a.X x ∧ Touch G a.X x

theorem Step.delta (s : Step G b c y z) (w : Reaches G a b) (P : V → Prop)
    (v : ∀ x, P x → Watches G a.X x) :
    Reverse.count P b.H + (@decide (P z) (Classical.propDecidable _)).toNat =
    Reverse.count P c.H + (@decide (P y) (Classical.propDecidable _)).toNat := by
  classical
  have eq : Reverse.count P (b.H.erase y) = Reverse.count P (c.H.erase z) := by
    unfold Reverse.count
    congr 1
    ext x
    rw [mem_filter,mem_filter]
    exact and_congr_left fun h => w.choose_spec.same s (v _ h)
  rw [count_swap P (mem_removable.mp s.fromH).1,count_swap P (mem_removable.mp s.toH).1,eq]
  omega

theorem Step.tie (s : Step G b c y z) (w : Reaches G a b) {P : V → Prop}
    (v : ∀ x, P x → Watches G a.X x) (h : P y ↔ P z) :
    Reverse.count P b.H = Reverse.count P c.H := by
  have := s.delta w P v
  by_cases t : P y
  · simp [t,h.mp t] at this; exact this
  simp [t,mt h.mpr t] at this
  omega

theorem Step.up (s : Step G b c y z) (w : Reaches G a b) {P : V → Prop}
    (v : ∀ x, P x → Watches G a.X x) (h : ¬ P y) (t : P z) :
    Reverse.count P b.H < Reverse.count P c.H := by
  have := s.delta w P v
  simp [h,t] at this
  omega

theorem Step.down (s : Step G b c y z) (w : Reaches G a b) {P : V → Prop}
    (v : ∀ x, P x → Watches G a.X x) (h : P y) (t : ¬ P z) :
    Reverse.count P c.H < Reverse.count P b.H := by
  have := s.delta w P v
  simp [h,t] at this
  omega

structure Displaced (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) : Prop where
  reach : Reaches G a b
  orig : ∀ c, Reaches G a c → Reverse.count (Original G a) c.H ≤ Reverse.count (Original G a) b.H

structure Top (G : SimpleGraph V) [DecidableRel G.Adj] (a b : Board V) : Prop
    extends Displaced G a b where
  fresh : ∀ c, Displaced G a c → Reverse.count (Fresh G a) c.H ≤ Reverse.count (Fresh G a) b.H
  charge : ∀ c, Displaced G a c → Reverse.count (Fresh G a) b.H ≤ Reverse.count (Fresh G a) c.H →
    Reverse.count (Charged G a) b.H ≤ Reverse.count (Charged G a) c.H

theorem Ready.top (r : Ready G a) : ∃ b, Top G a b := by
  classical
  let B := univ.filter (Reaches G a)
  have d : a ∈ B := mem_filter.mpr ⟨mem_univ _,0,Walk.start r⟩
  obtain ⟨v,vb,o⟩ := exists_max_image B (fun b => Reverse.count (Original G a) b.H) ⟨a,d⟩
  have u : Displaced G a v := ⟨(mem_filter.mp vb).2,
    fun c h => o _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  let C := univ.filter (Displaced G a)
  have vc : v ∈ C := mem_filter.mpr ⟨mem_univ _,u⟩
  obtain ⟨w,wc,f⟩ := exists_max_image C (fun b => Reverse.count (Fresh G a) b.H) ⟨v,vc⟩
  let D := C.filter (fun b => Reverse.count (Fresh G a) w.H ≤ Reverse.count (Fresh G a) b.H)
  have wd : w ∈ D := mem_filter.mpr ⟨wc,le_rfl⟩
  obtain ⟨b,bd,i⟩ := exists_min_image D (fun b => Reverse.count (Charged G a) b.H) ⟨w,wd⟩
  obtain ⟨bc,l⟩ := mem_filter.mp bd
  have high : ∀ c, Displaced G a c → Reverse.count (Fresh G a) c.H ≤ Reverse.count (Fresh G a) b.H :=
    fun c h => (f _ (mem_filter.mpr ⟨mem_univ _,h⟩)).trans l
  exact ⟨b,(mem_filter.mp bc).2,high,fun c h e => i _ (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,h⟩,l.trans e⟩)⟩

theorem Displaced.keep (t : Displaced G a b) (s : Step G b c y z)
    (h : ¬ Belongs G b.X y) : Displaced G a c := by
  have l : ¬ Original G a y := fun e => h ((t.reach.agree.groups.member _).mp e.2)
  have u : ¬ Original G a z := fun e =>
    h (s.kind.mpr (((t.reach.step s).agree.groups.member _).mp e.2))
  exact ⟨t.reach.step s,fun d r => (t.orig d r).trans (s.tie t.reach (P := Original G a) (fun _ h => .inl h.2) (iff_of_false l u)).le⟩

theorem Top.keep (t : Top G a b) (s : Step G b c y z)
    (h : ¬ Belongs G b.X y) (fy : ¬ Fresh G a y) (cz : ¬ Charged G a z) :
    Top G a c := by
  have d := t.toDisplaced.keep s h
  have no : ¬ Fresh G a z := fun u => (s.up t.reach (P := Fresh G a) (fun _ h => .inr h.2.2) fy u).not_ge (t.fresh _ d)
  have e := s.tie t.reach (P := Fresh G a) (fun _ h => .inr h.2.2) (iff_of_false fy no)
  have n : ¬ Charged G a y := fun u => (s.down t.reach (P := Charged G a) (fun _ h => .inr h.1.touch) u cz).not_ge (t.charge _ d e.le)
  have k := s.tie t.reach (P := Charged G a) (fun _ h => .inr h.1.touch) (iff_of_false n cz)
  exact ⟨d,fun v w => (t.fresh _ w).trans e.le,fun v w l => k.ge.trans (t.charge v w (e.le.trans l))⟩

end BK9.F.Credit

end

/-! ## FrontF -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

theorem Play.alone (h : Play G b E) (g : Minimum G) (w : Reaches G a b) : Alone G a E := by
  intro z m
  obtain ⟨x,s⟩ := h.enter g m
  exact ⟨_,w.step s,s.toH,erase_subset_erase _ h.opt.menu.sub⟩

theorem Top.no_charged (t : Top G a b) (g : Minimum G) (r : x ∈ removable G b.H 3) :
    ¬ Charged G a x := by
  intro h
  have al := t.reach.agree.groups
  have touch := (al.touch x).mp h.1.touch
  have step := t.reach.ready.repoint g r (.inr touch)
  have k : Top G a ⟨b.D,b.X,x⟩ := ⟨⟨t.reach.step step,t.orig⟩,t.fresh,t.charge⟩
  obtain ⟨E,w⟩ := step.target.play g (fun u => h.1.2.1 ((al.member _).mpr u))
  apply w.opt.menu.no_paths
  apply (w.alone g k.reach).paths g
  intro z m
  by_contra no
  obtain ⟨v,s⟩ := w.enter g m
  have l := k.keep s w.free (fun j => mem_compl.mp h.1.1 j.1) no
  have d := s.down k.reach (P := Charged G a) (fun _ f => .inr f.1.touch) h no
  exact d.not_ge (k.charge _ l.toDisplaced (l.fresh _ k.toDisplaced))

theorem Top.extra (t : Top G a b) (g : Minimum G) (r : x ∈ removable G b.H 3)
    (n : ¬ Belongs G a.X x) (p0 : Original G a p) (e : G.Adj p x) : Extra G a x := by
  refine ⟨n,?_⟩
  by_cases m : x ∈ a.D
  · exact .inl m
  exact .inr (by_contra fun h => t.no_charged g r
    ⟨⟨mem_compl.mpr m,n,p,p0,e.symm⟩,h⟩)

theorem Top.move (t : Top G a b) (s : Step G b c y z) (u : Original G a y)
    (v : Original G a z) : Top G a c := by
  have e := s.tie t.reach (P := Original G a) (fun _ k => .inl k.2) (iff_of_true u v)
  have f := s.tie t.reach (P := Fresh G a) (fun _ k => .inr k.2.2)
    (iff_of_false (fun p => p.2.1 u.2) (fun p => p.2.1 v.2))
  have h := s.tie t.reach (P := Charged G a) (fun _ k => .inr k.1.touch)
    (iff_of_false (fun p => p.1.2.1 u.2) (fun p => p.1.2.1 v.2))
  exact ⟨⟨t.reach.step s,fun _ a => (t.orig _ a).trans e.le⟩,
    fun _ a => (t.fresh _ a).trans f.le,fun _ a b => h.ge.trans (t.charge _ a (f.le.trans b))⟩
end BK9.F.Credit

end

/-! ## NoOld -/

section
open Finset
namespace BK9.F.Credit
open Reverse K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D J L Q P R T E S : Finset V} {x y z v p q : V} {X Y Z : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

open BK9.F.Parts

theorem Group.height (k : Group G X P) (g : Minimum G) (s : Stable G D X)
    (r : p ∈ removable G Dᶜ 3) (m : p ∈ P) (h : degIn G Dᶜ p = 3) :
    P ⊆ keys G P := by
  have z := (s.core g r k m).1
  intro x n
  by_cases j : x ∈ D
  · by_contra no
    have u := k.1.two_tips n (fun t => no (mem_keys.mpr ⟨n,t⟩))
    have c := (s.marks.nodes _ (k.trace g s.marks.nodes)).2.1
    have cap := k.1.one g (show P ∩ D ⊆ P from inter_subset_left) (fun _ a _ b => c.isClique a b)
    obtain ⟨y,v,off⟩ := exists_mem_notMem_of_card_lt_card (cap.trans_lt u)
    obtain ⟨ym,yk⟩ := mem_sdiff.mp v
    have outside : y ∈ Dᶜ := mem_compl.mpr fun yd => off (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ym,yd⟩,yk⟩)
    have e := ((mem_keys.mp z).2 _ ym (fun eq => yk (eq ▸ z))).symm
    exact yk (s.core g (low_propagates (s.split.1.not_three g) r h.le outside e) k ym).1
  by_cases t : x = p
  · exact t ▸ z
  have e := ((mem_keys.mp z).2 _ n t).symm
  exact (s.core g (low_propagates (s.split.1.not_three g) r h.le (mem_compl.mpr j) e) k n).1

theorem Group.old_count (k : Group G X P) (g : Minimum G) (s : Stable G D X) :
    (P \ D).card + 5 = P.card := by
  have c := (s.marks.nodes _ (k.trace g s.marks.nodes)).2.1
  simpa [c.card_eq] using card_sdiff_add_card_inter P D

theorem Group.small (k : Group G X P) (g : Minimum G) (no : ¬ Alternative G)
    (c : P ⊆ keys G P) : P.card ≤ 7 := by
  have := k.1.size g
  by_contra! n
  exact no (.inl ⟨P,fun _ i _ j => keys_clique G P _ (c i) _ (c j),by omega⟩)

theorem Displaced.new (t : Displaced G a b) (g : Minimum G) (no : ¬ Alternative G)
    (r : p ∈ removable G b.H 3) (h : Belongs G b.X p) : New G a p := by
  obtain ⟨P,k,m⟩ := h
  have aa := t.reach.choose_spec.start_ready.focus.stable
  have group := (t.reach.agree.groups P).mpr k
  have bound := group.old_count g aa
  have s := t.reach.ready.focus.stable
  obtain ⟨Q,E,Z,u,eq,_,mv⟩ := t.reach.ready.marked g r k m
  have sub : E ⊆ P := by
    rw [eq]
    exact (u.sub.trans inter_subset_left).trans (Parts.self u.six)
  have enough : (P \ a.D).card < E.card := by
    by_cases d : degIn G b.H p = 3
    · have c := k.height g s r m d
      have := k.small g no c
      rcases u.allOr with z|z
      · omega
      have := z.2 (by rw [← eq]; exact (show Q ⊆ P from eq ▸ Parts.self u.six).trans c)
      omega
    have v : Stable G ((insert p b.D).erase p) b.X := by rw [Board.outside (b := b) r]; exact s
    have j := (u.full v g (by rw [Board.outside (b := b) r]; exact r)
      (by rw [Board.outside (b := b) r]; exact d)).2
    have := k.1.size g
    omega
  obtain ⟨z,zm,n⟩ := exists_mem_notMem_of_card_lt_card enough
  have o : Original G a z := ⟨by_contra fun l => n (mem_sdiff.mpr ⟨sub zm,l⟩),P,group,sub zm⟩
  refine ⟨⟨?_,P,group,m⟩,_,_,t.reach.choose_spec,(mem_removable.mp r).1⟩
  by_contra j
  exact ((mv _ zm).up t.reach (P := Original G a) (fun _ v => .inl v.2)
    (fun w => j w.1) o).not_ge (t.orig _ (t.reach.step (mv _ zm)))
end BK9.F.Credit

end

/-! ## V5.Goal -/

section
open BK9

namespace V5

def NoMule : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Mule G → False

theorem via_minimality (h : NoMule) : BK9.Statement := by
  by_contra hn
  obtain ⟨V, i, j, G, d, m⟩ := BK9.exists_mule hn
  exact h V G m

theorem via_counterexample {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (g : BK9.Counterexample G) :
    ¬ BK9.Statement := by
  intro h
  exact g.not_colorable (h V G g.degree_le g.cliqueFree)

end V5

end

/-! ## Branch.Five -/

section
/-! The five-colour theorem of nested-013 for finite edge families without multiplicities. The ordinary graph case supplies exactly the input to reverse-006. -/
open Finset
namespace BK9.Branch
open Hyper
variable {V : Type} [DecidableEq V] {E : Finset (Finset V)} {T P : Finset V} {x y h : V}

variable {X Y Z R A B : Finset V} {a b c u v w t z : V}

theorem Base.Good.no_minus {D : Base E} (q : D.Good X) (nk : ¬ HasK6 E) (ih : Ind E)
    (c : K5Minus (rest E X) a b t x y) : False := by
  obtain ⟨ra,rb,rt,rx,dx,ry,dy,ne,ab,at',bt,ax,bx,tx,ay,by',ty⟩ := c
  have edge (i j : V) (m : ({i,j} : Finset V) ∈ rest E X) : OAdj E i j :=
    ⟨ne_of_pair_mem q.four.wf m,(mem_inside.mp m).1⟩
  have l := edge _ _ ab
  have r := edge _ _ at'
  have s := edge _ _ bt
  apply Fork.impossible (E := E) (x := x) (y := y) (T := {a,b,t})
  refine ⟨D.M,nk,ih,card_eq_three.mpr ⟨a,b,t,l.1,r.1,s.1,rfl⟩,?_,?_,
    (q.eligible rx dx).2.1,(q.eligible ry dy).2.1,?_,?_,ne⟩
  · intro i m j n d
    simp only [mem_insert,mem_singleton] at m n
    rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl
    · exact False.elim (d rfl)
    · exact l.2
    · exact r.2
    · exact l.symm.2
    · exact False.elim (d rfl)
    · exact s.2
    · exact r.symm.2
    · exact s.symm.2
    exact False.elim (d rfl)
  · intro i m
    apply rem_lift q.ind
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact ra.1
    · exact rb.1
    exact rt.1
  · intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact edge _ _ ax
    · exact edge _ _ bx
    exact edge _ _ tx
  · intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact edge _ _ ay
    · exact edge _ _ by'
    exact edge _ _ ty

theorem step [Fintype V] (h : Hyp E) (ih : Ind E) : HasK6 E := by
  by_contra nk
  obtain ⟨X₀,h₀⟩ := exists_cl3 h
  let D : Base E := ⟨h,X₀,h₀⟩
  obtain ⟨p⟩ := D.plan
  obtain ⟨X,x,A,B,b⟩ := p.best
  have w := walk b.good.four (p.guide X) b b.opt b.deg
  rcases k5minus_of_retInput b.good.four w with ⟨Q,s,c,r⟩|⟨_,_,_,_,_,k⟩
  · exact no_five h nk ih s (fun u m v n l => (mem_inside.mp (c u m v n l)).1)
      (fun _ i => rem_lift b.good.ind (r _ i))
  exact b.good.no_minus nk ih k

theorem five : Five := by
  intro V _ _ E
  induction E using (measure fun I : Finset (Finset V) => (verts I).card).wf.induction with
  | h E ih =>
    intro h
    exact step h (fun F lt => ih F lt)

end BK9.Branch

end

/-! ## Reverse.Final -/

section
/-! # B reverse-006

A BK9 counterexample of *globally* minimum order contains a seven-clique.
The size comparison runs over all BK9 counterexamples, with no restriction
on the number of edges or any additional clique restrictions.
-/

namespace BK9.Reverse

/-- The five-colour premise of the density argument, proved by induction. -/
theorem nested : Nested := Branch.nested_of_five Branch.five

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- B reverse-006. Every minimum-order BK9 counterexample contains a K₇. -/
theorem minimum_seven (g : Minimum G) : ∃ Q, G.IsNClique 7 Q := by
  classical
  exact minimum_seven_of_nested nested g

theorem reduction : Reduction := fun _ _ _ _ _ g => minimum_seven g

/-- Expanded version with only graph-theoretic hypotheses. -/
theorem seven_of_minimum_order
    (degree : ∀ v, G.degree v ≤ 9) (free : G.CliqueFree 9) (bad : ¬ G.Colorable 8)
    (smaller : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W < Fintype.card V →
      (∀ w, H.degree w ≤ 9) → H.CliqueFree 9 → H.Colorable 8) :
    ∃ Q, G.IsNClique 7 Q := by
  refine minimum_seven ⟨⟨degree,free,bad⟩,?_⟩
  intro W _ _ H _ h
  exact le_of_not_gt (fun lt =>
    h.not_colorable (smaller W H lt h.degree_le h.cliqueFree))

/-- If BK9 fails there is a minimum counterexample containing a seven-clique. -/
theorem obstruction (h : ¬ Statement) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      Minimum H ∧ ∃ Q, H.IsNClique 7 Q := by
  obtain ⟨W,i,_,H,d,m⟩ := exists_mule h
  exact ⟨W,i,H,d,minimum_of_mule m,minimum_seven (minimum_of_mule m)⟩

/-- The remaining cases for a global minimum are clique numbers seven and eight. -/
theorem remaining : Statement ↔ Excludes 7 ∧ Excludes 8 := by
  constructor
  · intro h
    have no (k : ℕ) : Excludes k := by
      intro W _ _ H _ m
      exact False.elim (m.not_colorable (h W H m.degree_le m.cliqueFree))
    exact ⟨no 7,no 8⟩
  · exact fun ⟨a,b⟩ => finish reduction a b

end BK9.Reverse

end

/-! ## Pins -/

section
open Finset BK9.Hyper
namespace Moon

variable {V : Type} [DecidableEq V]

/-- The vertices of Q index disjoint rows. N i lists the contacts of row i. -/
structure Rows (Q : Finset V) (N : V → Finset V) : Prop where
  size : ∀ i ∈ Q, (N i).card ≤ 2
  sep : ∀ i ∈ Q, ∀ j ∈ Q, ∀ v ∈ N i, v ∈ N j → i = j

def Sol (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v, c v < k) ∧
    (∀ e ∈ E, ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b) ∧
    ∃ f : Fin k ↪ V, (∀ a, f a ∈ Q) ∧ ∀ a, ∀ v ∈ N (f a), c v ≠ a.val

def Drop (N : V → Finset V) (v : V) : V → Finset V := fun i => (N i).erase v
def Can (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (k : ℕ) (v : V) :=
  Sol (del E v) Q (Drop N v) k
def deg (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (v : V) :=
  hdeg E v + if v ∈ Q.biUnion N then 1 else 0

structure Bound (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) : Prop where
  rows : Rows Q N
  wf : WF E
  fail : ¬ Sol E Q N 5
  exists_can : ∃ v, Can E Q N 5 v
  degree : ∀ v, Can E Q N 5 v → deg E Q N v ≤ 6
  matching : ∀ v a b, Can E Q N 5 v → deg E Q N v = 6 →
    Can E Q N 5 a → deg E Q N a = 6 → Can E Q N 5 b → deg E Q N b = 6 →
    OAdj E v a → OAdj E v b → a = b

def LowRows (E : Finset (Finset V)) (Q : Finset V) (N : V → Finset V) (S : Finset V) :=
  ∀ i ∈ S, ∀ v ∈ N i, Can E Q N 5 v → deg E Q N v ≤ 5

/-- The three uses in eight-highs §§1–2, one-exception and disjoint-six. -/
def Inner : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (E : Finset (Finset V))
    (Q : Finset V) (N : V → Finset V), Bound E Q N →
    ((Q.card = 7 ∧ (∃ i ∈ Q, (N i).card ≤ 1) ∧ LowRows E Q N Q) ∨
     (Q.card = 8 ∧ LowRows E Q N Q) ∨
     (Q.card = 8 ∧ ∃ i ∈ Q, (N i).card ≤ 1 ∧ LowRows E Q N (Q.erase i))) →
    ∃ P : Finset V, P.card = 6 ∧ OClique E P
end Moon

end

/-! ## Outer.Reference -/

section
/-! A reference argument on exterior three-sides. The relation L includes
every eligible vacancy over that exterior, irrespective of row allocation. -/
open Finset Relation BK9 BK9.Reverse BK9.K6Free
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {L : Finset V → V → Prop} {A B C M R S T : Finset V} {x y z p : V}

def Step (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V → V → Prop)
    (A B : Finset V) : Prop :=
  ∃ y p, L A y ∧ Permitted G univ (markSet G A y) p ∧ B = (insert y A).erase p

structure Law (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V → V → Prop) : Prop where
  min : Minimum G
  out : ∀ {B y}, L B y → y ∉ B
  active : ∀ {B y}, L B y → Active G (markSet G B y)
  closed : ∀ {B y}, L B y → ∀ {q w}, q ∈ markSet G B y → w ∈ B →
    G.Adj q w → w ∈ markSet G B y
  next : ∀ {B y p}, L B y → p ∈ markSet G B y → L ((insert y B).erase p) p
  small : ∀ {B y}, L B y → ∀ K, G.IsNClique 6 K → ¬ markSet G B y ⊆ K

def Terminal (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V → V → Prop)
    (A : Finset V) : Prop := ∀ B, ReflTransGen (Step G L) A B → ReflTransGen (Step G L) B A

structure Track (G : SimpleGraph V) [DecidableRel G.Adj] (B S T : Finset V) : Prop where
  label : Label G T S
  sub : T ⊆ B
  closed : ∀ {q w}, q ∈ T → w ∈ B → G.Adj q w → w ∈ T

theorem Law.start (a : Law G L) (h : L B y) (d : Permitted G univ (markSet G B y) p) :
    Track G ((insert y B).erase p) (roof G (markSet G B y)) ((markSet G B y).erase p) := by
  refine ⟨⟨_,_,a.active h,d,rfl,rfl⟩, erase_subset_erase p markSet_subset, ?_⟩
  intro q w qT wB e
  obtain ⟨ne,hw⟩ := mem_erase.mp wB
  refine mem_erase.mpr ⟨ne,?_⟩
  rcases mem_insert.mp hw with rfl|hw
  · exact self_mem_markSet
  exact a.closed h (mem_erase.mp qT).2 hw e

theorem Law.visit (a : Law G L) (h : L B y) (tr : Track G B S T)
    (hit : ∃ x ∈ T, G.Adj y x) : T ⊆ markSet G B y := by
  obtain ⟨v,hv,e⟩ := hit
  have m : v ∈ markSet G B y := mem_insert_of_mem (mem_anchors.mpr ⟨tr.sub hv,e⟩)
  intro x hx
  by_cases eq : v = x
  · exact eq ▸ m
  exact a.closed h m (tr.sub hx) (tr.label.three.isClique hv hx eq)

theorem Law.follow (a : Law G L) (tr : Track G B S T) (path : ReflTransGen (Step G L) B C) :
    ∃ U D, Track G C U D ∧ U ⊆ S := by
  induction path with
  | refl => exact ⟨_,_,tr,Subset.rfl⟩
  | tail _ e ih =>
    obtain ⟨U,D,t,us⟩ := ih
    obtain ⟨y,p,hy,per,rfl⟩ := e
    by_cases hit : ∃ x ∈ D, G.Adj y x
    · exact ⟨_,_,a.start hy per,(t.label.limits a.min (a.active hy) (a.visit hy t hit)).trans us⟩
    have pD : p ∉ D := by
      intro hp
      rcases mem_insert.mp per.1 with eq|hp'
      · exact a.out hy (eq ▸ t.sub hp)
      exact hit ⟨p,hp,(mem_anchors.mp hp').2⟩
    refine ⟨U,D,⟨t.label,fun x hx => mem_erase.mpr ⟨by grind,mem_insert_of_mem (t.sub hx)⟩,?_⟩,us⟩
    intro q w hq hw hqw
    rcases mem_insert.mp (mem_erase.mp hw).2 with rfl|wb
    · exact (hit ⟨q,hq,hqw.symm⟩).elim
    exact t.closed hq wb hqw

theorem Law.atRef (a : Law G L) (t : Terminal G L R)
    (r : ReflTransGen (Step G L) R B) (h : L B y) :
    ∃ D, Track G R (roof G (markSet G B y)) D := by
  have act := a.active h
  obtain ⟨p,_,per⟩ := act.release3 a.min (Subset.refl _) (by rw [act.four.card_eq]; decide)
  have step : Step G L B ((insert y B).erase p) := ⟨y,p,h,per,rfl⟩
  obtain ⟨U,D,w,u⟩ := a.follow (a.start h per) (t _ (r.tail step))
  obtain ⟨U',D',w',u'⟩ := a.follow w r
  have hit : ∃ x ∈ D', G.Adj y x := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D'.card by rw [w'.label.three.card_eq]; decide)
    have ne : x ≠ y := by rintro rfl; exact a.out h (w'.sub hx)
    exact ⟨x,hx,(mem_roof.mp (u (u' (w'.label.sub hx))) y self_mem_markSet ne).symm⟩
  have eq := Subset.antisymm u ((w'.label.limits a.min act (a.visit h w' hit)).trans u')
  exact ⟨D,eq ▸ w⟩

theorem Law.release (a : Law G L) (h : L B y) (l : Label G T (roof G (markSet G B y))) :
    ∃ p ∈ T, Permitted G univ (markSet G B y) p := by
  have b := a.active h
  have i := card_le_card (union_subset l.sub b.inside)
  have k := card_union_add_card_inter T (markSet G B y)
  rw [l.three.card_eq,b.four.card_eq] at k
  by_cases m : 3 ≤ (T ∩ markSet G B y).card
  · obtain ⟨v,hv,w⟩ := b.release3 a.min inter_subset_right m
    exact ⟨v,(mem_inter.mp hv).1,w⟩
  by_cases n : (roof G (markSet G B y)).card = 5
  · obtain ⟨v,hv,w⟩ := b.release2 a.min inter_subset_right
      (by omega : 2 ≤ (T ∩ markSet G B y).card) n
    exact ⟨v,(mem_inter.mp hv).1,w⟩
  rcases l.large b (by omega) with ⟨K,kc,s⟩|s
  · exact (a.small h K kc s).elim
  exact b.release3 a.min s (by rw [l.three.card_eq])

def Paired (G : SimpleGraph V) (L : V → Prop) : Prop :=
  ∀ x y z, L x → L y → L z → G.Adj x y → G.Adj x z → y = z

theorem Law.paired (a : Law G L) (t : Terminal G L R)
    (r : ReflTransGen (Step G L) R B) (all : ∀ x, L B x → x ∈ R) :
    Paired G (L B) := by
  intro x y z hx hy hz xy xz
  have b := a.active hx
  obtain ⟨D,d⟩ := a.atRef t r hx
  have dx : x ∈ D := by
    by_contra no
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < D.card by rw [d.label.three.card_eq]; decide)
    exact no (d.closed hp (all x hx) (d.label.universal hp (b.inside self_mem_markSet)
      (by grind)).symm)
  have dy := d.closed dx (all y hy) xy
  have dz := d.closed dx (all z hz) xz
  let M := markSet G B x
  have ym : y ∉ M := by
    intro e
    exact a.out hy ((mem_insert.mp (markSet_subset e)).resolve_left xy.ne')
  have zm : z ∉ M := by
    intro e
    exact a.out hz ((mem_insert.mp (markSet_subset e)).resolve_left xz.ne')
  by_contra ne
  have k := b.four.insert (a := y) (fun v hv => mem_roof.mp (d.label.sub dy) v hv (by grind))
  refine a.small hx (insert z (insert y M)) ?_ ((subset_insert ..).trans (subset_insert ..))
  refine k.insert ?_
  intro v hv
  have zv : z ≠ v := by grind
  rcases mem_insert.mp hv with rfl|vm
  · exact (d.label.three.isClique dy dz ne).symm
  exact mem_roof.mp (d.label.sub dz) _ vm zv

theorem Law.keep (a : Law G L) (h : ∃ y, L B y) (r : ReflTransGen (Step G L) B C) :
    ∃ y, L C y := by
  induction r with
  | refl => exact h
  | tail _ e _ =>
    obtain ⟨y,p,hy,per,rfl⟩ := e
    exact ⟨p,a.next hy per.1⟩

theorem Law.terminal (a : Law G L) (h : ∃ y, L B y) :
    ∃ R, Terminal G L R ∧ ∃ y, L R y := by
  obtain ⟨R,r,t⟩ := exists_terminal (Step G L) B
  exact ⟨R,t,a.keep h r⟩

theorem Law.pass (a : Law G L) (t : Terminal G L R) (h : ∃ y, L R y) :
    ∃ B, Terminal G L B ∧ (∃ y, L B y) ∧ (∀ x, L B x → x ∈ R) ∧ Paired G (L B) := by
  classical
  let K := univ.filter (ReflTransGen (Step G L) R)
  obtain ⟨B,b,best⟩ := exists_min_image K (fun s => (s ∩ R).card)
    ⟨R,mem_filter.mpr ⟨mem_univ _,ReflTransGen.refl⟩⟩
  have r := (mem_filter.mp b).2
  have all : ∀ x, L B x → x ∈ R := by
    intro x hx
    by_contra n
    obtain ⟨D,d⟩ := a.atRef t r hx
    obtain ⟨p,hp,u⟩ := a.release hx d.label
    have st : Step G L B ((insert x B).erase p) := ⟨x,p,hx,u,rfl⟩
    have pr := d.sub hp
    have pb : p ∈ B := (mem_insert.mp (markSet_subset u.1)).resolve_left (by grind)
    have inc : (insert x B).erase p ∩ R ⊆ (B ∩ R).erase p := by
      intro v hv
      simp only [mem_inter,mem_erase,mem_insert] at *
      grind
    have le := (best _ (mem_filter.mpr ⟨mem_univ _,r.tail st⟩)).trans (card_le_card inc)
    exact (not_lt.mpr le) (card_erase_lt_of_mem (mem_inter.mpr ⟨pb,pr⟩))
  exact ⟨B,fun _ e => (t _ (r.trans e)).trans r,a.keep h r,all,a.paired t r all⟩

end Moon

end

/-! ## Outer.Sparse -/

section
open Finset BK9.Hyper
namespace Moon
variable {V : Type} [DecidableEq V] {Q : Finset V} {N : V → Finset V}
  {E : Finset (Finset V)} {i j : V}

omit [DecidableEq V] in
theorem Rows.mono {P : Finset V} (a : Rows Q N) (s : P ⊆ Q) :
    Rows P N := ⟨fun i h => a.size i (s h), fun i h j k => a.sep i (s h) j (s k)⟩

theorem Can.mono {P : Finset V} {k} {v : V} (c : Can E P N k v) (s : P ⊆ Q) :
    Can E Q N k v := by
  obtain ⟨f,b,d,t,h,e⟩ := c
  exact ⟨f,b,d,t,fun a => s (h a),e⟩

theorem solve_two {c : V → ℕ} (rows : Rows Q N) (sz : 5 ≤ Q.card)
    (u : i ∈ Q) (v : j ∈ Q) (ne : i ≠ j)
    (p : ((N i).image c).card ≤ 1) (q : ((N j).image c).card ≤ 1)
    (d : Disjoint ((N i).image c) ((N j).image c))
    (b : ∀ x, c x < 5) (e : ∀ t ∈ E, ∃ a ∈ t, ∃ b ∈ t, c a ≠ c b) :
    Sol E Q N 5 := by
  let f := fun a : Fin 5 => Q.filter fun l => a.val ∉ (N l).image c
  have hall : ∀ s : Finset (Fin 5), s.card ≤ (s.biUnion f).card := by
    intro s
    have use (l : V) (hl : l ∈ Q) (small : ((N l).image c).card < s.card) :
        l ∈ s.biUnion f := by
      rw [← card_image_of_injective _ Fin.val_injective] at small
      obtain ⟨x,h,n⟩ := exists_mem_notMem_of_card_lt_card small
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hl,n⟩⟩
    by_cases t : 3 ≤ s.card
    · have w : Q ⊆ s.biUnion f := fun l h =>
        use l h (lt_of_le_of_lt (card_image_le.trans (rows.size l h)) t)
      exact (show s.card ≤ 5 by simpa using card_le_univ s).trans (sz.trans (card_le_card w))
    by_cases t' : 2 ≤ s.card
    · exact le_trans (show s.card ≤ 2 by omega) (one_lt_card.mpr
        ⟨i,use i u (by omega),j,use j v (by omega),ne⟩)
    by_cases w : s.card = 0
    · omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
    have : (s.biUnion f).Nonempty := by
      by_cases m : a.val ∈ (N i).image c
      · exact ⟨j,mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨v,disjoint_left.mp d m⟩⟩⟩
      exact ⟨i,mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨u,m⟩⟩⟩
    have := card_pos.mpr this
    omega
  obtain ⟨g,inj,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective f).mp hall
  exact ⟨c,b,e,⟨g,inj⟩,fun a => (mem_filter.mp (ok a)).1,
    fun a x hx eq => (mem_filter.mp (ok a)).2 (mem_image.mpr ⟨x,hx,eq⟩)⟩

theorem sparse_delete (rows : Rows Q N) (sz : 5 ≤ Q.card) (col : HCol E 5)
    (hi : i ∈ Q) (sm : (N i).card ≤ 1) : ∃ v, Can E Q N 5 v := by
  obtain ⟨c,b,e⟩ := col
  obtain ⟨j,hj,ji⟩ := exists_mem_ne (show 1 < Q.card by omega) i
  have take (v : V) (p : ((Drop N v i).image c).card ≤ 1)
      (q : ((Drop N v j).image c).card ≤ 1)
      (d : Disjoint ((Drop N v i).image c) ((Drop N v j).image c)) :
      ∃ v, Can E Q N 5 v := by
    have sub (l : V) : Drop N v l ⊆ N l := erase_subset _ _
    have dr : Rows Q (Drop N v) :=
      ⟨fun l h => (card_le_card (sub l)).trans (rows.size l h),
       fun l h m k x u w => rows.sep _ h _ k x (sub _ u) (sub _ w)⟩
    exact ⟨v,solve_two dr sz hi hj ji.symm p q d b (fun t ht => e t (mem_del.mp ht).1)⟩
  have p (v : V) : ((Drop N v i).image c).card ≤ 1 :=
    card_image_le.trans ((card_le_card (erase_subset _ _)).trans sm)
  by_cases small : ((N j).image c).card ≤ 1
  · obtain ⟨v,hv⟩ : ∃ v, (N i).erase v = ∅ := by
      by_cases eq : (N i).card = 0
      · exact ⟨i,by simp [card_eq_zero.mp eq]⟩
      obtain ⟨x,k⟩ := card_eq_one.mp (show (N i).card = 1 by omega)
      exact ⟨x,by simp [k]⟩
    exact take v (p v) ((card_le_card (image_mono c (erase_subset _ _))).trans small)
      (by simp [Drop,hv])
  have two := rows.size _ hj
  have inj : Set.InjOn c ↑(N j) := injOn_of_card_image_eq (by
    have l := card_image_le (s := N j) (f := c)
    omega)
  have choose (v : V) (hv : v ∈ N j) (good : ∀ x ∈ N i, ∀ y ∈ N j, c x = c y → y = v) :
      ∃ v, Can E Q N 5 v := by
    apply take v (p v) (card_image_le.trans (by unfold Drop; rw [card_erase_of_mem hv]; omega))
    rw [disjoint_left]
    intro z a h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    exact (mem_erase.mp hy).1 (good x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 eq.symm)
  by_cases k : ∃ x ∈ N i, ∃ y ∈ N j, c x = c y
  · obtain ⟨x,hx,y,hy,eq⟩ := k
    apply choose _ hy
    intro w hw z hz ew
    have := card_le_one.mp sm _ hw _ hx
    subst w
    exact inj hz hy (ew.symm.trans eq)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N j).card by
    have l := card_image_le (s := N j) (f := c)
    omega)
  exact choose y hy (fun x a z h b => (k ⟨x,a,z,h,b⟩).elim)

end Moon

end

/-! ## Outer.Finish -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.Hyper
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {L : Finset V → V → Prop} {B C Q E S : Finset V} {x y z p : V}

def ext (Q B : Finset V) := (Q ∪ B)ᶜ

def Full (G : SimpleGraph V) [DecidableRel G.Adj] (Q E : Finset V) :=
  Q.filter (fun i => degIn G E i = 2)

omit [Fintype V] in
theorem deg_sub {N : V → Finset V} {W : Finset (Finset V)} (s : S ⊆ Q) (v : V) :
    deg W S N v ≤ deg W Q N v := by
  unfold deg
  split_ifs with a b
  · exact le_rfl
  · obtain ⟨i,hi,h⟩ := mem_biUnion.mp a
    exact (b (mem_biUnion.mpr ⟨i,s hi,h⟩)).elim
  all_goals omega

structure Projection (G : SimpleGraph V) [DecidableRel G.Adj] (Q B : Finset V)
    (live : V → Prop) : Prop where
  rows : Rows Q (anchors G (ext Q B))
  col : ColOn G (ext Q B) 5
  many : 7 ≤ (Full G Q (ext Q B)).card
  fail : ¬ Sol (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) 5
  can : ∃ v, Can (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) 5 v
  bound : ∀ v, Can (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) 5 v →
    deg (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) v ≤ 6
  high : ∀ v, Can (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) 5 v →
    deg (edgeFam G (ext Q B)) Q (anchors G (ext Q B)) v = 6 → live v

variable {l : V → Prop}

theorem Projection.restrict (a : Projection G Q B l) (m : Paired G l) (s : S ⊆ Q)
    (c : ∃ v, Can (edgeFam G (ext Q B)) S (anchors G (ext Q B)) 5 v) :
    Bound (edgeFam G (ext Q B)) S (anchors G (ext Q B)) := by
  have hi (v : V) (u : Can (edgeFam G (ext Q B)) S (anchors G (ext Q B)) 5 v)
      (d : deg (edgeFam G (ext Q B)) S (anchors G (ext Q B)) v = 6) : l v :=
    a.high v (u.mono s) (le_antisymm (a.bound v (u.mono s)) (d ▸ deg_sub s v))
  refine ⟨a.rows.mono s,wf_edgeFam _,?_,c,fun v u => (deg_sub s v).trans (a.bound v (u.mono s)),?_⟩
  · rintro ⟨f,b,h,g,u,k⟩
    exact a.fail ⟨f,b,h,g,fun x => s (u x),k⟩
  intro v x y hv dv hx dx hy dy vx vy
  exact m _ _ _ (hi _ hv dv) (hi _ hx dx) (hi _ hy dy)
    (oadj_edgeFam_iff.mp vx).2.2 (oadj_edgeFam_iff.mp vy).2.2

structure Setting (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) : Prop where
  min : Minimum G
  eight : G.IsNClique 8 Q
  no : ∀ K, G.IsNClique 6 K → Disjoint Q K → False

theorem Setting.contacts (a : Setting G Q) (hi : x ∈ Q) :
    degIn G Qᶜ x ≤ 2 := by
  have e := clique_deg a.eight hi
  have d := degIn_union (G := G) (v := x) (disjoint_compl_right (a := Q))
  have u := (degIn_le_degree (G := G) (Q ∪ Qᶜ) x).trans (a.min.degree_le x)
  omega

theorem Projection.protect (a : Projection G Q B l) (g : Setting G Q)
    (r : ∀ x, l x → x ∈ C) (s : S ⊆ Q) {D : Finset V}
    (d : D ⊆ Full G Q (ext Q C)) :
    LowRows (edgeFam G (ext Q B)) S (anchors G (ext Q B)) D := by
  intro i hi v hv cv
  apply Nat.le_of_lt_succ
  have u := cv.mono s
  by_contra! h
  have vc := r _ (a.high _ u (le_antisymm (a.bound _ u) (h.trans (deg_sub s v))))
  obtain ⟨q,n⟩ := mem_filter.mp (d hi)
  have le : ext Q C ⊆ Qᶜ := by simp [ext]
  have eq : anchors G (ext Q C) i = anchors G Qᶜ i :=
    eq_of_subset_of_card_le (filter_subset_filter _ le) ((g.contacts q).trans (ge_of_eq n))
  obtain ⟨mem,adj⟩ := mem_anchors.mp hv
  have hq : v ∈ Qᶜ := by simp [ext] at mem; simp [mem.1]
  have : v ∈ ext Q C := (mem_anchors.mp (eq.symm ▸ (show v ∈ anchors G Qᶜ i from
    mem_anchors.mpr ⟨hq,adj⟩))).1
  simp [ext,vc] at this

theorem Setting.ban (g : Setting G Q) (i : Inner)
    (h : Bound (edgeFam G (ext Q B)) S (anchors G (ext Q B)))
    (o : (S.card = 7 ∧ (∃ x ∈ S, (anchors G (ext Q B) x).card ≤ 1) ∧
            LowRows (edgeFam G (ext Q B)) S (anchors G (ext Q B)) S) ∨
         (S.card = 8 ∧ LowRows (edgeFam G (ext Q B)) S (anchors G (ext Q B)) S) ∨
         (S.card = 8 ∧ ∃ x ∈ S, (anchors G (ext Q B) x).card ≤ 1 ∧
            LowRows (edgeFam G (ext Q B)) S (anchors G (ext Q B)) (S.erase x))) : False := by
  obtain ⟨K,n,c⟩ := i _ _ _ _ h o
  obtain ⟨sub,k⟩ := isNClique_of_oclique_edgeFam n c
  refine g.no _ k (disjoint_left.mpr ?_)
  intro v vq vk
  have := sub vk
  simp [ext,vq] at this

theorem Setting.allFull (g : Setting G Q) (i : Inner)
    (a : Projection G Q B l) (m : Paired G l) (r : ∀ x, l x → x ∈ C)
    (sz : 7 ≤ (Full G Q (ext Q C)).card) : Q ⊆ Full G Q (ext Q B) := by
  let S := Full G Q (ext Q C)
  have sub : S ⊆ Q := filter_subset _ _
  have n := g.eight.card_eq
  have b := a.restrict m (Subset.refl _) a.can
  by_cases eq : Q ⊆ S
  · exact (g.ban i b (.inr (.inl ⟨n,a.protect g r (Subset.refl _) eq⟩))).elim
  obtain ⟨u,uq,us⟩ := not_subset.mp eq
  have ss : S ⊆ Q.erase u := fun v h => mem_erase.mpr ⟨by grind,sub h⟩
  have card : (Q.erase u).card = 7 := by rw [card_erase_of_mem uq,n]
  have e := eq_of_subset_of_card_le ss (by rw [card]; exact sz)
  have sc : S.card = 7 := e ▸ card
  intro x hx
  apply mem_filter.mpr
  refine ⟨hx,?_⟩
  have two : degIn G (ext Q B) x ≤ 2 := a.rows.size x hx
  by_contra h
  have sm : (anchors G (ext Q B) x).card ≤ 1 := by change degIn G (ext Q B) x ≤ 1; omega
  by_cases xs : x ∈ S
  · have del := sparse_delete (a.rows.mono sub) (by omega) (hcol_edgeFam_of_colOn (by decide) a.col) xs sm
    exact g.ban i (a.restrict m sub del) (.inl ⟨sc,⟨x,xs,sm⟩,a.protect g r sub (Subset.refl _)⟩)
  have xu : x = u := by grind
  subst x
  exact g.ban i b (.inr (.inr ⟨n,u,uq,sm,a.protect g r (Subset.refl _) (by rw [← e])⟩))

def Exterior : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset V), Setting G Q → ∃ L : Finset V → V → Prop, Law G L ∧
    (∃ B y, L B y) ∧ ∀ B, (∃ y, L B y) → Paired G (L B) → Projection G Q B (L B)

theorem disjoint_of_parts (outer : Exterior) (inner : Inner)
    (g : Minimum G) (h : G.IsNClique 8 Q) : ∃ K, G.IsNClique 6 K ∧ Disjoint Q K := by
  by_contra! no
  have a : Setting G Q := ⟨g,h,no⟩
  obtain ⟨L,w,⟨_,y,k⟩,proj⟩ := outer V G Q a
  obtain ⟨R,t,e⟩ := w.terminal ⟨y,k⟩
  obtain ⟨A,ta,ea,_,ma⟩ := w.pass t e
  obtain ⟨B,tb,eb,ab,mb⟩ := w.pass ta ea
  have full := a.allFull inner (proj _ eb mb) mb ab (proj _ ea ma).many
  obtain ⟨C,_,ec,bc,mc⟩ := w.pass tb eb
  have p := proj _ ec mc
  exact a.ban inner (p.restrict mc (Subset.refl _) p.can)
    (.inr (.inl ⟨h.card_eq,p.protect a bc (Subset.refl _) full⟩))
end Moon

end

/-! ## Outer.Core -/

section
open Finset BK9 BK9.Reverse BK9.K6Free BK9.GallaiForest
namespace Moon
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B C D E H J L Q R S T : Finset V} {v w x y z p h : V} {k : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem crit_conn_off (u : Crit G k H) (c : CliqueOn G Q) : ConnOn G (H \ Q) := by
  classical
  intro x hx y hy
  by_contra no
  let A := (H \ Q).filter (Reach G (H \ Q) x)
  have xa : x ∈ A := mem_filter.mpr ⟨hx,.refl⟩
  have ya : y ∉ A := fun m => no (mem_filter.mp m).2
  let D := H ∩ Q
  have yh : y ∉ D := fun n => (mem_sdiff.mp hy).2 (mem_inter.mp n).2
  have ad : A ⊆ H \ Q := filter_subset _ _
  have dh : D ⊆ H := inter_subset_left
  have dq : D ⊆ Q := inter_subset_right
  have ax : x ∉ D := fun e => (mem_sdiff.mp hx).2 (dq e)
  have e : A ∪ D ⊆ H.erase y := by
    intro a ha
    rcases mem_union.mp ha with s|s
    · exact mem_erase.mpr ⟨by grind,(mem_sdiff.mp (ad s)).1⟩
    exact mem_erase.mpr ⟨by grind,dh s⟩
  obtain ⟨f,b,r⟩ := (u.2 y (mem_sdiff.mp hy).1).mono e
  obtain ⟨g,b',r'⟩ := u.2 x (mem_sdiff.mp hx).1
  have de : D ⊆ H.erase x := fun _ ha => mem_erase.mpr ⟨by grind,dh ha⟩
  let F : D → Fin k := fun i => ⟨f i,b i (mem_union_right _ i.property)⟩
  let P : D → Fin k := fun i => ⟨g i,b' i (de i.property)⟩
  have fi : Function.Injective F := by
    intro i j eq
    exact Subtype.ext (by
      by_contra ne
      exact r _ (mem_union_right _ i.property) _ (mem_union_right _ j.property)
        (c _ (dq i.property) _ (dq j.property) ne) (congrArg Fin.val eq))
  have pi' : Function.Injective P := by
    intro i j eq
    exact Subtype.ext (by
      by_contra ne
      exact r' _ (de i.property) _ (de j.property)
        (c _ (dq i.property) _ (dq j.property) ne) (congrArg Fin.val eq))
  obtain ⟨σ,agree⟩ := Equiv.Perm.exists_extending_pair F P fi pi'
  let d := fun v => if hv : v ∈ A then (σ ⟨f v,b v (mem_union_left _ hv)⟩).val else g v
  have same (v) (hv : v ∈ A ∪ D) : d v = (σ ⟨f v,b v hv⟩).val := by
    unfold d
    split
    · rfl
    next hn =>
      exact congrArg Fin.val (agree ⟨v,(mem_union.mp hv).resolve_left hn⟩).symm
  have off (v) (hv : v ∈ H) (n : v ∉ A) : v ∈ H.erase x := mem_erase.mpr ⟨by grind,hv⟩
  have inside (v w) (hv : v ∈ A) (hw : w ∈ H) (adj : G.Adj v w) : d v ≠ d w := by
    have m : w ∈ A ∪ D := by
      by_cases q : w ∈ Q
      · exact mem_union_right _ (mem_inter.mpr ⟨hw,q⟩)
      have m := mem_sdiff.mpr ⟨hw,q⟩
      exact mem_union_left _ (mem_filter.mpr ⟨m,((mem_filter.mp hv).2).tail ⟨adj,m⟩⟩)
    rw [same v (mem_union_left _ hv),same w m]
    exact fun eq => r v (mem_union_left _ hv) w m adj
      (congrArg Fin.val (σ.injective (Fin.ext eq)))
  refine u.1 ⟨d,fun v hv => ?_,fun v hv w hw a => ?_⟩
  · unfold d
    split
    · exact Fin.isLt _
    next hn => exact b' _ (off _ hv hn)
  by_cases va : v ∈ A
  · exact inside _ _ va hw a
  by_cases wa : w ∈ A
  · exact (inside _ _ wa hv a.symm).symm
  simpa [d,va,wa] using r' _ (off _ hv va) _ (off _ hw wa) a

omit [DecidableEq V] [Fintype V] in
theorem restrict_deg (s : B ⊆ A) (h : degIn G A v ≤ degIn G B v)
    (wA : w ∈ A) (a : G.Adj v w) : w ∈ B := by
  have eq : anchors G B v = anchors G A v :=
    eq_of_subset_of_card_le (filter_subset_filter _ s) h
  have u : w ∈ anchors G B v := by rw [eq]; exact mem_anchors.mpr ⟨wA,a⟩
  exact (mem_anchors.mp u).1

omit [Fintype V] in
theorem propagation (u : Crit G k H) (s : H ⊆ J) (c : CliqueOn G Q)
    (e : h ∈ H \ Q) (hc : ColOn G (J.erase h) k)
    (b : ∀ x ∈ J, x ∉ Q → ColOn G (J.erase x) k → degIn G J x ≤ k) :
    ∀ v ∈ H \ Q, ColOn G (J.erase v) k ∧ degIn G H v = k ∧ degIn G J v = k := by
  have no : ¬ ColOn G J k := fun a => u.1 (a.mono s)
  have reach (v : V) (r : Reach G (H \ Q) h v) : ColOn G (J.erase v) k := by
    induction r with
    | refl => exact hc
    | tail h1 h2 ih =>
      have m := mem_sdiff.mp (Reach.mem h1 e)
      exact colOn_erase_of_adj no ih (b _ (s m.1) m.2 ih) (s (mem_sdiff.mp h2.2).1) h2.1
  intro v hv
  have t := reach v (crit_conn_off u c _ e _ hv)
  obtain ⟨m,n⟩ := mem_sdiff.mp hv
  have h1 := b _ (s m) n t
  have h2 := u.le_degIn m
  have h3 := degIn_mono (G := G) s v
  exact ⟨t,by omega,by omega⟩

omit [DecidableEq V] in
theorem Setting.clique (g : Setting G Q) : CliqueOn G Q :=
  fun _ a _ b => g.eight.isClique a b

theorem Setting.separate (g : Setting G Q) (hv : v ∉ Q)
    (hx : x ∈ Q) (hy : y ∈ Q) (a : G.Adj v x) (b : G.Adj v y) : x = y :=
  card_le_one.mp (g.min.childMinimal.degIn_eight_le_one Q g.eight v hv)
    _ (mem_anchors.mpr ⟨hx,a⟩) _ (mem_anchors.mpr ⟨hy,b⟩)

theorem Setting.split_core (g : Setting G Q) (k3 : 3 ≤ k) (u : Crit G k H)
    (low : ∀ v ∈ H \ Q, degIn G H v = k) (vH : v ∈ H \ Q) (q : (H ∩ Q).card ≤ k) :
    (Disjoint H Q ∧ G.IsNClique (k+1) H) ∨
    ((H ∩ Q).card = k ∧ ∀ x ∈ H ∩ Q, 1 ≤ degIn G (H \ Q) x) := by
  have e : (H ∩ Q) ∪ (H \ Q) = H := by ext; simp
  have dec (x : V) : degIn G H x = degIn G (H ∩ Q) x + degIn G (H \ Q) x :=
    by simpa only [e] using degIn_union (G := G) (show Disjoint (H ∩ Q) (H \ Q) by simp [disjoint_left]; grind) x
  have t : CliqueOn G (H ∩ Q) := fun _ hx _ hy => g.clique _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2
  by_cases n : (H ∩ Q).card = k
  · refine .inr ⟨n,fun x hx => ?_⟩
    have := t.degIn_add_one hx
    have := dec x
    have := u.le_degIn (mem_inter.mp hx).1
    omega
  have c : G.IsNClique (k+1) H := u.clique_of_degIn_le k3 (by
    intro x hx
    by_cases hq : x ∈ Q
    · have := t.degIn_add_one (mem_inter.mpr ⟨hx,hq⟩)
      have := dec x
      have st : H \ Q ⊆ Qᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
      have := (degIn_mono st x).trans (g.contacts hq)
      omega
    exact (low _ (mem_sdiff.mpr ⟨hx,hq⟩)).le)
  refine .inl ⟨disjoint_left.mpr ?_,c⟩
  intro x hx xq
  have cs : H.erase x ⊆ Qᶜ := by
    intro y hy
    apply mem_compl.mpr
    intro yq
    obtain ⟨m,n⟩ := mem_sdiff.mp vH
    exact (mem_erase.mp hy).1 (g.separate n yq xq
      (c.isClique m (mem_erase.mp hy).2 (by grind)) (c.isClique m hx (by grind)))
  have le := (le_degIn_of_subset (G := G) cs (fun y hy =>
    c.isClique hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)).trans (g.contacts xq)
  rw [card_erase_of_mem hx,c.card_eq] at le
  omega

end Moon

end

/-! ## Rows -/

section
open Finset
namespace BK9.F
open Reverse MuleLemmas MuleLists
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K R : Finset V} {a b : V}

theorem equal_lists (m : Minimum G) (n : K.card = 6) {c : V → ℕ}
    (hc : Good G c (univ \ K)) (limit : ∀ v ∈ K, (seen G c (univ \ K) v).card ≤ 3) :
    ∃ B : Finset ℕ, B.card = 3 ∧ ∀ v ∈ K, seen G c (univ \ K) v = B := by
  let L (i : K) := range 8 \ seen G c (univ \ K) i.val
  have fail : ¬ ∀ S : Finset K, S.card ≤ (S.biUnion L).card := by
    intro h
    obtain ⟨f,i,l⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp h
    exact m.crit.1 (fill hc i l)
  push Not at fail
  obtain ⟨S,hs⟩ := fail
  let P := S.biUnion L
  have sub (v : K) (h : v ∈ S) : L v ⊆ P := subset_biUnion_of_mem _ h
  have le (v : K) : 5 ≤ (L v).card := by
    have b := limit v v.property
    have := le_card_sdiff (seen G c (univ \ K) v.val) (range 8)
    rw [card_range] at this
    unfold L
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have p := (le i).trans (card_le_card (sub _ hi))
  have sn := card_le_univ S
  rw [Fintype.card_coe,n] at sn
  change P.card < S.card at hs
  have five : P.card = 5 := by omega
  have full : S = univ := eq_univ_of_card _ (by rw [Fintype.card_coe,n]; omega)
  have eq (v : K) : L v = P := eq_of_subset_of_card_le (sub v (by rw [full]; simp))
    (five.le.trans (le v))
  refine ⟨range 8 \ P,?_,?_⟩
  · rw [card_sdiff_of_subset (show P ⊆ range 8 by rw [← eq i]; exact sdiff_subset),
      card_range,five]
  · intro v hv
    rw [← eq ⟨v,hv⟩]
    have within : seen G c (univ \ K) v ⊆ range 8 := by
      intro d hd
      obtain ⟨u,hu,_,rfl⟩ := mem_seen.mp hd
      exact mem_range.mpr (hc.1 u hu)
    change _ = range 8 \ (range 8 \ seen G c (univ \ K) v)
    ext d
    simp only [mem_sdiff]
    have := @within d
    tauto

structure Near (G : SimpleGraph V) (K : Finset V) (a b : V) : Prop where
  core : G.IsNClique 6 K
  miss : ¬ G.Adj a b
  ne : a ≠ b
  adj : ∀ v ∈ K, G.Adj a v ∧ G.Adj b v

def rest (K : Finset V) (a b : V) := (univ \ K) \ {a,b}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Near.out (u : Near G K a b) : a ∉ K ∧ b ∉ K :=
  ⟨fun m => (u.adj a m).1.ne rfl,fun m => (u.adj b m).2.ne rfl⟩

theorem Near.count (u : Near G K a b) {v : V} (h : v ∈ K) :
    degIn G (rest K a b) v + 7 = G.degree v := by
  have sub : ({a,b} : Finset V) ⊆ univ \ K :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,u.out.1⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,u.out.2⟩))
  have d := degIn_union (G := G) (sdiff_disjoint (s := ({a,b} : Finset V)) (t := univ \ K)) v
  rw [sdiff_union_of_subset sub] at d
  have both : degIn G {a,b} v = 2 := by
    simp [degIn,anchors,filter_insert,filter_singleton,(u.adj _ h).1.symm,(u.adj _ h).2.symm,u.ne]
  have := outer u.core h
  unfold rest
  omega

/-- B007 for six cores. The two colours are common to every row, for
every exterior colouring. -/
theorem Near.rows (u : Near G K a b) (m : Minimum G) {c : V → ℕ}
    (hc : Good G c (rest K a b)) :
    ∃ B : Finset ℕ, B.card = 2 ∧ ∀ v ∈ K, seen G c (rest K a b) v = B := by
  let R := rest K a b
  have bound (v : V) (h : ∀ i ∈ K, G.Adj v i) : (seen G c R v).card ≤ 3 := by
    have d := deg_compl m.childMinimal K v
    have l := le_degIn_of_subset (G := G) (v := v) (Subset.refl K) h
    rw [u.core.card_eq] at l
    exact (card_seen_le _ _ _).trans ((degIn_mono (show R ⊆ univ \ K from sdiff_subset) v).trans
      (by omega))
  have both := card_union_le (seen G c R a) (seen G c R b)
  have := bound a (fun i h => (u.adj i h).1)
  have := bound b (fun i h => (u.adj i h).2)
  obtain ⟨d,hd,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (seen G c R a ∪ seen G c R b).card < (range 8).card by rw [card_range]; omega)
  obtain ⟨g,old,good,ga,gb⟩ := colour_pair hc (show a ∉ rest K a b by simp [rest])
    (show b ∉ rest K a b by simp [rest]) u.ne u.miss (mem_range.mp hd)
    (fun h => hn (mem_union_left _ h)) (fun h => hn (mem_union_right _ h))
  have split : rest K a b ∪ {a,b} = univ \ K := sdiff_union_of_subset
    (insert_subset (mem_sdiff.mpr ⟨mem_univ _,u.out.1⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,u.out.2⟩)))
  rw [split] at good
  have row (v) (hv : v ∈ K) : seen G g (univ \ K) v = insert d (seen G c R v) := by
    ext i
    constructor
    · intro hi
      obtain ⟨y,yh,vy,rfl⟩ := mem_seen.mp hi
      rw [← split] at yh
      rcases mem_union.mp yh with h|h
      · exact mem_insert_of_mem (mem_seen.mpr ⟨y,h,vy,(old y h).symm⟩)
      rw [mem_insert]
      left
      rcases mem_insert.mp h with rfl|h
      · exact ga
      rw [mem_singleton.mp h]; exact gb
    · intro hi
      rcases mem_insert.mp hi with rfl|h
      · exact mem_seen.mpr ⟨a,mem_sdiff.mpr ⟨mem_univ _,u.out.1⟩,(u.adj _ hv).1.symm,ga⟩
      obtain ⟨y,yh,vy,rfl⟩ := mem_seen.mp h
      exact mem_seen.mpr ⟨y,(mem_sdiff.mp yh).1,vy,old y yh⟩
  have two (v) (h : v ∈ K) : (seen G c R v).card ≤ 2 := by
    have k := m.degree_le v
    have e := u.count h
    exact (card_seen_le c R v).trans (by unfold R; omega)
  obtain ⟨B,sz,all⟩ := equal_lists m u.core.card_eq good (by
    intro v h
    rw [row v h]
    exact (card_insert_le ..).trans (Nat.add_le_add_right (two v h) _))
  have eq (v) (h : v ∈ K) : seen G c R v = B.erase d := by
    have l := all v h
    rw [row v h] at l
    have n : d ∉ seen G c R v := by
      intro i
      rw [insert_eq_of_mem i] at l
      have t := two v h
      rw [l,sz] at t
      contradiction
    rw [← l,erase_insert n]
  obtain ⟨v,h⟩ := card_pos.mp (show 0 < K.card by rw [u.core.card_eq]; decide)
  have bd : d ∈ B := by rw [← all v h,row v h]; simp
  exact ⟨_,by rw [card_erase_of_mem bd,sz],eq⟩
end BK9.F

end
