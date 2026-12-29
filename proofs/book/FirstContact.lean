import SharedTarget
import FixedFour
import SinkProjection

/-! # Reading the two exits directly from the starting position -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w : V} {J F : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] {W T A : Finset V} {K : Holds V}

theorem quiet_keeps (steps : ReflTransGen (P.MoveAvoiding G r K b A) s t)
    (here : A ⊆ s b) : A ⊆ t b := by
  induction steps with
  | refl => exact here
  | tail _ e ih =>
    obtain ⟨_,_,_,g,_,d,rfl,_,dis⟩ := e
    intro j h
    have ne : j ≠ g := fun eq => Finset.disjoint_left.mp dis h (eq ▸ d.mem)
    simp [exchange,ih h,ne]

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
include m sel

/-- A release with two neighbours in the protected set cannot occur in
a witness disjoint from that set. Add it to the protected set. -/
theorem protect (steps : ReflTransGen (P.MoveAvoiding G r K b A) s t)
    (here : A ⊆ s b) (rw : Release G (s b) w) (two : 2 ≤ degIn G A w) :
    ReflTransGen (P.MoveAvoiding G r K b (insert w A)) s t := by
  induction steps with
  | refl => exact .refl
  | @tail p l path e ih =>
    obtain ⟨I,dec,Y,g,i,d,rfl,next,dis⟩ := e
    have ra := quiet_star m sel ih (mem_insert_self ..) rw
    have no : w ∉ Y := by
      intro wy
      have cap := ((d.cur.1.1.1 b).1.opposite (m.degree_le _) ra.1.1 ra.1.2).1
      have inc := degIn_mono (G := G) (union_subset (quiet_keeps path here) d.witness.sub) w
      rw [degIn_union dis,cap] at inc
      have := d.witness.lower wy
      omega
    exact ih.tail ⟨I,dec,Y,g,i,d,rfl,next,disjoint_insert_left.mpr ⟨no,dis⟩⟩

section
variable (o : P.Offer G r K s b w W)
include o
/-- Even if the actual departure differs from the one certifying the
offer, two other row members stay on the old shore. -/
theorem Offer.two_stay (d : P.Departure G r K s b x w J W) :
    2 ≤ degIn G (W.erase x) w := by
  have many := o.size
  have size := card_le_card (show o.row ⊆ insert x (anchors G (W.erase x) w) by
    intro i hi
    by_cases ix : i = x
    · exact mem_insert.mpr (.inl ix)
    have mem := mem_union_left o.pool hi
    have ri := o.ready.domain.release _ mem (o.ready.here hi)
    have wi := o.ready.domain.adjacent sel (mem_union_right _ o.spare) mem
      (fun e => o.away (e.symm ▸ ri.1))
    have xi := (d.meets m sel ri ix).mpr wi
    exact mem_insert_of_mem (mem_anchors.mpr ⟨mem_erase.mpr ⟨ix,(d.all_contacts m ri.1 xi).1⟩,wi⟩))
  have k := size.trans (card_insert_le ..)
  unfold degIn
  omega

end

/-- Actual edges from releases in C to the side outside T. -/
noncomputable def exits (G : SimpleGraph V) [DecidableRel G.Adj] (t : Sides V)
    (b : Bool) (T C : Finset V) :=
  crossing G (C \ fixed G t b) (t b \ T)

variable (sink : Sink (P.Move G r K b) s)
    (d : P.Departure G r K s b x w J W)
    (next : (P.chosen G r).current K (exchange s b x w))
include d next

theorem Departure.still_out
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t) :
    x ∉ t b ∧ w ∈ t b ∧ W.erase x ⊆ t b := by
  obtain ⟨j,rj,xj⟩ := d.mate
  have ja := mem_erase.mpr ⟨xj.ne.symm,(d.all_contacts m rj.1 xj).1⟩
  have star := quiet_star m sel path ja (d.persists m sel next rj xj.ne.symm)
  have jw := ((d.meets m sel rj xj.ne.symm).mp xj).symm
  refine ⟨?_,(mem_anchors.mp (star.2.ge (mem_anchors.mpr ⟨(d.enters m next).1.1,jw⟩))).1,
    quiet_keeps path ?_⟩
  · intro xt
    have k := (mem_anchors.mp (star.2.le (mem_anchors.mpr ⟨xt,xj.symm⟩))).1
    simp [exchange,(mem_anchors.mp d.hit).2.ne] at k
  intro j hj
  simp [exchange,(mem_erase.mp hj).1,d.witness.sub (mem_of_mem_erase hj)]

include sink in
/-- Continue any prescribed quiet prefix until the first witness meeting the remainder. -/
theorem Departure.first_contact
    (pre : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) p) :
    ∃ t, ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t ∧
      ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) p t ∧
      (P.chosen G r).current K t ∧ ∃ I Y, Witness G (t b) I Y ∧ (W.erase x ∩ Y).Nonempty := by
  suffices aux : ∀ t, ReflTransGen (P.Move G r K b) t s →
      ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t →
      ∃ p, ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) p ∧
        ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) t p ∧
        (P.chosen G r).current K p ∧ ∃ I Y, Witness G (p b) I Y ∧ (W.erase x ∩ Y).Nonempty from
    aux _ (sink _ (d.return_path next pre)) pre
  intro t reach
  induction reach using ReflTransGen.head_induction_on with
  | refl => exact fun path => ((d.still_out m sel next path).1 (d.source m).1).elim
  | @head l p move _ ih =>
    intro path
    obtain ⟨I,di,Y,g,i,e,rfl,after⟩ := move
    by_cases dis : Disjoint (W.erase x) Y
    · have step : P.MoveAvoiding G r K b (W.erase x) l (exchange l b g i) := ⟨I,di,Y,g,i,e,rfl,after,dis⟩
      obtain ⟨v,k,h,z⟩ := ih (path.tail step)
      exact ⟨v,k,h.head step,z⟩
    exact ⟨l,path,.refl,e.cur,I,Y,e.witness,not_disjoint_iff_nonempty_inter.mp dis⟩

noncomputable def exitSet (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sides V)
    (b : Bool) (W : Finset V) := cutEdges G (W \ fixed G s b) (s b \ W)

variable (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x w) t)
    (cur : (P.chosen G r).current K t) (f : Witness G (t b) F T)
include sink path cur f

/-- The projection of w has to be x. The images of the other exterior
vertices therefore avoid W, so a fixed vertex cannot supply an exit. -/
theorem Departure.cut_sub :
    cutEdges G (W.erase x ∩ T) ((T \ W.erase x).erase w) ⊆ exitSet G s b W ∧
    ∀ i ∈ (T \ W.erase x).erase w, G.Adj w i → i ∈ fixed G t b := by
  classical
  have reach := d.return_path next path
  obtain ⟨g,proj⟩ := sink_projection m sel sink reach
  obtain ⟨_,wt,stay⟩ := d.still_out m sel next path
  have pin {j} (ja : j ∈ W.erase x) := proj.pins _ (stay ja) (d.witness.sub (mem_of_mem_erase ja))
  have inj {i j} (it : i ∈ t b) (jt : j ∈ t b) (eq : g i = g j) : i = j :=
    proj.inj it jt eq
  have aside {i} (it : i ∈ t b) (io : i ∉ W.erase x) : g i ∉ W.erase x := by
    intro k
    exact io ((inj (stay k) it (pin k)) ▸ k)
  have release {i} (it : i ∈ t b) (ri : Release G (t b) i) : Release G (s b) (g i) := by
    by_contra no
    exact (mem_filter.mp ((proj.fixed_iff _ it).mp (mem_filter.mpr ⟨proj.maps _ it,no⟩))).2 ri
  obtain ⟨j,rj,xj⟩ := d.mate
  have ja := mem_erase.mpr ⟨xj.ne.symm,(d.all_contacts m rj.1 xj).1⟩
  have rj' := (quiet_star m sel path ja (d.persists m sel next rj xj.ne.symm)).1
  have rw : Release G (t b) w := by
    by_contra no
    exact d.outside (mem_filter.mp (proj.same.le (mem_filter.mpr ⟨wt,no⟩))).1
  have wj := proj.edge _ wt (fun k => ((mem_filter.mp k).2 rw).elim)
    _ (stay ja) (fun k => ((mem_filter.mp k).2 rj').elim) ((d.meets m sel rj xj.ne.symm).mp xj)
  rw [pin ja] at wj
  have gw : g w = x := by
    by_contra ne
    have adj := link m d.cur sel (release wt rw) (d.source m) rj ne wj.symm xj.symm
    exact aside wt (fun h => d.outside (d.witness.sub (mem_of_mem_erase h)))
      (mem_erase.mpr ⟨ne,(d.all_contacts m (proj.maps _ wt) adj.symm).1⟩)
  have outside {i} (ib : i ∈ (T \ W.erase x).erase w) : g i ∉ W := by
    obtain ⟨ne,ab⟩ := mem_erase.mp ib
    obtain ⟨jt,jo⟩ := mem_sdiff.mp ab
    intro k
    exact aside (f.sub jt) jo (mem_erase.mpr ⟨fun eq => ne (inj (f.sub jt) wt (eq.trans gw.symm)),k⟩)
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro i ib wi
    have it := f.sub (mem_sdiff.mp (mem_of_mem_erase ib)).1
    refine mem_filter.mpr ⟨it,fun ri => ?_⟩
    have e := proj.edge _ wt (fun k => ((mem_filter.mp k).2 rw).elim)
      _ it (fun k => ((mem_filter.mp k).2 ri).elim) wi
    rw [gw] at e
    exact outside ib (d.all_contacts m (proj.maps _ it) e).1
  intro e he
  obtain ⟨es,eb,ij⟩ := mem_cutEdges.mp he
  obtain ⟨ia,it⟩ := mem_inter.mp es
  obtain ⟨ne,ab⟩ := mem_erase.mp eb
  obtain ⟨jt,jo⟩ := mem_sdiff.mp ab
  have out := outside eb
  have iw := mem_of_mem_erase ia
  have free : e.1 ∉ fixed G s b := by
    intro fix
    by_cases q : e.2 ∈ fixed G t b
    · have js := (mem_filter.mp (proj.same.le q)).1
      rw [proj.pins _ (f.sub jt) js] at out
      exact out (fixed_keeps m sel cur d.cur (sink _ reach) f d.witness it iw fix js
        (.inl jt) ij)
    have rj'' : Release G (t b) e.2 := by_contra fun no => q (mem_filter.mpr ⟨f.sub jt,no⟩)
    have adj := proj.edge _ (f.sub it) (fun _ => ⟨J,W,d.witness,iw⟩)
      _ (f.sub jt) (fun k => (q k).elim) ij
    rw [pin ia] at adj
    exact out (release_closed m d.cur d.witness iw fix (release (f.sub jt) rj'') adj)
  have ri : Release G (s b) e.1 := by_contra fun no => free (mem_filter.mpr ⟨d.witness.sub iw,no⟩)
  have old := d.old_exit m sel next path ia ri (f.sub jt) ij (by simp [ne,jo])
  exact mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨iw,free⟩,mem_sdiff.mpr old,ij⟩

end ThreeEdges.Support.Policy
