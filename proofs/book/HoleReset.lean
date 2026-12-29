import StaticCores
import SpareBarrier

/-! # A component must fill completely before the next loss -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool}
    {K : Holds V} {D C A B : Finset V} {p : V → V} {z : V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (fc : C ⊆ fixed G s b) (conn : ConnOn G C)
include m sel sink fc conn

/-- A single hole excludes every witness from the entire connected set. -/
theorem component_clear {v : V} (vc : v ∈ C) (seen : Seen G (s b) v) :
    Disjoint C (P.holes G r K s b) := by
  classical
  obtain ⟨J,W,j,vw⟩ := seen
  apply Finset.disjoint_left.mpr
  intro z zc h
  obtain ⟨_,t,path,drop⟩ := mem_filter.mp h
  obtain ⟨p,inj,maps⟩ := match_positions sel m sink path
  apply drop.not_ge
  apply card_le_card_of_injOn p _ (inj.mono (by exact_mod_cast filter_subset ..))
  intro q k
  obtain ⟨qt,e⟩ := mem_anchors.mp k
  rcases maps q qt with ⟨eq,qs⟩|⟨out,ps,_,L,a⟩
  · rw [Finset.mem_coe,eq]
    exact mem_anchors.mpr ⟨qs,e⟩
  refine mem_anchors.mpr ⟨ps,?_⟩
  by_contra miss
  have guard : Guarded G C {p q} {q} := by
    intro Z sub pos
    by_cases zz : z ∈ Z
    · exact ⟨z,zz,.inl ⟨⟨q,by simp,e.symm⟩,p q,by simp,fun ad => miss ad.symm⟩⟩
    by_contra! no
    have cl : Closed G C Z := by
      intro l hl i ic edge
      by_contra io
      exact (no l hl).2 i (mem_sdiff.mpr ⟨ic,io⟩) edge
    obtain ⟨l,hl⟩ := pos
    exact zz (conn_in_closed conn le_rfl Subset.rfl cl
      (not_disjoint_iff.mpr ⟨l,hl,sub hl⟩) zc)
  have barrier := a.barrier m sel sink .refl j
    (show ({p q} : Finset V) ⊆ {q,p q} by simp)
    (show ({q} : Finset V) ⊆ {q,p q} by simp)
    (by simpa using (show ∃ u, ReflTransGen (P.Move G r K b) s u ∧ q ∈ u b from
      ⟨t,path,qt⟩)) guard fc (singleton_subset_iff.mpr ps) (disjoint_singleton_left.mpr out)
  exact Finset.disjoint_left.mp barrier.1 vc vw

omit m sel sink fc conn in
theorem mem_hole_iff :
    z ∈ P.holes G r K s b ↔ z ∈ fixed G s b ∧
      ∃ t, ReflTransGen (P.Move G r K b) s t ∧ degIn G (s b) z < degIn G (t b) z := by
  classical
  exact mem_filter

variable {J : SimpleGraph V} [DecidableRel J.Adj] {x w : V}
omit sink fc conn sel in
theorem Departure.step_degree (d : P.Departure G r K s b x w J D) (z : V) :
    degIn G (exchange s b x w b) z + (if G.Adj z x then 1 else 0) =
      degIn G (s b) z + (if G.Adj z w then 1 else 0) := by
  have out := Finset.disjoint_right.mp (d.cur.1.1.1 b).1.disj (mem_anchors.mp d.hit).1
  have e := K6Free.degIn_insert_of_notMem (G := G) (x := z) (notMem_erase x (s b))
  rw [insert_erase (d.source m).1] at e
  simp only [exchange,↓reduceIte,K6Free.degIn_insert_of_notMem
    (show w ∉ (s b).erase x from fun h => out (mem_of_mem_erase h)),e]
  omega

theorem Departure.clear_or_miss (d : P.Departure G r K s b x w J D) :
    Disjoint C (P.holes G r K s b) ∨ ∀ z ∈ C, ¬ G.Adj z x := by
  classical
  by_cases h : Disjoint C (P.holes G r K s b)
  · exact .inl h
  exact .inr fun z zc e => h (component_clear m sel sink fc conn zc
    ⟨J,D,d.witness,(d.all_contacts m (mem_filter.mp (fc zc)).1 e.symm).1⟩)


/-- Along any walk either all the original contacts with C survive,
or the walk passes through a position with C full. -/
theorem reset_or_keep (path : ReflTransGen (P.Move G r K b) s t) :
    (∃ u, ReflTransGen (P.Move G r K b) s u ∧ ReflTransGen (P.Move G r K b) u t ∧
      Disjoint C (P.holes G r K u b)) ∨
    (∀ z ∈ C, anchors G (s b) z ⊆ anchors G (t b) z) := by
  classical
  induction path with
  | refl => exact .inr fun _ _ => Subset.rfl
  | @tail l k prev step ih =>
    rcases ih with ⟨a,p,q,clear⟩|keep
    · exact .inl ⟨a,p,q.tail step,clear⟩
    have one := ReflTransGen.single step
    obtain ⟨J,dec,W,x,w,d,rfl,next⟩ := step
    rcases d.clear_or_miss m sel (sink_again sink prev) (fc.trans (fixed_eq m sel sink prev).ge)
      conn with clear|miss
    · exact .inl ⟨l,prev,one,clear⟩
    right
    intro z zc i h
    obtain ⟨il,e⟩ := mem_anchors.mp (keep z zc h)
    have ne : i ≠ x := fun eq => miss z zc (eq ▸ e)
    exact mem_anchors.mpr ⟨by simp [exchange,ne,il],e⟩

/-- At every position all remaining holes on C were opened together.
We retain the actual swap, including the absent high and its replacement. -/
theorem common_departure (dirty : ¬ Disjoint C (P.holes G r K s b)) :
    ∃ l x w, ReflTransGen (P.Move G r K b) s l ∧
      P.Move G r K b l (exchange l b x w) ∧ x ∈ l b ∧ w ∉ l b ∧
      Disjoint C (P.holes G r K l b) ∧ x ∉ s b ∧
      ∀ z ∈ C, z ∈ P.holes G r K s b → G.Adj z x ∧ ¬ G.Adj z w := by
  classical
  obtain ⟨z,zc,h⟩ := not_disjoint_iff.mp dirty
  obtain ⟨_,u,up,more⟩ := mem_hole_iff.mp h
  have aux (t) (p : ReflTransGen (P.Move G r K b) u t) :
      (∀ i ∈ C, degIn G (u b) i ≤ degIn G (t b) i) ∨
      Disjoint C (P.holes G r K t b) ∨
      ∃ l x w, ReflTransGen (P.Move G r K b) s l ∧
        P.Move G r K b l (exchange l b x w) ∧ x ∈ l b ∧ w ∉ l b ∧
        Disjoint C (P.holes G r K l b) ∧ x ∉ t b ∧
        ∀ i ∈ C, i ∈ P.holes G r K t b → G.Adj i x ∧ ¬ G.Adj i w := by
    induction p with
    | refl => exact .inl fun _ _ => le_rfl
    | @tail l k prev step ih =>
      have reach := up.trans prev
      have home := sink_again sink reach
      have lf := fc.trans (fixed_eq m sel sink reach).ge
      have one := ReflTransGen.single step
      obtain ⟨J,dec,W,x,w,d,rfl,next⟩ := step
      have loss (i) (ic : i ∈ C) := degree_plus_hole m sel home one (lf ic)
      by_cases clear : Disjoint C (P.holes G r K l b)
      · have xs := d.witness.sub d.mem
        have off := Finset.disjoint_right.mp (d.cur.1.1.1 b).1.disj (mem_anchors.mp d.hit).1
        refine .inr (.inr ⟨l,x,w,reach,⟨J,dec,W,x,w,d,rfl,next⟩,xs,off,clear,
          by simp [exchange,show x ≠ w from fun e => off (e ▸ xs)],?_⟩)
        intro i ic hi
        have e := loss i ic
        rw [ite_eq_right (Finset.disjoint_left.mp clear ic),ite_eq_left hi] at e
        have diff := d.step_degree m i
        split_ifs at diff <;> first | omega | exact ⟨by assumption,by assumption⟩
      have miss := (d.clear_or_miss m sel home lf conn).resolve_left clear
      have grow (i) (ic : i ∈ C) := d.step_degree m i
      rcases ih with all | c | ⟨a,y,q,p,move,ya,qa,ca,yo,edges⟩
      · left
        intro i ic
        have e := grow i ic
        rw [ite_eq_right (miss i ic)] at e
        exact (all i ic).trans (by omega)
      · exact (clear c).elim
      right
      by_cases done : Disjoint C (P.holes G r K (exchange l b x w) b)
      · exact .inl done
      have stay (i) (ic : i ∈ C) (hi : i ∈ P.holes G r K (exchange l b x w) b) :
          i ∈ P.holes G r K l b ∧ ¬ G.Adj i w := by
        have e := grow i ic
        rw [ite_eq_right (miss i ic)] at e
        have h' := loss i ic
        rw [ite_eq_left hi] at h'
        split_ifs at e h' <;> first | omega | exact ⟨by assumption,by assumption⟩
      obtain ⟨i,ic,hi⟩ := not_disjoint_iff.mp done
      have ne : y ≠ w := fun eq => (stay i ic hi).2 (eq ▸ (edges i ic (stay i ic hi).1).1)
      exact .inr ⟨a,y,q,p,move,ya,qa,ca,by simp [exchange,ne,yo],
        fun j jc hj => edges j jc (stay j jc hj).1⟩
  exact ((aux s (sink _ up)).resolve_left fun k => more.not_ge (k z zc)).resolve_left dirty

#print axioms component_clear
#print axioms reset_or_keep
#print axioms common_departure
end ThreeEdges.Support.Policy
