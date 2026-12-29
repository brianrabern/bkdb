import FiveBoundary

/-! # A single witness for the entire pool of spares -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation TwoExits
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t p : Sides V} {b : Bool}
    {x w q : V} {J F I : SimpleGraph V} [DecidableRel J.Adj]
    [DecidableRel F.Adj] [DecidableRel I.Adj]
    {W T B Y S A C : Finset V} {K : Holds V}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (o : P.Offer G r K s b w W)

include m sel sink in
/-- While the support is present, every releasing vertex has the same
number of exits anywhere in the sink. -/
theorem exits_invariant (a : ReflTransGen (P.Move G r K b) s t)
    (c : ReflTransGen (P.Move G r K b) s p)
    (cur : (P.chosen G r).current K t) (now : (P.chosen G r).current K p)
    (here : T ⊆ t b) (there : T ⊆ p b) :
    exits G t b T T = exits G p b T T := by
  classical
  have same := (fixed_eq m sel sink a).trans (fixed_eq m sel sink c).symm
  unfold exits
  rw [same,crossing_comm,crossing_comm G (T \ fixed G p b)]
  apply sum_congr rfl
  intro i h
  obtain ⟨k,no⟩ := mem_sdiff.mp h
  have rt : Release G (t b) i :=
    by_contra fun bad => no (same.le (mem_filter.mpr ⟨here k,bad⟩))
  have rp : Release G (p b) i :=
    by_contra fun bad => no (mem_filter.mpr ⟨there k,bad⟩)
  have eq := degIn_union (G := G) (disjoint_sdiff (s := T) (t := t b)) i
  have ep := degIn_union (G := G) (disjoint_sdiff (s := T) (t := p b)) i
  rw [union_sdiff_of_subset here] at eq
  rw [union_sdiff_of_subset there] at ep
  have := ((cur.1.1.1 b).1.opposite (m.degree_le _) rt.1 rt.2).1
  have := ((now.1.1.1 b).1.opposite (m.degree_le _) rp.1 rp.2).1
  omega

/-- One graph and one support, chosen before the spare. The walk
after the initial exchange avoids the old remainder. -/
def CommonFive (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (x : V) (W Q : Finset V) : Prop :=
  ∃ H U, Disjoint Q U ∧ (∃ t, ReflTransGen (P.Move G r K b) s t ∧
      Witness G (t b) H U ∧ exits G t b U U = 5 ∧ P.FiveBoundary G r K s t b U) ∧ ∀ q ∈ Q, P.Move G r K b s (exchange s b x q) ∧
    ∃ p, ReflTransGen (P.MoveAvoiding G r K b (W.erase x)) (exchange s b x q) p ∧
      Witness G (p b) H U ∧ exits G p b U U = 5

/-- An alternative anywhere in this sink. -/
def CutOrSix (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) : Prop :=
  ∃ t, ReflTransGen (P.Move G r K b) s t ∧
    ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj) (T : Finset V), Witness G (t b) F T ∧
      (ProperFour F T ∨ 6 ≤ exits G t b T T)

omit [DecidableRel F.Adj] in
include m sel sink o in
theorem Offer.common_five
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase o.high)) (exchange s b o.high w) t)
    (f : Witness G (t b) F T) (out : w ∉ T) (five : exits G t b T T = 5)
    (boundary : P.FiveBoundary G r K s t b T) :
    P.CommonFive G r K s b o.high W o.pool := by
  obtain ⟨d,next⟩ := o.move_data m sel
  have a := d.return_path next path
  have cur := (o.ready.domain.along m sel a).cur
  refine ⟨F,T,Finset.disjoint_left.mpr ?_,⟨t,a,f,five,boundary⟩,?_⟩
  · intro q hq qt
    by_cases eq : w = q
    · exact out (eq.symm ▸ qt)
    let rival : P.Offer G r K s b q W := {o with spare := hq}
    exact d.rival_across m sel next path (rival.move_data m sel).1 eq (f.sub qt)
  intro q hq
  let rival : P.Offer G r K s b q W := {o with spare := hq}
  obtain ⟨e,after⟩ := rival.move_data m sel
  refine ⟨⟨o.graph,_,W,o.high,q,e,rfl,after⟩,?_⟩
  by_cases eq : w = q
  · subst q
    exact ⟨t,path,f,five⟩
  have walk := o.replay m sel sink d next e after eq path
  have c := e.return_path after walk
  have now := (o.ready.domain.along m sel c).cur
  have here : T ⊆ exchange t b w q b := by
    intro i hi
    have ne : i ≠ w := fun k => out (k ▸ hi)
    simp [exchange,ne,f.sub hi]
  exact ⟨_,walk,⟨here,f.edges,f.critical⟩,
    (exits_invariant m sel sink a c cur now f.sub here).symm.trans five⟩

include m sel sink o in
theorem Offer.thin_of_no_common
    (no : ¬ P.CutOrSix G r K s b)
    (none : ¬ P.CommonFive G r K s b o.high W o.pool)
    (path : ReflTransGen (P.MoveAvoiding G r K b (W.erase o.high)) (exchange s b o.high w) t)
    (f : Witness G (t b) F T) (hit : (W.erase o.high ∩ T).Nonempty) : ThinReturn G t b F T w := by
  classical
  obtain ⟨d,next⟩ := o.move_data m sel
  have a := d.return_path next path
  refine ⟨fun cut => no ⟨t,a,F,inferInstance,T,f,.inl cut⟩,?_,?_⟩
  · by_contra! big
    exact no ⟨t,a,F,inferInstance,T,f,.inr big⟩
  intro H U h ut out
  by_contra! big
  have lim : exits G t b U U ≤ 5 := by
    by_contra! large
    exact no ⟨t,a,H,inferInstance,U,h,.inr large⟩
  apply none
  apply o.common_five m sel sink path h out (by omega)
  have cur := (o.ready.domain.along m sel a).cur
  by_cases met : (W.erase o.high ∩ U).Nonempty
  · exact o.missing_boundary m sel sink d next path cur h met
      (fun k => no ⟨s,.refl,o.graph,o.dec,W,o.j,.inl k⟩) out lim
  have sub : W.erase o.high ∩ T ⊆ T \ U := fun i k =>
    mem_sdiff.mpr ⟨(mem_inter.mp k).2,fun hu => met ⟨i,mem_inter.mpr ⟨(mem_inter.mp k).1,hu⟩⟩⟩
  have two : 2 ≤ (T \ U).card := by
    by_cases wt : w ∈ T
    · obtain ⟨v,hv⟩ := hit
      have ne : w ≠ v := fun eq => o.away (eq.symm ▸ o.j.sub (mem_of_mem_erase (mem_inter.mp hv).1))
      exact one_lt_card.mpr ⟨w,mem_sdiff.mpr ⟨wt,out⟩,v,sub hv,ne⟩
    exact le_trans (by decide : 2 ≤ 4)
      ((d.missing_size m sel sink next path cur f hit wt).trans (card_le_card sub))
  exact inner_boundary m sel cur f a (fun k => no ⟨t,a,F,inferInstance,T,f,.inl k⟩) h ut two lim

include m sel sink o in
/-- With two spares, either a nontrivial four-cut or six exits occur
in this sink, or a single five-exit witness works for every spare. -/
theorem Offer.cut_six_or_common {i} (hi : i ∈ o.pool) (hq : q ∈ o.pool) (diff : i ≠ q) :
    P.CutOrSix G r K s b ∨ P.CommonFive G r K s b o.high W o.pool := by
  classical
  by_contra! bad
  let a : P.Offer G r K s b i W := {o with spare := hi}
  let c : P.Offer G r K s b q W := {o with spare := hq}
  obtain ⟨d,next⟩ := a.move_data m sel
  obtain ⟨e,after⟩ := c.move_data m sel
  obtain ⟨t,path,_,cur,F,T,f,hit⟩ := d.first_contact m sel sink next .refl
  have pre := a.replay m sel sink d next e after diff path
  obtain ⟨p,walk,tail,now,I,Y,j,touch⟩ := e.first_contact m sel sink after pre
  have lim : exits G s b W W ≤ 5 := by
    by_contra! big
    exact bad.1 ⟨s,.refl,o.graph,o.dec,W,o.j,.inr big⟩
  have cut := o.ready.five_replay m sel sink d next path cur f e after walk now j hit touch a c
    diff tail o.hrow o.size hi hq (a.thin_of_no_common m sel sink bad.1 bad.2 path f hit)
    (c.thin_of_no_common m sel sink bad.1 bad.2 walk j touch) (.inl lim)
  exact bad.1 ⟨s,.refl,o.graph,o.dec,W,o.j,.inl cut⟩

include m sel sink o in
/-- At either threshold, a uniform upper bound on exits forces a
nontrivial cut of at most that size in an actual witness of the sink. -/
theorem Offer.cut_of_exit_bound {i} (hi : i ∈ o.pool) (hq : q ∈ o.pool) (diff : i ≠ q)
    {n : ℕ} (low : 4 ≤ n) (high : n ≤ 5)
    (bound : ∀ t, ReflTransGen (P.Move G r K b) s t →
      ∀ H U, Witness G (t b) H U → exits G t b U U ≤ n) :
    ∃ t, ReflTransGen (P.Move G r K b) s t ∧
      ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (U D : Finset V),
        Witness G (t b) H U ∧ D ⊆ U ∧ 2 ≤ D.card ∧ 2 ≤ (U \ D).card ∧
        crossing H D (U \ D) ≤ n := by
  rcases o.cut_six_or_common m sel sink hi hq diff with ⟨t,a,H,dec,U,h,cut | big⟩ |
      ⟨H,U,_,⟨t,a,h,eq,l,c,L,dec,Z,D,_,_,j,sub,_,left,right,five,_⟩,_⟩
  · obtain ⟨D,sub,left,right,eq⟩ := cut
    exact ⟨t,a,H,dec,U,D,h,sub,left,right,eq.le.trans low⟩
  · have := bound t a H U h
    omega
  have := bound t a H U h
  exact ⟨l,c,L,dec,Z,D,j,sub,left,right,by omega⟩

#print axioms Offer.cut_six_or_common
#print axioms Offer.cut_of_exit_bound
end ThreeEdges.Support.Policy
