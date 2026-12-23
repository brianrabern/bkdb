import CandidateBudget

/-! # Contacts certified by a terminal elsewhere in the restriction -/

namespace BK9.V3.Slots.MovingFamily
open Finset SimpleGraph HighLabels BK9.V3.Partition Displays.WitnessPlacement
open scoped Classical
variable {A N V : Type*} [DecidableEq V] [Fintype V]
    {F : Restriction A N V} {G J : SimpleGraph V} [DecidableRel G.Adj]
    {s : A} {S T : Finset V} {P : Finset (Finset V)}
    {x y u : V} {X : N} (M : MovingFamily G F)

theorem pair_fixed [DecidableRel J.Adj] (occ : M.occurs s J S P)
    (d : LowTriangle J S T x y) (t : A) :
    T ⊆ anchors G (F.H t) x ∧ ∀ u ∈ T, ∀ n, u ∉ F.family.pool n := by
  have q := M.positions occ
  have w := (M.inputs occ).witness
  obtain ⟨hx,hy⟩ := M.tips occ d
  have fixed : ∀ u ∈ T, ∀ n, u ∉ F.family.pool n := by
    intro a at' n an
    by_cases mark : ∃ Q ∈ P, x ∈ Q
    · obtain ⟨Q,hQ,xQ⟩ := mark
      obtain ⟨sub,size,cl⟩ := (M.inputs occ).labels.fours _ hQ
      have eq := d.complete_tip sub size cl xQ hx.2.le
      exact q.fixed hQ (mem_of_mem_erase (eq.symm ▸ at' : a ∈ Q.erase x)) an
    have off : OffHigh J S P x := ⟨hx,fun Q hQ xQ => mark ⟨Q,hQ,xQ⟩⟩
    obtain ⟨m,_,xm⟩ := q.moving off
    have eq := q.same off (mem_filter.mp (d.low at')).1 (d.first _ at') xm an
    subst m
    exact Finset.disjoint_left.mp (M.no_candidate_rows occ d xm) at' an
  refine ⟨?_,fixed⟩
  intro a at'
  exact mem_anchors.mpr ⟨(F.fixed_H (fixed _ at') s t).mp
    (w.sub (mem_filter.mp (d.low at')).1),w.edges (d.first _ at')⟩

theorem red_rows (uniq : M.PartnerUnique) (red : (M.displays uniq).red x) (t : A) :
    ∃ (s : A) (J : SimpleGraph V) (_ : DecidableRel J.Adj) (S : Finset V)
      (P : Finset (Finset V)) (T : Finset V) (y : V),
      M.occurs s J S P ∧ LowTriangle J S T x y ∧ insert y T ∈ P ∧
      y ∈ F.H t ∧ T ⊆ anchors G (F.H t) x ∧ ∀ u ∈ T, ∀ n, u ∉ F.family.pool n := by
  obtain ⟨y,⟨s,J,inst,S,P,T,occ,d⟩,outside⟩ := red
  have hy := (M.tips occ d).2
  have mark : ∃ Q ∈ P, y ∈ Q := by
    by_contra no
    obtain ⟨n,_,yn⟩ := (M.positions occ).moving (x := y)
      ⟨hy,fun Q hQ yQ => no ⟨Q,hQ,yQ⟩⟩
    exact outside n yn
  obtain ⟨Q,hQ,yQ⟩ := mark
  obtain ⟨sub,size,cl⟩ := (M.inputs occ).labels.fours _ hQ
  have eq := d.swap.four_tip sub size cl yQ hy.2.le
  exact ⟨s,J,inst,S,P,T,y,occ,d,eq ▸ hQ,
    (F.fixed_H outside s t).mp ((M.positions occ).inside d.hy),M.pair_fixed occ d t⟩

theorem plain_fixed (plain : M.plain X x) (a : A) :
    ∃ U ⊆ anchors G (F.H a) x, U.card = 4 ∧ ¬ triangular G U ∧
      ∀ u ∈ U, ∀ n, u ∉ F.family.pool n := by
  obtain ⟨s,J,dec,S,P,t,m,K,dK,R,T,i,j,occ,p,d,eq,edge,xn⟩ := plain
  obtain ⟨B,mn⟩ := M.primary s
  have q := M.positions occ
  have w := (M.inputs occ).witness
  have ne : (T ∩ protectedSet J S P).Nonempty := by rw [eq]; simp
  have takes : ∀ u ∈ T ∩ protectedSet J S P, J.Adj (m u) x := by
    rw [eq]
    exact fun _ hu => (mem_singleton.mp hu).symm ▸ edge
  have rows := p.contact_rows d ne takes w.edges (fun _ hu => w.upper mn (M.bound _) hu)
  simp only [eq,image_singleton,card_singleton] at rows
  have fixed := (q.single_pool p d eq edge xn).2
  refine ⟨anchors J S x \ {m i},?_,by omega,rows.2.2.2,fixed⟩
  intro v hv
  obtain ⟨vs,e⟩ := mem_anchors.mp (mem_sdiff.mp hv).1
  exact mem_anchors.mpr ⟨(F.fixed_H (fixed _ hv) s a).mp (w.sub vs),w.edges e⟩

theorem plain_external (e : EndPlacement M) (plain : M.plain X y)
    (hx : F.family.high s X x) (hy : y ∈ F.family.occupied s X) :
    ¬ triangular G (anchors G (F.H s) y \ F.family.pool X) := by
  obtain ⟨A,sub,size,no,fixed⟩ := M.plain_fixed plain s
  have eq : A = anchors G (F.H s) y \ F.family.pool X := by
    apply eq_of_subset_of_card_le (fun _ ha => mem_sdiff.mpr ⟨sub ha,fixed _ ha X⟩)
    have two := (M.plain_valid plain).1
    have := e.external hx hy
    omega
  exact eq ▸ no

end BK9.V3.Slots.MovingFamily
