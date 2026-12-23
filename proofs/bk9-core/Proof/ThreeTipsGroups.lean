import ThreeTipsPair
import Partition.CompleteClass

/-! A353 v2 VIII §5. Completion groups at the filled ties. The actual
occupants of the *first* recurrent class already give the needed stars. -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]
  {H B P W X : Finset V} {x y z u i : V} {p q : Position V}

/-- All completions of the four. At a filled minimum they lie on H. -/
noncomputable def completions (G : SimpleGraph V) (P : Finset V) : Finset V := by
  classical
  exact univ.filter (Completes G P)

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem mem_completions : u ∈ completions G P ↔ Completes G P u := by
  classical
  simp [completions]

noncomputable abbrev highGroup (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (x : V) := completions G (anchors G B x)

omit [DecidableEq V] in
theorem mem_highGroup (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (x : V) :
    x ∈ highGroup G B x := mem_completions.mpr fun _ hv => (mem_anchors.mp hv).2

theorem completions_card (m : Reverse.Minimum G) (four : G.IsNClique 4 P) :
    (completions G P).card ≤ 4 := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := card_eq_four.mp four.card_eq
  have ha : a ∈ P := by rw [eq];simp
  have hb : b ∈ P := by rw [eq];simp
  have hc : c ∈ P := by rw [eq];simp
  have hd : d ∈ P := by rw [eq];simp
  have bound := m.childMinimal.noSix a b c (four.isClique ha hb ab)
    (four.isClique ha hc ac) (four.isClique hb hc bc) (insert d (completions G P)) (by
      intro v hv
      rcases mem_insert.mp hv with rfl | h
      · exact ⟨four.isClique hd ha ad.symm,four.isClique hd hb bd.symm,four.isClique hd hc cd.symm⟩
      have hit := mem_completions.mp h
      exact ⟨hit _ ha,hit _ hb,hit _ hc⟩)
  rw [card_insert_of_notMem (fun h => (mem_completions.mp h).outside hd)] at bound
  omega

theorem Stable.actual_sees (g : Stable G q) (m : Reverse.Minimum G)
    (lab : q.left i = some (P,z)) (mem : x ∈ actual G q i)
    (cy : Completes G P y) (diff : y ≠ x) : G.Adj y x := by
  obtain ⟨r,walk,R,w,current,xr⟩ := mem_actual.mp mem
  obtain ⟨A,v,here,eq⟩ := (g.terminal.fixed m g.toReady walk).1 i _ _ lab
  rw [current] at here
  cases here
  have sup : y ∈ support G R := by rw [eq];exact Or.inr cy
  rcases sup with yr | hit
  · exact ((g.reached m walk).left.label _ _ _ current).four.isClique yr xr diff
  exact hit _ xr

theorem Departure.sees_completion (a : Departure G q x) (m : Reverse.Minimum G)
    (b : Best G p q) (cy : Completes G (anchors G q.B x) y) (diff : y ≠ x) :
    G.Adj y x := by
  obtain ⟨i,ord⟩ := a.activation m b
  have g := ((a.delete m b).target.stable m)
  obtain ⟨z,lab⟩ := ord.label
  exact g.actual_sees m lab (ord.actual_mem m g.toGood) cy diff

theorem CompleteClass.group_eq (c : CompleteClass G X) (m : Reverse.Minimum G)
    (t : Tied G p q) (xx : x ∈ X) (hi : High G q.H x) :
    highGroup G q.B x = X ∩ q.H := by
  have h := (t.stable m).primary.flip
  have eq := c.opposite m t xx hi.mem (hi.saves m h)
  have four := hi.four m h
  ext u
  rw [highGroup,mem_completions,mem_inter]
  constructor
  · intro cu
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (anchors G q.B x).card by rw [four.card_eq];decide)
    have vx := (mem_inter.mp (eq ▸ hv : v ∈ X ∩ q.B)).1
    exact ⟨large_five_inside m c.piece (c.large vx) (four.insert cu)
      (mem_insert_of_mem hv) vx (mem_insert_self ..),
      t.filled.flip.completion h.right (filter_subset ..) four cu⟩
  rintro ⟨ux,uh⟩ v hv
  rw [eq] at hv
  obtain ⟨vx,vb⟩ := mem_inter.mp hv
  exact c.clique ux vx (fun e => disjoint_left.mp h.disj uh (e.symm ▸ vb))

/-- This holds for every witness high at the ties, including the
noninitiating protected case. -/
theorem High.sees_completion (hi : High G q.H x) (m : Reverse.Minimum G)
    (t : Tied G p q) (cy : Completes G (anchors G q.B x) y) (diff : y ≠ x) :
    G.Adj y x := by
  have g := t.stable m
  by_cases large : Large G x
  · obtain ⟨X,c,xx⟩ := hi.complete m t large
    have mem : y ∈ highGroup G q.B x := mem_completions.mpr cy
    rw [c.group_eq m t xx hi] at mem
    exact c.clique (mem_inter.mp mem).1 xx diff
  by_cases off : Off q.right x
  · have dep : Departure G q x := ⟨hi.mem,large,off,hi.saves m g.primary.flip⟩
    exact dep.sees_completion m t.toBest cy diff
  unfold Off at off
  push Not at off
  obtain ⟨i,R,z,lab,xr⟩ := off
  have prot : Protected G q.flip i x R := ⟨t.filled.flip,hi,⟨z,lab⟩,xr⟩
  have d : Double G R (anchors G q.B x) x z y :=
    ⟨prot.paired m g.flip.toGood (g.right.label _ _ _ lab).record,cy,diff⟩
  exact d.sees m

theorem High.group_tip (hi : High G q.H x) (m : Reverse.Minimum G)
    (t : Tied G p q) (mem : y ∈ (highGroup G q.B x).erase x) :
    Completes G (insert x (anchors G q.B x)) y := by
  obtain ⟨diff,hit⟩ := mem_erase.mp mem
  have cy := mem_completions.mp hit
  intro v hv
  rcases mem_insert.mp hv with rfl | h
  · exact hi.sees_completion m t cy diff
  exact cy v h

theorem Witness.completion_group (w : Witness G q.H J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (hx : x ∈ W) (high : 5 ≤ degIn J W x) :
    highGroup G q.B x ⊆ W ∧ (highGroup G q.B x).card ≤ 4 ∧
    ∀ y ∈ highGroup G q.B x, x ≠ y → J.Adj x y := by
  have h := (t.stable m).primary.flip
  have hi : High G q.H x := ⟨J,W,w,hx,_,high⟩
  have four := hi.four m h
  have row (y) (hy : y ∈ highGroup G q.B x) (ne : x ≠ y) : y ∈ anchors J W x := by
    have cy := mem_completions.mp hy
    rw [(w.saturated h (m.degree_le _) hx high).2.2.1]
    exact mem_anchors.mpr ⟨t.filled.flip.completion h.right (filter_subset ..) four cy,
      (hi.sees_completion m t cy ne.symm).symm⟩
  refine ⟨?_,completions_card m four,fun y hy n => (mem_anchors.mp (row y hy n)).2⟩
  intro y hy
  by_cases e : x = y
  · exact e ▸ hx
  exact (mem_anchors.mp (row y hy e)).1

theorem Witness.group_overlap (w : Witness G q.H J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (other : High G q.H y) (ux : u ∈ highGroup G q.B x) (uy : u ∈ highGroup G q.B y) :
    anchors G q.B x = anchors G q.B y := by
  have h := (t.stable m).primary.flip
  have hi : High G q.H x := ⟨J,W,w,hx,_,high⟩
  have uw := (w.completion_group m t hx high).1 ux
  have inc : anchors G q.B x ∪ anchors G q.B y ⊆ anchors G q.B u := by
    apply union_subset
    · exact fun _ hv => mem_anchors.mpr ⟨(mem_anchors.mp hv).1,mem_completions.mp ux _ hv⟩
    exact fun _ hv => mem_anchors.mpr ⟨(mem_anchors.mp hv).1,mem_completions.mp uy _ hv⟩
  have bound := degIn_le_degree (G := G) (q.H ∪ q.B) u
  rw [degIn_union h.disj] at bound
  have lo := (w.lower uw).trans (degIn_mono w.sub u)
  have cap := m.degree_le u
  have le : (anchors G q.B x ∪ anchors G q.B y).card ≤ degIn G q.B u := card_le_card inc
  have size := card_union_add_card_inter (anchors G q.B x) (anchors G q.B y)
  rw [(hi.four m h).card_eq,(other.four m h).card_eq] at size
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (anchors G q.B x ∩ anchors G q.B y).card by omega)
  obtain ⟨vx,vy⟩ := mem_inter.mp hv
  exact h.opp_coincide m.degree_le other.mem (other.saves m h) (filter_subset ..)
    (hi.four m h) vx (mem_anchors.mp vy).2

end BK9.V3.Partition
