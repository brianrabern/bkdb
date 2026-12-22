import Reverse.Priorities

/-! At maximum displacement a removable representative started on D.
Its five group-mates consume five of its nine possible incident edges. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D Q R T E L : Finset V} {x y z p : V} {X : Finset (Finset V)}
  {a b c d : Board V} {i j : ℕ}

omit [DecidableRel G.Adj] in
theorem Fixed.off (v : Fixed G Q X) (n : Nodes G D X) (h : p ∈ Q) (m : p ∈ Dᶜ) :
    Q.erase p ⊆ D ∧ Q.erase p ∈ X := by
  obtain ⟨_,x,_,k⟩ := v
  have s := (n _ k).1
  have eq : p = x := by
    by_contra ne
    exact mem_compl.mp m (s (mem_erase.mpr ⟨ne,h⟩))
  exact eq ▸ And.intro s k

theorem Walk.start_ready (w : Walk G a i b) : Ready G a := by
  induction w with
  | start r => exact r
  | next _ _ ih => exact ih

theorem Displaced.original (t : Displaced G a b) (g : Minimum G) (f : G.CliqueFree 7)
    (r : y ∈ removable G b.H 3) (m : Member G b.X y) : Original G a y := by
  have up := t.reach.agree.groups
  have mm := up.member.mpr m
  refine ⟨?_,mm⟩
  by_contra n
  obtain ⟨Q,E,k,s,hy,count,moves⟩ := t.reach.ready.marked g f r m
  have ra := t.reach.choose_spec.start_ready
  have v := ((up Q).mpr k).off ra.focus.stable.marks.nodes (s hy) (mem_compl.mpr n)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (E.erase y).card by
    rw [card_erase_of_mem hy]; omega)
  obtain ⟨ne,ze⟩ := mem_erase.mp hz
  obtain ⟨c,step⟩ := moves _ ze
  have zo : Original G a z :=
    ⟨v.1 (mem_erase.mpr ⟨ne,s ze⟩),⟨Q,(up Q).mpr k,s ze⟩⟩
  exact (step.up (fun e => n e.1) zo).not_ge (t.orig _ (t.reach.step step))

theorem Member.five (m : Member G b.X p) (t : Ready G b) (hp : p ∈ b.H)
    (s : Align G b c) (k : Ready G c) (u : p ∈ c.H) :
    ∃ P ⊆ b.D, P ⊆ c.D ∧ P.card = 5 ∧ ∀ v ∈ P, G.Adj p v := by
  obtain ⟨Q,q,h⟩ := m
  refine ⟨Q.erase p,(q.off t.focus.stable.marks.nodes h hp).1,
    (((s.groups _).mp q).off k.focus.stable.marks.nodes h u).1,
    (unique_minus q.1 h).card_eq,fun v hv => ?_⟩
  exact q.1.isClique h (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm

theorem Member.outside (m : Member G b.X p) (t : Ready G b) (r : p ∈ removable G b.H 3)
    (g : Minimum G) (l : T ⊆ b.D) (no : ∀ x ∈ T, ¬ Member G b.X x) :
    degIn G T p ≤ 1 := by
  obtain ⟨Q,q,h⟩ := m
  have dj : Disjoint (Q.erase p) T := disjoint_left.mpr fun z hz e =>
    no z e ⟨Q,q,(mem_erase.mp hz).2⟩
  have sub := (q.off t.focus.stable.marks.nodes h (mem_removable.mp r).1).1
  have hi := degIn_mono (G := G) (union_subset sub l) p
  have cap := (degIn_le_degree (G := G) (b.D ∪ b.H) p).trans (g.degree_le _)
  rw [degIn_union dj,degIn_erase_self] at hi
  have eq := clique_deg q.1 h
  have d : Disjoint b.D b.H := disjoint_compl_right
  rw [degIn_union d] at cap
  have lo := t.focus.stable.split.1.degree g r
  unfold Board.H at cap
  omega

end BK9.Reverse
