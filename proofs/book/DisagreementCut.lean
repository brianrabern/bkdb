import OneThinCut
import UnseenExits

/-! # A second return cannot use a second two-edge cut -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj]

variable {n : ℕ} {L : V → Finset V}

def Returns (P : Policy V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Sides V) (K : Holds V) (s : Sides V) (b : Bool) (W : Finset V)
    (L : V → Finset V) (i : V) (n : ℕ) :=
  ∃ (o : P.Offer G r K s b i W) (J : SimpleGraph V) (_ : DecidableRel J.Adj),
    Witness G (o.afterSwap i b) J (L i) ∧ i ∈ L i ∧ n ≤ o.row.card

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (few : exits G s b W W ≤ 2)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem whole_outside : Region G (s b) (· ∈ W) (s b \ W) := by
  have eq : outside (s b) (· ∈ W) = s b \ W := by ext; simp [outside]
  exact ⟨eq.ge,fun _ _ _ h _ => eq.le h⟩

include m sel sink

theorem Returns.chosen (h : P.Returns G r K s b W L i n) :
    P.Chosen G r K s b (· ∈ W) (s b \ W) L i := by
  obtain ⟨o,J,_,f,k,_⟩ := h
  exact ⟨_,J,o.single_entry m sel sink f k⟩

include few

/-- Every return uses precisely the same two old edges. -/
theorem Entry.all_exits (a : P.Entry G r K s b (· ∈ W) (s b \ W) i t J T) :
    let U := T.erase i
    let D := U \ W
    D.Nonempty ∧ (U \ D).Nonempty ∧
    cutEdges J (U \ D) D = exitSet G s b W ∧ (exitSet G s b W).card = 2 := by
  let U := T.erase i
  let D := U \ W
  obtain ⟨z,k,u,_⟩ := a.new
  have non : D.Nonempty := ⟨z,mem_sdiff.mpr ⟨mem_erase.mpr
    ⟨fun e => a.away (e ▸ (mem_sdiff.mp k).1),u⟩,(mem_sdiff.mp k).2⟩⟩
  obtain ⟨v,l,h⟩ := a.old
  obtain ⟨F,Y,f,y,_⟩ := a.base _ h
  have rest : (U \ D).Nonempty := ⟨v,mem_sdiff.mpr ⟨mem_erase.mpr
    ⟨fun e => a.away (e ▸ f.sub y),l⟩,fun g => (mem_sdiff.mp g).2 h⟩⟩
  have sub : cutEdges J (U \ D) D ⊆ exitSet G s b W := by
    rintro ⟨v,z⟩ p
    obtain ⟨d,r,e⟩ := mem_cutEdges.mp p
    obtain ⟨vt,no⟩ := mem_sdiff.mp d
    obtain ⟨zt,out⟩ := mem_sdiff.mp r
    have vw : v ∈ W := by_contra fun j => no (mem_sdiff.mpr ⟨vt,j⟩)
    obtain ⟨I,A,g,w,sub⟩ := a.base _ vw
    have adj := a.wit.edges e
    refine mem_cutEdges.mpr ⟨mem_sdiff.mpr ⟨vw,fun vf => out (sub _ ?_)⟩,
      mem_sdiff.mpr ⟨a.rest zt,out⟩,adj⟩
    exact fixed_keeps m sel a.now a.cur (sink _ a.path) a.wit g (mem_of_mem_erase vt) w vf
      (a.rest zt) (.inl (mem_of_mem_erase zt)) adj
  have lo : 2 ≤ (cutEdges J (U \ D) D).card :=
    a.crossing_bound m (.inl le_rfl) sdiff_subset non rest
  have hi : (exitSet G s b W).card ≤ 2 := by rw [exitSet,card_cutEdges]; exact few
  exact ⟨non,rest,eq_of_subset_of_card_le sub (hi.trans lo),
    Nat.le_antisymm hi (lo.trans (card_le_card sub))⟩

theorem Returns.contains_target (h : P.Returns G r K s b W L i n)
    {e : V × V} (k : e ∈ exitSet G s b W) : e.2 ∈ L i := by
  obtain ⟨o,J,d,f,t,size⟩ := h
  have a := o.single_entry m sel sink f t
  obtain ⟨_,_,eq,_⟩ := a.all_exits m sel sink few
  rw [← eq] at k
  exact mem_of_mem_erase (mem_sdiff.mp (mem_cutEdges.mp k).2.1).1


/-- All old contacts remain in the old part. The fixed contacts
outside the old witness are absent from every earlier return. -/
theorem Offer.private_price (o : P.Offer G r K s b i W)
    (f : Witness G (o.afterSwap i b) J (L i)) (t : i ∈ L i)
    (prev : ∀ j ∈ Q, P.Returns G r K s b W L j n) (fresh : i ∉ Q) (earlier : Q.Nonempty)
    (B : Finset V) (bs : B ⊆ (L i).erase i) (defB : B =
      ((L i).erase i ∩ (s b \ W)).filter fun y => ¬ Ink (· ∈ W) L Q y) :
    o.row.card ≤ (cutEdges J ((L i).erase i \ B) B).card := by
  let U := (L i).erase i
  let D := U \ W
  let A := U \ D
  have a := o.single_entry m sel sink f t
  obtain ⟨dn,an,eq,num⟩ := a.all_exits m sel sink few
  have cut : crossing J A D = 2 := by rw [← card_cutEdges,eq,num]
  have cap := capJ m a.now f _ t
  have high := (TwoExits.rigid f.critical (sdiff_union_of_subset (show D ⊆ U from sdiff_subset)).symm
    t disjoint_sdiff.symm an dn cut cap).1
  have sat := (f.saturated (a.now.1.1.1 b).1 (m.degree_le _) t high.ge).2.2.1
  obtain ⟨d,_⟩ := o.move_data m sel
  have row : o.row ⊆ insert o.high (anchors J A i) := by
    intro v k
    by_cases h : v = o.high
    · exact mem_insert.mpr (.inl h)
    have mem := mem_union_left o.pool k
    have here := o.ready.here k
    have rv := o.ready.domain.release _ mem here
    have iv := o.ready.domain.adjacent sel (mem_union_right _ o.spare) mem
      (fun e => o.away (e.symm ▸ here))
    have vw := (d.all_contacts m here ((d.meets m sel rv h).mpr iv)).1
    have vt : v ∈ o.afterSwap i b := by simp [Offer.afterSwap,exchange,h,here]
    obtain ⟨l,e⟩ := mem_anchors.mp (sat.ge (mem_anchors.mpr ⟨vt,iv⟩))
    exact mem_insert_of_mem (mem_anchors.mpr ⟨mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨iv.ne.symm,l⟩,fun p => (mem_sdiff.mp p).2 vw⟩,e⟩)
  have ra : o.row.card ≤ degIn J A i + 1 := (card_le_card row).trans (card_insert_le ..)
  have rb : 2 ≤ degIn J B i := by
    apply (o.two_outside m sel).trans
    apply card_le_card
    intro v k
    obtain ⟨fix,e⟩ := mem_anchors.mp k
    obtain ⟨vf,vw⟩ := mem_sdiff.mp fix
    have here := (mem_filter.mp vf).1
    have h : v ≠ o.high := fun r => vw (r.symm ▸ o.first.1)
    have vt : v ∈ o.afterSwap i b := by simp [Offer.afterSwap,exchange,h,here]
    obtain ⟨l,g⟩ := mem_anchors.mp (sat.ge (mem_anchors.mpr ⟨vt,e⟩))
    rw [defB]
    refine mem_anchors.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨mem_erase.mpr ⟨e.ne.symm,l⟩,
      mem_sdiff.mpr ⟨here,vw⟩⟩,?_⟩,g⟩
    rintro (old|⟨j,u,p⟩)
    · exact vw old
    obtain ⟨y,F,c⟩ := (prev j u).chosen m sel sink
    have off : i ∉ y b := fun z => fresh
      (((mem_insert.mp (c.side z)).resolve_right a.away).symm ▸ u)
    exact o.private_unseen m sel sink fix e c.path off ⟨F,L j,c.wit,p⟩
  have sub : B ⊆ D := by
    intro v p
    exact mem_sdiff.mpr ⟨bs p,fun w => (mem_filter.mp (defB.le p)).2 (.inl w)⟩
  have sep : ∀ u ∈ A, ∀ v ∈ B, ¬ J.Adj u v := by
    obtain ⟨j,k⟩ := earlier
    intro u l v p g
    have edge : (u,v) ∈ cutEdges J A D := mem_cutEdges.mpr ⟨l,sub p,g⟩
    have mark := (prev j k).contains_target m sel sink few (eq.le edge)
    exact (mem_filter.mp (defB.le p)).2 (.inr ⟨j,k,mark⟩)
  have ds : Disjoint A B := disjoint_sdiff.symm.mono_right sub
  have max := (degIn_mono (G := J) (show U ⊆ L i from erase_subset ..) i).trans cap
  have tot := (degIn_mono (G := J) (union_subset (show A ⊆ U from sdiff_subset) bs) i).trans max
  rw [degIn_union ds] at tot
  have size := o.size
  have ha : degIn J A i = 2 ∨ degIn J A i = 3 := by omega
  have hb : degIn J B i = 2 ∨ degIn J B i = 3 := by omega
  have back : U \ A = D := by ext; simp [A,D]
  have crit : CriticalOn J (insert i U) := by
    rw [show insert i U = L i from insert_erase t]; exact f.critical
  have out := notMem_erase i (L i)
  obtain ⟨c,p⟩ := crit.colour_proper (ssubset_insert out)
  rw [card_cutEdges,crossing_comm]
  by_contra! small
  change crossing J B (U \ B) < o.row.card at small
  have l : crossing J A (U \ A) < degIn J A i * (4 - degIn J A i) := by
    rw [back,cut]; rcases ha with h|h <;> rw [h] <;> decide
  have r : crossing J B (U \ B) < degIn J B i * (4 - degIn J B i) := by
    rcases hb with h|h <;> rw [h] <;> omega
  have := Palette.touch (c := c) crit.bad out p ds sdiff_subset bs l r sep
  omega

theorem Returns.progress {E : Finset V} (h : P.Returns G r K s b W L i n)
    (prev : ∀ j ∈ Q, P.Returns G r K s b W L j n) (early : Q ⊆ E) (fresh : i ∉ Q) :
    (settled G s b (· ∈ W) (s b \ W) L E Q).card + (if Q = ∅ then 2 else n) ≤
      (settled G s b (· ∈ W) (s b \ W) L E (insert i Q)).card := by
  obtain ⟨o,J,d,f,t,size⟩ := h
  have a := o.single_entry m sel sink f t
  let U := (L i).erase i
  let B := (U ∩ (s b \ W)).filter fun y => ¬ Ink (· ∈ W) L Q y
  obtain ⟨bs,non,left,step⟩ := a.growth_cut m sel sink early rfl
    (fun j l => (prev j l).chosen m sel sink) whole_outside fresh
  apply le_trans _ step
  apply Nat.add_le_add_left
  split
  · exact a.crossing_bound m (.inl le_rfl) bs non left
  next ne =>
    exact size.trans (o.private_price m sel sink few f t prev fresh (ne_empty_iff_nonempty.mp ne) B bs rfl)

#print axioms Returns.progress
end ThreeEdges.Support.Policy
