import JointRepair

/-! # Leave the shared releases uncoloured as well -/
namespace ThreeEdges.Support.Policy.Offer
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition BK9.V3.Static Palette Relation
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {K : Holds V} {Y W D A B S : Finset V} {w i j z u : V}
    {o : P.Offer G r K s b w W} {c : V → ℕ}

/-- A release used by tests for different candidates. The witnesses
may be chosen independently, even for different boundary vertices. -/
def Shared (o : P.Offer G r K s b w W) (Y : Finset V) (u : V) :=
  u ∈ o.outside Y ∧ ∃ i j D A, o.Test Y i D ∧ o.Test Y j A ∧ i ≠ j ∧
    ∃ z ∈ D, G.Adj u z ∧ ∃ v ∈ A, G.Adj u v

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (p : P.BestPaint G r K s b Y) (blank : o.high ∈ s b \ Y)
include m sel p blank

/-- Even with the candidate present, a shared release has degree at most
three. Adding the private test brings this to at most four. -/
theorem Shared.bounds (share : o.Shared Y u) (h : o.Test Y i D) :
    degIn G (insert i (o.outside Y)) u ≤ 3 ∧ degIn G (insert i (o.outside Y) ∪ D) u ≤ 4 := by
  obtain ⟨ue,j,k,A,B,g,f,ne,z,za,uz,v,vb,uv⟩ := share
  obtain ⟨cur,sub,_,_,_⟩ := o.option_data m sel p blank h.option
  have ut := sub (mem_insert_of_mem (o.outside_sub ue))
  have ru : Release G (o.atOption i b) u := by_contra fun no =>
    g.border za ue uz.symm ((fixed_eq m sel p.sink (o.path m sel h.option)).le
      (mem_filter.mpr ⟨ut,no⟩))
  have five := ((cur.1.1.1 b).1.opposite (m.degree_le _) ru.1 ru.2).1
  have vY := f.parts vb
  have zY := g.parts za
  have zv : z ≠ v := fun e => Finset.disjoint_left.mp (g.disjoint m sel p f ne) za (e.symm ▸ vb)
  have no := (o.option_data m sel p blank h.option).2.2.1
  have vi : v ≠ i := fun r => no (r ▸ vY.1)
  have zi : z ≠ i := fun r => no (r ▸ zY.1)
  constructor
  · have le := card_le_card (show insert z (insert v (anchors G (insert i (o.outside Y)) u)) ⊆
        anchors G (o.atOption i b) u from
      insert_subset (mem_anchors.mpr ⟨sub (mem_insert_of_mem zY.1),uz⟩)
        (insert_subset (mem_anchors.mpr ⟨sub (mem_insert_of_mem vY.1),uv⟩)
          (filter_subset_filter _ ((insert_subset_insert i o.outside_sub).trans sub))))
    rw [card_insert_of_notMem (by simp [zv,zi,mem_anchors,zY.2.2]),
      card_insert_of_notMem (by simp [vi,mem_anchors,vY.2.2])] at le
    unfold degIn at five ⊢
    omega
  have lost : ∃ x ∈ Y, G.Adj u x ∧ x ∉ o.outside Y ∪ D := by
    by_cases e : i = j
    · exact ⟨v,vY.1,uv,fun a => (mem_union.mp a).elim vY.2.2
        (Finset.disjoint_right.mp (h.disjoint m sel p f (e ▸ ne)) vb)⟩
    exact ⟨z,zY.1,uz,fun a => (mem_union.mp a).elim zY.2.2
      (Finset.disjoint_right.mp (h.disjoint m sel p g e) za)⟩
  obtain ⟨x,xy,e,no⟩ := lost
  have xi : x ≠ i := fun r => (o.option_data m sel p blank h.option).2.2.1 (r ▸ xy)
  have ds : D ⊆ Y := fun _ k => (h.parts k).1
  have le := card_le_card (show insert x (anchors G (insert i (o.outside Y) ∪ D) u) ⊆
      anchors G (o.atOption i b) u from
    insert_subset (mem_anchors.mpr ⟨sub (mem_insert_of_mem xy),e⟩)
      (filter_subset_filter _ (union_subset ((insert_subset_insert i o.outside_sub).trans sub)
        (ds.trans ((subset_insert ..).trans sub)))))
  rw [card_insert_of_notMem (fun h => no (by
    have k := (mem_anchors.mp h).1
    rwa [insert_union,mem_insert,or_iff_right xi] at k))] at le
  unfold degIn at five ⊢
  omega

variable (shared : ∀ u ∈ S, o.Shared Y u)
include shared

/-- With the seat empty even the colours of all shared releases
can be chosen after the rest of the common graph. -/
theorem restore_shared (d : V → Finset V) (hd : ∀ i ∈ o.options, o.Test Y i (d i))
    (pc : Paint G (o.outside Y \ S) 4 c) :
    Extends G 4 (o.outside Y \ S) (S ∪ o.options.biUnion d) (fun v a => a = c v) := by
  have se : S ⊆ o.outside Y := fun _ h => (shared _ h).1
  have eq := sdiff_union_of_subset se
  have cap (u) (k : u ∈ S) : degIn G (o.outside Y \ S ∪ S) u ≤ 3 := by
    rw [eq]
    exact (degIn_mono (subset_insert ..) _).trans ((shared u k).bounds m sel p blank (hd _ (mem_insert_self ..))).1
  have step : Extends G 4 (o.outside Y \ S) S (fun v a => a = c v) := by
    by_contra no
    obtain ⟨_,s,⟨v,h⟩,_,_,_,k⟩ := stalled (L := fun v a => a = c v) ⟨c,by simpa using pc,fun _ _ => rfl⟩ no
      disjoint_sdiff.symm (fun u a => (cap u a).trans (by decide))
    exact (cap v (s h)).not_gt (by rw [k v h]; decide)
  obtain ⟨g,paint,agree⟩ := step
  rw [eq] at paint
  obtain ⟨f,k,same⟩ := restore_tests m sel p blank d hd paint
  exact ⟨f,by rwa [← union_assoc,eq],fun _ h => (same _ (mem_sdiff.mp h).1).trans (agree _ h)⟩

/-- No assumptions about how colours on S can be coordinated are needed.
Every stalled family still contains a private fixed contact. -/
theorem Test.with_shared (h : o.Test Y i D) (q : Pairing)
    (pc : Paint G (insert i (o.outside Y \ S)) 4 c) :
    ∃ A ⊆ S ∪ D, Closed G (S ∪ D) A ∧ 0 < degIn G (A ∩ D) i ∧
      ¬ Extends G 4 (insert i (o.outside Y \ S)) A (q.allows c) ∧
      ∀ B, q.Free G (insert i (o.outside Y \ S)) c B → (cutEdges G A B).card ≠ 1 := by
  let E := insert i (o.outside Y \ S)
  have se : S ⊆ o.outside Y := fun _ h => (shared _ h).1
  have eq : E ∪ (S ∪ D) = insert i (o.outside Y) ∪ D := by
    unfold E
    rw [← union_assoc,insert_union,sdiff_union_of_subset se]
  have no := (o.option_data m sel p blank h.option).2.2.1
  have dis : Disjoint E (S ∪ D) := by
    apply Finset.disjoint_left.mpr
    intro v k a
    rcases mem_union.mp a with t|t
    · exact (mem_insert.mp k).elim (fun r => no (r ▸ o.outside_sub (se t))) fun g => (mem_sdiff.mp g).2 t
    exact Finset.disjoint_right.mp h.apart t (insert_subset_insert i sdiff_subset k)
  have cap (v) (k : v ∈ S ∪ D) : degIn G (E ∪ (S ∪ D)) v ≤ 4 := by
    rw [eq]
    exact (mem_union.mp k).elim (fun t => ((shared _ t).bounds m sel p blank h).2)
      (fun t => (h.degree m sel p blank t).le)
  have bad : ¬ Extends G 4 E (S ∪ D) (q.allows c) := by
    rintro ⟨g,hg,_⟩
    rw [eq] at hg
    exact h.bad ⟨g,hg⟩
  have start : Extends G 4 E ∅ (q.allows c) := ⟨c,by simpa [E] using pc,fun _ _ => .inl rfl⟩
  obtain ⟨A,s,n,miss,cl,k,tight⟩ := stalled start bad dis cap
  have pos : (A ∩ D).Nonempty := by
    obtain ⟨v,va⟩ := n
    rcases mem_union.mp (s va) with vs|vd
    · by_contra empty
      have none : degIn G D v = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro y
        obtain ⟨u,ud,e⟩ := degIn_pos_iff.mp y
        exact empty ⟨u,mem_inter.mpr ⟨cl _ va _ (mem_union_right _ ud) e,ud⟩⟩
      have t := tight v va
      rw [eq,degIn_union h.apart,none,Nat.add_zero] at t
      exact ((shared v vs).bounds m sel p blank h).1.not_gt (by rw [t]; decide)
    exact ⟨v,mem_inter.mpr ⟨va,vd⟩⟩
  have part : Closed G D (A ∩ D) := fun _ t _ a e =>
    mem_inter.mpr ⟨cl _ (mem_inter.mp t).1 _ (mem_union_right _ a) e,a⟩
  exact ⟨A,s,cl,h.contact m sel p blank inter_subset_right pos part,miss,fun _ a => k _ (q.turn pc a)⟩

#print axioms restore_shared
#print axioms Test.with_shared
end ThreeEdges.Support.Policy.Offer
