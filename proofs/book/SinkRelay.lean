import SinkEight

/-! # Passing a single fixed blank through an exchange -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {C D A B Q R W T : Finset V} {v w x y z i : V}
    {J : SimpleGraph V} [DecidableRel J.Adj] {c : V → ℕ}

variable (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (sink : Sink (P.Move G r K b) s)
    (h : P.Trim G r K s b D) (comp : Component G D C)
    (a : P.Opens G r K s b C x i)
    (bad : ∀ t, ReflTransGen (P.Move G r K b) s t → ¬ ColOn G (slice G t b D) 4)
    (col : FourOn G (withoutPart G s b D C) c)

include m sel sink h comp a bad col
/-- If the fixed blank cannot be passed on, then the incoming release
lies in a four with eight separate contacts of the departing colour.
Every other departure opening C for this spare is excluded. -/
theorem Opens.relay :
    (∃ v ∈ D, ColOn G (slice G (exchange s b x i) b (D.erase v)) 4) ∨
    ((∀ y, P.Opens G r K s b C y i → y = x) ∧
      ∃ Q, i ∈ Q ∧ Row G (exchange s b x i b) Q i ∧ Q.card = 4 ∧
        (∀ y ∈ Q, (anchors G (D \ C) y).card = 2 ∧
          ∀ v ∈ anchors G (D \ C) y, c v = c x) ∧
        ∀ y ∈ Q, ∀ w ∈ Q, y ≠ w →
          Disjoint (anchors G (D \ C) y) (anchors G (D \ C) w)) := by
  let t := exchange s b x i
  have path := ReflTransGen.single a.step
  have same := fixed_eq m sel sink path
  have df := h.sub.trans same.ge
  have st := sink_again sink path
  by_cases go : ∃ v ∈ D, ColOn G (slice G t b (D.erase v)) 4
  · exact .inl go
  right
  have drop (A : Finset V) (sub : A ⊆ D) (no : ¬ ColOn G (slice G t b A) 4) :
      ¬ ColOn G (slice G t b (A \ C)) 4 := by
    obtain ⟨B,k,g⟩ := core_inside (sub.trans df) no
    have inc : B ⊆ A \ C := fun v l => mem_sdiff.mpr ⟨k l,fun vc => a.2.2
      (component_clear m sel st (comp.sub.trans df) comp.conn vc (g.seen l))⟩
    exact fun p => g.bad (colOn_of_subgraph p (union_subset_union Subset.rfl inc)
      (fun _ _ _ _ e => e))
  have stop : Stuck G t b (D \ C) := by
    refine ⟨drop D Subset.rfl (bad _ path),fun v l => ?_⟩
    have eq : (D \ C).erase v = D.erase v \ C := by ext; simp; tauto
    rw [eq]
    exact drop _ (erase_subset ..) (fun p => go ⟨v,(mem_sdiff.mp l).1,p⟩)
  obtain ⟨J,dec,W,d⟩ := a.1
  have ri := (d.enters m a.2.1).1
  have rt (v) (k : v ∈ releaseSetAt G t b) (ne : v ≠ i) :
      v ∈ releaseSetAt G s b ∧ v ≠ x := by
    obtain ⟨vt,n⟩ := mem_sdiff.mp k
    have l : v ∈ (s b).erase x := by simpa [t,exchange,ne] using vt
    exact ⟨mem_sdiff.mpr ⟨mem_of_mem_erase l,fun f => n (same.ge f)⟩,(mem_erase.mp l).1⟩
  have inc : (slice G t b (D \ C)).erase i ⊆ withoutPart G s b D C := by
    intro v k
    obtain ⟨ne,l⟩ := mem_erase.mp k
    exact (mem_union.mp l).elim (fun g => mem_union_left _ (rt _ g ne).1) (mem_union_right _)
  have paint : FourOn G ((slice G t b (D \ C)).erase i) c :=
    ⟨fun _ k => col.bound _ (inc k),fun _ k _ l => col.valid _ (inc k) _ (inc l)⟩
  have sub := (sdiff_subset (s := D) (t := C)).trans df
  obtain ⟨Q,iq,row,size,b',_,pairs⟩ := stop.four m sel a.2.1 sub ri paint
  have eq : b' = c x := by
    obtain ⟨v,k,e⟩ := mem_image.mp ((two_openings m sel sink h comp bad
      (singleton_nonempty x) (fun y l => (mem_singleton.mp l).symm ▸ a) col).2.1
      (mem_image_of_mem c (mem_singleton_self x)))
    have l := mem_anchors.mp k
    exact ((pairs i iq).2 v (mem_anchors.mpr ⟨(mem_inter.mp l.1).1,l.2⟩)).symm.trans e
  subst b'
  refine ⟨?_,Q,iq,row,size,pairs,fun _ k _ l ne =>
    row.separate_four m sel a.2.1 sub iq size k l ne⟩
  intro y other
  let S : Finset V := {x,y}
  have non : S.Nonempty := ⟨x,by simp [S]⟩
  have all (w) (l : w ∈ S) : P.Opens G r K s b C w i := by
    rcases mem_insert.mp l with rfl|l
    · exact a
    exact (mem_singleton.mp l).symm ▸ other
  have yS : y ∈ S := by simp [S]
  obtain ⟨v,k,e⟩ := mem_image.mp ((two_openings m sel sink h comp bad non all col).2.1
    (mem_image_of_mem c yS))
  have l := mem_anchors.mp k
  exact opening_inj m sel all col yS (show x ∈ S by simp [S])
    (e.symm.trans ((pairs i iq).2 v (mem_anchors.mpr ⟨(mem_inter.mp l.1).1,l.2⟩)))

#print axioms Opens.relay
end ThreeEdges.Support.Policy
