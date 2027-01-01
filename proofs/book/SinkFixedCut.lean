import SinkSmallCuts
import PairDegrees

/-! # No fixed vertex separates incoming contacts -/
namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Partition Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s t u : Sides V} {b : Bool} {K : Holds V}
    {D A B Q R Z W F : Finset V} {v w x y z i : V} {c : V → ℕ}

open ThreeEdges.SmallCuts
variable {J : SimpleGraph V} [DecidableRel J.Adj]
    (d : P.Departure G r K s b x w J W) (m : Reverse.Minimum G)
    (next : (P.chosen G r).current K (exchange s b x w)) (sel : P.Selected G r K)

omit [Fintype V] [DecidableRel J.Adj] in
theorem linked_zero {S : Finset V} (cn : ConnOn J W) (le : J ≤ G) (sub : W ⊆ S)
    (sat : anchors G S x ⊆ W) : Together G S x 0 := by
  intro A asub zero
  by_contra n
  obtain ⟨u,h⟩ := card_pos.mp (show 0 < degIn G A x by omega)
  obtain ⟨v,k⟩ := card_pos.mp (show 0 < degIn G (S \ A) x by omega)
  have uf := sat (filter_subset_filter _ asub h)
  have vf := sat (filter_subset_filter _ sdiff_subset k)
  obtain ⟨i,l,j,r,o,e⟩ := exists_crossing cn (show W ∩ A ⊆ W from inter_subset_left)
    ⟨u,mem_inter.mpr ⟨uf,(mem_anchors.mp h).1⟩⟩ vf
    (fun t => (mem_sdiff.mp (mem_anchors.mp k).1).2 (mem_inter.mp t).2)
  rw [← card_cutEdges] at zero
  exact (card_pos.mpr (show (cutEdges G A (S \ A)).Nonempty from
    ⟨(i,j),mem_cutEdges.mpr ⟨(mem_inter.mp l).2,mem_sdiff.mpr
      ⟨sub r,fun a => o (mem_inter.mpr ⟨r,a⟩)⟩,le e⟩⟩)).not_ge zero

omit [Fintype V] in
private theorem positive {S : Finset V} (a : degIn G S x = 5) (z : V) :
    2*0 < degIn G (S.erase z) x := by
  by_cases t : z ∈ S
  · have h := K6Free.degIn_insert_of_notMem (G := G) (x := x) (notMem_erase z S)
    rw [insert_erase t,a] at h
    split_ifs at h <;> omega
  rw [erase_eq_of_notMem t,a]
  decide

include d m in
theorem Departure.connected_off_fixed (fix : z ∈ fixed G s b) :
    ConnOn J ((W.erase x).erase z) := by
  have nz : x ≠ z := fun e => (mem_filter.mp fix).2 (e ▸ d.source m)
  by_cases l : z ∈ W
  · by_contra bad
    obtain ⟨_,_,_,_,q,h,f,_⟩ := d.witness.critical.ore_split d.mem l nz bad
    have p := (d.cur.1.1.1 b).1
    have cap (u) (k : u ∈ W) : degIn J W u ≤ 5 :=
      (card_le_card (d.witness.anchors_le u)).trans (d.witness.upper p (m.degree_le _) k)
    have hi := (q.critical_degrees h f (cap _ d.mem) (cap _ l)).2.1
    exact (mem_filter.mp fix).2 ⟨d.witness.sub l,
      (d.witness.saturated p (m.degree_le _) l hi.ge).1⟩
  rw [erase_eq_of_notMem (fun h => l (mem_of_mem_erase h))]
  exact d.witness.critical.two_connected.2 _ d.mem

include d m in
theorem Departure.avoid_fixed (fix : z ∈ fixed G s b) :
    Together G (((s b).erase x).erase z) x 0 := by
  have cn := d.connected_off_fixed m fix
  apply linked_zero cn d.witness.edges (erase_subset_erase z (erase_subset_erase x d.witness.sub))
  intro v h
  obtain ⟨i,e⟩ := mem_anchors.mp h
  obtain ⟨n,k⟩ := mem_erase.mp i
  exact mem_erase.mpr ⟨n,mem_erase.mpr
    ⟨e.ne.symm,(d.all_contacts m (mem_of_mem_erase k) e).1⟩⟩

include m sel in
theorem fixed_walk (path : ReflTransGen (P.Move G r K b) s t) (fix : z ∈ fixed G t b) :
    ReflTransGen (SmallCuts.Step G 0) ((s b).erase z) ((t b).erase z) := by
  induction path with
  | refl => exact .refl
  | @tail u v _ e ih =>
    have old := fixed_sub m sel (.single e) fix
    apply (ih old).tail
    obtain ⟨L,dec,T,y,a,g,rfl,n⟩ := e
    obtain ⟨out,l,r,_⟩ := g.cut_data m n
    have zy : z ≠ y := fun h => (mem_filter.mp old).2 (h.symm ▸ g.source m)
    have za : z ≠ a := fun h => g.outside (h ▸ (mem_filter.mp old).1)
    refine ⟨((u b).erase y).erase z,y,a,?_,?_,fun h => notMem_erase y _ (mem_of_mem_erase h),
      fun h => out (mem_of_mem_erase h),positive l z,positive r z,g.avoid_fixed m old⟩
    · have := (g.source m).1
      ext v
      simp only [mem_erase,mem_insert]
      grind
    ext v
    simp only [exchange,↓reduceIte,mem_insert,mem_erase]
    grind

include d m next sel in
/-- Delete z for the entire walk. The zero-cut version now applies
even when the five neighbours have only four survivors. -/
theorem Departure.together_off_fixed (sink : Sink (P.Move G r K b) s)
    (fix : z ∈ fixed G s b) : Together G (((s b).erase x).erase z) w 0 := by
  have move : P.Move G r K b s (exchange s b x w) := ⟨J,_,W,x,w,d,rfl,next⟩
  have path := fixed_walk m sel (sink _ (.single move)) fix
  obtain ⟨out,l,r,_⟩ := d.cut_data m next
  have zx : z ≠ x := fun h => (mem_filter.mp fix).2 (h.symm ▸ d.source m)
  have zw : z ≠ w := fun h => d.outside (h ▸ (mem_filter.mp fix).1)
  apply SmallCuts.recurrent (fun h => notMem_erase x _ (mem_of_mem_erase h))
    (fun h => out (mem_of_mem_erase h)) (positive l z) (positive r z) (d.avoid_fixed m fix)
  have a : insert x (((s b).erase x).erase z) = (s b).erase z := by
    have := (d.source m).1
    ext v
    simp only [mem_insert,mem_erase]
    grind
  have t : insert w (((s b).erase x).erase z) = (exchange s b x w b).erase z := by
    ext v
    simp only [exchange,↓reduceIte,mem_insert,mem_erase]
    grind
  rwa [a,t]

#print axioms Departure.together_off_fixed
end ThreeEdges.Support.Policy
