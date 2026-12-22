import Branch.Basic

/-! Transport ordinary adjacency and degree-six removability across the
edge-family encoding in lean-a021/K6Free/MatchingGraph. -/
open Finset
namespace BK9.Branch
open Hyper Reverse K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L : Finset V}

theorem edge_chain (k : Kernel G J L) (s : Shape G L (highs G L)) :
    Chain (edgeFam G L) := by
  have hi : ∀ v, High (edgeFam G L) v → v ∈ highs G L := by
    intro v h
    obtain ⟨d,r⟩ := (rem_edgeFam_iff k.bad).mp h.1
    exact mem_highs.mpr ⟨d,r,(hdeg_edgeFam d).symm.trans h.2⟩
  constructor
  · intro p x y z hp hx hy hz a b c i j l
    have m : ({x,y,z} : Finset V) ⊆ anchors G (highs G L) p := by
      exact insert_subset (mem_anchors.mpr ⟨hi _ hx,(oadj_edgeFam_iff.mp a).2.2⟩)
        (insert_subset (mem_anchors.mpr ⟨hi _ hy,(oadj_edgeFam_iff.mp b).2.2⟩)
        (singleton_subset_iff.mpr (mem_anchors.mpr ⟨hi _ hz,(oadj_edgeFam_iff.mp c).2.2⟩)))
    have h := (card_le_card m).trans (s.degree _ (hi _ hp))
    rw [card_insert_of_notMem (by simp [i,j]),card_pair l] at h
    contradiction
  · intro x y z w hx hy hz a b c d e f
    have t : G.IsNClique 3 {x,y,z} := by
      have q : G.IsNClique 1 {z} := ⟨by simp,card_singleton _⟩
      have r := q.insert (fun v hv => show G.Adj y v from
        (mem_singleton.mp hv) ▸ (oadj_edgeFam_iff.mp c).2.2)
      apply r.insert
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact (oadj_edgeFam_iff.mp a).2.2
      exact (oadj_edgeFam_iff.mp b).2.2
    apply s.apart _ (insert_subset (hi _ hx)
      (insert_subset (hi _ hy) (singleton_subset_iff.mpr (hi _ hz)))) t w
      (oadj_edgeFam_iff.mp d).1
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact (oadj_edgeFam_iff.mp d).2.2
    · exact (oadj_edgeFam_iff.mp e).2.2
    exact (oadj_edgeFam_iff.mp f).2.2
  · intro S n u two
    have sub : S ⊆ highs G L := fun _ h => hi _ (u _ h)
    obtain ⟨Q,v,q⟩ := s.cycles S sub n (by
      intro x hx
      obtain ⟨y,hy,z,hz,i,b,c⟩ := two x hx
      have t : {y,z} ⊆ anchors G S x := insert_subset (mem_anchors.mpr
        ⟨hy,(oadj_edgeFam_iff.mp b).2.2⟩) (singleton_subset_iff.mpr (mem_anchors.mpr
        ⟨hz,(oadj_edgeFam_iff.mp c).2.2⟩))
      exact (card_pair i) ▸ card_le_card t)
    have e (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (ne : x ≠ y) : OAdj (edgeFam G L) x y :=
      oadj_edgeFam_iff.mpr ⟨(mem_highs.mp (sub (v hx))).1,(mem_highs.mp (sub (v hy))).1,
        q.isClique hx hy ne⟩
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp (by rw [q.card_eq]; decide : 2 < Q.card)
    exact ⟨x,v hx,y,v hy,z,v hz,e _ hx _ hy xy,e _ hx _ hz xz,e _ hy _ hz yz⟩

theorem nested_of_five (h : Five) : Nested := by
  intro V _ _ G _ J L k s
  obtain ⟨x,r⟩ := k.hole
  have m : Hyp (edgeFam G L) := by
    refine ⟨⟨wf_edgeFam _,fun hc => k.bad (colOn_of_hcol_edgeFam hc),
      ⟨x,(rem_edgeFam_iff k.bad).mpr (mem_removable.mp (k.restrict r))⟩,?_⟩,edge_chain k s⟩
    intro v hv
    have u := ((rem_edgeFam_iff k.bad).mp hv).1
    rw [hdeg_edgeFam u]
    exact k.high u
  obtain ⟨Q,q,c⟩ := h V _ m
  obtain ⟨sub,a⟩ := isNClique_of_oclique_edgeFam q c
  exact k.free Q (sub.trans k.sub) a

theorem reduction_of_five (h : Five) : Reduction := reduction_of_nested (nested_of_five h)

end BK9.Branch
