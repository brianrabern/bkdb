import DirectCover

/-! # XIV §2. Choosing a joined pair on a six. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R A B K : Finset V} {s v a q y : V}

theorem three_of_six (m : Minimum G) (cl : G.IsNClique 6 K)
    (cap : degIn G K v ≤ 4) : degIn G K v ≤ 3 := by
  have out : v ∉ K := by
    intro i
    have h := clique_degIn (C := K) (G := G) (fun _ j _ k => cl.isClique j k) i
    rw [cl.card_eq] at h
    omega
  have l := le_card_sdiff (anchors G K v) K
  rw [cl.card_eq] at l
  unfold degIn at cap
  obtain ⟨x,i,z,j,ne⟩ := one_lt_card.mp (show 1 < (K \ anchors G K v).card by omega)
  obtain ⟨xi,ex⟩ := mem_sdiff.mp i
  obtain ⟨zi,ez⟩ := mem_sdiff.mp j
  exact BK9.F.three m cl out xi zi ne (fun e => ex (mem_anchors.mpr ⟨xi,e⟩))
    (fun e => ez (mem_anchors.mpr ⟨zi,e⟩))

omit [Fintype V] [DecidableRel G.Adj] in
theorem spare (size : A.card = 3) (s v : V) : ∃ x ∈ A, x ≠ s ∧ x ≠ v := by
  obtain ⟨x,i,j⟩ := exists_mem_notMem_of_card_lt_card
    (show ({s,v} : Finset V).card < A.card from card_le_two.trans_lt (by omega))
  exact ⟨x,i,by simpa using j⟩

theorem Frame.joined_choice (f : Frame G A q y) (m : Minimum G) (r : R ⊆ f.base)
    (n : f.B.card = 3) (cap : ∀ v ∈ f.B, degIn G R v ≤ 4) :
    ∃ s ∈ A, ∃ v ∈ f.B, ∃ a ∈ A, ∃ b ∈ f.B, s ≠ a ∧ v ≠ b ∧
      ∀ K, G.IsNClique 6 K → K ⊆ nb G R {s,v} → K ⊆ nb G R {a,b} → False := by
  classical
  by_contra! bad
  obtain ⟨s,hs,_⟩ := spare f.triangle.card_eq q y
  obtain ⟨v,hv,_⟩ := spare n q y
  obtain ⟨a,ha,sa,_⟩ := spare f.triangle.card_eq s s
  obtain ⟨b,hb,vb,_⟩ := spare n v v
  obtain ⟨K,cl,ks,_⟩ := bad _ hs _ hv _ ha _ hb sa.symm vb.symm
  have covers (u) (i : u ∈ A) : K ⊆ nb G R {u,v} := by
    obtain ⟨x,hx,xs,xu⟩ := spare f.triangle.card_eq s u
    obtain ⟨P,hp,ps,px,_⟩ := bad _ hs _ hv _ hx _ hb xs.symm vb.symm
    obtain ⟨Q,hq,qx,qu,_⟩ := bad _ hx _ hb _ i _ hv xu vb
    have kp := six_unique m
      (fun h => disjoint_left.mp f.dis_wing (mem_union_left _ hs) (r h))
      (fun h => disjoint_left.mp f.dis_wing (mem_union_right _ hv) (r h))
      (f.left_cost m hs r) (cap v hv) cl hp ks ps
    have pq := six_unique m
      (fun h => disjoint_left.mp f.dis_wing (mem_union_left _ hx) (r h))
      (fun h => disjoint_left.mp f.dis_wing (mem_union_right _ hb) (r h))
      (f.left_cost m hx r) (cap b hb) hp hq px qx
    rw [kp,pq]; exact qu
  have kr := (pair_cover ks).1
  let C := K \ anchors G K v
  have count : 3 ≤ C.card := by
    have h := three_of_six m cl ((degIn_mono kr _).trans (cap v hv))
    have l := le_card_sdiff (anchors G K v) K
    rw [cl.card_eq] at l
    unfold degIn at h
    unfold C
    omega
  let X := insert y (f.T ∪ A)
  have dis : Disjoint X C := by
    refine disjoint_left.mpr ?_
    intro u i j
    have l := r (kr (mem_sdiff.mp j).1)
    exact (mem_sdiff.mp l).2 ((insert_subset_insert y
      (union_subset_union (Subset.refl _) subset_union_left)) i)
  have large : 6 ≤ X.card := by
    have out : y ∉ f.T ∪ A := fun h => (mem_union.mp h).elim f.yT f.yA
    unfold X
    rw [card_insert_of_notMem out,card_union_of_disjoint (f.apart.mono_right subset_union_left),
      f.triangle.card_eq]
    have := f.centre.size
    omega
  have small := BK9.F.Parts.small m (F := A) (U := X ∪ C)
    ((subset_union_right.trans (subset_insert ..)).trans subset_union_left)
    f.triangle.card_eq.ge (by
      intro u i w j ne
      rcases mem_union.mp j with l | l
      · rcases mem_insert.mp l with rfl | k
        · exact (f.touch _ i).symm
        rcases mem_union.mp k with k | k
        · exact (f.centre.full _ k _ (mem_union_left _ i)).symm
        · exact f.triangle.isClique i k ne.symm
      obtain ⟨k,e⟩ := mem_sdiff.mp l
      exact (mem_anchors.mp ((mem_union.mp ((pair_cover (covers u i)).2 k)).resolve_right e)).2)
  rw [card_union_of_disjoint dis] at small
  omega

end BK9.V3.Direct
