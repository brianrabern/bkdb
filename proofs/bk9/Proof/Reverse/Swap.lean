import Reverse.Disjoint

/-! Moving an unmarked omission without changing any marked node. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B P : Finset V} {y z : V} {X Y : Finset (Finset V)}

/-- Fragment of A-045 used here. -/
def Overlap (G : SimpleGraph V) : Prop :=
  ∀ A B, G.IsNClique 6 A → G.IsNClique 6 B → Hit A B → 5 ≤ (A ∩ B).card

omit [DecidableRel G.Adj] in
theorem Overlap.parts (a : Overlap G) : Parts G := by
  intro A B C ca cb cc h g d
  have u : A ∩ B ∪ (B ∩ C) ⊆ B := union_subset inter_subset_right inter_subset_left
  have e := card_le_card u
  rw [card_union_of_disjoint (Disjoint.mono inter_subset_left inter_subset_right d),
    cb.card_eq] at e
  have := a _ _ ca cb h
  have := a _ _ cb cc g
  omega

omit [DecidableEq V] in
theorem miss_deg (s : ∀ v ∈ A, ¬ G.Adj z v) : degIn G A z = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun _ hv =>
    s _ (mem_anchors.mp hv).1 (mem_anchors.mp hv).2

omit [DecidableEq V] in
theorem miss_of_deg (s : degIn G A z = 0) : ∀ v ∈ A, ¬ G.Adj z v := by
  intro x hx e
  have t : x ∈ anchors G A z := mem_anchors.mpr ⟨hx,e⟩
  rw [card_eq_zero.mp s] at t
  exact notMem_empty _ t

omit [DecidableRel G.Adj] in
theorem Nodes.lower (n : Nodes G J X) (m : y ∉ cut X) : Nodes G (J.erase y) X := by
  intro Q hq
  obtain ⟨s,c,K,hk,u,f⟩ := n _ hq
  refine ⟨?_,c,K,hk,u,fun R hr a v hv => f _ hr a (mem_inter.mpr
    ⟨(mem_inter.mp hv).1,(mem_erase.mp (mem_inter.mp hv).2).2⟩)⟩
  intro v hv
  exact mem_erase.mpr ⟨by rintro rfl; exact m (mem_biUnion.mpr ⟨Q,hq,hv⟩),s hv⟩

theorem Nodes.raise (a : Overlap G) (n : Nodes G (J.erase z) X)
    (h : degIn G (cut X) z = 0) : Nodes G J X := by
  intro Q hq
  obtain ⟨s,c,K,hk,u,f⟩ := n _ hq
  refine ⟨s.trans (erase_subset ..),c,K,hk,u,fun R hr r v hv => ?_⟩
  obtain ⟨vr,vj⟩ := mem_inter.mp hv
  apply f _ hr r
  refine mem_inter.mpr ⟨vr,mem_erase.mpr ⟨?_,vj⟩⟩
  rintro rfl
  have d : Disjoint (R ∩ K) Q := by
    apply disjoint_left.mpr
    intro w hw wq
    exact miss_of_deg h w (mem_biUnion.mpr ⟨Q,hq,wq⟩)
      (hr.isClique vr (mem_inter.mp hw).1 (mem_erase.mp (s wq)).1.symm)
  have e := card_le_card (union_subset (inter_subset_right (s₁ := R)) u)
  rw [card_union_of_disjoint d,hk.card_eq,c.card_eq] at e
  have := a _ _ hr hk r
  omega

theorem erase_score (hy : y ∈ J) (m : y ∉ cut X) :
    score G (J.erase y) X + 2 * degIn G (keep J X) y = score G J X := by
  have e := e2_erase (G := G) (show y ∈ keep J X from mem_sdiff.mpr ⟨hy,m⟩)
  have eq : (keep J X).erase y = keep (J.erase y) X := by ext; simp [keep,and_assoc]
  rw [eq] at e
  unfold score
  omega

variable [Fintype V]

theorem Best.preserves (b : Best G (J.erase y) X) (hy : y ∈ J) (hz : z ∈ J)
    (d : degIn G J y ≤ 6) (f : degIn G J z = 6)
    (s : MaxSplit G (J.erase z)) (a : Overlap G) (n : Marks G (J.erase z) Y)
    (m : y ∉ cut Y) (h : degIn G (cut Y) z = 0) :
    Best G (J.erase z) X ∧ degIn G J y = 6 ∧ degIn G (cut X) y = 0 ∧ degIn G (cut X) z = 0 := by
  have r := Nodes.raise a n.nodes h
  have k := b.marks.best Y (r.lower m)
  have u := b.minScore _ _ s n
  have t := erase_score (G := G) hy m
  have v := erase_score (G := G) hz (X := Y) (fun g => (mem_erase.mp (n.nodes.sub g)).1 rfl)
  have p (x : V) : degIn G J x = degIn G (cut Y) x + degIn G (keep J Y) x := by
    unfold keep
    rw [← degIn_union disjoint_sdiff,union_sdiff_of_subset r.sub]
  have := p y
  have := p z
  have e : score G (J.erase z) Y = score G (J.erase y) X := by omega
  have eq : score G (J.erase y) Y = score G (J.erase y) X := by omega
  have l := b.marks.le (show Peak G (J.erase y) Y from
    ⟨r.lower m,fun W w => (b.marks.best _ w).trans eq.ge⟩)
  have w := b.minKeep _ _ s n e
  have c := n.nodes.size
  have g := b.marks.nodes.size
  rw [card_erase_of_mem hz] at c
  rw [card_erase_of_mem hy] at g
  have eqXY := eq_of_subset_of_card_le l (by omega)
  subst Y
  exact ⟨b.change s n e (by omega),by omega,by omega,h⟩

end BK9.Reverse
