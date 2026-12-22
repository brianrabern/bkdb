import Reverse.Overlap

/-! Ordinary moves in the cases of no six-clique or several six-cliques. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B P : Finset V} {y z : V} {X Y : Finset (Finset V)}

omit [DecidableRel G.Adj] in
theorem hits_all (a : A ⊆ J) (c : G.IsNClique 6 A) (h : y ∈ removable G J 5) :
    y ∈ A := by
  by_contra n
  have hm : A ⊆ J.erase y := fun v hv => mem_erase.mpr ⟨by grind,a hv⟩
  obtain ⟨w,r,t⟩ := (mem_removable.mp h).2
  have f : Set.MapsTo w A (range 5) := fun v hv => mem_range.mpr (r _ (hm hv))
  have i : Set.InjOn w A := by
    intro v hv u hu eq
    by_contra ne
    exact t v (hm hv) u (hm hu) (c.isClique hv hu ne) eq
  have := card_le_card_of_injOn w f i
  rw [card_range,c.card_eq] at this
  omega

omit [DecidableRel G.Adj] in
theorem six_size (a : G.IsNClique 6 A) (b : G.IsNClique 6 B) (ne : A ≠ B) :
    7 ≤ (A ∪ B).card := by
  by_contra! h
  have sa := eq_of_subset_of_card_le (subset_union_left (s₁ := A) (s₂ := B))
    (by rw [a.card_eq]; omega)
  have sb := eq_of_subset_of_card_le (subset_union_right (s₁ := A) (s₂ := B))
    (by rw [b.card_eq]; omega)
  exact ne (sa.trans sb.symm)

theorem cores (ov : Overlap G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (bad : ¬ ColOn G J 5)
    (hy : y ∈ removable G J 5) (d : ∀ v ∈ J, degIn G J v ≤ 6) :
    5 ≤ (A ∩ B).card ∧ y ∈ A ∩ B ∧ A ∩ B ⊆ removable G J 5 ∧
      ∀ v ∈ A ∩ B, degIn G J v = 6 ∧ anchors G J v ⊆ A ∪ B := by
  have ya := hits_all sa a hy
  have yb := hits_all sb b hy
  have l := ov A B a b (fun h => disjoint_left.mp h ya yb)
  have cap := six_removable bad hy (d _ (mem_removable.mp hy).1) sa a
  have notsub : ¬ A ⊆ B := fun h => ne (eq_of_subset_of_card_le h (by rw [a.card_eq,b.card_eq]))
  obtain ⟨x,xa,xb⟩ := not_subset.mp notsub
  have xn : x ∈ A \ removable G J 5 :=
    mem_sdiff.mpr ⟨xa,fun h => xb (hits_all sb b h)⟩
  refine ⟨l,mem_inter.mpr ⟨ya,yb⟩,?_,?_⟩
  · intro v hv
    obtain ⟨va,vb⟩ := mem_inter.mp hv
    by_contra no
    exact xb ((card_le_one.mp cap _ (mem_sdiff.mpr ⟨va,no⟩) _ xn) ▸ vb)
  intro v hv
  obtain ⟨va,vb⟩ := mem_inter.mp hv
  have sub : (A ∪ B).erase v ⊆ anchors G J v := by
    intro u hu
    obtain ⟨h,hm⟩ := mem_erase.mp hu
    exact mem_anchors.mpr ⟨union_subset sa sb hm,(mem_union.mp hm).elim
      (fun e => a.isClique va e h.symm) (fun e => b.isClique vb e h.symm)⟩
  have lt : 6 ≤ ((A ∪ B).erase v).card := by
    rw [card_erase_of_mem (mem_union_left B va)]
    have := six_size a b ne
    omega
  have hi := d _ (sa va)
  have eq := eq_of_subset_of_card_le sub (hi.trans lt)
  exact ⟨hi.antisymm (lt.trans (card_le_card sub)),eq ▸ erase_subset ..⟩

omit [DecidableRel G.Adj] in
theorem clear_multi (ov : Overlap G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (hz : z ∈ A ∩ B)
    (n : Nodes G (J.erase z) X) : Disjoint (A ∪ B) (cut X) := by
  obtain ⟨za,zb⟩ := mem_inter.mp hz
  apply disjoint_left.mpr
  intro v hv h
  obtain ⟨Q,q,vq⟩ := mem_biUnion.mp h
  obtain ⟨_,cq,K,k,u,t⟩ := n _ q
  have ab : Hit A B := fun e => disjoint_left.mp e za zb
  have ak : Hit A K := by
    rcases mem_union.mp hv with h|h
    · exact fun e => disjoint_left.mp e h (u vq)
    exact ov.parts A B K a b k ab (fun e => disjoint_left.mp e h (u vq))
  have bk := ov.parts B A K b a k (fun e => ab e.symm) ak
  have s : (A ∪ B).erase z ⊆ Q := by
    intro w hw
    obtain ⟨wz,m⟩ := mem_erase.mp hw
    have e := mem_erase.mpr ⟨wz,union_subset sa sb m⟩
    exact (mem_union.mp m).elim (fun p => t A a ak (mem_inter.mpr ⟨p,e⟩))
      (fun p => t B b bk (mem_inter.mpr ⟨p,e⟩))
  have := card_le_card s
  rw [cq.card_eq,card_erase_of_mem (mem_union_left B za)] at this
  have := six_size a b ne
  omega

variable [Fintype V]

theorem Kernel.swap (k : Kernel G J L) (ov : Overlap G) (m : Best G (J.erase y) X)
    (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3) (hz : z ∈ highs G L) :
    Best G (J.erase z) X ∧ degIn G J y = 6 ∧ degIn G (cut X) y = 0 ∧
      degIn G (cut X) z = 0 := by
  obtain ⟨Y,n⟩ := marks_exists G (J.erase z)
  obtain ⟨r,e,f⟩ := k.full hz
  have dj := k.miss_marks (mem_highs.mp hz).1 n
  have yl := (mem_removable.mp (k.restrict (mem_removable.mpr ⟨hy,m.split.1.1⟩))).1
  have s := full_swap m.split hy h z r
  refine m.preserves hy (mem_removable.mp r).1 (k.deg _ hy) e s ov n
    (disjoint_left.mp dj yl) (miss_deg fun v hv g => ?_)
  exact disjoint_right.mp dj hv (f _ (mem_erase.mp (n.nodes.sub hv)).2 g)

theorem multi_swap (ov : Overlap G) (a : G.IsNClique 6 A) (b : G.IsNClique 6 B)
    (sa : A ⊆ J) (sb : B ⊆ J) (ne : A ≠ B) (bad : ¬ ColOn G J 5)
    (hy : y ∈ J) (h : y ∈ removable G (J.erase y)ᶜ 3)
    (d : ∀ v ∈ J, degIn G J v ≤ 6) (m : Best G (J.erase y) X) :
    5 ≤ (A ∩ B).card ∧ y ∈ A ∩ B ∧ ∀ z ∈ A ∩ B,
      Best G (J.erase z) X ∧ degIn G J z = 6 ∧ degIn G (cut X) z = 0 := by
  obtain ⟨l,yi,t,p⟩ := cores ov a b sa sb ne bad (mem_removable.mpr ⟨hy,m.split.1.1⟩) d
  refine ⟨l,yi,fun v hv => ?_⟩
  obtain ⟨Y,n⟩ := marks_exists G (J.erase v)
  have dj := clear_multi ov a b sa sb ne hv n.nodes
  obtain ⟨e,u⟩ := p _ hv
  have h0 := miss_deg (G := G) (A := cut Y) (z := v) (fun w hw g =>
    disjoint_right.mp dj hw (u (mem_anchors.mpr ⟨(mem_erase.mp (n.nodes.sub hw)).2,g⟩)))
  have swap := full_swap m.split hy h v (t hv)
  have res := m.preserves hy (sa (mem_inter.mp hv).1) (d _ hy) e swap ov n
    (disjoint_left.mp dj (mem_union_left _ (mem_inter.mp yi).1)) h0
  exact ⟨res.1,e,res.2.2.2⟩
end BK9.Reverse
