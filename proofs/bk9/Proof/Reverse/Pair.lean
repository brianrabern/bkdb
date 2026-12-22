import Reverse.Kernel

/-! The two-node covering case of A-089 §3. Pick the colour of z first on
both cliques. A relative shift of the other four colours then suffices. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B : Finset V} {z : V}

namespace Kernel

theorem large (k : Kernel G J L) : 7 ≤ L.card := by
  obtain ⟨x,hx,d⟩ := k.high_fork
  obtain ⟨a,b,h⟩ := mem_highs.mp hx
  have hsub : anchors G L x ⊆ L.erase x := fun _ hv => mem_erase_of_mem_anchors hv
  have := card_le_card hsub
  have := card_erase_add_one a
  unfold degIn at h
  omega

theorem miss (k : Kernel G J L) (ha : G.IsNClique 5 A) (s : A ⊆ J) (hz : z ∈ J) :
    (A \ anchors G A z).Nonempty := by
  by_contra! h
  apply k.free (insert z A) (insert_subset_iff.mpr ⟨hz,s⟩)
  refine ha.insert fun b hb => ?_
  have hm : b ∈ anchors G A z := by
    by_contra n
    have g := mem_sdiff.mpr ⟨hb,n⟩
    rw [h] at g
    exact notMem_empty b g
  exact (mem_anchors.mp hm).2

theorem neighbours_other (k : Kernel G J L) (ha : G.IsNClique 5 A) (s : A ⊆ J)
    (t : B ⊆ J) (d : Disjoint A B) : ∀ x ∈ A, degIn G B x ≤ 2 := by
  intro x hx
  have := (degIn_mono (union_subset s t) x).trans (k.deg _ (s hx))
  rw [degIn_union d] at this
  have := clique_deg ha hx
  omega

theorem avoid (k : Kernel G J L) (ha : G.IsNClique 5 A) (hb : G.IsNClique 5 B)
    (s : A ⊆ J) (t : B ⊆ J) (d : Disjoint A B) (hz : z ∈ J) (e : links G A B ≤ 3) :
    ∃ x ∈ A, ∃ y ∈ B, ¬ G.Adj z x ∧ ¬ G.Adj z y ∧ ¬ G.Adj x y := by
  let M := A \ anchors G A z
  let N := B \ anchors G B z
  obtain ⟨a,am⟩ := k.miss ha s hz
  obtain ⟨b,bn⟩ := k.miss hb t hz
  by_contra! no
  have comp : ∀ x ∈ M, ∀ y ∈ N, G.Adj x y := by
    intro x hx y hy
    obtain ⟨i,j⟩ := mem_sdiff.mp hx
    obtain ⟨l,m⟩ := mem_sdiff.mp hy
    exact no x i y l (fun f => j (mem_anchors.mpr ⟨i,f⟩)) (fun f => m (mem_anchors.mpr ⟨l,f⟩))
  have le : ∀ x ∈ M, N.card ≤ degIn G B x := by
    intro x hx
    exact card_le_card fun y hy => mem_anchors.mpr ⟨(mem_sdiff.mp hy).1,comp x hx y hy⟩
  have ln := (le a am).trans (k.neighbours_other ha s t d a (mem_sdiff.mp am).1)
  have lm : M.card ≤ 2 := by
    refine le_trans ?_ (k.neighbours_other hb t s d.symm b (mem_sdiff.mp bn).1)
    exact card_le_card fun x hx => mem_anchors.mpr ⟨(mem_sdiff.mp hx).1,(comp x hx b bn).symm⟩
  have cnt : 4 ≤ M.card + N.card := by
    have h := (degIn_mono (union_subset s t) z).trans (k.deg z hz)
    rw [degIn_union d] at h
    have p := card_sdiff_add_card_eq_card (show anchors G A z ⊆ A from filter_subset ..)
    have q := card_sdiff_add_card_eq_card (show anchors G B z ⊆ B from filter_subset ..)
    unfold M N
    unfold degIn at h
    rw [ha.card_eq] at p
    rw [hb.card_eq] at q
    omega
  have sum : (∑ _x ∈ M, N.card) ≤ 3 :=
    (sum_le_sum le).trans ((links_mono G (show M ⊆ A from sdiff_subset) Subset.rfl).trans e)
  rw [sum_const,smul_eq_mul,show M.card = 2 by omega, show N.card = 2 by omega] at sum
  contradiction

theorem impossible_pair (k : Kernel G J L) (ha : G.IsNClique 5 A) (hb : G.IsNClique 5 B)
    (d : Disjoint A B) (eq : L = insert z (A ∪ B)) (e : links G A B ≤ 3) : False := by
  have s : insert z (A ∪ B) ⊆ J := eq ▸ k.sub
  obtain ⟨hz,u⟩ := insert_subset_iff.mp s
  obtain ⟨x,hx,y,hy,zx,zy,xy⟩ := k.avoid ha hb (subset_union_left.trans u)
    (subset_union_right.trans u) d hz e
  have c4 : ColOn G (A.erase x ∪ B.erase y) 4 := by
    apply color_join
    · apply colOn_of_card_le; rw [card_erase_of_mem hx,ha.card_eq]
    · apply colOn_of_card_le; rw [card_erase_of_mem hy,hb.card_eq]
    · exact Nat.lt_succ_of_le ((links_mono G (erase_subset ..) (erase_subset ..)).trans e)
  have c1 : ColOn G {x,y,z} 1 := by
    refine ⟨fun _ => 0,by simp,?_⟩
    have xz := fun h : G.Adj x z => zx h.symm
    have yz := fun h : G.Adj y z => zy h.symm
    have yx := fun h : G.Adj y x => xy h.symm
    simp [zx,zy,xy]
    exact ⟨xz,yx,yz⟩
  apply k.bad
  apply (colOn_union_add c4 c1).mono
  rw [eq]
  intro v
  simp only [mem_insert,mem_erase,mem_union,mem_singleton]
  tauto

end Kernel
end BK9.Reverse
