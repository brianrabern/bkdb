import Partition.Wide

/-! # A353 v2 VII §2. Relabelling a protected high and its critical subgraph -/

namespace BK9.V3.Partition
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {G J K : SimpleGraph V}
  {x : V} {W H B : Finset V}

/-- Only edges on the selected support matter. -/
theorem critical_image (w : CriticalOn J W) (f : V ≃ V)
    (edges : ∀ u ∈ W, ∀ v ∈ W, K.Adj (f u) (f v) ↔ J.Adj u v) :
    CriticalOn K (W.image f) := by
  have pre {u : V} (h : u ∈ W.image f) : f.symm u ∈ W := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    simpa
  have back {u v : V} (hu : u ∈ W.image f) (hv : v ∈ W.image f) (e : K.Adj u v) :
      J.Adj (f.symm u) (f.symm v) :=
    (edges _ (pre hu) _ (pre hv)).mp (by simpa using e)
  constructor
  · rintro ⟨c,bound,proper⟩
    exact w.bad ⟨c ∘ f,fun _ hu => bound _ (mem_image_of_mem f hu),
      fun _ hu _ hv a => proper _ (mem_image_of_mem f hu) _ (mem_image_of_mem f hv)
        ((edges _ hu _ hv).mpr a)⟩
  · intro x hx
    obtain ⟨c,bound,proper⟩ := w.vertex _ (pre hx)
    have old {u : V} (h : u ∈ (W.image f).erase x) : f.symm u ∈ W.erase (f.symm x) :=
      mem_erase.mpr ⟨fun he => (mem_erase.mp h).1 (f.symm.injective he),pre (mem_erase.mp h).2⟩
    exact ⟨c ∘ f.symm,fun _ h => bound _ (old h),fun _ hu _ hv a =>
      proper _ (old hu) _ (old hv) (back (mem_erase.mp hu).2 (mem_erase.mp hv).2 a)⟩
  intro x hx y hy adj
  obtain ⟨c,bound,proper⟩ := w.edge _ (pre hx) _ (pre hy) (back hx hy adj)
  refine ⟨c ∘ f.symm,fun _ h => bound _ (pre h),?_⟩
  intro u hu v hv e
  obtain ⟨a,no⟩ := deleteEdges_adj.mp e
  refine proper _ (pre hu) _ (pre hv) (deleteEdges_adj.mpr ⟨back hu hv a,?_⟩)
  intro bad
  apply no
  simp only [Set.mem_singleton_iff,Sym2.eq_iff,f.symm.injective.eq_iff] at bad ⊢
  exact bad


theorem High.transport (a : High G H x) (f : V ≃ V)
    (sub : ∀ v ∈ H, f v ∈ B) (pres : ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → G.Adj (f u) (f v)) :
    High G B (f x) := by
  classical
  obtain ⟨J,W,w,hx,dJ,hi⟩ := a
  let K := G ⊓ J.comap f.symm
  have edges (u : V) (hu : u ∈ W) (v : V) (hv : v ∈ W) :
      K.Adj (f u) (f v) ↔ J.Adj u v := by
    simp only [K,inf_adj,comap_adj,Equiv.symm_apply_apply]
    exact ⟨And.right,fun h => ⟨pres _ (w.sub hu) _ (w.sub hv) (w.edges h),h⟩⟩
  have support : W.image f ⊆ B := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact sub v (w.sub hv)
  let dK : DecidableRel K.Adj := Classical.decRel _
  refine ⟨K,W.image f,⟨support,inf_le_left,critical_image w.critical f edges⟩,
    mem_image_of_mem _ hx,dK,?_⟩
  have inc : (anchors J W x).image f ⊆ anchors K (W.image f) (f x) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨vw,e⟩ := mem_anchors.mp hv
    exact mem_anchors.mpr ⟨mem_image_of_mem _ vw,(edges _ hx _ vw).mpr e⟩
  have bound := card_le_card inc
  rw [card_image_of_injective _ f.injective] at bound
  exact hi.trans bound

end BK9.V3.Partition
