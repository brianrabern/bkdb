import K6Free.Final
import BK9.MuleLemmas

/-! Global minimum in B reverse 006. In particular no edge-maximality assumption. -/
open Finset
namespace BK9.Reverse

structure Minimum {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop extends Counterexample G where
  fewest : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj], Counterexample H → Fintype.card V ≤ Fintype.card W

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem minimum_of_mule (h : Mule G) : Minimum G :=
  ⟨h.toCounterexample, h.fewest⟩

theorem Minimum.childMinimal (hG : Minimum G) : ChildMinimal G := by
  classical
  refine ⟨hG.toCounterexample, fun G' _ f R hn _ hd hK => ?_⟩
  let S := R.image f
  change ColOn G' S 8
  rw [colOn_iff]
  by_contra hno
  have hC : Counterexample (G'.induce (↑S : Set V)) := by
    refine ⟨fun v => ?_, ?_, hno⟩
    · rw [degree_induce_eq_degIn]; exact hd v.1 v.2
    · intro K hcl
      refine hK (K.map (Function.Embedding.subtype _)) ?_ ?_
      · intro x hx
        obtain ⟨y, -, rfl⟩ := mem_map.mp hx
        exact y.2
      · refine ⟨?_, by rw [card_map]; exact hcl.card_eq⟩
        intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := mem_map.mp (mem_coe.mp ha)
        obtain ⟨b', hb', rfl⟩ := mem_map.mp (mem_coe.mp hb)
        exact hcl.isClique ha' hb' (fun h => hab (congrArg _ h))
  have h1 := hG.fewest _ (G'.induce (↑S : Set V)) hC
  have h2 : Fintype.card (↑S : Set V) = S.card := by simp
  have h3 : S.card < Fintype.card V := by
    rw [← card_univ]; exact card_lt_card (Finset.ssubset_univ_iff.mpr hn)
  omega

theorem Minimum.crit (hG : Minimum G) : Crit G 8 univ := by
  refine ⟨fun h => hG.not_colorable ((colOn_univ_iff G 8).mp h),
    fun v _ => hG.childMinimal.colOn ?_⟩
  intro h
  exact notMem_erase v univ (by rw [h]; exact mem_univ v)

omit [DecidableEq V] in
theorem Minimum.hasSix (hG : Minimum G) : ∃ Q, G.IsNClique 6 Q := by
  classical
  by_contra! h
  exact hG.not_colorable (K6Free.k6free_colorable_final hG.degree_le (fun Q => h Q))

/-- The precise statement sought in B reverse 006. -/
def Reduction : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj], Minimum F → ∃ Q, F.IsNClique 7 Q

/-- The two remaining cases, under the precise global minimum hypothesis. -/
def Excludes (k : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj], Minimum F → F.CliqueFree (k+1) → F.CliqueFree k

theorem finish (r : Reduction) (seven : Excludes 7) (eight : Excludes 8) : Statement := by
  by_contra hn
  obtain ⟨W, f, e, F, a, h⟩ := exists_mule hn
  have hF := minimum_of_mule h
  obtain ⟨Q, hQ⟩ := r W F hF
  exact seven W F hF (eight W F hF h.cliqueFree) Q hQ

end BK9.Reverse
