import MergeSeven

/-! # XI §3. Realizing merged requests on the supplying eights -/

namespace BK9.V3.Static
open Finset SimpleGraph Requests
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q T F : Finset V} {P : Finset (Finset V)} {x y v w a : V}

variable {B : Finset V → Finset V} {i : Finset V → V} {c : V → ℕ}

/- All four colours appear on four positions with distinct colours. -/
omit [Finite V] [DecidableEq V] in
theorem four_palette (size : Q.card = 4) (bound : ∀ u ∈ Q, c u < 4) (inj : Set.InjOn c ↑Q) :
    Q.image c = range 4 := by
  apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun u h => mem_range.mpr (bound u h)))
  rw [card_image_of_injOn inj,card_range,size]

namespace Merge
variable (m : Merge G S P F C x y B i)
include m

theorem no_eight_low (none : (eightLows G S P).card = 0) : False := by
  let E := eightHighs G S P
  let A (T) := (B T).image (merge P i)
  have sub (T) : A T ⊆ E := image_subset_iff.mpr (fun _ h => m.route (m.sub _ h))
  have four := m.edge_degree (A := E) (fun _ h => m.high_position (mem_filter.mp h).1)
  have miss : merge P i x ∉ A C := by
    intro h
    obtain ⟨v,hv,e⟩ := mem_image.mp h
    have eq : v = x := m.distinct (m.sub C hv) (mem_filter.mp m.left).1
      (fun _ q k => m.unused _ q C (k.symm ▸ hv))
      (fun Q q k => (m.supply Q q).2.1 (k.symm ▸ m.forbidden m.left)) e
    exact m.miss (eq ▸ hv)
  obtain ⟨c,hc,ok,inj,cx,diff⟩ := shared_sets (B := A) (group P) four
    (m.route (mem_filter.mp m.left).1) (sub C) miss (card_image_le.trans m.two) sub
    (fun T => card_image_le.trans (m.three T)) m.disjoint_images
    (fun T _ Q h => m.sparse _ _ (fun _ e => ⟨fixed e,rfl⟩) T Q h)
  apply m.ready ⟨hc,ok⟩ inj (fun _ h => (diff _ h).ne.trans_eq cx.symm)
  intro v hv
  rw [card_eq_zero.mp none] at hv
  exact (notMem_empty v hv).elim

theorem force_eight (lo : w ∈ eightLows G S P) (ah : a ∈ highs G S)
    (e : (exterior G P).Adj w a)
    (col : GroupColour P (insert w (eightHighs G S P)) c)
    (diff : c w ≠ c (merge P i a)) : Repeat G S (c ∘ merge P i) w := by
  obtain ⟨q,wq⟩ := m.on_group (Eights.low_position lo)
  have sub : group P w ⊆ insert w (eightHighs G S P) := by
    intro u hu
    by_cases ne : u = w
    · exact mem_insert.mpr (.inl ne)
    exact mem_insert_of_mem (mem_filter.mpr ⟨m.eight_mate lo hu ne,
      by rw [m.group_eq q hu,(mem_filter.mp lo).2]⟩)
  have inj : Set.InjOn c ↑(group P w) := by
    intro u hu v hv
    exact col.proper _ (sub hu) _ (sub hv) ((m.group_eq q hu).trans (m.group_eq q hv).symm)
  have h : c (merge P i a) ∈ (group P w).image c := by
    rw [four_palette (mem_filter.mp lo).2 (fun _ h => col.bound _ (sub h)) inj]
    exact mem_range.mpr (col.bound _ (mem_insert_of_mem (m.route ah)))
  obtain ⟨u,hu,k⟩ := mem_image.mp h
  have ne : u ≠ w := by rintro rfl;exact diff k
  have ue := (mem_insert.mp (sub hu)).resolve_left ne
  exact m.copies (mem_filter.mp lo).1 (mem_filter.mp ue).1 hu ah e
    (by simp only [Function.comp_apply,fixed ue,k])

theorem one_eight_low (lo : w ∈ eightLows G S P) (ah : a ∈ highs G S)
    (e : (exterior G P).Adj w a) (empty : C = ∅) : False := by
  let E := insert w (eightHighs G S P)
  let A (T) := (B T).image (merge P i)
  have sub (T) : A T ⊆ E := image_subset_iff.mpr (fun _ h => mem_insert_of_mem (m.route (m.sub _ h)))
  have four := m.edge_degree (A := E) (insert_subset (Eights.low_position lo)
    (fun _ h => m.high_position (mem_filter.mp h).1))
  obtain ⟨f,three,hit,_⟩ := private_leaves E A
    (fun T => card_image_le.trans (m.three T)) m.disjoint_images
  have ne : w ≠ merge P i a := fun eq =>
    disjoint_left.mp StaticCore.high_low (mem_filter.mp (m.route ah)).1 (eq ▸ (mem_filter.mp lo).1)
  obtain ⟨c,col,cw,ca⟩ := separated_colouring (mem_insert_self ..)
    (mem_insert_of_mem (m.route ah)) ne four three
  have full : GroupColour P E c := ⟨col.bound,fun u hu v hv k eq => col.unique u hu v hv eq (.inl k)⟩
  apply m.ready (full.restrict (subset_insert ..))
  · intro T u hu v hv eq
    exact col.unique _ (sub T hu) _ (sub T hv) eq (.inr ((hit T u hu).trans (hit T v hv).symm))
  · intro v hv
    have no : ¬ Component G (ungrouped S P) C := fun p => p.nonempty.ne_empty empty
    simp [m.empty no] at hv
  intro v hv
  rw [card_le_one.mp m.few_eight v hv w lo]
  exact m.force_eight lo ah e full (by omega)

end Merge
end BK9.V3.Static
