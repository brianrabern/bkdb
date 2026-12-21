import Fractional.Transversal
import Fractional.Event

/-!
# Constructing the outside random independent set

Select all vertices satisfying the sufficient rank event simultaneously.
The last selected neighbour of a block guarantees that at least four
vertices remain free there. No recursive greedy scan is needed.
-/

open Finset
open scoped Classical
noncomputable section
namespace FractionalNine

namespace Ranks
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {x y v : V}

def core (G : SimpleGraph V) (x : V) : Finset V :=
  if h : ∃ B, G.IsNClique 8 B ∧ x ∈ B then h.choose else ∅

omit [DecidableRel G.Adj] in
lemma core_spec (hx : ¬ Outside G x) : G.IsNClique 8 (core G x) ∧ x ∈ core G x := by
  unfold Outside at hx
  push Not at hx
  unfold core
  rw [dite_eq_left hx]
  exact hx.choose_spec

lemma core_eq (deg : ∀ v, G.degree v ≤ 9) (sep : Separated G)
    (hb : G.IsNClique 8 B) (hx : x ∈ B) : core G x = B := by
  obtain ⟨hc,hx'⟩ := core_spec (show ¬ Outside G x from fun h => h _ hb hx)
  exact Transversal.unique_block deg sep hc hb hx' hx

lemma unique_neighbor (sep : Separated G) (hb : G.IsNClique 8 B)
    (hv : v ∉ B) (hx : x ∈ B) (hy : y ∈ B) (hxv : G.Adj x v) (hyv : G.Adj y v) :
    x = y :=
  card_le_one.mp (sep B hb v hv) _ (mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr hxv.symm,hx⟩) _ (mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr hyv.symm,hy⟩)

def links (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :=
  (G.neighborFinset v).filter fun x => ¬ Outside G x

omit [DecidableEq V] in
lemma total (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (publicNbr G v).card + (links G v).card = G.degree v := by
  unfold publicNbr links
  rw [card_filter_add_card_filter_not,SimpleGraph.card_neighborFinset_eq_degree]

def other (G : SimpleGraph V) (x : V) := (core G x).erase x

def event (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) (v : V) : Prop :=
  goodEvent (publicNbr G v) (links G v) (other G) (publicNbr G) (early r v)

def chosen (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ℕ) : Finset V :=
  univ.filter (fun v => Outside G v ∧ event G r v)

@[simp] lemma mem_chosen {r : V → ℕ} :
    v ∈ chosen G r ↔ Outside G v ∧ event G r v := by simp [chosen]

lemma eligible (deg : ∀ v, G.degree v ≤ 9) (sep : Separated G) (hv : Outside G v)
    (hx : x ∈ links G v) :
    (other G x).card = 7 ∧
    (∀ z ∈ other G x, v ∉ publicNbr G z ∧ (publicNbr G z).card ≤ 2) ∧
    (∀ z ∈ other G x, ∀ w ∈ other G x, z ≠ w → Disjoint (publicNbr G z) (publicNbr G w)) := by
  obtain ⟨he,ho⟩ := mem_filter.mp hx
  obtain ⟨hb,hxB⟩ := core_spec ho
  have hvx := (G.mem_neighborFinset _ _).mp he
  refine ⟨by rw [other,card_erase_of_mem hxB,hb.card_eq],?_,?_⟩
  · intro z hz
    obtain ⟨hne,hzB⟩ := mem_erase.mp hz
    refine ⟨fun h => ?_,nbr_size deg hb hzB⟩
    have hzv := (G.mem_neighborFinset _ _).mp (mem_filter.mp h).1
    exact hne (unique_neighbor sep hb (hv _ hb) hzB hxB hzv hvx.symm)
  intro z hz w hw hne
  refine disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨hyz,hyo⟩ := mem_filter.mp hy
  exact hne (unique_neighbor sep hb (hyo _ hb) (mem_of_mem_erase hz) (mem_of_mem_erase hw)
    ((G.mem_neighborFinset _ _).mp hyz) ((G.mem_neighborFinset _ _).mp (mem_filter.mp hy').1))

lemma stable {r : V → ℕ} (hr : Function.Injective r) :
    G.IsIndepSet ↑(chosen G r) := by
  intro x hx y hy hxy e
  obtain ⟨ho,hx'⟩ := mem_chosen.mp hx
  obtain ⟨ho',hy'⟩ := mem_chosen.mp hy
  rcases lt_or_gt_of_ne (hr.ne hxy) with h|h
  · exact disjoint_left.mp hy'.1 (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,ho⟩)
      (mem_filter.mpr ⟨mem_univ _,h⟩)
  · exact disjoint_left.mp hx'.1 (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ho'⟩)
      (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma space (deg : ∀ v, G.degree v ≤ 9) (sep : Separated G) {r : V → ℕ}
    (hr : Function.Injective r) (hb : G.IsNClique 8 B) :
    4 ≤ (available G (chosen G r) B).card := by
  let T := chosen G r
  let M := T.filter (fun v => ∃ x ∈ B, G.Adj x v)
  let F := B \ available G T B
  have witness (y) (hy : y ∈ F) : ∃ v ∈ M, G.Adj y v := by
    obtain ⟨hyB,hyn⟩ := mem_sdiff.mp hy
    rw [Transversal.avail_iff] at hyn
    have h : ¬ ∀ v ∈ T, ¬ G.Adj y v := fun h => hyn ⟨hyB,h⟩
    push Not at h
    obtain ⟨v,hv,e⟩ := h
    exact ⟨v,mem_filter.mpr ⟨hv,y,hyB,e⟩,e⟩
  suffices h : F.card ≤ 4 by
    have hs : available G T B ⊆ B := fun _ h => (Transversal.avail_iff.mp h).1
    have he : F.card + (available G T B).card = 8 :=
      (card_sdiff_add_card_eq_card hs).trans hb.card_eq
    change 4 ≤ (available G T B).card
    omega
  rcases M.eq_empty_or_nonempty with hm|hne
  · have h : F = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨v,hv,_⟩ := witness y hy
      exact notMem_empty _ (hm ▸ hv)
    simp [h]
  obtain ⟨v,hv,hmax⟩ := M.exists_max_image r hne
  obtain ⟨hvT,x,hx,hxv⟩ := mem_filter.mp hv
  obtain ⟨hvo,he⟩ := mem_chosen.mp hvT
  have hxL : x ∈ links G v := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxv.symm,
    fun h => h _ hb hx⟩
  let D := (other G x).filter (fun z => ¬ Disjoint (publicNbr G z) (early r v))
  have hd : D.card ≤ 3 := he.2 x hxL
  have hf : F ⊆ insert x D := by
    intro y hy
    have hyB := (mem_sdiff.mp hy).1
    by_cases hyx : y = x
    · exact mem_insert.mpr (.inl hyx)
    obtain ⟨u,hu,e⟩ := witness y hy
    have huv : u ≠ v := by
      rintro rfl
      exact hyx (unique_neighbor sep hb (hvo B hb) hyB hx e hxv)
    have hut := (mem_filter.mp hu).1
    have huN : u ∈ publicNbr G y :=
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(mem_chosen.mp hut).1⟩
    have hun : r u < r v := lt_of_le_of_ne (hmax u hu) (hr.ne huv)
    refine mem_insert_of_mem (mem_filter.mpr ⟨?_,fun h => disjoint_left.mp h huN
      (mem_filter.mpr ⟨mem_univ _,hun⟩)⟩)
    rw [other,core_eq deg sep hb hx]
    exact mem_erase.mpr ⟨hyx,hyB⟩
  exact (card_le_card hf).trans ((card_insert_le _ _).trans (by omega))

end Ranks
open Ranks

theorem select {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (deg : ∀ v, G.degree v ≤ 9)
    (sep : Separated G) (pr : RankLaw V) : RankSelection G := by
  obtain ⟨I,inst,μ,r,hr,h⟩ := pr
  refine ⟨I,inst,μ,fun i => chosen G (r i),?_,?_⟩
  · exact fun i => ⟨fun _ h => (mem_chosen.mp h).1,stable (hr i),
      fun _ hb => space deg sep (hr i) hb⟩
  intro v hv
  have hh {x : V} (hx : x ∈ links G v) := eligible deg sep hv hx
  have hpub : v ∉ publicNbr G v := fun h =>
    G.notMem_neighborFinset_self v (mem_filter.mp h).1
  have hdeg := (total G v).trans_le (deg v)
  have he := h v (publicNbr G v) (links G v) (other G) (publicNbr G)
    hpub hdeg (fun _ h => (hh h).1) (fun _ h => (hh h).2.1) (fun _ h => (hh h).2.2)
  have eq : blockCount G v = (links G v).card := by
    unfold blockCount links
    congr 1
  rw [eq]
  refine he.trans_eq ?_
  apply congrArg (fun f : I → ℚ => (μ.avg f : ℝ))
  funext i
  exact if_congr (by rw [mem_chosen]; exact ⟨fun h => ⟨hv,h⟩, And.right⟩) rfl rfl

end FractionalNine
