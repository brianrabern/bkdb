import DirectFrame

/-! # XIV §1. Exterior pairs are equal or disjoint and anticomplete. -/
namespace BK9.V3.Direct.Frame
open Finset Reverse MuleLists MuleLemmas Tips
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {q y s v a b : V} (f : Frame G A q y)

theorem add_edge (m : Minimum G) (hs : s ∈ A) (hv : v ∈ f.B) (miss : ¬ G.Adj s v)
    (ha : a ∈ f.E q) (hb : b ∈ f.E f.w) (ne : a ≠ b) :
    ∃ c, Good G c (f.test s v) ∧ c s = c v ∧ c a ≠ c b := by
  have aj := f.ext_base f.tip ha
  have bj := f.ext_base f.other hb
  have cost (z x : V) (hx : x ∈ f.T) (i : z ∈ f.E x) : degIn G (f.test s v) z ≤ 8 := by
    have l := deleted_neighbors m (G := G) (z := z) (A := {x}) (S := f.test s v)
      (fun u j => mem_sdiff.mpr ⟨mem_univ _,fun h =>
        disjoint_left.mp (f.keep hs hv).1 (mem_singleton.mp h ▸ hx) j⟩)
      (by simpa using (f.ext _ hx _ i).1.symm)
    rw [card_singleton] at l
    omega
  have pair : Disjoint f.base {s,v} := f.dis_wing.symm.mono_right
    (insert_subset (mem_union_left _ hs) (singleton_subset_iff.mpr (mem_union_right _ hv)))
  have sv : s ≠ v := fun e => disjoint_left.mp f.separate hs (e.symm ▸ hv)
  have cst : (anchors G (f.test s v) s ∪ anchors G (f.test s v) v).card ≤ 9 := by
    apply (card_union_le ..).trans
    change degIn G (f.test s v) s + degIn G (f.test s v) v ≤ 9
    unfold test
    rw [degIn_union pair,degIn_union pair]
    have e : ¬ G.Adj v s := fun h => miss h.symm
    have z : degIn G {s,v} s = 0 ∧ degIn G {s,v} v = 0 := by
      simp [degIn,anchors,filter_insert,filter_singleton,e,miss]
    have := f.left_cost m hs (Subset.refl _)
    have := f.right_cost m hv (Subset.refl _)
    omega
  obtain ⟨c,r,g,d,k⟩ := m.childMinimal.exists_ne_eq (R := f.test s v)
    (mem_union_left _ aj) (mem_union_left _ bj) (by simp [test] : s ∈ f.test s v)
    (by simp [test] : v ∈ f.test s v) ne sv
    (pair.mono_left (insert_subset aj (singleton_subset_iff.mpr bj))) miss
    (cost _ _ f.tip ha) (cost _ _ f.other hb) cst
  exact ⟨c,⟨r,g⟩,k,d⟩

theorem exterior (m : Minimum G) (diff : f.E q ≠ f.E f.w) :
    Disjoint (f.E q) (f.E f.w) ∧ ∀ a ∈ f.E q, ∀ b ∈ f.E f.w, ¬ G.Adj a b := by
  obtain ⟨s,hs,v,hv,miss⟩ := f.basic
  have inj (c : V → ℕ) (hc : Good G c (f.test s v)) (eq : c s = c v) :
      Set.InjOn c ↑(f.E q) :=
    card_image_iff.mp ((f.palette m hs hv hc eq).2.trans (f.pair _ f.tip).symm)
  have dis : Disjoint (f.E q) (f.E f.w) := by
    by_contra h
    obtain ⟨z,hz,kz⟩ := not_disjoint_iff.mp h
    have choose (X : Finset V) (i : z ∈ X) (size : X.card = 2) :
        ∃ a, a ≠ z ∧ X = {a,z} := by
      obtain ⟨a,ha⟩ := card_eq_one.mp (show (X.erase z).card = 1 by
        rw [card_erase_of_mem i,size])
      exact ⟨a, (mem_erase.mp (show a ∈ X.erase z by rw [ha]; simp)).1,
        by rw [← insert_erase i,ha,pair_comm]⟩
    obtain ⟨a,az,ea⟩ := choose _ hz (f.pair _ f.tip)
    obtain ⟨b,_,eb⟩ := choose _ kz (f.pair _ f.other)
    have ai : a ∈ f.E q := by simp [ea]
    have bi : b ∈ f.E f.w := by simp [eb]
    obtain ⟨c,g,eq,ab⟩ := f.add_edge m hs hv miss ai bi (fun e => diff (by rw [ea,eb,e]))
    have hit := mem_image_of_mem c ai
    rw [← (f.palette m hs hv g eq).1,eb,image_insert,image_singleton,mem_insert,
      mem_singleton] at hit
    exact az (inj c g eq ai hz (hit.resolve_left ab))
  refine ⟨dis,?_⟩
  intro a ai b bi e
  obtain ⟨x,xi⟩ := card_eq_one.mp (show ((f.E q).erase a).card = 1 by
    rw [card_erase_of_mem ai,f.pair _ f.tip])
  have hx : x ∈ f.E q := (mem_erase.mp (show x ∈ (f.E q).erase a by rw [xi]; simp)).2
  obtain ⟨c,g,eq,xb⟩ := f.add_edge m hs hv miss hx bi (fun h =>
    disjoint_left.mp dis hx (h.symm ▸ bi))
  have hit := mem_image_of_mem c bi
  rw [(f.palette m hs hv g eq).1] at hit
  obtain ⟨r,hr,rb⟩ := mem_image.mp hit
  by_cases h : r = a
  · subst r
    exact g.2 a (mem_union_left _ (f.ext_base f.tip ai)) b
      (mem_union_left _ (f.ext_base f.other bi)) e rb
  have j := mem_erase.mpr ⟨h,hr⟩
  rw [xi,mem_singleton] at j
  exact xb (j ▸ rb)

end BK9.V3.Direct.Frame
