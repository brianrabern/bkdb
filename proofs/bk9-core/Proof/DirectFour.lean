import DirectCentre

/-! # XIV §3. A pair on a four with lists of size at least three can change. -/
namespace BK9.V3.Direct
open Finset Reverse MuleLists MuleLemmas Tips

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R L : Finset V} {c : V → ℕ} {P : Finset ℕ} {a b : V}

def options (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (c : V → ℕ) (v : V) :=
  range 8 \ seen G c R v

theorem freeze (hc : Good G c (R ∪ L)) (dj : Disjoint L R) (n : L.card = 4)
    (cl : CliqueOn G L) (three : ∀ v ∈ L, 3 ≤ (options G R c v).card)
    (hp : P.card ≤ 2) (ha : a ∈ L)
    (fixed : ∀ d, (∀ v ∈ R, d v = c v) → Good G d (R ∪ L) → d a ∈ P) :
    ∀ v ∈ L.erase a, options G R c v = (L.erase a).image c := by
  classical
  let F (v : V) := if v = a then options G R c v \ P else options G R c v
  have sub (v : V) : F v ⊆ options G R c v := by
    unfold F
    split
    · exact sdiff_subset
    · exact Subset.refl _
  have bad : ¬ ∀ S ⊆ L, S.card ≤ (S.biUnion F).card := by
    intro h
    obtain ⟨f,mem,inj⟩ := Hyper.clique_sdr h
    have legal (v) (i : v ∈ L) := mem_sdiff.mp (sub _ (mem v i))
    let d v := if v ∈ L then f v else c v
    have old (v) (i : v ∈ R) : d v = c v := ite_eq_right (disjoint_right.mp dj i)
    have new (v) (i : v ∈ L) : d v = f v := ite_eq_left i
    have edge (v) (i : v ∈ L) (u) (j : u ∈ R) (e : G.Adj v u) : d v ≠ d u := by
      rw [new _ i,old _ j]
      exact fun k => (legal _ i).2 (mem_seen.mpr ⟨u,j,e,k.symm⟩)
    have g : Good G d (R ∪ L) := by
      constructor
      · intro v i
        rcases mem_union.mp i with j | j
        · rw [old _ j]; exact hc.1 _ i
        · rw [new _ j]; exact mem_range.mp (legal _ j).1
      · intro v i u j e
        rcases mem_union.mp i with l | l <;> rcases mem_union.mp j with k | k
        · rw [old _ l,old _ k]; exact hc.2 _ i _ j e
        · exact (edge _ k _ l e.symm).symm
        · exact edge _ l _ k e
        rw [new _ l,new _ k]
        exact fun h => e.ne (inj l k h)
    have hold := fixed _ old g
    rw [new _ ha] at hold
    have haveA := mem a ha
    simp only [F,ite_true,mem_sdiff] at haveA
    exact haveA.2 hold
  push Not at bad
  obtain ⟨S,inc,short⟩ := bad
  have inU (v) (i : v ∈ S) : F v ⊆ S.biUnion F := fun _ j => mem_biUnion.mpr ⟨v,i,j⟩
  have sz := card_le_card inc
  have ea (v) (i : v ∈ S) (ne : v ≠ a) : options G R c v ⊆ S.biUnion F := by
    simpa [F,ne] using inU _ i
  have big : 3 ≤ (S.biUnion F).card := by
    by_cases h : ∃ v ∈ S, v ≠ a
    · obtain ⟨v,i,ne⟩ := h
      exact (three v (inc i)).trans (card_le_card (ea _ i ne))
    have sm : S ⊆ {a} := fun v i => mem_singleton.mpr (by_contra fun ne => h ⟨v,i,ne⟩)
    have le := card_le_card sm
    rw [card_singleton] at le
    obtain ⟨v,i⟩ := card_pos.mp (show 0 < S.card by omega)
    have eq := mem_singleton.mp (sm i)
    subst v
    have low := card_le_card (inU a i)
    rw [show F a = _ from ite_eq_left (rfl : a = a)] at low
    have := three _ ha
    have := le_card_sdiff P (options G R c a)
    omega
  have eq := eq_of_subset_of_card_le inc (by omega)
  have inj : Set.InjOn c ↑(L.erase a) := by
    intro u i v j k
    have ui := (mem_erase.mp i).2
    have vj := (mem_erase.mp j).2
    exact by_contra fun ne => hc.2 _ (mem_union_right _ ui) _
      (mem_union_right _ vj) (cl _ ui _ vj ne) k
  have pal : (L.erase a).image c = S.biUnion F := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro d j
      obtain ⟨u,i,rfl⟩ := mem_image.mp j
      obtain ⟨ne,k⟩ := mem_erase.mp i
      have ur := mem_union_right R k
      apply ea u (eq.symm ▸ k) ne
      refine mem_sdiff.mpr ⟨mem_range.mpr (hc.1 u ur),?_⟩
      intro e
      obtain ⟨v,l,uv,h⟩ := mem_seen.mp e
      exact hc.2 u ur v (mem_union_left _ l) uv h.symm
    · rw [card_image_of_injOn inj,card_erase_of_mem ha,n]; omega
  intro v i
  obtain ⟨ne,k⟩ := mem_erase.mp i
  rw [pal]
  exact eq_of_subset_of_card_le (ea v (eq.symm ▸ k) ne) (by have := three _ k; omega)

theorem change_pair (hc : Good G c (R ∪ L)) (dj : Disjoint L R) (n : L.card = 4)
    (cl : CliqueOn G L) (three : ∀ v ∈ L, 3 ≤ (options G R c v).card)
    (hp : P.card ≤ 2) (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b)
    (fixed : ∀ d, (∀ v ∈ R, d v = c v) → Good G d (R ∪ L) → d a ∈ P ∧ d b ∈ P) : False := by
  obtain ⟨v,i,j⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < L.card by rw [card_pair ne,n]; decide)
  simp only [mem_insert,mem_singleton,not_or] at j
  have one := freeze hc dj n cl three hp ha (fun d h g => (fixed d h g).1)
    v (mem_erase.mpr ⟨j.1,i⟩)
  have two := freeze hc dj n cl three hp hb (fun d h g => (fixed d h g).2)
    v (mem_erase.mpr ⟨j.2,i⟩)
  have hit := mem_image_of_mem c (mem_erase.mpr ⟨ne,ha⟩ : a ∈ L.erase b)
  rw [← two,one] at hit
  obtain ⟨u,k,e⟩ := mem_image.mp hit
  obtain ⟨ua,h⟩ := mem_erase.mp k
  exact hc.2 _ (mem_union_right _ h) _ (mem_union_right _ ha) (cl _ h _ ha ua) e

end BK9.V3.Direct
