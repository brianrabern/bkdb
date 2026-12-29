import PaletteDeletion
import PairShores

/-! # Brooks via colours available on two shores -/
namespace ThreeEdges.Palette
open Finset SimpleGraph BK9 BK9.V3
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B S : Finset V} {x : V} {c d : V → ℕ} {n : ℕ}

open BK9.GallaiForest
variable {y : V}

private theorem through (h : Crit G (n+1) S) (p : PairShores G S A B x y)
    (low : degIn G S x ≤ n+1) : n ≤ degIn G A y := by
  have hx : x ∈ S := p.support.ge (mem_insert_self ..)
  have out : x ∉ insert y (A ∪ B) := by simp [p.ne,p.xout]
  have eq : S.erase x = A ∪ insert y B := by
    rw [p.support,erase_insert out,union_insert]
  have ay : y ∉ A := fun k => p.yout (mem_union_left _ k)
  have dis := disjoint_insert_right.mpr ⟨ay,p.dis⟩
  have bound := low_deletion h hx eq dis p.left (insert_nonempty ..) low
  have zero : crossing G A B = 0 := by
    rw [← card_cutEdges]
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro e k
    obtain ⟨a,b,g⟩ := mem_cutEdges.mp k
    exact p.apart _ a _ b g
  have by' : y ∉ B := fun k => p.yout (mem_union_right _ k)
  unfold crossing at zero bound
  rwa [sum_insert by',zero,add_zero] at bound

/-- A low vertex can only be in a separating pair with a vertex
of degree at least twice the remaining palette size. -/
theorem pair_connected (h : Crit G (n+1) S) (hx : x ∈ S) (hy : y ∈ S)
    (ne : x ≠ y) (low : degIn G S x ≤ n+1) (small : degIn G S y < 2*n) :
    ConnOn G ((S.erase x).erase y) := by
  by_contra sep
  obtain ⟨A,B,p⟩ := pairShores_of_not_conn hx hy ne sep
  have bound := degIn_mono (G := G) (show A ∪ B ⊆ S by
    rw [p.support]; exact (subset_insert ..).trans (subset_insert ..)) y
  rw [degIn_union p.dis] at bound
  have l := through h p low
  have r := through h p.swap low
  omega

/-- The critical form of Brooks. Precolour the ends of an induced
two-edge path alike and colour the connected rest towards its middle. -/
theorem brooks (h : Crit G (n+1) S) (big : 2 ≤ n)
    (cap : ∀ i ∈ S, degIn G S i ≤ n+1) : CliqueOn G S := by
  classical
  by_contra no
  obtain ⟨v,hv,a,ha,b,hb,va,vb,ab,miss⟩ := exists_induced_path h.connOn no
  let D := (S.erase a).erase b
  have conn : ConnOn G D := pair_connected h ha hb ab (cap _ ha)
    (by have := cap _ hb; omega)
  have sub : D ⊆ S := (erase_subset ..).trans (erase_subset ..)
  have vd : v ∈ D := mem_erase.mpr ⟨vb.ne,mem_erase.mpr ⟨va.ne,hv⟩⟩
  let L := fun _ : V => range (n+1)
  let c := fun _ : V => (0 : ℕ)
  have lists (i) (hi : i ∈ D) : degIn G D i ≤ (left G S D L c i).card :=
    card_left sub c (by simpa [L] using cap _ (sub hi))
  have extra : degIn G D v < (left G S D L c v).card := by
    have first := degIn_erase_lt ha va
    have second := degIn_erase_lt (mem_erase.mpr ⟨ab.symm,hb⟩) vb
    have deg : degIn G D v < n := by unfold D; have := cap _ hv; omega
    have one : ((anchors G (S \ D) v).image c).card ≤ 1 :=
      card_le_one.mpr (by simp [c])
    have diff : (L v).card - ((anchors G (S \ D) v).image c).card ≤
        (left G S D L c v).card := le_card_sdiff ..
    rw [show (L v).card = n+1 from card_range _] at diff
    omega
  have ends (i) (hi : i ∈ S \ D) : i = a ∨ i = b := by
    by_contra! ne
    exact (mem_sdiff.mp hi).2 (mem_erase.mpr ⟨ne.2,mem_erase.mpr ⟨ne.1,(mem_sdiff.mp hi).1⟩⟩)
  have ok : ListCol G S L := by
    apply glue (D := S) (E := D) (c := c) _ _ (listCol_of_surplus conn lists vd extra)
    · simp [L,c]
    intro i hi j hj e
    rcases ends i hi with rfl|rfl <;> rcases ends j hj with rfl|rfl <;>
      first | exact (e.ne rfl).elim | exact (miss e).elim | exact (miss e.symm).elim
  obtain ⟨g,bd,valid⟩ := ok
  exact h.1 ⟨g,fun i hi => mem_range.mp (bd i hi),valid⟩

#print axioms brooks
end ThreeEdges.Palette
