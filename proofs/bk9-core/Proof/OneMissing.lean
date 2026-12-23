import PairLists
import Tight

/-! # A353 v2 I §1, witnesses missing exactly one member of a clique -/

open Finset
namespace BK9.V3.Tips
open Reverse K6Free MuleLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Q : Finset V} {n : ℕ} {a b u v : V}

/-- The common missing member rule, including adjacent witnesses at a four.
Only vertex criticality and maximum degree are needed. -/
theorem one_missing_of_critical (crit : Crit G 8 univ) (bound : ∀ x, G.degree x ≤ 9)
    (cl : G.IsNClique n Q) (size : 5 ≤ n ∨ (4 ≤ n ∧ G.Adj u v))
    (hu : u ∉ Q) (hv : v ∉ Q) (ha : a ∈ Q) (hb : b ∈ Q)
    (ua : ¬ G.Adj u a) (vb : ¬ G.Adj v b)
    (left : ∀ x ∈ Q, x ≠ a → G.Adj u x)
    (right : ∀ x ∈ Q, x ≠ b → G.Adj v x) : a = b := by
  by_contra ab
  have uv : u ≠ v := fun e => ua (e.symm ▸ right _ ha ab)
  have au : a ≠ u := fun e => hu (e ▸ ha)
  have bu : b ≠ u := fun e => hu (e ▸ hb)
  have av : a ≠ v := fun e => hv (e ▸ ha)
  have bv : b ≠ v := fun e => hv (e ▸ hb)
  let D := insert u (insert v Q)
  have uoff : u ∉ insert v Q := by simp [uv, hu]
  have cnt : D.card = n + 2 := by
    rw [show D = insert u (insert v Q) from rfl, card_insert_of_notMem uoff,
      card_insert_of_notMem hv, cl.card_eq]
  have sub : Q ⊆ D := (subset_insert v Q).trans (subset_insert u _)
  have um : u ∈ D := mem_insert_self ..
  have vm : v ∈ D := mem_insert_of_mem (mem_insert_self ..)
  have large : 4 ≤ n := by omega
  apply crit.no_choosable (subset_univ D) ⟨u,um⟩
  intro L lo
  have need (x : V) (i : x ∈ D) :
      degIn G Q x + (if G.Adj x v then 1 else 0) + (if G.Adj x u then 1 else 0)
        ≤ (L x).card + 1 := by
    have eq := degIn_union (G := G) (sdiff_disjoint (s := D) (t := univ)) x
    rw [sdiff_union_of_subset (subset_univ _), degIn_univ] at eq
    have lim := bound x
    have len := lo x i
    have h : degIn G D x ≤ (L x).card + 1 := by omega
    rwa [show D = insert u (insert v Q) from rfl, degIn_insert_of_notMem uoff,
      degIn_insert_of_notMem hv] at h
  have tip (z f : V) (i : f ∈ Q) (h : ∀ x ∈ Q, x ≠ f → G.Adj z x) :
      n - 1 ≤ degIn G Q z := by
    have l := le_degIn_of_subset (G := G) (v := z) (erase_subset f Q)
      (fun x hx => h x (mem_erase.mp hx).2 (mem_erase.mp hx).1)
    rwa [card_erase_of_mem i, cl.card_eq] at l
  have l := tip u a ha left
  have r := tip v b hb right
  have us : 3 ≤ (L u).card := by
    have lim := need u um
    rcases size with z | ⟨_, e⟩
    · omega
    · rw [ite_eq_left e] at lim
      omega
  have vs : 3 ≤ (L v).card := by
    have lim := need v vm
    rcases size with z | ⟨_, e⟩
    · omega
    · rw [ite_eq_left e.symm] at lim
      omega
  have clique (x : V) (i : x ∈ Q) : n ≤ degIn G Q x + 1 := by
    rw [← cl.card_eq]
    exact clique_degIn (fun _ j _ k => cl.isClique j k) i
  have base (x : V) (i : x ∈ Q) : n ≤ (L x).card + 1 := by
    have lim := need x (sub i)
    have := clique x i
    by_cases e : x = a
    · subst x
      rw [ite_eq_left (right a ha ab).symm] at lim
      omega
    · rw [ite_eq_left (left x i e).symm] at lim
      omega
  refine two_pair_lists (sub ha) um au (sub hb) vm bv
    (by simp [Ne.symm ab, av.symm, bu, uv.symm]) (fun e => ua e.symm) (fun e => vb e.symm)
    ?_ ?_ ?_ ?_
  · intro x i
    rcases mem_insert.mp i with rfl | j
    · exact us
    rcases mem_insert.mp j with rfl | k
    · exact vs
    have := base x k
    omega
  · intro x i j k
    simp only [mem_insert, mem_singleton, not_or] at j k
    have ix := (mem_insert.mp ((mem_insert.mp i).resolve_left j.2)).resolve_left k.2
    have lim := need x i
    rw [ite_eq_left (right x ix k.1).symm, ite_eq_left (left x ix j.1).symm] at lim
    have := clique x ix
    omega
  · have := base a ha
    omega
  · have := base b hb
    omega

theorem one_missing (m : Minimum G) (cl : G.IsNClique n Q)
    (size : 5 ≤ n ∨ (4 ≤ n ∧ G.Adj u v))
    (hu : u ∉ Q) (hv : v ∉ Q) (ha : a ∈ Q) (hb : b ∈ Q)
    (ua : ¬ G.Adj u a) (vb : ¬ G.Adj v b)
    (left : ∀ x ∈ Q, x ≠ a → G.Adj u x)
    (right : ∀ x ∈ Q, x ≠ b → G.Adj v x) : a = b :=
  one_missing_of_critical m.crit m.degree_le cl size hu hv ha hb ua vb left right

end BK9.V3.Tips
