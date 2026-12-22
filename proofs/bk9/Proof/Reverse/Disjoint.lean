import Reverse.Pair

/-! In the six-clique-free case none of the sparsely attached nodes
can touch a least obstruction with lifting. -/
open Finset
namespace BK9.Reverse
open K6Free
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J L A B P W N : Finset V} {z : V} {X Y : Finset (Finset V)}

namespace Kernel
theorem meets (k : Kernel G J L) (c : G.IsNClique 5 P) (s : P ⊆ J)
    (h : ¬ Disjoint L P) : 4 ≤ (P ∩ L).card := by
  obtain ⟨p,pl,pp⟩ := not_disjoint_iff.mp h
  have t := (degIn_mono (union_subset k.sub ((sdiff_subset (t := L)).trans s)) p).trans
    (k.deg p (k.sub pl))
  rw [degIn_union disjoint_sdiff_self_right] at t
  have b : (P \ L).card ≤ degIn G (P \ L) p := by
    apply card_le_card
    intro x hx
    exact mem_anchors.mpr ⟨hx,c.isClique pp (mem_sdiff.mp hx).1
      (by rintro rfl; exact (mem_sdiff.mp hx).2 pl)⟩
  have := k.low pl
  have := card_sdiff_add_card_inter P L
  have := c.card_eq
  omega

theorem outside (k : Kernel G J L) (n : Nodes G (J.erase z) Y)
    (t : ∀ P ∈ Y, ¬ Disjoint L P) :
    e2 G (cut Y ∩ L) + 8 * (cut Y \ L).card ≤ e2 G (cut Y) := by
  have h : ∀ x ∈ cut Y \ L, 4 ≤ degIn G (cut Y ∩ L) x := by
    intro x hx
    obtain ⟨w,g⟩ := mem_sdiff.mp hx
    obtain ⟨Q,hq,xq⟩ := mem_biUnion.mp w
    have c := (n Q hq).2.1
    refine (k.meets c ((n Q hq).1.trans (erase_subset ..)) (t Q hq)).trans (card_le_card ?_)
    intro y hy
    obtain ⟨p,u⟩ := mem_inter.mp hy
    exact mem_anchors.mpr ⟨mem_inter.mpr ⟨mem_biUnion.mpr ⟨Q,hq,p⟩,u⟩,
      c.isClique xq p (by rintro rfl; contradiction)⟩
  have b := sum_le_sum h
  rw [sum_const,smul_eq_mul] at b
  change _ ≤ links G _ _ at b
  have d : Disjoint (cut Y \ L) (cut Y ∩ L) :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hu).2 (mem_inter.mp hv).2
  have e := edges_join G d
  rw [sdiff_union_inter] at e
  omega

theorem remainder (k : Kernel G J L) (hz : z ∈ L) (s : A ⊆ L) (u : z ∉ A)
    (h : L \ insert z A ⊆ N) (neq : L ≠ insert z A) :
    5 * A.card + 5 ≤ e2 G A + 2 * links G A N + 6 := by
  let C := L \ insert z A
  have sub := insert_subset_iff.mpr ⟨hz,s⟩
  have eq : insert z A ∪ C = L := union_sdiff_of_subset sub
  have dc : Disjoint (insert z A) C := disjoint_sdiff_self_right
  have nc : C.Nonempty := by
    by_contra! e
    rw [e,union_empty] at eq
    exact neq eq.symm
  have b := k.cut_lower eq dc (insert_nonempty ..) nc
  have d : Disjoint A {z} := disjoint_singleton_right.mpr u
  rw [← union_singleton] at eq dc b
  rw [links_symm,links_union G _ d,links_symm G C A,links_symm G C {z}] at b
  have a := sum_le_sum (s := A) fun x hx => k.low (s hx)
  rw [sum_const,smul_eq_mul] at a
  change _ ≤ links G A L at a
  rw [← eq,links_union G _ dc,links_union G _ d,links_symm G A {z}] at a
  have g := k.high hz
  rw [← eq,degIn_union dc,degIn_union d] at g
  change _ ≤ links G A A + _ + _ at a
  simp only [links, sum_singleton] at a b
  have l := links_mono G (Subset.rfl (s := A)) h
  unfold links at l ⊢
  unfold e2
  change (∑ v ∈ A, degIn G C v) ≤ _ at l
  omega


theorem miss_marks (k : Kernel G J L) (hz : z ∈ L) (m : Marks G (J.erase z) X) :
    Disjoint L (cut X) := by
  classical
  by_contra bad
  let Y := X.filter (fun P => ¬ Disjoint L P)
  let A := cut Y ∩ L
  let N := keep (J.erase z) X
  have s : Y ⊆ X := filter_subset ..
  have n := m.nodes.mono s
  have mem : ∀ x ∈ L, x ∈ cut X → x ∈ A := by
    intro x hx h
    obtain ⟨Q,q,u⟩ := mem_biUnion.mp h
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨Q,mem_filter.mpr
      ⟨q,fun d => disjoint_left.mp d hx u⟩,u⟩,hx⟩
  obtain ⟨x,hx,h⟩ := not_disjoint_iff.mp bad
  obtain ⟨Q,q,_⟩ := mem_biUnion.mp (mem_inter.mp (mem x hx h)).1
  have yn : Y.Nonempty := ⟨Q,q⟩
  have u : z ∉ A := fun e => (mem_erase.mp (n.sub (mem_inter.mp e).1)).1 rfl
  have sub : A ⊆ L := inter_subset_right
  have o := k.outside n (fun _ h => (mem_filter.mp h).2)
  have t : A ⊆ cut Y := inter_subset_left
  have l := links_mono G t (Subset.rfl (s := N))
  have b : e2 G (cut Y) + 2 * links G (cut Y) N < 24 * Y.card := m.sparse s yn
  have even := even_edges G (cut Y)
  have c := card_sdiff_add_card_inter (cut Y) L
  change _ + A.card = _ at c
  change e2 G A + _ ≤ _ at o
  rw [n.count] at c
  have d : L \ insert z A ⊆ N := by
    intro v hv
    obtain ⟨a,b⟩ := mem_sdiff.mp hv
    simp only [mem_insert, not_or] at b
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨b.1,k.sub a⟩,fun f => b.2 (mem v a f)⟩
  have eq : L = insert z A := by
    by_contra ne
    have := k.remainder hz sub u d ne
    omega
  have le := k.total
  have large := k.large
  have up := (degIn_mono sub z).trans (k.high hz)
  rw [eq,card_insert_of_notMem u,e2_insert u] at le
  rw [eq,card_insert_of_notMem u] at large
  have same := eq_of_subset_of_card_le t (by rw [n.count]; omega)
  have two : Y.card = 2 := by omega
  have sp : e2 G (cut Y) ≤ 46 := by omega
  rw [same] at eq
  obtain ⟨P,R,ne,g⟩ := card_eq_two.mp two
  rw [g] at n eq sp
  have hp : P ∈ ({P,R} : Finset (Finset V)) := by simp
  have hr : R ∈ ({P,R} : Finset (Finset V)) := by simp
  have cp := (n _ hp).2.1
  have cr := (n _ hr).2.1
  have dj : Disjoint P R := n.disj hp hr ne
  simp only [cut,biUnion_insert,singleton_biUnion,id] at eq sp
  rw [edges_join G dj,five_edges cp,five_edges cr] at sp
  exact k.impossible_pair cp cr dj eq (by omega)

end Kernel
end BK9.Reverse
