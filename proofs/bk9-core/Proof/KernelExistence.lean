import CriticalWitness

/-! # Existence of kernels with one independent part

Edges may be directed both ways. All edges inside B are bidirected. Among
independent sets dominating the A vertices, maximize the number in B.
An undominated B vertex could then be added, expelling only A vertices
which point to it. The argument works on every induced subset.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B D : Finset V}
    {R : V → V → Prop}

structure KernelOrientation (G : SimpleGraph V) (A B : Finset V) (R : V → V → Prop) : Prop where
  independent : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b
  adjacent : ∀ u v, R u v → G.Adj u v
  oriented : ∀ u v, G.Adj u v → R u v ∨ R v u
  bidirected : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → R u v

structure KernelOn (G : SimpleGraph V) (D K : Finset V) (R : V → V → Prop) : Prop where
  sub : K ⊆ D
  independent : ∀ u ∈ K, ∀ v ∈ K, ¬ G.Adj u v
  dominates : ∀ u ∈ D, u ∉ K → ∃ v ∈ K, R u v

omit [DecidableEq V] in
theorem KernelOn.nonempty {K : Finset V} (k : KernelOn G D K R) (ne : D.Nonempty) :
    K.Nonempty := by
  obtain ⟨v,hv⟩ := ne
  by_cases inside : v ∈ K
  · exact ⟨_,inside⟩
  obtain ⟨u,hu,_⟩ := k.dominates v hv inside
  exact ⟨_,hu⟩

theorem KernelOrientation.kernel (o : KernelOrientation G A B R) (sub : D ⊆ A ∪ B) :
    ∃ K, KernelOn G D K R := by
  classical
  let good (K : Finset V) := K ⊆ D ∧ (∀ i ∈ K, ∀ j ∈ K, ¬ G.Adj i j) ∧
    (∀ a ∈ D, a ∈ A → a ∉ K → ∃ b ∈ K, R a b)
  have start : good (D ∩ A) :=
    ⟨inter_subset_left, fun i hi j hj => o.independent i (mem_inter.mp hi).2 j (mem_inter.mp hj).2,
      fun _ hd ha out => (out (mem_inter.mpr ⟨hd,ha⟩)).elim⟩
  obtain ⟨K,hk,maximal⟩ := exists_max_image (D.powerset.filter good) (fun K => (K ∩ B).card)
    ⟨_, mem_filter.mpr ⟨mem_powerset.mpr start.1, start⟩⟩
  obtain ⟨kd,ind,dom⟩ := (mem_filter.mp hk).2
  refine ⟨K,kd,ind,?_⟩
  intro u hu out
  by_contra miss
  have ub := (mem_union.mp (sub hu)).resolve_left fun ha => miss (dom u hu ha out)
  have retain (v) (hv : v ∈ K) (vb : v ∈ B) : ¬ G.Adj u v :=
    fun e => miss ⟨_,hv,o.bidirected u ub v vb e⟩
  let I := K.filter (fun v => ¬ G.Adj u v)
  have ig : good (insert u I) := by
    refine ⟨insert_subset hu ((filter_subset ..).trans kd), ?_, ?_⟩
    · intro i hi j hj
      rcases mem_insert.mp hi with rfl | li <;> rcases mem_insert.mp hj with rfl | lj
      · exact fun e => e.ne rfl
      · exact (mem_filter.mp lj).2
      · exact fun e => (mem_filter.mp li).2 e.symm
      · exact ind _ (mem_filter.mp li).1 _ (mem_filter.mp lj).1
    · intro a hd ha gone
      by_cases mem : a ∈ K
      · have e : G.Adj u a := by
          by_contra no
          exact gone (mem_insert_of_mem (mem_filter.mpr ⟨mem,no⟩))
        exact ⟨u,mem_insert_self ..,(o.oriented _ _ e).resolve_left (fun r => miss ⟨_,mem,r⟩)⟩
      · obtain ⟨b,hb,r⟩ := dom a hd ha mem
        have bb := (mem_union.mp (sub (kd hb))).resolve_left
          fun ba => o.independent a ha b ba (o.adjacent _ _ r)
        exact ⟨b,mem_insert_of_mem (mem_filter.mpr ⟨hb,retain _ hb bb⟩),r⟩
  have lt : K ∩ B ⊂ insert u I ∩ B := by
    constructor
    · intro v hv
      obtain ⟨hk,hb⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_filter.mpr ⟨hk,retain _ hk hb⟩),hb⟩
    · intro inc
      exact out (mem_inter.mp (inc (mem_inter.mpr ⟨mem_insert_self ..,ub⟩))).1
  exact (card_lt_card lt).not_ge
    (maximal _ (mem_filter.mpr ⟨mem_powerset.mpr ig.1,ig⟩))

end BK9.V3
