import Key
open Finset
namespace BK9.F.Parts
open Reverse MuleLists MuleLemmas K6Free Hyper
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A B X Y D P : Finset V} {p q : V}

def Piece (G : SimpleGraph V) (X : Finset V) := ∃ A, G.IsNClique 6 A ∧ X = part G A
noncomputable def keys (G : SimpleGraph V) (X : Finset V) : Finset V :=
  by classical exact X.filter (Key G X)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_keys : p ∈ keys G X ↔ p ∈ X ∧ Key G X p := by
  classical exact mem_filter

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem keys_clique (G : SimpleGraph V) (X : Finset V) : CliqueOn G (keys G X) :=
  fun _ m _ h n => (mem_keys.mp h).2 _ (mem_keys.mp m).1 n

namespace Piece

omit [DecidableRel G.Adj] in
theorem six (u : Piece G X) : ∃ A ⊆ X, G.IsNClique 6 A := by
  obtain ⟨A,a,rfl⟩ := u
  exact ⟨A,self a,a⟩

theorem same (u : Piece G X) (v : Piece G Y) (m : Minimum G) (h : Hit X Y) : X = Y := by
  obtain ⟨A,a,rfl⟩ := u
  obtain ⟨B,b,rfl⟩ := v
  exact part_eq m a b fun d => h (disjoint m a b d)

theorem six_eq (u : Piece G X) (m : Minimum G) (a : G.IsNClique 6 A)
    (h : Hit A X) : part G A = X :=
  (show Piece G (part G A) from ⟨_,a,rfl⟩).same u m (fun d => h (d.mono_left (self a)))

theorem size (u : Piece G X) (m : Minimum G) : X.card ≤ 8 := by
  obtain ⟨_,a,rfl⟩ := u
  exact Parts.size m a

theorem tips (u : Piece G X) (m : Minimum G) (i : p ∈ X) (j : q ∈ X)
    (a : ¬ Key G X p) (b : ¬ Key G X q) : ¬ G.Adj p q := by
  obtain ⟨_,h,rfl⟩ := u
  exact independent m h i j a b

theorem one (u : Piece G X) (m : Minimum G) (sub : A ⊆ X) (k : CliqueOn G A) :
    (A \ keys G X).card ≤ 1 := by
  apply card_le_one.mpr
  intro i im j jm
  obtain ⟨ia,it⟩ := mem_sdiff.mp im
  obtain ⟨ja,jt⟩ := mem_sdiff.mp jm
  exact by_contra fun ne => u.tips m (sub ia) (sub ja)
    (fun h => it (mem_keys.mpr ⟨sub ia,h⟩)) (fun h => jt (mem_keys.mpr ⟨sub ja,h⟩)) (k _ ia _ ja ne)

theorem key_count (u : Piece G X) (m : Minimum G) : 5 ≤ (keys G X).card := by
  obtain ⟨A,s,h⟩ := u.six
  have := u.one m s (fun _ x _ y => h.isClique x y)
  have j := le_card_sdiff (keys G X) A
  rw [h.card_eq] at j
  omega

omit [DecidableRel G.Adj] in
theorem two_tips (_u : Piece G X) (h : p ∈ X) (n : ¬ Key G X p) :
    2 ≤ (X \ keys G X).card := by
  unfold Key at n
  push Not at n
  obtain ⟨q,m,k,t⟩ := n
  exact one_lt_card.mpr ⟨q,mem_sdiff.mpr ⟨m,fun b => t ((mem_keys.mp b).2 _ h k.symm).symm⟩,
    p,mem_sdiff.mpr ⟨h,fun b => t ((mem_keys.mp b).2 _ m k)⟩,k⟩

theorem five_meet (u : Piece G X) (m : Minimum G) (a : G.IsNClique 6 A)
    (h : Hit A X) (p) (i : p ∈ X) : 5 ≤ degIn G A p :=
  five m a ((u.six_eq m a h).symm ▸ i)

theorem trace (u : Piece G X) (m : Minimum G) (c : G.IsNClique 5 P)
    (s : P ⊆ X) : ∃ A, G.IsNClique 6 A ∧ P ⊆ A ∧ part G A = X := by
  have miss : ∃ p ∈ X, p ∉ P ∧ ∀ i ∈ P, G.Adj p i := by
    by_cases all : keys G X ⊆ P
    · have eq := eq_of_subset_of_card_le all (by rw [c.card_eq];exact u.key_count m)
      obtain ⟨A,t,a⟩ := u.six
      obtain ⟨p,pa,off⟩ := exists_mem_notMem_of_card_lt_card (show P.card < A.card by
        rw [c.card_eq,a.card_eq];decide)
      refine ⟨p,t pa,off,?_⟩
      intro i h
      exact (mem_keys.mp (eq.symm ▸ h)).2 _ (t pa) (fun e => off (e ▸ h))
    obtain ⟨p,k,n⟩ := not_subset.mp all
    exact ⟨p,(mem_keys.mp k).1,n,fun i h => ((mem_keys.mp k).2 _ (s h) (fun e => n (e ▸ h))).symm⟩
  obtain ⟨p,pm,_,k⟩ := miss
  exact ⟨_,c.insert k,subset_insert ..,u.six_eq m (c.insert k)
    (fun d => disjoint_left.mp d (mem_insert_self ..) pm)⟩

end Piece

theorem node_iff (m : Minimum G) :
    Node G D P ↔ G.IsNClique 5 P ∧ ∃ X, Piece G X ∧ X ∩ D = P := by
  constructor
  · rintro ⟨d,c,A,a,b,k⟩
    refine ⟨c,_,⟨A,a,rfl⟩,Subset.antisymm ?_ (subset_inter (b.trans (self a)) d)⟩
    intro i h
    obtain ⟨p,t⟩ := mem_inter.mp h
    obtain ⟨_,z,x,l⟩ := mem_part.mp p
    exact k _ z x (mem_inter.mpr ⟨l,t⟩)
  rintro ⟨c,X,u,rfl⟩
  obtain ⟨A,a,s,eq⟩ := u.trace m c inter_subset_left
  refine ⟨inter_subset_right,c,A,a,s,?_⟩
  intro B b h i j
  obtain ⟨k,l⟩ := mem_inter.mp j
  exact mem_inter.mpr ⟨eq ▸ mem_part.mpr ⟨B,b,h,k⟩,l⟩

end BK9.F.Parts
