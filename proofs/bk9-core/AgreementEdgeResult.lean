import AgreementBalanced

/-! The conclusion for the original graph, without an auxiliary graph
or a minimality hypothesis on the separator. -/
namespace BK9.V3.Agreement
open Finset SimpleGraph GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S R W D A : Finset V} {x y z i u v : V} {c : V → ℕ}


def SplitEdge (G : SimpleGraph V) (S D : Finset V) (x y : V) :=
  ¬ Reach (G.deleteEdges {s(x,y)}) (S \ D) x y

theorem Least.bridgeCases (h : Least G S) (low : D ⊆ lowPart G 4 S)
    (cn : ConnOn G D) (lx : x ∈ lowPart G 4 S)
    (a : x ∈ S \ D) (b : y ∈ S \ D) (e : G.Adj x y) (sep : SplitEdge G S D x y) :
    (∃ T ⊆ D, Fan G S T x) ∨
    (∃ C ⊆ D, degIn G C x = 0 ∧
      ∃ P : Finset V, P.card = 3 ∧ ∀ u ∈ P, HighAt G S u ∧
        degIn G ((S \ C).erase y) u = 4 ∧
        ForcedPair G ((S \ C).erase y) x u ∧ DoubleAt G S x u) := by
  obtain ⟨C,s,n⟩ := edgeNarrow h.crit low cn a b e sep
  have p : LowBridge G (G.deleteEdges {s(x,y)}) S C x y :=
    ⟨n,G.deleteEdges_le _,s.trans low,lx,e,h.crit.edge _ n.pin.1 _ n.pin.2.1 e⟩
  rcases p.outcome h with ⟨T,t,f⟩|k
  · exact .inl ⟨T,t.trans s,f⟩
  exact .inr ⟨C,s,k⟩

theorem Least.bridgePins (h : Least G S) (low : D ⊆ lowPart G 4 S)
    (cn : ConnOn G D) (lx : x ∈ lowPart G 4 S)
    (a : x ∈ S \ D) (b : y ∈ S \ D) (e : G.Adj x y) (sep : SplitEdge G S D x y) :
    ∃ W, MinimalPins G S W := by
  rcases h.bridgeCases low cn lx a b e sep with ⟨T,_,f⟩|⟨C,_,_,P,sz,k⟩
  · obtain ⟨W,_,w⟩ := f.minimal h
    exact ⟨W,w⟩
  have pin : TriplePin G S ((S \ C).erase y) := by
    refine ⟨P,sz,fun _ m => (k _ m).2.2.1.2.1,fun i m => ?_,?_⟩
    · rw [(k i m).1.2,(k i m).2.1]; decide
    exact fun c g i m j n =>
      ((k i m).2.2.1.2.2.2 c g).symm.trans ((k j n).2.2.1.2.2.2 c g)
  obtain ⟨W,_,w⟩ := pin.minimize (Finset.ssubset_of_subset_of_ssubset
    (erase_subset_erase _ sdiff_subset) (erase_ssubset (mem_sdiff.mp b).1))
  exact ⟨W,w⟩

omit [Fintype V] in
theorem bridge_of_single (a : x ∈ S \ D) (b : y ∈ (S \ D).erase x)
    (one : ∀ j ∈ anchors G ((S \ D).erase x) x, Reach G ((S \ D).erase x) y j → j = y) :
    SplitEdge G S D x y := by
  intro path
  have no : ∀ j, Reach (G.deleteEdges {s(x,y)}) (S \ D) x j →
      j ≠ x → ¬ Reach G ((S \ D).erase x) y j := by
    intro j p
    induction p with
    | refl => exact fun d => (d rfl).elim
    | @tail i j q e ih =>
      intro diff back
      have g := (deleteEdges_adj.mp e.1).1
      by_cases same : i = x
      · subst i
        have jy := one _ (mem_anchors.mpr ⟨mem_erase.mpr ⟨diff,e.2⟩,g⟩) back
        subst j
        exact (deleteEdges_adj.mp e.1).2 (Set.mem_singleton _)
      exact ih same (back.tail ⟨g.symm,mem_erase.mpr ⟨same,Reach.mem q a⟩⟩)
  exact no _ path (mem_erase.mp b).1 .refl

end BK9.V3.Agreement
