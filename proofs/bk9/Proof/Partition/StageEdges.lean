import Partition.ClosedSets

/-! # A353 v2 VII §3. Every entrant in the recurrent class misses D -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {x y : V} {p q r : Position V} {D T : Finset V}
  {l k : Lift V}

theorem Initiate.reduced (a : Initiate G p D q x y r) (m : Reverse.Minimum G)
    (sub : T ⊆ D) :
    r.H \ T = insert y ((q.H \ T).erase x) ∧ x ∈ q.H \ T ∧ y ∉ q.H ∧
    degIn G ((q.H \ T).erase x) x = 5 ∧ Linked G ((q.H \ T).erase x) x ∧
    degIn G ((q.H \ T).erase x) y ≤ 5 := by
  have e := (a.wide m).effect m
  have out := disjoint_left.mp (a.source.stable m).primary.disj (mem_anchors.mp e.hit).1
  have yt : y ∉ T := fun h => out (a.declared.sub (sub h))
  obtain ⟨five,link⟩ := a.five_linked m (sdiff_subset_sdiff (Subset.refl _) sub) sdiff_subset
  refine ⟨?_,mem_sdiff.mpr ⟨e.own,fun h => a.out (sub h)⟩,out,five,link,
    (degIn_mono (erase_subset_erase x sdiff_subset) _).trans e.contacts.le⟩
  rw [(a.wide m).right]
  ext v
  simp only [mem_sdiff,mem_insert,mem_erase]
  grind

theorem Initiate.edge_change (a : Initiate G p D q x y r) (m : Reverse.Minimum G)
    (sub : T ⊆ D) :
    edges G (r.H \ T) + 5 = edges G (q.H \ T) + degIn G ((q.H \ T).erase x) y := by
  obtain ⟨next,xh,yh,deg,_,_⟩ := a.reduced m sub
  have old := edges_insert (G := G) (notMem_erase x (q.H \ T))
  rw [insert_erase xh,deg] at old
  rw [next,edges_insert (fun h => yh (mem_sdiff.mp (mem_erase.mp h).2).1),old]
  omega

theorem Stage.edges_eq (g : Stage G p D l) (m : Reverse.Minimum G) (sub : T ⊆ D)
    (walk : ReflTransGen (Transit G p D) l k) :
    edges G (l.state.H \ T) = edges G (k.state.H \ T) := by
  apply g.terminal.constant (fun s => OrderDual.toDual (edges G (s.state.H \ T))) _ walk
  intro s t _ step
  obtain ⟨x,y,a,_⟩ := step
  change edges G (t.state.H \ T) ≤ edges G (s.state.H \ T)
  have eq := a.edge_change m sub
  have bound := (a.reduced m sub).2.2.2.2.2
  omega

theorem Stage.entry_degree (g : Stage G p D l) (m : Reverse.Minimum G)
    (a : Initiate G p D l.state x y r) (sub : T ⊆ D) :
    degIn G ((l.state.H \ T).erase x) y = 5 := by
  have same : edges G (l.state.H \ T) = edges G (r.H \ T) :=
    g.edges_eq m sub (.single (a.advance (l := l)))
  have eq := a.edge_change m sub
  omega

theorem Stage.entry_misses (g : Stage G p D l) (m : Reverse.Minimum G)
    (a : Initiate G p D l.state x y r) : ∀ v ∈ D, ¬ G.Adj y v := by
  have e := (a.wide m).effect m
  have eq := eq_of_subset_of_card_le
    (show anchors G ((l.state.H \ D).erase x) y ⊆ anchors G (l.state.H.erase x) y from
      filter_subset_filter _ (erase_subset_erase _ sdiff_subset))
    (e.contacts.le.trans (g.entry_degree m a (Subset.refl D)).ge)
  intro v hv edge
  have mem : v ∈ anchors G (l.state.H.erase x) y := mem_anchors.mpr
    ⟨mem_erase.mpr ⟨fun h => a.out (h ▸ hv),g.declared.sub hv⟩,edge⟩
  rw [← eq] at mem
  exact (mem_sdiff.mp (mem_erase.mp (mem_anchors.mp mem).1).2).2 hv

end BK9.V3.Partition
