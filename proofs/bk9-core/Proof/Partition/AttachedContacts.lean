import Partition.CurrentOrdinary

/-! # A353 v2 VII §3. The five H contacts of each attached ordinary occupant -/

namespace BK9.V3.Partition
open Finset Relation

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {p : Position V} {D I : Finset V} {l k : Lift V} {x y u v : V}

theorem attached_contacts (m : Reverse.Minimum G) (g : Stage G p D l)
    (path : ReflTransGen (Transit G p D) l k) (a : Histories.OrdinaryUse G D k I x)
    (now : OrdinaryRow G p D l I y) (h : Histories.Attached G l.state.B (l.rows I) u) :
    degIn G (l.state.B \ l.rows I) u = 1 ∧
    ∃ i R z, l.state.right i = some (R,z) ∧ anchors G l.state.H u = insert y R := by
  have t := g.reached m path
  have changing := a.site m t path
  have f := changing.index m g
  have old := Histories.attached_stays m g path f h
  rw [a.row] at old
  have cap := (Histories.changing_reach changing m g f h.1).cap m
    (Histories.wide m p) (f.sub h.1)
  have split := Histories.four_degree (G := G) f.sub f.four h.1
  have pos := h.2
  have four : degIn G l.state.B u = 4 := by omega
  obtain ⟨i,z,lab⟩ := (t.tied.stable m).flip.exit_label m t.tied.filled.flip a.high_full
    a.small a.off old.1 old.2
  obtain ⟨R,b,cur,key⟩ := (t.books m (g.terminal _ path)).2 _ _ _ lab
  have gg := g.tied.stable m
  have label := gg.right.label _ _ _ cur
  have mem : u ∈ support G R := by
    rw [key]
    exact .inr fun _ hit => (mem_anchors.mp hit).2
  have see := mem.resolve_left (fun hu =>
    disjoint_left.mp gg.primary.disj (f.sub h.1) (label.sub hu))
  have sub : insert y R ⊆ anchors G l.state.H u := insert_subset
    (mem_anchors.mpr ⟨(mem_sdiff.mp now.own).1,(now.only.1 _ h.1).symm⟩)
    (fun _ hv => mem_anchors.mpr ⟨label.sub hv,see _ hv⟩)
  have bound := (degIn_le_degree (G := G) (l.state.B ∪ l.state.H) u).trans (m.degree_le _)
  rw [degIn_union gg.primary.disj] at bound
  refine ⟨by omega,i,R,b,cur,(eq_of_subset_of_card_le sub ?_).symm⟩
  rw [card_insert_of_notMem (now.off i R b cur),label.four.card_eq]
  change degIn G l.state.H u ≤ _
  omega

theorem attached_misses (m : Reverse.Minimum G) (g : Stage G p D l)
    (path : ReflTransGen (Transit G p D) l k) (a : Histories.OrdinaryUse G D k I x)
    (unc : ¬ CountedFour G l.state.B (l.rows I))
    (h : Histories.Attached G l.state.B (l.rows I) u)
    (vh : v ∈ l.state.H) (off : Off l.state.right v) (miss : ¬ Completes G (l.rows I) v) :
    ¬ G.Adj v u := by
  obtain ⟨y,now⟩ := current_ordinary m g path a unc
  obtain ⟨_,i,R,z,lab,eq⟩ := attached_contacts m g path a now h
  intro edge
  have mem : v ∈ anchors G l.state.H u := mem_anchors.mpr ⟨vh,edge.symm⟩
  rw [eq] at mem
  exact miss (((mem_insert.mp mem).resolve_right (off i R z lab)).symm ▸ now.only.1)

theorem ordinary_test (m : Reverse.Minimum G) (g : Stage G p D l)
    (path : ReflTransGen (Transit G p D) l k) (a : Histories.OrdinaryUse G D k I x)
    (unc : ¬ CountedFour G l.state.B (l.rows I)) (vh : v ∈ l.state.H)
    (off : Off l.state.right v) (miss : ¬ Completes G (l.rows I) v)
    (hit : ∃ z ∈ l.rows I, OptionAt G p l.state z ∧ G.Adj v z) :
    Histories.Test G p D l I v :=
  ⟨unc,.inl ⟨⟨k,path,x,a⟩,hit,fun _ h => attached_misses m g path a unc h vh off miss⟩⟩

theorem two_test (m : Reverse.Minimum G) (g : Stage G p D l)
    (path : ReflTransGen (Transit G p D) l k) (a : Histories.TwoUse G D k I x y u)
    (unc : ¬ CountedFour G l.state.B (l.rows I)) (one : degIn G (l.rows I ∩ {x,y,u}) v = 1) :
    Histories.Test G p D l I v :=
  ⟨unc,.inr ⟨k,path,x,y,u,a,two_at_index m g path a,one⟩⟩

end BK9.V3.Partition
