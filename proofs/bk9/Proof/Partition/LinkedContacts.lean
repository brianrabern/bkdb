import Partition.FixedD

/-! # A353 v2 VII §3. Every initiating row has five contacts connected off that row -/

namespace BK9.V3.Partition
open Finset GallaiForest

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {x y : V} {p q r : Position V}
  {D W H S : Finset V}

def Linked (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : Prop :=
  ∀ u ∈ anchors G S x, ∀ v ∈ anchors G S x, Reach G S u v

omit [Fintype V] [DecidableRel G.Adj] [DecidableRel J.Adj] in
theorem Witness.connect (w : Witness G S J W) (hx : x ∈ W) :
    ∀ u ∈ W.erase x, ∀ v ∈ W.erase x, Reach G (S.erase x) u v := by
  intro u hu v hv
  have path := w.critical.two_connected.2 x hx u hu v hv
  clear hv
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail ⟨w.edges edge.1,erase_subset_erase _ w.sub edge.2⟩

omit [Fintype V] in
theorem Additional.link (a : Additional G J q D W x y) (sub : W ⊆ q.H \ D) (u : V)
    (hu : u ∈ anchors G q.H x) :
    ∃ v ∈ W.erase x, Reach G ((q.H \ D).erase x) u v := by
  have inside (h : u ∈ W) : ∃ v ∈ W.erase x, Reach G ((q.H \ D).erase x) u v :=
    ⟨u,mem_erase.mpr ⟨(mem_anchors.mp hu).2.ne.symm,h⟩,.refl⟩
  cases a with
  | first all => exact inside (all hu)
  | second z _ all _ links =>
    rw [all] at hu
    rcases mem_insert.mp hu with rfl | hit
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (anchors G (W.erase x) u).card from
        lt_of_lt_of_le (by decide : 0 < 2) links)
      obtain ⟨vw,e⟩ := mem_anchors.mp hv
      exact ⟨v,vw,.single ⟨e,erase_subset_erase _ sub vw⟩⟩
    exact inside (mem_anchors.mp hit).1
  | third z _ all _ cyc =>
    rw [all] at hu
    rcases mem_insert.mp hu with rfl | hit
    · obtain ⟨v,hv,ne,path⟩ := cyc.2.2
      have h : v ∈ anchors G q.H x := mem_anchors.mpr
        ⟨(mem_sdiff.mp (mem_anchors.mp hv).1).1,(mem_anchors.mp hv).2⟩
      rw [all] at h
      exact ⟨v,mem_erase.mpr ⟨(mem_anchors.mp hv).2.ne.symm,
        (mem_anchors.mp ((mem_insert.mp h).resolve_left ne)).1⟩,path⟩
    exact inside (mem_anchors.mp hit).1

theorem Initiate.link (a : Initiate G p D q x y r) (m : Reverse.Minimum G) :
    ∀ u ∈ anchors G q.H x, ∀ v ∈ anchors G q.H x, Reach G ((q.H \ D).erase x) u v := by
  obtain ⟨J,W,w,hx,d,rule⟩ := a.test
  have link (u : V) (hu : u ∈ anchors G q.H x) :
      ∃ v ∈ W.erase x, Reach G ((q.H \ D).erase x) u v := by
    rcases rule.inside m a.source w hx with inc | ⟨test,_⟩
    · exact ⟨u,mem_erase.mpr ⟨(mem_anchors.mp hu).2.ne.symm,inc hu⟩,.refl⟩
    exact test.link w.sub u hu
  intro u hu v hv
  obtain ⟨z,hz,uz⟩ := link _ hu
  obtain ⟨k,hk,vk⟩ := link _ hv
  have vs := mem_erase.mpr ⟨(mem_anchors.mp hv).2.ne.symm,a.clean m hv⟩
  exact (uz.trans (w.connect hx _ hz _ hk)).trans (Reach.symm vk vs)

theorem Initiate.five_linked (a : Initiate G p D q x y r) (m : Reverse.Minimum G)
    (sub : q.H \ D ⊆ S) (inc : S ⊆ q.H) :
    degIn G (S.erase x) x = 5 ∧ Linked G (S.erase x) x := by
  have eq : anchors G (S.erase x) x = anchors G q.H x := by
    refine Subset.antisymm (filter_subset_filter _ ((erase_subset _ _).trans inc)) ?_
    intro v hv
    have e := (mem_anchors.mp hv).2
    exact mem_anchors.mpr ⟨mem_erase.mpr ⟨e.ne.symm,sub (a.clean m hv)⟩,e⟩
  rw [degIn,Linked,eq]
  exact ⟨(a.wide m).five m,fun _ hu _ hv =>
    Reach.mono (a.link m _ hu _ hv) (erase_subset_erase _ sub)⟩

end BK9.V3.Partition
