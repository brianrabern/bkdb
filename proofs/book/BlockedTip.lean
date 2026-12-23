import SplitBridge

/-! # Translating a blocked tip into restrictions on the Ore split -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : Bool}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

open LowTriangle

theorem blocked_tip (m : Reverse.Minimum G) (sel : P.Selected G r K)
    (cur : (P.chosen G r).current K s) (sink : Sink (P.Move G r K b) s)
    (j : Witness G (s b) J W) (ore : FiveOreOn J W) (d : LowTriangle J W T x y)
    (ar : a ∈ rest W T x y) (ra : Release G (s b) a) (xa : J.Adj x a)
    (bad : P.TwinEnd G s b x a) (p : V) (pr : p ∈ rest W T x y)
    (pa : p ≠ a) (xp : J.Adj x p) :
    (∀ z ∈ rest W T x y, J.Adj y z → J.Adj z a → J.Adj z p → False) ∧
    (J.Adj a p → ¬ P.TwinEnd G s b a x) := by
  classical
  let Q := anchors G (s (!b)) x
  let D := carrier G Q
  have rx := release_high m cur j (d.tip_high j.critical (capJ m cur j)).1
  obtain ⟨off,_,six,w,wq,tw⟩ := bad
  have id : D = insert a (insert x Q) := (sel.twin m cur rx ra (j.edges xa)
    (fun e => off (.inr e)) (fun e => off (.inl e))).1
  have xd : x ∈ D := id.ge (mem_insert_of_mem (mem_insert_self ..))
  have ad : a ∈ D := id.ge (mem_insert_self ..)
  have wd : w ∈ D := contained _ _ wq
  have across {v} (vw : v ∈ W) {u} (uq : u ∈ Q) : v ≠ u := fun e =>
    Finset.disjoint_left.mp (cur.1.1.1 b).1.disj (j.sub vw) (e.symm ▸ (mem_anchors.mp uq).1)
  have far {v} (vw : v ∈ W) (vx : v ≠ x) (va : v ≠ a) : v ∉ D := by
    intro hv
    have vq := (mem_insert.mp ((mem_insert.mp (id.le hv)).resolve_left va)).resolve_left vx
    exact across vw vq rfl
  have outside {v} (vr : v ∈ LowTriangle.rest W T x y) : v ∉ T :=
    fun vt => (mem_sdiff.mp vr).2 (mem_insert_of_mem (mem_insert_of_mem vt))
  have inside {v} (vt : v ∈ T) : v ∈ W := (mem_filter.mp (d.low vt)).1
  have both {v} (vw : v ∈ W) (xv : J.Adj x v) : G.Adj w v :=
    (tw.2 _ xv.ne.symm (across vw wq)).mp (j.edges xv)
  have aw := across (mem_sdiff.mp ar).1 wq
  have ac : a ∈ D \ ({x,w} : Finset V) := mem_sdiff.mpr ⟨ad,by simp [xa.ne.symm,aw]⟩
  have cl : G.IsNClique 3 T := ⟨fun _ h _ k e => j.edges (d.clique _ h _ k e),d.size⟩
  have four := cl.insert (a := x) (fun _ h => j.edges (d.first _ h))
  have wing : TwinWings G T D {x,w} := by
    refine ⟨?_,six,d.size,by simp [tw.1.ne],insert_subset xd (singleton_subset_iff.mpr wd),
      Finset.disjoint_left.mpr (fun v vt => far (inside vt) (d.first _ vt).ne.symm
        (fun e => outside ar (e ▸ vt)))⟩
    rw [show T ∪ {x,w} = insert w (insert x T) by ext; simp; tauto]
    apply four.insert
    intro v hv
    rcases mem_insert.mp hv with rfl | vt
    · exact tw.1.symm
    exact both (inside vt) (d.first _ vt)
  have po := far (mem_sdiff.mp pr).1 xp.ne.symm pa
  have k := d.reverse_join j.critical
  constructor
  · intro z zr yz za zp
    have cp : ∀ u ∈ ({x,w} : Finset V), G.Adj u p := by
      simp only [mem_insert,mem_singleton]
      rintro u (rfl|rfl)
      · exact j.edges xp
      exact both (mem_sdiff.mp pr).1 xp
    exact wing.bridge m ac po (outside pr) cp
      (far d.hy d.ne.symm (fun e => k.y_out (e.symm ▸ ar)))
      (fun yt => (d.second _ yt).ne rfl) (fun e => k.y_out (e.symm ▸ pr))
      (fun _ ht => j.edges (d.second _ ht))
      (far (mem_sdiff.mp zr).1 (fun e => k.x_out (e ▸ zr)) za.ne) (outside zr)
      (j.edges yz) (j.edges za) (j.edges zp)
  · rintro ap ⟨_,_,_,u,uq,twin⟩
    rw [← sel.separated.common s cur b x a rx ra (j.edges xa)] at uq
    have uw : u ≠ w := by
      rintro rfl
      obtain ⟨v,vt⟩ := card_pos.mp (show 0 < T.card by rw [d.size]; decide)
      have va : v ≠ a := fun e => outside ar (e ▸ vt)
      have av := (twin.2 v va (across (inside vt) uq)).mpr (both (inside vt) (d.first _ vt))
      exact d.no_cross vt ar ((ore_induced m sel cur sink j ore (inside vt)
        (mem_sdiff.mp ar).1).mp av.symm)
    have uc : u ∈ D \ ({x,w} : Finset V) := mem_sdiff.mpr
      ⟨contained _ _ uq,by simp [uw,(across d.hx uq).symm]⟩
    have up := (twin.2 p pa (across (mem_sdiff.mp pr).1 uq)).mp (j.edges ap)
    exact twin.1.ne (card_le_one.mp (wing.limited m (mem_insert_self ..) po (outside pr)
      (j.edges xp)) a (mem_anchors.mpr ⟨ac,(j.edges ap).symm⟩) u (mem_anchors.mpr ⟨uc,up.symm⟩))

#print axioms blocked_tip
end ThreeEdges.Support.Policy
