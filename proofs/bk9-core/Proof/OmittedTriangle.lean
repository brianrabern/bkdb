import MarkedSlots

/-! # X §4. Components with fewer than three ordinary rows -/

namespace BK9.V3.Static.Omitted
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S X Q C : Finset V} {P : Finset (Finset V)} {x y v u : V}
variable (m : Omitted G S P X x y) (p : Component G (lowPart G 4 S) C)
include m p

theorem triangle (few : (C \ {x,y}).card < 3) : C.card = 3 ∧ CliqueOn G C := by
  have count := card_sdiff_add_card_inter C {x,y}
  have le : (C ∩ {x,y}).card ≤ 2 := (card_le_card inter_subset_right).trans (card_pair m.ne).le
  have reg (z) (hz : z ∈ C) : degIn G C z = 2 := (p.degree hz).trans (m.regular z (p.sub hz))
  obtain ⟨size,_,odd⟩ := regular_odd m.critical p.sub p.nonempty reg p.conn
  have n : C.card = 3 := by omega
  refine ⟨n,?_⟩
  intro i hi j hj ne
  have eq : anchors G C i = C.erase i := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨zc,e⟩ := mem_anchors.mp hz
      exact mem_erase.mpr ⟨e.ne.symm,zc⟩
    rw [card_erase_of_mem hi,n]
    exact (reg i hi).ge
  have hit : j ∈ anchors G C i := eq.symm ▸ mem_erase.mpr ⟨ne.symm,hj⟩
  exact (mem_anchors.mp hit).2

theorem marked_size (few : (C \ {x,y}).card < 3) :
    (C \ {x,y}).card = 2 ∧ (C ∩ {x,y}).card = 1 := by
  have count := card_sdiff_add_card_inter C {x,y}
  obtain ⟨size,cl⟩ := m.triangle p few
  have le : (C ∩ {x,y}).card ≤ 1 := by
    by_contra! gt
    have eq : C ∩ {x,y} = ({x,y} : Finset V) := eq_of_subset_of_card_le inter_subset_right
      (by rw [card_pair m.ne];omega)
    have sub : ({x,y} : Finset V) ⊆ C := eq ▸ (show C ∩ {x,y} ⊆ C from inter_subset_left)
    exact m.missing (cl x (sub (mem_insert_self ..)) y
      (sub (mem_insert_of_mem (mem_singleton_self _))) m.ne)
  omega

theorem small_off (few : (C \ {x,y}).card < 3)
    (hv : v ∈ touching G (highs G S) (C \ {x,y})) : v ∉ X := by
  obtain ⟨hi,z,hz,e⟩ := mem_touching.mp hv
  obtain ⟨zc,miss⟩ := mem_sdiff.mp hz
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (C ∩ {x,y}).card by rw [(m.marked_size p few).2];decide)
  obtain ⟨ac,defic⟩ := mem_inter.mp ha
  have free := m.free (p.sub zc) miss
  have one := m.single _ m.member m.width z (mem_sdiff.mpr
    ⟨(mem_filter.mp free).1,ungrouped_out free m.member⟩)
  have edge := (m.triangle p few).2 z zc a ac (fun k => miss (k.symm ▸ defic))
  intro vx
  have eq := card_le_one.mp one v (mem_anchors.mpr ⟨vx,e.symm⟩)
    a (mem_anchors.mpr ⟨m.pair_sub defic,edge⟩)
  exact disjoint_left.mp StaticCore.high_low (eq ▸ hi) (m.deficient defic).1

theorem marked_triple {c : V → ℕ} (col : GroupColour P (S \ ungrouped S P) c)
    (few : (C \ {x,y}).card < 3) (hv : v ∈ touching G (highs G S) (C \ {x,y}))
    (same : c v = c x ∨ c v = c y) : 3 ≤ ((touching G (highs G S) C).image c).card := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (C ∩ {x,y}).card by rw [(m.marked_size p few).2];decide)
  obtain ⟨ac,k⟩ := mem_inter.mp ha
  obtain ⟨z,zz,eq⟩ : ∃ z ∈ ({x,y} : Finset V), c v = c z := by
    rcases same with ex | ey
    · exact ⟨x,by simp,ex⟩
    exact ⟨y,by simp,ey⟩
  let T := insert z (X \ {x,y})
  have sub : T ⊆ X := insert_subset (m.pair_sub zz) sdiff_subset
  have size : T.card = 3 := by
    rw [show T = _ from rfl,card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 zz),m.pair_size]
  have inj : Set.InjOn c ↑T := by
    intro i hi j hj h
    exact col.proper _ (m.on_position m.member (sub hi)) _ (m.on_position m.member (sub hj))
      ((m.group_eq m.member (sub hi)).trans (m.group_eq m.member (sub hj)).symm) h
  have incl : T.image c ⊆ (touching G (highs G S) C).image c := by
    apply image_subset_iff.mpr
    intro u hu
    rcases mem_insert.mp hu with h | h
    · have hit : v ∈ touching G (highs G S) C := by
        obtain ⟨hi,b,hb,e⟩ := mem_touching.mp hv
        exact mem_touching.mpr ⟨hi,b,(mem_sdiff.mp hb).1,e⟩
      exact mem_image.mpr ⟨v,hit,h.symm ▸ eq⟩
    rw [← m.pair_contacts k] at h
    obtain ⟨hi,e⟩ := mem_anchors.mp h
    exact mem_image_of_mem _ (mem_touching.mpr ⟨hi,a,ac,e.symm⟩)
  have le := card_le_card incl
  rwa [card_image_of_injOn inj,size] at le

end BK9.V3.Static.Omitted
