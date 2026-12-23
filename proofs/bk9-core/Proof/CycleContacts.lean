import NineExclusion

/-! # IX §§2–3. Distinct high contacts of a low cycle can be separated -/

namespace BK9.V3.Static
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S C Q : Finset V} {P : Finset (Finset V)} {x y v : V}

/-- A whole low cycle in the order of application in IX §2. The conditional
triangle exclusion is vacuous in the first pass without small highs. -/
structure CycleData (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (P : Finset (Finset V)) (C : Finset V) : Prop where
  data : Static G S P
  comp : Component G (lowPart G 4 S) C
  regular : ∀ v ∈ C, degIn G C v = 2
  ungrouped : (smallHighs G S P).card = 0 → C ⊆ Static.ungrouped S P
  notips : 0 < (smallHighs G S P).card → ∀ T x y, ¬ LowTriangle G S T x y

namespace CycleData
variable (p : CycleData G S P C)
include p

omit [Finite V] in
theorem sub : C ⊆ S := p.comp.sub.trans (filter_subset ..)

omit [Finite V] in
theorem odd : 3 ≤ C.card ∧ Odd C.card :=
  regular_odd p.data.critical p.comp.sub p.comp.nonempty p.regular p.comp.conn

omit [Finite V] in
theorem row_size (hv : v ∈ C) : (anchors G (S \ C) v).card = 2 := by
  have add := degIn_union (G := G) (disjoint_sdiff (s := C) (t := S)) v
  rw [union_sdiff_of_subset p.sub,(mem_filter.mp (p.comp.sub hv)).2,p.regular v hv] at add
  change degIn G (S \ C) v = 2
  omega

omit [Finite V] in
theorem high (hx : x ∈ touching G (S \ C) C) : x ∈ highs G S := by
  obtain ⟨k,v,hv,e⟩ := mem_touching.mp hx
  exact (p.data.high_or_low (mem_sdiff.mp k).1).resolve_right
    (fun lo => (mem_sdiff.mp k).2 (p.comp.closed v hv x lo e.symm))

theorem no_eight_low (hv : v ∈ C) (q : Q ∈ eights P) : v ∉ Q := by
  obtain ⟨qp,four⟩ := mem_filter.mp q
  by_cases zero : (smallHighs G S P).card = 0
  · exact (Nine.ungrouped_iff.mp (p.ungrouped zero hv)).2 Q qp
  intro vq
  have cases := p.data.small_cases (Nat.pos_of_ne_zero zero)
  have le : (eightLows G S P).card ≤ 1 := by omega
  have cost (u) (uq : u ∈ Q) (lo : u ∈ lowPart G 4 S) : u ∈ eightLows G S P :=
    mem_filter.mpr ⟨lo,by rw [p.data.group_eq qp uq,four]⟩
  have v8 := cost v vq (p.comp.sub hv)
  have incl : Q.erase v ⊆ anchors G (S \ C) v := by
    intro w hw
    obtain ⟨ne,wq⟩ := mem_erase.mp hw
    have outside : w ∉ C := fun wc => ne
      (card_le_one.mp le w (cost w wq (p.comp.sub wc)) v v8)
    exact mem_anchors.mpr ⟨mem_sdiff.mpr ⟨p.data.support _ qp wq,outside⟩,
      p.data.clique Q qp v vq w wq ne.symm⟩
  have n := card_le_card incl
  rw [card_erase_of_mem vq,four,p.row_size hv] at n
  omega

omit [Finite V] in
theorem palette {c : V → ℕ} (col : FourOn G (S \ C) c) :
    ∃ W : Finset ℕ, W.card = 2 ∧ ∀ v ∈ C, (anchors G (S \ C) v).image c = W :=
  p.data.critical.cycle_contacts p.comp.sub (two_regular p.comp.conn p.regular)
    p.comp.nonempty p.regular col

theorem separate (hx : x ∈ touching G (S \ C) C) (hy : y ∈ touching G (S \ C) C) (ne : x ≠ y) :
    ∃ c, FourOn G (S \ C) c ∧ c x ≠ c y := by
  by_contra no
  have forced : ForcedPair G (S \ C) x y := ⟨(mem_touching.mp hx).1,(mem_touching.mp hy).1,
    ne,fun c hc => by_contra fun h => no ⟨c,hc,h⟩⟩
  have xh := p.high hx
  have yh := p.high hy
  obtain ⟨X,xs,H,h,e,_⟩ := project_one p.data.toStaticCore
    (sdiff_ssubset p.sub p.comp.nonempty) xh yh forced
  have pay (v) (hv : v ∈ ({x,y} : Finset V)) : ∃ w ∈ S \ X, w ∈ C ∧ G.Adj v w := by
    have hit : v ∈ touching G (S \ C) C :=
      insert_subset hx (singleton_subset_iff.mpr hy) hv
    obtain ⟨_,w,wc,k⟩ := mem_touching.mp hit
    exact ⟨w,mem_sdiff.mpr ⟨p.sub wc,fun l => (mem_sdiff.mp (xs l)).2 wc⟩,wc,k⟩
  have one : OneProjection G S P H X x y := by
    refine ⟨h,p.data,e,xh,yh,?_⟩
    intro v hv
    obtain ⟨w,hw,wc,k⟩ := pay v hv
    exact ⟨w,hw,k,fun _ q => p.no_eight_low wc q⟩
  apply one.impossible _ (fun pos T => p.notips pos T x y)
  intro zero v hv
  obtain ⟨w,hw,wc,k⟩ := pay v hv
  exact ⟨w,hw,k,(mem_filter.mp (p.ungrouped zero wc)).2⟩

end CycleData
end BK9.V3.Static
