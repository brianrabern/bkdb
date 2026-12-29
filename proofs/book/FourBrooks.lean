import FourOffers
import RepairFive

/-! # Simultaneous suppression of any forest of low fours

Keep the graph outside the forest. Each component contributes one edge
between two contacts. A five-clique in the result is repaired by using
a third contact of one component instead.
-/
namespace ThreeEdges.Fours
open Finset SimpleGraph BK9 BK9.V3 BK9.V3.Static BK9.GallaiForest ThreeEdges.Cut
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S L : Finset V}
local notation "U" => S \ L
open scoped Classical

private def addPairs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (f : Row G S × Bool → V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ ∃ d i, f (d,i) = x ∧ f (d,!i) = y)
  symm := by
    constructor
    rintro x y (g|⟨n,d,i,r,s⟩)
    · exact .inl g.symm
    exact .inr ⟨n.symm,d,!i,s,by simpa using r⟩
  loopless := by constructor; rintro x (g|⟨n,_⟩); exact g.ne rfl; exact n rfl

variable {f : Row G L × Bool → V}
local notation "J" => addPairs G L f

omit [Fintype V] in
theorem third (m : Core G S) {D : Finset V} (comp : Component G L D)
    (ls : L ⊆ lo G S) {x y : V} (a : x ∈ U) (b : y ∈ U) (n : x ≠ y)
    (big : 3 ≤ (U).card) : ∃ z ∈ U, 0 < degIn G D z ∧ z ≠ x ∧ z ≠ y := by
  by_contra! no
  have sub := comp.sub.trans (ls.trans low_sub)
  have out {v} (i : v ∈ D) : v ∈ (S.erase x).erase y := by
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp b).2 (e ▸ comp.sub i),
      mem_erase.mpr ⟨fun e => (mem_sdiff.mp a).2 (e ▸ comp.sub i),sub i⟩⟩
  obtain ⟨v,hv⟩ := comp.nonempty
  have stuck (u) (p : Reach G ((S.erase x).erase y) v u) : u ∈ D := by
    induction p with
    | refl => exact hv
    | @tail k t _ e ih =>
      obtain ⟨ny,h⟩ := mem_erase.mp e.2
      obtain ⟨nx,s⟩ := mem_erase.mp h
      by_cases i : t ∈ L
      · exact comp.closed _ ih _ i e.1
      have p : 0 < degIn G D t := degIn_pos_iff.mpr ⟨k,ih,e.1.symm⟩
      exact (ny (no t (mem_sdiff.mpr ⟨s,i⟩) p nx)).elim
  have small : U ⊆ ({x,y} : Finset V) := by
    intro t i
    by_contra miss
    simp only [mem_insert,mem_singleton,not_or] at miss
    have pt : t ∈ (S.erase x).erase y :=
      mem_erase.mpr ⟨miss.2,mem_erase.mpr ⟨miss.1,(mem_sdiff.mp i).1⟩⟩
    exact (mem_sdiff.mp i).2 (comp.sub (stuck t (m.pair x (mem_sdiff.mp a).1 y
      (mem_sdiff.mp b).1 n v (out hv) t pt)))
  have := card_le_card small
  rw [card_pair n] at this
  omega

private theorem compress (m : Core G S) (big : 5 < S.card) (ls : L ⊆ lo G S)
    (many : ∀ v ∈ hi G S, 2 ≤ degIn G L v)
    (pos : ∀ e, f e ∈ U ∧ 0 < degIn G e.1.val (f e))
    (diff : ∀ d, f (d,false) ≠ f (d,true))
    (load : ∀ v, (univ.filter fun e => f e = v).card ≤ Allow G L v) :
    ∃ c, FourOn G U c ∧ ∀ d : Row G L, ∃ x ∈ U, ∃ y ∈ U,
      0 < degIn G d.val x ∧ 0 < degIn G d.val y ∧ c x ≠ c y := by
  classical
  let P := fun v => univ.filter fun e => f e = v
  let g := fun e : Row G L × Bool => f (e.1,!e.2)
  have account (v) (i : v ∈ U) :
      degIn J U v ≤ 4 ∧ (4 ≤ degIn J U v → Set.InjOn g ↑(P v)) := by
    have inc : anchors J U v ⊆ anchors G U v ∪ (P v).image g := by
      intro w h
      obtain ⟨a,e|⟨_,d,t,u,k⟩⟩ := mem_anchors.mp h
      · exact mem_union_left _ (mem_anchors.mpr ⟨a,e⟩)
      exact mem_union_right _ (mem_image.mpr ⟨(d,t),mem_filter.mpr ⟨mem_univ _,u⟩,k⟩)
    have sum : degIn J U v ≤ degIn G U v + ((P v).image g).card :=
      (card_le_card inc).trans (card_union_le ..)
    have l : ((P v).image g).card ≤ (P v).card := card_image_le
    have k : (P v).card ≤ (degIn G L v + 1) / 2 := load v
    have total := degrees ls v
    have vs := (mem_sdiff.mp i).1
    have limit : degIn G U v + (P v).card ≤ 4 := by
      by_cases lo : degIn G S v = 4
      · omega
      have := many v (mem_sdiff.mpr ⟨vs,fun a => lo (mem_filter.mp a).2⟩)
      have := m.degree _ vs
      omega
    exact ⟨by omega,fun e => card_image_iff.mp (by omega)⟩
  have picks (Y) (h : Repair.Five J U Y) :
      ∃ x y z, x ∈ Y ∧ y ∈ Y ∧ x ≠ y ∧ ¬ G.Adj x y ∧ z ∈ U ∧ z ≠ y ∧ z ≠ x ∧
        ∀ d i, f (d,i) = x → f (d,!i) = y → 0 < degIn G d.val z := by
    have notFull : ¬ CliqueOn G Y := by
      intro cl
      have eq := m.crit.five_eq (h.1.trans sdiff_subset) h.2.1 cl
      have := h.2.1
      rw [eq] at this
      omega
    unfold CliqueOn at notFull
    push Not at notFull
    obtain ⟨x,a,y,b,n,miss⟩ := notFull
    obtain ⟨_,d,t,r,s⟩ := (h.2.2 x a y b n).resolve_left miss
    obtain ⟨z,zs,hit,zx,zy⟩ := third m d.property ls (h.1 a) (h.1 b) n
      (le_trans (by decide : 3 ≤ 5) (h.2.1.ge.trans (card_le_card h.1)))
    refine ⟨x,y,z,a,b,n,miss,zs,zy,zx,?_⟩
    intro e j u v
    have k : 4 ≤ degIn J U x := by
      have := h.2.2.degIn_add_one a
      have := h.2.1
      exact le_trans (by omega : 4 ≤ degIn J Y x) (degIn_mono h.1 _)
    have same : (e,j) = (d,t) := (account x (h.1 a)).2 k
      (mem_filter.mpr ⟨mem_univ _,u⟩) (mem_filter.mpr ⟨mem_univ _,r⟩) (v.trans s.symm)
    exact (show e = d from congrArg Prod.fst same).symm ▸ hit
  let _ : Nonempty V := ⟨(card_pos.mp (show 0 < S.card by omega)).choose⟩
  choose! x y z h using picks
  obtain ⟨c,k,proper⟩ := Repair.colour x y z (G := J) (fun i a => (account i a).1)
    (fun Y a => ⟨(h Y a).1,(h Y a).2.1,(h Y a).2.2.1,(h Y a).2.2.2.2.2.1⟩)
  refine ⟨c,⟨k,?_⟩,?_⟩
  · intro i a j b e
    apply proper i a j b
    left
    refine ⟨.inl e,?_⟩
    intro Y t r
    have bad := (h Y t).2.2.2.1
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact bad e
    exact bad e.symm
  intro d
  have base := diff d
  have use (i : Bool) (Y) (t : Repair.Five J U Y) (a : f (d,i) = x Y) (b : f (d,!i) = y Y) :
      ∃ u ∈ U, ∃ v ∈ U, 0 < degIn G d.val u ∧ 0 < degIn G d.val v ∧ c u ≠ c v := by
    obtain ⟨_,_,_,_,zs,_,zx,rule⟩ := h Y t
    obtain ⟨m,l⟩ := pos (d,i)
    change f (d,i) ∈ U at m
    change 0 < degIn G d.val (f (d,i)) at l
    rw [a] at m l
    exact ⟨_,m,_,zs,l,rule _ _ a b,proper _ m _ zs (.inr ⟨zx.symm,Y,t,.inl ⟨rfl,rfl⟩⟩)⟩
  by_cases kept : ∀ Y, Repair.Five J U Y → ¬ ((f (d,false) = x Y ∧ f (d,true) = y Y) ∨
      (f (d,true) = x Y ∧ f (d,false) = y Y))
  · exact ⟨_,(pos (d,false)).1,_,(pos (d,true)).1,(pos (d,false)).2,(pos (d,true)).2,
      proper _ (pos (d,false)).1 _ (pos (d,true)).1
        (.inl ⟨.inr ⟨base,d,false,rfl,rfl⟩,kept⟩)⟩
  push Not at kept
  obtain ⟨Y,t,⟨a,b⟩|⟨a,b⟩⟩ := kept
  · exact use false Y t a b
  exact use true Y t a b

/-- Even a forest chosen inside the lows must miss all but at most one
neighbour of some high. -/
theorem exposed (m : Core G S) (big : 5 < S.card) (five : FiveAcross G S)
    (ls : L ⊆ lo G S) (trees : ∀ D, Component G L D → FourTree G D) :
    ∃ v ∈ hi G S, degIn G L v ≤ 1 := by
  classical
  by_contra! many
  obtain ⟨a,pos,diff,load⟩ := choose m big five ls trees
  obtain ⟨c,hc,hit⟩ := compress m big ls many pos diff load
  have finish : ListCol G L (residual G S L c) := by
    apply list_components
    intro D comp
    by_contra no
    have blocked : Blocked G D (residual G S L c) := by
      refine ⟨fun i _ => sdiff_subset,?_,no⟩
      intro i hi
      rw [comp.degree hi]
      exact residual_degree ls c i (comp.sub hi)
    obtain ⟨k,_,same⟩ := (trees D comp).constant _ blocked
    obtain ⟨x,xu,y,yu,l,r,ne⟩ := hit ⟨D,comp⟩
    have forced (w) (i : w ∈ U) (p : 0 < degIn G D w) : c w = k := by
      obtain ⟨v,hv,e⟩ := degIn_pos_iff.mp p
      apply same v hv _ (mem_range.mpr (hc.bound _ i))
      intro avail
      exact (mem_sdiff.mp avail).2 (mem_image_of_mem c (mem_anchors.mpr ⟨i,e.symm⟩))
    exact ne ((forced _ xu l).trans (forced _ yu r).symm)
  obtain ⟨d,bound,proper⟩ := glue (fun v h => mem_range.mpr (hc.bound v h)) hc.valid finish
  exact m.crit.bad ⟨d,fun _ h => mem_range.mp (bound _ h),proper⟩

local notation "H" => hi G S
omit [Fintype V] in
theorem high_ceiling (m : Core G S) {x} (xh : x ∈ H) : degIn G H x ≤ 3 := by
  by_contra! no
  obtain ⟨Q,sub,size⟩ := exists_subset_card_eq (show 4 ≤ (anchors G H x).card from no)
  have first (u) (h : u ∈ Q) := mem_anchors.mp (sub h)
  have out : x ∉ Q := fun h => (first _ h).2.ne rfl
  have qs : Q ⊆ S := fun _ k => (high m (first _ k).1).1
  have cl : CliqueOn G (insert x Q) := by
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|i
    · exact (first _ ((mem_insert.mp hb).resolve_left ne.symm)).2
    rcases mem_insert.mp hb with rfl|j
    · exact (first _ i).2.symm
    exact m.cluster _ _ _ (high m (first _ i).1) (high m (first _ j).1) (high m xh)
      ne (first _ i).2.symm (first _ j).2.symm
  exact m.crit.no_high_five (insert_subset (high m xh).1 qs)
    (by rw [card_insert_of_notMem out,size]) cl (mem_insert_self ..) (high m xh).2.ge

theorem missing (m : Core G S) (big : 5 < S.card) (five : FiveAcross G S) :
    ∃ D, Component G (lo G S) D ∧ ¬ FourTree G D := by
  by_contra! no
  obtain ⟨v,hv,k⟩ := exposed m big five (L := lo G S) Subset.rfl no
  have := high_ceiling m hv
  have p := part (G := G) (S := S) v
  rw [(high m hv).2] at p
  omega

end ThreeEdges.Fours
