import NineOnly
import ThreeTipsGroups
import DirectParent

/-! # Two opposite fours at a terminal triangle -/

namespace ThreeEdges.Support.Policy
open Finset SimpleGraph BK9 BK9.V3.Partition
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Policy V} {r s : Sides V} {b : V}
    {x y w z : V} {R Q D E : Finset V}
open BK9.V3
variable {J : SimpleGraph V} [DecidableRel J.Adj] {W X Y C T : Finset V}
    {K : Holds V} {u v : V}

variable {A B L U : Finset V} {a c : V} {F : SimpleGraph V} [DecidableRel F.Adj]

open LowTriangle

/-- A vertex with three contacts and four misses rules out both kinds of large class. -/
theorem small_corner (m : Reverse.Minimum G) (tri : G.IsNClique 3 T)
    (four : G.IsNClique 4 Q) (dis : Disjoint (insert x T) Q)
    (five : G.IsNClique 5 (insert w (insert x T))) (cx : Completes G Q x)
    (yt : Completes G T y) (yx : y ≠ x) (yq : y ∉ Q) (miss : ∀ v ∈ Q, ¬ G.Adj y v) :
    ¬ Large G x := by
  intro big
  let S := insert x T ∪ Q
  have eight : S.card = 8 := by
    have n : x ∉ T := fun h => by
      have le := card_insert_le w (insert x T)
      rw [five.card_eq,insert_eq_of_mem h,tri.card_eq] at le
      omega
    rw [card_union_of_disjoint dis,card_insert_of_notMem n,tri.card_eq,four.card_eq]
  have inside {X} (p : BK9.F.Parts.Piece G X) (hx : x ∈ X) : S = X := by
    have l := large_five_inside m p big five (mem_insert_of_mem (mem_insert_self ..)) hx
    have r := large_five_inside m p big (four.insert cx) (mem_insert_self ..) hx
    exact eq_of_subset_of_card_le (union_subset ((subset_insert ..).trans l)
      ((subset_insert ..).trans r)) ((p.size m).trans eight.ge)
  have out : y ∉ S := by simp [S,yx,yt.outside,yq]
  have inc : T ⊆ S := (subset_insert ..).trans subset_union_left
  have low : 3 ≤ degIn G S y := tri.card_eq.ge.trans (le_degIn_of_subset inc yt)
  rcases big.classify m with ⟨X,c,hx⟩ | ⟨F,a,b,d,hx⟩
  · have eq := inside c.piece hx
    have k : G.IsNClique 8 S := ⟨by rw [eq]; exact c.clique,eight⟩
    have := m.childMinimal.degIn_eight_le_one S k y out
    omega
  have eq := inside (d.piece m) hx
  have hit {R : Finset V} (rs : R ⊆ S) (large : 2 < R.card) : ∃ t ∈ R, t ∈ F := by
    obtain ⟨t,tr,no⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (show ({a,b} : Finset V).card ≤ 2 from card_le_two) large)
    exact ⟨t,tr,(mem_union.mp (eq.le (rs tr))).resolve_right no⟩
  obtain ⟨t,ht,tf⟩ := hit inc (by rw [tri.card_eq]; decide)
  obtain ⟨v,hv,vf⟩ := hit (R := Q) subset_union_right (by rw [four.card_eq]; decide)
  have le := d.partial_contacts m.childMinimal (mem_sdiff.mpr ⟨mem_univ y,by rwa [← eq]⟩)
    tf vf (yt _ ht).symm (fun e => miss _ hv e.symm)
  rw [← eq] at le
  omega

/-- A proposed extension gives two disjoint fours. The opposite tip
sees the triangle and misses the entire opposite four. -/
structure Corner (G J : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (X Y W T : Finset V) (x y w : V) : Prop where
  min : Reverse.Minimum G
  primary : Primary G X Y
  filled : Filled X Y
  full : Witness G X J W
  term : LowTriangle J W T x y
  high : HighAt J W x
  yout : y ∉ Y
  rows : insert x T ⊆ X
  paired : Paired G (insert x T) (anchors G Y x) x w
  miss : ∀ v ∈ anchors G Y x, ¬ G.Adj y v
  clean : ∀ v ∈ rest W T x y, ∀ u ∈ T, ¬ G.Adj u v

namespace Corner
variable (h : Corner G J X Y W T x y w)
include h

theorem nontransfer (ht : a ∈ T) : ¬ Completes G (anchors G Y x) a := by
  intro ca
  have k : Double G (insert x T) (anchors G Y x) x w a :=
    ⟨h.paired,ca,(h.term.first _ ht).ne.symm⟩
  have yn : y ≠ w := fun e => h.yout (e.symm ▸ (mem_anchors.mp h.paired.wp).1)
  have out : y ∉ insert w (insert x T) := by simp [h.term.ne.symm,h.term.y_out,yn]
  have cap := (k.triangle h.min (mem_insert_of_mem ht)).no_three h.min
    (t := x) (mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self ..),
      mem_insert_of_mem (mem_insert_self ..)⟩) out
  have le := le_degIn_of_subset (G := G) (v := y)
    (show T ⊆ (insert w (insert x T)).erase x from fun _ i =>
      mem_erase.mpr ⟨(h.term.first _ i).ne.symm,mem_insert_of_mem (mem_insert_of_mem i)⟩)
    (fun _ i => h.full.edges (h.term.second _ i))
  rw [h.term.size] at le
  omega

theorem saturation : anchors J W x = anchors G X x :=
  (h.full.saturated h.primary (h.min.degree_le _) h.high.1 h.high.2.ge).2.2.1

theorem agrees (hv : v ∈ X) (e : G.Adj x v) : v ∈ W ∧ J.Adj x v := by
  apply mem_anchors.mp
  rw [h.saturation]
  exact mem_anchors.mpr ⟨hv,e⟩

-- Adapt the local frame construction of FramesCentre and FramesPosition.
-- No marked positions, ties or global descent are required here.
open Direct
variable {i : V}
theorem opposite (hu : u ∈ completions G (insert x T)) :
    u ∈ anchors G Y x ∧ degIn G (Y \ anchors G Y x) u = 0 :=
  h.full.protected_exit h.primary h.filled h.min h.high.1
    h.high.2.ge h.rows h.paired.left h.paired.xr (mem_completions.mp hu)

theorem b_four : completions G (insert x T) ⊆ anchors G Y x :=
  fun _ h' => (h.opposite h').1

theorem outside_label : x ∉ completions G (insert x T) := fun e =>
  (mem_completions.mp e).outside h.paired.xr

theorem number : 1 ≤ (completions G (insert x T)).card ∧
    (completions G (insert x T)).card ≤ 2 := by
  have wm := mem_completions.mpr h.paired.wr
  refine ⟨card_pos.mpr ⟨w,wm⟩,?_⟩
  by_cases one : ∀ u ∈ completions G (insert x T), u = w
  · have e := card_le_card (show completions G (insert x T) ⊆ {w} from
      fun _ h' => mem_singleton.mpr (one _ h'))
    simp at e
    omega
  push Not at one
  obtain ⟨u,hu,ne⟩ := one
  have d : Double G (anchors G Y x) (insert x T) w x u :=
    ⟨h.paired.flip h.min,mem_completions.mp hu,ne⟩
  refine le_trans ?_ (card_pair ne.symm).le
  apply card_le_card
  intro v hv
  rw [mem_insert,mem_singleton]
  exact d.exact_right h.min (mem_completions.mp hv)

theorem off : Disjoint T (anchors G Y x) :=
  h.paired.sep.mono_left (subset_insert ..)

theorem center_full (hu : u ∈ insert x (completions G (insert x T)))
    (ha : a ∈ T ∪ (anchors G Y x \ completions G (insert x T))) : G.Adj u a := by
  rcases mem_insert.mp hu with rfl | c <;> rcases mem_union.mp ha with l | r
  · exact h.full.edges (h.term.first _ l)
  · exact (mem_anchors.mp (mem_sdiff.mp r).1).2
  · exact mem_completions.mp c _ (mem_insert_of_mem l)
  exact h.paired.right.isClique (h.b_four c) (mem_sdiff.mp r).1
    (fun eq => (mem_sdiff.mp r).2 (eq ▸ c))

theorem b_neighbour (hu : u ∈ insert x (completions G (insert x T))) (hb : b ∈ Y)
    (e : G.Adj u b) : b ∈ anchors G Y x := by
  rcases mem_insert.mp hu with rfl | c
  · exact mem_anchors.mpr ⟨hb,e⟩
  by_contra miss
  exact (Nat.ne_of_gt (degIn_pos_iff.mpr ⟨b,mem_sdiff.mpr ⟨hb,miss⟩,e⟩))
    (h.opposite c).2

theorem center_cover (hu : u ∈ insert x (completions G (insert x T))) (e : G.Adj u a)
    (out : a ∉ insert x (completions G (insert x T))) :
    a ∈ T ∪ (anchors G Y x \ completions G (insert x T)) ∨
      a ∈ anchors G (X \ insert x T) u := by
  by_cases aa : a ∈ T
  · exact .inl (mem_union_left _ aa)
  rcases (h.filled a).symm with hb | ha
  · exact .inl (mem_union_right _ (mem_sdiff.mpr ⟨h.b_neighbour hu hb e,
      fun ac => out (mem_insert_of_mem ac)⟩))
  exact .inr (mem_anchors.mpr ⟨mem_sdiff.mpr ⟨ha,fun k =>
    out (mem_insert.mpr (.inl ((mem_insert.mp k).resolve_right aa)))⟩,e⟩)

theorem card_pair_ext (hu : u ∈ insert x (completions G (insert x T))) :
    (anchors G (X \ insert x T) u).card = 2 := by
  have sub : T ⊆ X.erase x := fun v hv =>
    mem_erase.mpr ⟨(h.term.first _ hv).ne.symm,h.rows (mem_insert_of_mem hv)⟩
  have five : degIn G (X.erase x) u = 5 := by
    rcases mem_insert.mp hu with rfl | c
    · have eq : anchors G (X.erase u) u = anchors G X u := by
        ext v
        rw [mem_anchors,mem_anchors,mem_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
      rw [degIn,eq,← h.saturation]
      exact h.high.2
    have label : Recorded G X (insert x T) w :=
      ⟨h.rows,h.paired.left,h.paired.wr,(h.paired.flip h.min).small⟩
    exact (h.full.protected_swap h.primary h.filled h.min h.high.1 h.high.2.ge label
      h.paired.xr (mem_completions.mp c)).contacts
  have eq : anchors G T u = T := eq_of_subset_of_card_le (filter_subset ..) (card_le_card
    (show T ⊆ anchors G T u from fun _ h' => mem_anchors.mpr
      ⟨h',h.center_full hu (mem_union_left _ h')⟩))
  have le := degIn_union (G := G) (disjoint_sdiff (s := T) (t := X.erase x)) u
  have same : X.erase x \ T = X \ insert x T := by
    ext z
    simp only [mem_sdiff,mem_erase,mem_insert];tauto
  rw [union_sdiff_of_subset sub,five,same,degIn,eq,h.term.size] at le
  change degIn G (X \ insert x T) u = 2
  omega

theorem away_mate (hu : u ∈ insert x (completions G (insert x T))) : ¬ G.Adj u y := by
  rcases mem_insert.mp hu with rfl | c
  · exact fun e => h.term.missing (h.agrees (h.full.sub h.term.hy) e).2
  exact fun e => h.miss _ (h.b_four c) e.symm

theorem centre : Direct.Centre G (insert x (completions G (insert x T)))
    (T ∪ (anchors G Y x \ completions G (insert x T))) (anchors G (X \ insert x T)) := by
  refine ⟨?_,?_,fun _ i => (h.card_pair_ext i).le,fun _ hu _ => h.center_cover hu,
    fun _ hu _ => h.center_full hu⟩
  · rw [card_insert_of_notMem h.outside_label];exact Nat.succ_le_succ h.number.1
  rw [card_union_of_disjoint (h.off.mono_right sdiff_subset),card_insert_of_notMem h.outside_label,
    h.term.size]
  have := card_sdiff_add_card_eq_card h.b_four
  rw [h.paired.right.card_eq] at this
  omega

theorem cross_left (ha : a ∈ T) : ∃ b ∈ anchors G Y x \ completions G (insert x T),
    ¬ G.Adj a b := by
  by_contra! all
  apply h.nontransfer ha
  intro b hb
  by_cases c : b ∈ completions G (insert x T)
  · exact (mem_completions.mp c _ (mem_insert_of_mem ha)).symm
  exact all _ (mem_sdiff.mpr ⟨hb,c⟩)

theorem cross_right (hb : b ∈ anchors G Y x \ completions G (insert x T)) :
    ∃ a ∈ T, ¬ G.Adj a b := by
  by_contra! all
  obtain ⟨k,out⟩ := mem_sdiff.mp hb
  apply out
  apply mem_completions.mpr
  intro z hz
  rcases mem_insert.mp hz with rfl | l
  · exact (mem_anchors.mp k).2.symm
  exact (all _ l).symm

theorem block_eq : insert y (insert x (completions G (insert x T)) ∪
    (T ∪ (anchors G Y x \ completions G (insert x T)))) =
    insert x (insert y T) ∪ anchors G Y x := by
  rw [insert_union,← union_assoc,union_comm (completions ..),union_assoc,
    union_sdiff_of_subset h.b_four,insert_union,insert_union,insert_comm]

theorem avoids (ha : a ∈ X) (out : a ∉ insert x (insert y T)) :
    a ∉ insert x (insert y T) ∪ anchors G Y x := by
  intro k
  exact disjoint_right.mp h.primary.disj.symm ha
    (mem_anchors.mp ((mem_union.mp k).resolve_left out)).1

theorem edge_out (hu : u ∈ insert x (completions G (insert x T)))
    (ha : a ∈ anchors G (X \ insert x T) u) :
    G.Adj u a ∧ a ∉ insert x (insert y T) ∪ anchors G Y x := by
  obtain ⟨k,e⟩ := mem_anchors.mp ha
  obtain ⟨own,off⟩ := mem_sdiff.mp k
  refine ⟨e,h.avoids own ?_⟩
  have ne : a ≠ y := by rintro rfl;exact h.away_mate hu e
  simp only [mem_insert] at off ⊢
  tauto

theorem exterior : anchors G (X \ insert x T) x = anchors J (LowTriangle.rest W T x y) x := by
  ext a
  rw [mem_anchors,mem_anchors]
  constructor
  · rintro ⟨k,e⟩
    obtain ⟨own,off⟩ := mem_sdiff.mp k
    obtain ⟨aw,adj⟩ := h.agrees own e
    have ne : a ≠ y := by rintro rfl;exact h.term.missing adj
    refine ⟨mem_sdiff.mpr ⟨aw,?_⟩,adj⟩
    simp only [mem_insert] at off ⊢
    tauto
  rintro ⟨k,e⟩
  obtain ⟨aw,off⟩ := mem_sdiff.mp k
  refine ⟨mem_sdiff.mpr ⟨h.full.sub aw,?_⟩,h.full.edges e⟩
  simp only [mem_insert] at off ⊢
  tauto

omit h in
noncomputable def frame (s : Corner G J X Y W T x y w) : Direct.Frame G T x y where
  T := insert x (completions G (insert x T))
  B := anchors G Y x \ completions G (insert x T)
  w := w
  E := anchors G (X \ insert x T)
  centre := s.centre
  upper := by rw [card_insert_of_notMem s.outside_label];exact Nat.succ_le_succ s.number.2
  triangle := ⟨fun _ ha _ hb ne => s.full.edges (s.term.clique _ ha _ hb ne),s.term.size⟩
  five := by
    rw [insert_union,union_sdiff_of_subset s.b_four]
    exact s.paired.right.insert s.paired.xp
  separate := s.off.mono_right sdiff_subset
  tip := mem_insert_self ..
  other := mem_insert_of_mem (mem_completions.mpr s.paired.wr)
  ne := (mem_anchors.mp s.paired.wp).2.ne
  yout := by
    have miss : y ∉ insert x T ∪ anchors G Y x := by
      rw [mem_union,mem_insert]
      exact fun k => k.elim (fun e => e.elim s.term.ne.symm s.term.y_out)
        (fun i => s.away_mate (mem_insert_self ..) (mem_anchors.mp i).2)
    rw [insert_union,← union_assoc,union_comm (completions ..),union_assoc,
      union_sdiff_of_subset s.b_four]
    rwa [insert_union] at miss
  touch := fun _ ha => s.full.edges (s.term.second _ ha)
  ext := by rw [s.block_eq];exact fun _ hu _ => s.edge_out hu
  pair := fun _ hu => s.card_pair_ext hu
  cross := fun _ hb => s.cross_right hb

theorem block : h.frame.block = insert x (insert y T) ∪ anchors G Y x := h.block_eq

theorem positioned : Direct.Positioned J W h.frame := by
  refine ⟨?_,h.exterior,fun _ i _ j => h.clean _ i _ j,
    fun _ i => h.cross_left i⟩
  intro v hv
  rw [Direct.Frame.base,h.block]
  exact mem_sdiff.mpr ⟨mem_univ _,h.avoids (h.full.sub (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2⟩


theorem impossible (nine : W.card = 9) : False :=
  h.positioned.nine h.min h.full.edges h.term h.full.critical nine

end Corner
end ThreeEdges.Support.Policy
