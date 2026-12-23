import Six.Cycle

/-! # Localizing the two cycles and selecting independent highs -/
open Finset
open BK9.K6Free (colOn_union_add)
namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {J R S X : Finset V} {x y : V}

def Selected (G : SimpleGraph V) [DecidableRel G.Adj] (J X : Finset V) : Prop :=
  (∀ x ∈ X, High G J x) ∧ ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y

def Maximum (G : SimpleGraph V) [DecidableRel G.Adj] (J R X : Finset V) : Prop :=
  Opt G J R ∧ Selected G J X ∧
  ∀ A B Y, Opt G A B → Selected G A Y → Y.card ≤ X.card

theorem exists_maximum (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ J R X, Maximum G J R X := by
  classical
  obtain ⟨U,W,o,_⟩ := exists_best G
  obtain ⟨X,h,k⟩ := exists_max_image
    (univ.filter fun X : Finset V => ∃ A B, Opt G A B ∧ Selected G A X) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,U,W,o,by simp [Selected]⟩⟩
  obtain ⟨A,B,u,v⟩ := (mem_filter.mp h).2
  exact ⟨A,B,X,u,v,fun I K Y i j => k Y (mem_filter.mpr ⟨mem_univ _,I,K,i,j⟩)⟩

/- Any independent set of highs in a subset consumes at least as many
selected vertices in that same subset. -/
variable (d : ∀ v, G.degree v ≤ 6)
include d

theorem lift_high (o : Opt G J R) (s : S ⊆ J) (h : High G S x) :
    High G J x ∧ anchors G J x = anchors G S x := by
  have eq : anchors G S x = anchors G J x := eq_of_subset_of_card_le
    (filter_subset_filter _ s) ((max_four d o (s h.1)).trans h.2.ge)
  exact ⟨⟨s h.1,by rw [degIn,← eq]; exact h.2⟩,eq.symm⟩

theorem local_bound (m : Maximum G J R X) (s : S ⊆ J) {Y : Finset V}
    (h : Selected G S Y) : Y.card ≤ (X ∩ S).card := by
  have far : ∀ a ∈ Y, ∀ b ∈ X \ S, ¬ G.Adj a b := by
    intro a ha b hb e
    obtain ⟨i,n⟩ := mem_sdiff.mp hb
    have l : b ∈ anchors G J a := mem_anchors.mpr ⟨(m.2.1.1 b i).1,e⟩
    rw [(lift_high d m.1 s (h.1 a ha)).2] at l
    exact n (mem_anchors.mp l).1
  have good : Selected G J (Y ∪ (X \ S)) := by
    constructor
    · intro a ha
      rcases mem_union.mp ha with i|i
      · exact (lift_high d m.1 s (h.1 a i)).1
      exact m.2.1.1 a (mem_sdiff.mp i).1
    intro a ha b hb e
    rcases mem_union.mp ha with i|i <;> rcases mem_union.mp hb with j|j
    · exact h.2 a i b j e
    · exact far a i b j e
    · exact far b j a i e.symm
    exact m.2.1.2 a (mem_sdiff.mp i).1 b (mem_sdiff.mp j).1 e
  have dis : Disjoint Y (X \ S) :=
    disjoint_left.mpr fun a ha j => (mem_sdiff.mp j).2 (h.1 a ha).1
  have l := m.2.2 J R _ m.1 good
  rw [card_union_of_disjoint dis] at l
  have := card_sdiff_add_card_inter X S
  omega

theorem subcubic (m : Maximum G J R X) (v : V) (hv : v ∈ J \ X) :
    degIn G (J \ X) v ≤ 3 := by
  by_contra! b
  have a := (degIn_mono (G := G) (sdiff_subset (s := J) (t := X)) v).trans
    (max_four d m.1 (mem_sdiff.mp hv).1)
  have h : Selected G (J \ X) {v} := by
    have z : High G (J \ X) v := ⟨hv,by omega⟩
    simp [Selected,z]
  have l := local_bound d m sdiff_subset h
  simp at l

omit d [Fintype V] in
theorem pair {A : Finset V} (u : High G A x) (v : High G A y) (n : ¬ G.Adj x y) :
    Selected G A {x,y} := by
  have n' : ¬ G.Adj y x := fun e => n e.symm
  simp [Selected,u,v,n,n']

theorem two_selected (free : G.CliqueFree 3) (m : Maximum G J R X)
    (s : S ⊆ J) (c : Crit G 3 S) : 2 ≤ (X ∩ S).card := by
  obtain ⟨x,y,h,k,n,b,_⟩ := near_highs c
    (fun v hv => (degIn_mono s v).trans (max_four d m.1 (s hv))) free
  have l := local_bound d m s (pair h k b)
  rw [card_pair n] at l
  exact l

theorem one_group (free : G.CliqueFree 3) (m : Maximum G J R X)
    (s : S ⊆ J) (small : (X ∩ S).card ≤ 1) : ColOn G S 3 := by
  by_contra bad
  obtain ⟨T,t,c⟩ := exists_crit _ bad
  have l := (two_selected d free m (t.trans s) c).trans
    (card_le_card (inter_subset_inter (Subset.refl X) t))
  omega

theorem private_bound (free : G.CliqueFree 3) (m : Maximum G J R X) (hx : x ∈ X) :
    ((anchors G (J \ X) x).filter (fun v => degIn G (J \ X) v = 3)).card ≤ 1 := by
  by_contra! l
  obtain ⟨a,i,b,j,n⟩ := one_lt_card.mp l
  let S := insert x (J \ X)
  have sub : S ⊆ J := insert_subset (m.2.1.1 x hx).1 sdiff_subset
  have h : ∀ u ∈ anchors G (J \ X) x, degIn G (J \ X) u = 3 → High G S u := by
    intro u hu k
    obtain ⟨v,e⟩ := mem_anchors.mp hu
    refine ⟨mem_insert_of_mem v,?_⟩
    unfold S
    rw [K6Free.degIn_insert_of_notMem (fun z => (mem_sdiff.mp z).2 hx),k]
    simp [e.symm]
  obtain ⟨a1,a2⟩ := mem_filter.mp i
  obtain ⟨b1,b2⟩ := mem_filter.mp j
  have miss := no_common free (mem_anchors.mp b1).2 (mem_anchors.mp a1).2.symm
  have t := local_bound d m sub (pair (h a a1 a2) (h b b1 b2) miss)
  have u : X ∩ S ⊆ {x} := by
    intro p hp
    obtain ⟨i',j'⟩ := mem_inter.mp hp
    exact mem_singleton.mpr ((mem_insert.mp j').resolve_right fun r => (mem_sdiff.mp r).2 i')
  have v := t.trans (card_le_card u)
  rw [card_pair n,card_singleton] at v
  omega

/-- Two anticomplete induced odd cycles on vertices of degree six, within
distance three. Their roots lie in the same arbitrary critical subset. -/
theorem local_cycles (free : G.CliqueFree 3) (o : Opt G J R)
    (s : S ⊆ J) (c : Crit G 3 S) :
    ∃ x y C D, High G S x ∧ High G S y ∧ Near G S x y ∧
      Ring G J R x C ∧ Ring G J R y D ∧
      Disjoint C D ∧ ∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b := by
  obtain ⟨x,y,h,k,n,b,r⟩ := near_highs c
    (fun v hv => (degIn_mono s v).trans (max_four d o (s hv))) free
  have u := (lift_high d o s h).1
  have v := (lift_high d o s k).1
  obtain ⟨C,l⟩ := ring d free o u
  obtain ⟨D,j⟩ := ring d free o v
  exact ⟨x,y,C,D,h,k,r,l,j,apart d o u v n b l j⟩

end BK9.Six

namespace BK9.Six
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two induced odd cycles among the degree-six vertices with no edges
between them, joined by a path of length two or three. -/
def CloseCycles (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ C D : Finset V, OddCycleOn G C ∧ OddCycleOn G D ∧ 5 ≤ C.card ∧ 5 ≤ D.card ∧
    (∀ v ∈ C ∪ D, G.degree v = 6) ∧ Disjoint C D ∧
    (∀ a ∈ C, ∀ b ∈ D, ¬ G.Adj a b) ∧
    ∃ x ∈ C, ∃ y ∈ D, Near G (univ \ (C ∪ D)) x y

theorem close_cycles (d : ∀ v, G.degree v ≤ 6) (free : G.CliqueFree 3)
    (bad : ¬ G.Colorable 5) : CloseCycles G := by
  obtain ⟨J,R,o,_⟩ := exists_best G
  have no : ¬ ColOn G J 3 := by
    intro a
    apply bad
    rw [← colOn_univ_iff,← o.1.2.1]
    exact colOn_union_add a o.1.2.2
  obtain ⟨S,s,c⟩ := exists_crit J no
  obtain ⟨x,y,C,D,h,k,⟨a,i,b,j,u,v,r⟩,l,t,dis,anti⟩ := local_cycles d free o s c
  refine ⟨C,D,l.odd,t.odd,l.large,t.large,?_,dis,anti,x,l.root,y,t.root,a,?_,b,?_,u,v,r⟩
  · intro p hp
    exact (mem_union.mp hp).elim (l.sat p) (t.sat p)
  · refine mem_sdiff.mpr ⟨mem_univ _,fun m => ?_⟩
    rcases mem_union.mp m with z|z
    · exact disjoint_left.mp o.1.1 (s i) ((mem_insert.mp (l.sub z)).resolve_left u.ne)
    exact anti x l.root a z u.symm
  · refine mem_sdiff.mpr ⟨mem_univ _,fun m => ?_⟩
    rcases mem_union.mp m with z|z
    · exact anti b z y t.root v
    exact disjoint_left.mp o.1.1 (s j) ((mem_insert.mp (t.sub z)).resolve_left v.ne)

theorem five_of_no_close_cycles (d : ∀ v, G.degree v ≤ 6) (free : G.CliqueFree 3)
    (no : ¬ CloseCycles G) : G.Colorable 5 :=
  by_contra fun bad => no (close_cycles d free bad)

end BK9.Six
