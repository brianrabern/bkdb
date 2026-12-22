import Partition.Initiation

/-! # A353 v2 VII §1. Fixed-D rules are wide steps and preserve the declarations -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {x y : V} {p q r : Position V} {D W : Finset V}

theorem Rule.use (a : Rule G J p q D W x y) (m : Reverse.Minimum G)
    (t : Tied G p q) (w : Witness G (q.H \ D) J W) (hx : x ∈ W) : Use G p q x y := by
  have h := (t.stable m).primary.flip
  have full := w.enlarge sdiff_subset
  have high (hi : 5 ≤ degIn J W x) : High G q.H x := ⟨J,W,full,hx,_,hi⟩
  cases a with
  | high hi off choice hit =>
    have save := (high hi).saves m h
    by_cases large : Large G x
    · obtain ⟨X,c,xx⟩ := (high hi).complete m t large
      exact .large c xx (full.sub hx) save hit
    exact .ordinary ⟨full.sub hx,large,off,save⟩ hit (choice.resolve_left large)
  | omitted c xx zx zw diff miss hit =>
    have save := (full.omitted h (m.degree_le _) hx zw (c.clique xx zx diff) miss).2.2.1
    exact .large c xx (full.sub hx) save hit
  | @single i z R hi lab xr only one =>
    exact .paired (i := i) (R := R) ⟨t.filled.flip,high hi,⟨z,lab⟩,xr⟩ only one
  | @double i z u R hi lab xr pair =>
    exact .two (i := i) (z := u) (R := R) ⟨⟨t.filled.flip,high hi,⟨z,lab⟩,xr⟩,pair⟩
  | additional saves _ place hit =>
    rcases place with ⟨X,c,_,xx⟩ | ⟨small,off,_,_,o⟩
    · exact .large c xx (full.sub hx) saves hit
    exact .ordinary ⟨full.sub hx,small,off,saves⟩ hit o

theorem Initiate.wide (a : Initiate G p D q x y r) (m : Reverse.Minimum G) :
    Wide G p q x y r := by
  obtain ⟨J,W,w,hx,d,rule⟩ := a.test
  exact ⟨a.source,rule.use m a.source w hx,a.target_eq⟩

theorem Initiate.out (a : Initiate G p D q x y r) : x ∉ D := by
  obtain ⟨J,W,w,hx,_⟩ := a.test
  exact (mem_sdiff.mp (w.sub hx)).2

theorem Initiate.after (a : Initiate G p D q x y r) (m : Reverse.Minimum G) :
    Declared G r D := by
  have step := a.wide m
  have g := a.source.stable m
  have ex := step.effect m
  have yb := (mem_anchors.mp ex.hit).1
  have right := a.declared
  refine ⟨?_,right.small,?_⟩
  · intro v hv
    rw [step.right]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => a.out (e ▸ hv),right.sub hv⟩)
  intro v hv
  have off := right.off _ hv
  have ne : v ≠ y := fun e => disjoint_left.mp g.primary.disj yb (e ▸ right.sub hv)
  rw [step.book_right]
  intro i R z lab
  obtain ⟨⟨U,k⟩,old,eq⟩ := Option.map_eq_some_iff.mp lab
  have out := off _ _ _ old
  simp only at eq
  split at eq <;> cases eq <;> simp [ne,out]

theorem Rule.inside (a : Rule G J p q D W x y) (m : Reverse.Minimum G)
    (t : Tied G p q) (w : Witness G (q.H \ D) J W) (hx : x ∈ W) :
    anchors G q.H x ⊆ W ∨ Additional G J q D W x y ∧ anchors G q.H x ⊆ q.H \ D := by
  have h := (t.stable m).primary.flip
  have full := w.enlarge sdiff_subset
  have high (hi : 5 ≤ degIn J W x) : anchors G q.H x ⊆ W := by
    rw [← (full.saturated h (m.degree_le _) hx hi).2.2.1]
    exact filter_subset _ _
  cases a with
  | high hi | single hi | double hi => exact .inl (high hi)
  | omitted c xx zx zw diff miss =>
    obtain ⟨low,deg,_,_⟩ := full.omitted h (m.degree_le _) hx zw (c.clique xx zx diff) miss
    have lt : degIn J W x < degIn G W x :=
      card_lt_card ((ssubset_iff_of_subset (w.anchors_le x)).mpr
        ⟨_,mem_anchors.mpr ⟨zw,c.clique xx zx diff⟩,fun hm => miss (mem_anchors.mp hm).2⟩)
    have eq := eq_of_subset_of_card_le (filter_subset_filter (G.Adj x) full.sub)
      (show degIn G q.H x ≤ degIn G W x by omega)
    left
    rw [anchors,← eq]
    exact filter_subset _ _
  | additional _ clean _ _ test => exact .inr ⟨test,clean⟩

theorem Initiate.clean (a : Initiate G p D q x y r) (m : Reverse.Minimum G) :
    anchors G q.H x ⊆ q.H \ D := by
  obtain ⟨J,W,w,hx,d,rule⟩ := a.test
  rcases rule.inside m a.source w hx with all | ⟨_,clean⟩
  · exact all.trans w.sub
  exact clean

theorem Initiate.misses (a : Initiate G p D q x y r) (m : Reverse.Minimum G) :
    ∀ v ∈ D, ¬ G.Adj x v := by
  intro v hv edge
  exact (mem_sdiff.mp (a.clean m (mem_anchors.mpr ⟨a.declared.sub hv,edge⟩))).2 hv

end BK9.V3.Partition
