import ThreeTipsSmall
import Partition.Initiation
import NoAmbientTriangle
import DiamondLists

/-! A353 v2 VIII §5. Single contacts at eights and omitted edges. -/

namespace BK9.V3.Partition
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj] {W D X : Finset V}
  {x y z u v a b : V} {p q : Position V}

theorem High.group_large (hi : High G q.H x) (m : Reverse.Minimum G)
    (t : Tied G p q) (large : Large G x) :
    ∃ X, CompleteClass G X ∧ x ∈ X ∧ highGroup G q.B x = X ∩ q.H ∧
      anchors G q.B x = X ∩ q.B ∧ X.card = (highGroup G q.B x).card + 4 := by
  obtain ⟨X,c,xx⟩ := hi.complete m t large
  have h := (t.stable m).primary.flip
  have hg := c.group_eq m t xx hi
  have bg := c.opposite m t xx hi.mem (hi.saves m h)
  have eq : X ∩ q.H ∪ X ∩ q.B = X := by
    ext u
    simp only [mem_union,mem_inter,← and_or_left,t.filled.flip u,and_true]
  have count := card_union_of_disjoint (h.disj.mono (show X ∩ q.H ⊆ q.H from inter_subset_right)
    (show X ∩ q.B ⊆ q.B from inter_subset_right))
  rw [eq,← hg,← bg,(hi.four m h).card_eq] at count
  exact ⟨X,c,xx,hg,bg,count⟩

theorem High.four_group (hi : High G q.H x) (m : Reverse.Minimum G)
    (t : Tied G p q) (size : (highGroup G q.B x).card = 4) :
    Large G x ∧ (∀ u ∈ highGroup G q.B x, Large G u) ∧
    ∀ v ∈ q.H, v ∉ highGroup G q.B x → degIn G (highGroup G q.B x) v ≤ 1 := by
  have large : Large G x := by
    by_contra no
    have := (hi.nonlarge_group m t no).1
    omega
  obtain ⟨X,c,_,hg,_,num⟩ := hi.group_large m t large
  have eight : G.IsNClique 8 X := ⟨c.clique,by omega⟩
  rw [hg]
  refine ⟨large,fun _ hu => c.large (mem_inter.mp hu).1,?_⟩
  intro v vh out
  exact (degIn_mono inter_subset_left v).trans (m.childMinimal.degIn_eight_le_one
    X eight v (fun h => out (mem_inter.mpr ⟨h,vh⟩)))

/-- A missing edge in a large group has low ends. Every other group
member is high by the diamond test, hence this is the sole omission.
Each end may initiate for every choice on the opposite four. -/
theorem Witness.large_omission (w : Witness G (q.H \ D) J W) (m : Reverse.Minimum G)
    (t : Tied G p q) (decl : Declared G q D) (hx : x ∈ W) (high : 5 ≤ degIn J W x)
    (large : Large G x) (ha : a ∈ highGroup G q.B x) (hb : b ∈ highGroup G q.B x)
    (diff : a ≠ b) (miss : ¬ J.Adj a b) :
    a ∈ lowPart J 4 W ∧ b ∈ lowPart J 4 W ∧
    (∀ y ∈ highGroup G q.B x, y ≠ a → y ≠ b → degIn J W y = 5) ∧
    anchors G q.B a = anchors G q.B x ∧
    (∀ y ∈ anchors G q.B x, Initiate G p D q a y (q.turn a y)) := by
  have full := w.enlarge (show q.H \ D ⊆ q.H from sdiff_subset)
  have h := (t.stable m).primary.flip
  have hi : High G q.H x := ⟨J,W,full,hx,_,high⟩
  obtain ⟨X,c,xx,hg,bg,_⟩ := hi.group_large m t large
  obtain ⟨sub,_,star⟩ := full.completion_group m t hx high
  have inside : highGroup G q.B x ⊆ X := by rw [hg];exact inter_subset_left
  have edge := c.clique (inside ha) (inside hb) diff
  obtain ⟨la,_,save,_⟩ := full.omitted h (m.degree_le _) (sub ha) (sub hb) edge miss
  have lb := (full.omitted h (m.degree_le _) (sub hb) (sub ha) edge.symm (fun e => miss e.symm)).1
  have eq := (c.opposite m t (inside ha) (full.sub (sub ha)) save).trans bg.symm
  refine ⟨mem_filter.mpr ⟨sub ha,la⟩,mem_filter.mpr ⟨sub hb,lb⟩,?_,eq,?_⟩
  · intro y hy ya yb
    have cap (v) (hv : v ∈ W) := full.upper h (m.degree_le v) hv
    have max (v) (hv : v ∈ W) : degIn J W v ≤ 5 :=
      (card_le_card (full.anchors_le _)).trans (cap v hv)
    have := max y (sub hy)
    by_contra ne
    have ly := w.critical.min_degree (sub hy)
    have yx : y ≠ x := fun e => ne (e.symm ▸ le_antisymm (max x hx) high)
    have xa : x ≠ a := fun e => by subst a;omega
    have xb : x ≠ b := fun e => by subst b;omega
    have ay : J.Adj a y := by
      by_contra no
      exact w.critical.two_omissions w.edges cap (sub ha) (sub hb) (sub hy) yb.symm edge
        (c.clique (inside ha) (inside hy) ya.symm) miss no
    have by' : J.Adj b y := by
      by_contra no
      exact w.critical.two_omissions w.edges cap (sub hb) (sub ha) (sub hy) ya.symm edge.symm
        (c.clique (inside hb) (inside hy) yb.symm) (fun e => miss e.symm) no
    exact miss (w.critical.no_diamond (sub hy) hx (sub ha) (sub hb) (by omega)
      (max x hx) la lb (star _ hy yx.symm).symm ay.symm (star _ ha xa)
      by'.symm (star _ hb xb) diff)
  intro y hit
  exact ⟨t,decl,⟨J,W,w,sub ha,_,.omitted c (inside ha) (inside hb) (sub hb) diff miss
    (eq.symm ▸ hit)⟩,rfl⟩

end BK9.V3.Partition
