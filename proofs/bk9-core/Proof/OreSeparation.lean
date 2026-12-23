import OreComposition
import AlignColour

/-!
# Separating colours after removing an Ore edge

For the add-one-edge argument, a minimal pair forced equal already implies
all pairs can be separated on proper subsets. This hereditary hypothesis
passes directly through the edge child of an Ore composition.
-/

namespace BK9.V3
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V]
variable {G H F K : SimpleGraph V} {S T D A B : Finset V}
variable {x y u v w : V} {c d : V → ℕ}

namespace OreJoin
variable (j : OreJoin G S F A K B x y)
include j

theorem edge_colours (bad : ¬ ColOn F A 4) (h : FourOn G A c) : c x = c y := by
  by_contra ne
  apply bad
  refine ⟨c, h.bound, fun u hu v hv a => ?_⟩
  rcases (j.edge_child u hu v hv).mp a with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.valid u hu v hv e
  · exact ne
  · exact fun eq => ne eq.symm

theorem split_colours (bad : ¬ ColOn K (insert x B) 4) (h : FourOn G T c)
    (hx : x ∈ T) (hy : y ∈ T) (sub : B ⊆ T) : c x ≠ c y := by
  intro eq
  apply bad
  have inc : insert x B ⊆ T := insert_subset hx sub
  have cross (u) (hu : u ∈ B) (a : K.Adj x u) : c x ≠ c u := by
    rcases (j.split u hu).mp a with e | e
    · exact h.valid x hx u (sub hu) e
    · rw [eq]
      exact h.valid y hy u (sub hu) e
  refine ⟨c, fun _ h' => h.bound _ (inc h'), fun u hu v hv a => ?_⟩
  rcases mem_insert.mp hu with rfl | ub
  · exact cross v ((mem_insert.mp hv).resolve_left a.ne.symm) a
  rcases mem_insert.mp hv with rfl | hv
  · exact (cross u ub a.symm).symm
  · exact h.valid u (sub ub) v (sub hv) ((j.interior u ub v hv).mp a)

end OreJoin

theorem FiveOreOn.not_colourable (h : FiveOreOn G S) : ¬ ColOn G S 4 := by
  induction h with
  | @five G S size cl =>
    rintro ⟨c, bound, ok⟩
    have inj : Set.InjOn c S := by
      intro u hu v hv eq
      by_contra ne
      exact ok u hu v hv (cl u hu v hv ne) eq
    have sub : S.image c ⊆ range 4 :=
      image_subset_iff.mpr fun v hv => mem_range.mpr (bound v hv)
    have := card_le_card sub
    rw [card_image_of_injOn inj, size, card_range] at this
    omega
  | @join G S F A K B x y j _ _ f k =>
    rintro ⟨c, bound, ok⟩
    have h : FourOn G S c := ⟨bound, ok⟩
    have a : A ⊆ S := j.support.symm ▸ subset_union_left
    have b : B ⊆ S := j.support.symm ▸ subset_union_right
    exact j.split_colours k h (a j.hx) (a j.hy) b
      (j.edge_colours f (h.restrict a (fun _ _ _ _ e => e)))

/-- Every distinct pair separates in a four-colouring of every proper part. -/
def ProperSeparation (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ D ⊂ S, ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ∃ c, FourOn H D c ∧ c a ≠ c b

/-- The graph H differs from G on S only by deleting the edge uv. -/
structure OneMissing (H G : SimpleGraph V) (S : Finset V) (u v : V) : Prop where
  hu : u ∈ S
  hv : v ∈ S
  ne : u ≠ v
  missing : ¬ H.Adj u v
  adj : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b ↔ H.Adj a b ∨ s(a,b) = s(u,v)

namespace OneMissing

variable (h : OneMissing H G S u v) (j : OreJoin G S F A K B x y)
include h

omit [DecidableEq V] in
theorem back {a b : V} (ha : a ∈ S) (hb : b ∈ S) (e : H.Adj a b) : G.Adj a b :=
  (h.adj _ ha _ hb).mpr (.inl e)

omit [DecidableEq V] in
theorem old {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (ne : s(a,b) ≠ s(u,v)) (e : G.Adj a b) : H.Adj a b :=
  ((h.adj _ ha _ hb).mp e).resolve_right ne

include j

theorem edge_side (ore : FiveOreOn F A) (sep : ProperSeparation H S) : u ∈ A ∧ v ∈ A := by
  have sub : A ⊆ S := j.support.symm ▸ subset_union_left
  obtain ⟨w, hw, _⟩ := j.first
  have ss : A ⊂ S := (ssubset_iff_of_subset sub).mpr
    ⟨w, j.support.symm ▸ mem_union_right _ hw, fun a => Finset.disjoint_left.mp j.disjoint a hw⟩
  obtain ⟨d, hd, diff⟩ := sep A ss x j.hx y j.hy j.ne
  by_contra no
  apply diff
  apply j.edge_colours ore.not_colourable
  refine hd.restrict (Subset.rfl) ?_
  intro a ha b hb e
  apply h.old (sub ha) (sub hb) _ e
  intro eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact no ⟨ha,hb⟩
  · exact no ⟨hb,ha⟩

private theorem edge_restore (hu : u ∈ A) (hv : v ∈ A) :
    OneMissing (F.deleteEdges {s(u,v)}) F A u v ∧
    ∀ a ∈ A, ∀ b ∈ A, (F.deleteEdges {s(u,v)}).Adj a b ↔
      H.Adj a b ∨ s(a,b) = s(x,y) := by
  have sub : A ⊆ S := j.support.symm ▸ subset_union_left
  have given : G.Adj u v := (h.adj _ h.hu _ h.hv).mpr (.inr rfl)
  have diff : s(x,y) ≠ s(u,v) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact j.missing given
    · exact j.missing given.symm
  have restored : F.Adj u v := (j.edge_child u hu v hv).mpr (.inl given)
  constructor
  · refine ⟨hu, hv, h.ne, by simp, ?_⟩
    intro a ha b hb
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    by_cases eq : s(a,b) = s(u,v)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact iff_of_true restored (.inr eq)
      · exact iff_of_true restored.symm (.inr eq)
    · tauto
  · intro a ha b hb
    rw [deleteEdges_adj, Set.mem_singleton_iff, j.edge_child _ ha _ hb,
      h.adj _ (sub ha) _ (sub hb), ← Sym2.eq_iff]
    have nh : H.Adj a b → s(a,b) ≠ s(u,v) := by
      intro edge eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h.missing edge
      · exact h.missing edge.symm
    grind

/- The side representing the split vertex, with its two copies included. -/
omit h j in
def shore (B : Finset V) (x y : V) := insert x (insert y B)

omit h in
private theorem shore_sub : shore B x y ⊆ S := by
  rw [j.support]
  exact insert_subset (mem_union_left _ j.hx)
    (insert_subset (mem_union_left _ j.hy) subset_union_right)

omit h in
private theorem shore_proper (ore : FiveOreOn F A) : shore B x y ⊂ S := by
  have ha := ore.order.1
  have sz := card_insert_le y B
  have sz' := card_insert_le x (insert y B)
  have lt : (shore B x y).card < S.card := by
    rw [j.support, card_union_of_disjoint j.disjoint]
    unfold shore
    omega
  exact ssubset_of_subset_of_ne (shore_sub j) (fun eq => lt.ne (congrArg card eq))

private theorem endpoints_differ (hu : u ∈ A) (hv : v ∈ A)
    (ore : FiveOreOn K (insert x B)) (hc : FourOn H T c) (sub : shore B x y ⊆ T) :
    c x ≠ c y := by
  have inside (a) (ha : a ∈ shore B x y) (ha' : a ∈ A) : a = x ∨ a = y := by
    rcases mem_insert.mp ha with e | h'
    · exact .inl e
    · exact .inr ((mem_insert.mp h').resolve_right (Finset.disjoint_left.mp j.disjoint ha'))
  have uv : G.Adj u v := (h.adj _ h.hu _ h.hv).mpr (.inr rfl)
  have impossible (hu' : u ∈ shore B x y) (hv' : v ∈ shore B x y) : False := by
    rcases inside u hu' hu with a | a <;> rcases inside v hv' hv with b | b <;>
      rw [a,b] at uv
    · exact uv.ne rfl
    · exact j.missing uv
    · exact j.missing uv.symm
    · exact uv.ne rfl
  refine j.split_colours ore.not_colourable (T := shore B x y) (hc.restrict sub ?_)
    (by simp [shore]) (by simp [shore]) (fun _ h => mem_insert_of_mem (mem_insert_of_mem h))
  intro a ha b hb e
  apply h.old (shore_sub j ha) (shore_sub j hb) _ e
  intro eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact impossible ha hb
  · exact impossible hb ha

private theorem inherited (hu : u ∈ A) (hv : v ∈ A)
    (s : FiveOreOn K (insert x B)) (sep : ProperSeparation H S) :
    ProperSeparation (F.deleteEdges {s(u,v)}) A := by
  intro D ds a ha b hb ne
  have strict : D ∪ B ⊂ S := by
    rw [j.support]
    apply ssubset_of_subset_of_ne (union_subset (ds.1.trans subset_union_left) subset_union_right)
    intro eq
    have sizes := congrArg card eq
    rw [card_union_of_disjoint (j.disjoint.mono_left ds.1), card_union_of_disjoint j.disjoint] at sizes
    have := card_lt_card ds
    omega
  obtain ⟨c, hc, diff⟩ := sep _ strict a (mem_union_left _ ha) b (mem_union_left _ hb) ne
  refine ⟨c, ⟨fun _ hl => hc.bound _ (mem_union_left _ hl), ?_⟩, diff⟩
  intro l hl r hr e
  rcases ((h.edge_restore j hu hv).2 _ (ds.1 hl) _ (ds.1 hr)).mp e with old | pair
  · exact hc.valid _ (mem_union_left _ hl) _ (mem_union_left _ hr) old
  · have side : shore B x y ⊆ D ∪ B := by
      rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact insert_subset (mem_union_left _ hl) (insert_subset (mem_union_left _ hr) subset_union_right)
      · exact insert_subset (mem_union_left _ hr) (insert_subset (mem_union_left _ hl) subset_union_right)
    have distinct := h.endpoints_differ j hu hv s hc side
    rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact distinct
    · exact distinct.symm

/-- Glue two colourings with agreeing colours at the two endpoints. -/
private theorem glue (l : FourOn H A c) (r : FourOn H (shore B x y) d)
    (ex : d x = c x) (ey : d y = c y) :
    ∃ z, FourOn H S z ∧ (∀ a ∈ A, z a = c a) ∧ ∀ b ∈ B, z b = d b := by
  let z a := if a ∈ A then c a else d a
  have lz (a) (ha : a ∈ A) : z a = c a := ite_eq_left ha
  have rz (b) (hb : b ∈ B) : z b = d b :=
    ite_eq_right (fun ha => Finset.disjoint_left.mp j.disjoint ha hb)
  have bs : B ⊆ shore B x y := fun _ hb => mem_insert_of_mem (mem_insert_of_mem hb)
  have cross (a) (ha : a ∈ A) (b) (hb : b ∈ B) (edge : H.Adj a b) : z a ≠ z b := by
    rw [lz a ha, rz b hb]
    have g := h.back (j.support.symm ▸ mem_union_left _ ha) (j.support.symm ▸ mem_union_right _ hb) edge
    rcases j.boundary _ ha _ hb g with ax | ay
    · rw [ax, ← ex]
      exact r.valid _ (mem_insert_self ..) _ (bs hb) (ax ▸ edge)
    · rw [ay, ← ey]
      exact r.valid _ (mem_insert_of_mem (mem_insert_self ..)) _ (bs hb) (ay ▸ edge)
  refine ⟨z, ⟨?_, ?_⟩, lz, rz⟩
  · intro a ha
    rw [j.support, mem_union] at ha
    rcases ha with ha | ha
    · rw [lz _ ha]
      exact l.bound a ha
    · rw [rz _ ha]
      exact r.bound a (bs ha)
  · intro a ha b hb edge
    rw [j.support, mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [lz _ ha, lz _ hb]
      exact l.valid a ha b hb edge
    · exact cross a ha b hb edge
    · exact (cross b hb a ha edge.symm).symm
    · rw [rz _ ha, rz _ hb]
      exact r.valid _ (bs ha) _ (bs hb) edge

omit h j in
private theorem spare {a b t : ℕ} : ∃ i < 4, i ≠ a ∧ i ≠ b ∧ i ≠ t := by
  have le : ({a,b,t} : Finset ℕ).card < (range 4).card := by
    have := card_insert_le a {b,t}
    have := card_insert_le b {t}
    rw [card_singleton] at this
    rw [card_range]
    omega
  obtain ⟨i, hi, no⟩ := exists_mem_notMem_of_card_lt_card le
  simpa using (show ∃ i ∈ range 4, i ∉ ({a,b,t} : Finset ℕ) from ⟨i, hi, no⟩)

private theorem third_split (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ B)
    (e : FiveOreOn F A) (s : FiveOreOn K (insert x B)) (sep : ProperSeparation H S)
    (hc : FourOn H S c) : ∃ z, FourOn H S z ∧ z u ≠ z w := by
  have a : A ⊆ S := j.support.symm ▸ subset_union_left
  have l : FourOn H A c := hc.restrict a (fun _ _ _ _ e => e)
  have xside : x ∈ shore B x y := mem_insert_self ..
  have yside : y ∈ shore B x y := mem_insert_of_mem (mem_insert_self ..)
  have wside : w ∈ shore B x y := mem_insert_of_mem (mem_insert_of_mem hw)
  have ne := h.endpoints_differ j hu hv s hc (shore_sub j)
  have finish (d) (hd : FourOn H (shore B x y) d)
      (dx : d x = c x) (dy : d y = c y) (diff : c u ≠ d w) :
      ∃ z, FourOn H S z ∧ z u ≠ z w := by
    obtain ⟨z, hz, lz, rz⟩ := h.glue j l hd dx dy
    exact ⟨z, hz, by rwa [lz u hu, rz w hw]⟩
  have move (t) (ht : t ∈ shore B x y) (tw : t ≠ w)
      (eq : c u = c t) (which : t = x ∨ t = y) : ∃ z, FourOn H S z ∧ z u ≠ z w := by
    obtain ⟨d, hd, diff⟩ := sep _ (shore_proper j e) _ ht _ wside tw
    have dne := h.endpoints_differ j hu hv s hd (Subset.rfl)
    obtain ⟨q, hq, ex, ey, keep⟩ := hd.align xside yside dne (l.bound _ j.hx) (l.bound _ j.hy) ne
    apply finish q hq ex ey
    have same : q t = c t := which.elim (fun ax => ax.symm ▸ ex) (fun ay => ay.symm ▸ ey)
    rw [eq, ← same]
    exact keep _ _ diff
  by_cases ex : c u = c x
  · exact move x xside (fun eq => j.x_out (eq.symm ▸ hw)) ex (.inl rfl)
  by_cases ey : c u = c y
  · exact move y yside (fun eq => j.y_out (eq.symm ▸ hw)) ey (.inr rfl)
  by_cases eq : c u = c w
  · obtain ⟨b, hb, bx, by', bu⟩ := spare (a := c x) (b := c y) (t := c u)
    have hd := (hc.restrict (H := H) (shore_sub j) (fun _ _ _ _ e => e)).recolour (l.bound _ hu) hb
    apply finish _ hd
    · simp [Equiv.swap_apply_def, Ne.symm ex, bx.symm]
    · simp [Equiv.swap_apply_def, Ne.symm ey, by'.symm]
    · simpa [← eq] using bu.symm
  · exact ⟨c, hc, eq⟩

end OneMissing

open OneMissing

/-- A minimal forced equality obtained by restoring an Ore edge cannot force
a third specified vertex to equal the pair. Only four-colourability and the
ability to separate pairs on proper subsets are used in the induction. -/
theorem FiveOreOn.separate_third (ore : FiveOreOn G S)
    (h : OneMissing H G S u v) (sep : ProperSeparation H S) (hc : FourOn H S c)
    (hw : w ∈ S) (wu : w ≠ u) (wv : w ≠ v) :
    ∃ z, FourOn H S z ∧ z u ≠ z w := by
  induction ore generalizing H with
  | five size cl =>
    refine ⟨c, hc, hc.valid _ h.hu _ hw ?_⟩
    apply h.old h.hu hw _ (cl _ h.hu _ hw wu.symm)
    rw [Ne, Sym2.eq_iff]
    tauto
  | @join G S F A K B x y j e s ih _ =>
    obtain ⟨hu, hv⟩ := h.edge_side j e sep
    have sub : A ⊆ S := j.support.symm ▸ subset_union_left
    have side := shore_sub j
    have diff := h.endpoints_differ j hu hv s hc side
    rw [j.support, mem_union] at hw
    rcases hw with ha | hb
    · obtain ⟨restored, rel⟩ := h.edge_restore j hu hv
      have child : FourOn (F.deleteEdges {s(u,v)}) A c := by
        refine ⟨fun a h' => hc.bound _ (sub h'), ?_⟩
        intro a ha b hb adj
        rcases (rel a ha b hb).mp adj with edge | pair
        · exact hc.valid a (sub ha) b (sub hb) edge
        · rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact diff
          · exact diff.symm
      obtain ⟨d, hd, neq⟩ := ih restored (h.inherited j hu hv s sep) child ha
      have dne := hd.valid x j.hx y j.hy ((rel _ j.hx _ j.hy).mpr (.inr rfl))
      have l : FourOn H A d := hd.restrict (Subset.rfl)
        (fun a ha b hb e => (rel a ha b hb).mpr (.inl e))
      have r : FourOn H (shore B x y) c := hc.restrict side (fun _ _ _ _ e => e)
      obtain ⟨z, hz, zx, zy, _⟩ := r.align (x := x) (y := y)
        (by simp [shore]) (by simp [shore]) diff (l.bound _ j.hx) (l.bound _ j.hy) dne
      obtain ⟨f, hf, onA, _⟩ := h.glue j l hz zx zy
      exact ⟨f, hf, by rwa [onA _ hu, onA _ ha]⟩
    · exact h.third_split j hu hv hb e s sep hc

end BK9.V3
