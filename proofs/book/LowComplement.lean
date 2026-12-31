import LowComponents
import CriticalLists

/-! # No connected low separator, for any palette size -/
namespace ThreeEdges.LowShore
open Finset SimpleGraph BK9 BK9.V3.Static Relation GallaiForest
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D T A : Finset V} {x : V}

theorem attach (c : ConnOn G A) (h : ∃ v ∈ A, G.Adj v x) : ConnOn G (insert x A) := by
  obtain ⟨v,m,e⟩ := h
  apply connOn_of_root (mem_insert_of_mem m : v ∈ insert x A)
  intro a i
  rcases mem_insert.mp i with rfl|k
  · exact .single ⟨e,mem_insert_self ..⟩
  exact Reach.mono (c _ m a k) (subset_insert ..)

theorem noncut (cn : ConnOn G D) (ne : D.Nonempty) :
    ∃ x ∈ D, ConnOn G (D.erase x) := by
  classical
  let Q := D.powerset.filter fun A => A ≠ D ∧ ConnOn G A
  obtain ⟨E,h,top⟩ := exists_max_image Q card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),ne.ne_empty.symm,by simp [ConnOn]⟩⟩
  obtain ⟨l,n,c⟩ := mem_filter.mp h
  have sub := mem_powerset.mp l
  obtain ⟨w,k,o⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,n⟩)
  have step : ∃ v ∈ D, v ∉ E ∧ ConnOn G (insert v E) := by
    rcases E.eq_empty_or_nonempty with rfl|e
    · exact ⟨w,k,o,by intro a i b j; simp at i j; rw [i,j]⟩
    obtain ⟨u,i,v,j,t,a⟩ := exists_crossing cn sub e k o
    exact ⟨v,j,t,attach c ⟨u,i,a⟩⟩
  obtain ⟨v,j,t,a⟩ := step
  have eq : insert v E = D := by
    by_contra no
    have z := top _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset j sub),no,a⟩)
    rw [card_insert_of_notMem t] at z
    omega
  exact ⟨v,j,by rw [← eq,erase_insert t]; exact c⟩

variable [DecidableRel G.Adj] {k : ℕ}
include k

/-- Neighbours outside a connected low set cannot lie in different
components if they see the same vertex in the set. -/
theorem same_component (crit : Crit G k T) (low : D ⊆ lowPart G k T)
    (c : ConnOn G D) (xd : x ∈ D) {v w : V}
    (vR : v ∈ T \ D) (wR : w ∈ T \ D) (ev : G.Adj x v) (ew : G.Adj x w) :
    Reach G (T \ D) v w := by
  classical
  by_contra no
  let R := T \ D
  have sub := low.trans (filter_subset ..)
  obtain ⟨f,b,p⟩ := crit.2 x (sub xd)
  have r : R ⊆ T.erase x := fun y h => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp h).2 (e.symm ▸ xd),(mem_sdiff.mp h).1⟩
  let d (y : V) := if Reach G R v y then Equiv.swap (f v) (f w) (f y) else f y
  let L := fun _ : V => range k
  have valid (y) (h : y ∈ R) : d y ∈ L y := by
    have := b v (r vR)
    have := b w (r wR)
    have := b y (r h)
    simp only [L,d,mem_range,Equiv.swap_apply_def]
    split_ifs <;> assumption
  have proper (y) (h : y ∈ R) (z) (m : z ∈ R) (e : G.Adj y z) : d y ≠ d z := by
    have eq : Reach G R v y ↔ Reach G R v z :=
      ⟨fun a => a.tail ⟨e,m⟩,fun a => a.tail ⟨e.symm,h⟩⟩
    have n := p _ (r h) _ (r m) e
    simp only [d,eq]
    split
    · exact fun f => n ((Equiv.swap _ _).injective f)
    exact n
  have rep : ¬ Set.InjOn d ↑(anchors G R x) := by
    intro inj
    have eq : v = w := inj (mem_anchors.mpr ⟨vR,ev⟩) (mem_anchors.mpr ⟨wR,ew⟩)
      (by simp [d,show Reach G R v v from .refl,show ¬ Reach G R v w from no])
    exact no (by rw [eq])
  have strict : ((anchors G R x).image d).card < degIn G R x :=
    lt_of_le_of_ne card_image_le fun eq => rep (card_image_iff.mp eq)
  have deg := degIn_union (G := G) (disjoint_sdiff (s := D) (t := T)) x
  rw [union_sdiff_of_subset sub,(mem_filter.mp (low xd)).2] at deg
  have le : k - ((anchors G R x).image d).card ≤ (left G T D L d x).card :=
    (card_range k) ▸ (le_card_sdiff ((anchors G R x).image d) (range k))
  have enough (y) (h : y ∈ D) := card_left (G := G) sub (L := L) d (v := y)
    ((mem_filter.mp (low h)).2.le.trans (card_range _).ge)
  change k = degIn G D x + degIn G R x at deg
  obtain ⟨g,t,u⟩ := glue valid proper (listCol_of_surplus c enough xd (by omega))
  exact crit.1 ⟨g,fun y h => mem_range.mp (t y h),u⟩

/-- Deleting any connected set of degree-k vertices from a vertex-critical
obstruction to k-colouring leaves a connected graph. -/
theorem complement_connected (crit : Crit G k T) (low : D ⊆ lowPart G k T)
    (cn : ConnOn G D) : ConnOn G (T \ D) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|ne
    · simpa using crit.connOn
    obtain ⟨v,i,c⟩ := noncut cn ne
    have prev := ih _ (erase_ssubset i) ((erase_subset ..).trans low) c
    have eq : T \ D.erase v = insert v (T \ D) := by
      have vt := (mem_filter.mp (low i)).1
      ext x; simp; grind
    rw [eq] at prev
    intro y h z l
    by_contra no
    obtain ⟨A,p,a⟩ := component_exists G h
    obtain ⟨B,q,b⟩ := component_exists G l
    have link (C) (f : Component G (T \ D) C) : ∃ u ∈ C, G.Adj v u := by
      obtain ⟨u,k,w,j,n,e⟩ := exists_crossing prev (f.sub.trans (subset_insert ..)) f.nonempty
        (mem_insert_self ..) (fun t => (mem_sdiff.mp (f.sub t)).2 i)
      have wv := (mem_insert.mp j).resolve_right fun r => n (f.closed _ k _ r e)
      exact ⟨u,k,wv ▸ e.symm⟩
    obtain ⟨u,ua,e⟩ := link _ p
    obtain ⟨w,wb,g⟩ := link _ q
    exact no ((Reach.mono (p.conn _ a _ ua) p.sub).trans
      ((same_component crit low cn i (p.sub ua) (q.sub wb) e g).trans
        (Reach.mono (q.conn _ wb _ b) q.sub)))

#print axioms complement_connected
end ThreeEdges.LowShore
