import HistoriesTransport

/-! VII §4. Two independent colour changes. For each pool and a *given*
colouring pick one neighbour whose colour can be moved to a missed row.
The two chosen neighbours can then be left out of the forbidden list. -/

namespace BK9.V3.Histories
open Finset BK9.V3.Partition

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v u z a b : V} {S R O P Q : Finset V} {c d : V → ℕ}

/-- The containing four R may have rows outside the current palette S.
Only the free options O and the missed row z have to lie in S. -/
structure Pool (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V)
    (R O : Finset V) (z : V) : Prop where
  four : G.IsNClique 4 R
  sub : O ⊆ R
  two : 2 ≤ O.card
  here : O ⊆ S
  free : ∀ u ∈ O, degIn G (S \ R) u = 0
  hit : ∃ u ∈ O, G.Adj v u
  row : z ∈ R
  present : z ∈ S
  miss : ¬ G.Adj v z
  exit : degIn G (S \ R) z ≤ 1
  choice : z ∈ O ∨ ∀ u ∈ O, G.Adj v u

namespace Pool
variable (p : Pool G S v R O z) (f : FourOn G S c)
include p

theorem inside (hu : u ∈ O) (ha : a ∈ S) (e : G.Adj u a) : a ∈ R := by
  by_contra out
  exact (Nat.ne_of_gt ((card_pos (s := anchors G (S \ R) u)).mpr
    ⟨a,mem_anchors.mpr ⟨mem_sdiff.mpr ⟨ha,out⟩,e⟩⟩)) (p.free u hu)

include f

theorem select : ∃ u ∈ O, G.Adj v u ∧ ∀ t ∈ S \ R, G.Adj z t → c u ≠ c t := by
  rcases p.choice with hz | all
  · obtain ⟨a,ha,e⟩ := p.hit
    exact ⟨a,ha,e,fun t ht h =>
      ((mem_sdiff.mp ht).2 (p.inside hz (mem_sdiff.mp ht).1 h)).elim⟩
  let X := (anchors G (S \ R) z).image c
  have le : X.card ≤ 1 := card_image_le.trans p.exit
  have large : 2 ≤ (O.image c).card := by
    rw [card_image_of_injOn]
    · exact p.two
    intro a ha b hb eq
    by_contra ne
    exact f.valid a (p.here ha) b (p.here hb) (p.four.isClique (p.sub ha) (p.sub hb) ne) eq
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
    (show X.card < (O.image c).card by omega)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  exact ⟨u,hu,all u hu,fun t ht e eq =>
    out (mem_image.mpr ⟨t,mem_anchors.mpr ⟨ht,e⟩,eq.symm⟩)⟩

theorem trade : ∃ u ∈ O, G.Adj v u ∧ ∀ i : ℕ, ∃ d, FourOn G S d ∧ d u ≠ i ∧
    ∀ t, t ≠ u → t ≠ z → d t = c t := by
  obtain ⟨u,hu,hv,safe⟩ := p.select f
  refine ⟨u,hu,hv,fun i => ?_⟩
  by_cases eq : c u = i
  case neg => exact ⟨c,f,eq,fun _ _ _ => rfl⟩
  have uz : u ≠ z := fun e => p.miss (e ▸ hv)
  have edge := p.four.isClique (p.sub hu) p.row uz
  let d := c ∘ Equiv.swap u z
  have du : d u = c z := by simp [d]
  have dz : d z = c u := by simp [d]
  have same (t : V) (tu : t ≠ u) (tz : t ≠ z) : d t = c t := by
    simp [d,Equiv.swap_apply_of_ne_of_ne tu tz]
  have atU (t : V) (ht : t ∈ S) (e : G.Adj u t) : d u ≠ d t := by
    rw [du]
    by_cases tz : t = z
    · rw [tz,dz]; exact (f.valid _ (p.here hu) _ p.present edge).symm
    rw [same t e.ne.symm tz]
    exact f.valid _ p.present _ ht (p.four.isClique p.row (p.inside hu ht e) (Ne.symm tz))
  have atZ (t : V) (ht : t ∈ S) (e : G.Adj z t) : d z ≠ d t := by
    by_cases tu : t = u
    · subst t; exact (atU z p.present edge).symm
    rw [dz,same t tu e.ne.symm]
    by_cases htR : t ∈ R
    · exact f.valid _ (p.here hu) _ ht (p.four.isClique (p.sub hu) htR (Ne.symm tu))
    exact safe _ (mem_sdiff.mpr ⟨ht,htR⟩) e
  refine ⟨d,⟨?_,?_⟩,by rw [du,← eq]; exact (f.valid _ (p.here hu) _ p.present edge).symm,same⟩
  · intro t ht
    by_cases tu : t = u
    · rw [tu,du]; exact f.bound _ p.present
    by_cases tz : t = z
    · rw [tz,dz]; exact f.bound _ (p.here hu)
    rw [same _ tu tz]; exact f.bound _ ht
  intro a ha b hb e
  by_cases au : a = u
  · subst a; exact atU _ hb e
  by_cases az : a = z
  · subst a; exact atZ _ hb e
  by_cases bu : b = u
  · subst b; exact (atU _ ha e.symm).symm
  by_cases bz : b = z
  · subst b; exact (atZ _ ha e.symm).symm
  rw [same _ au az,same _ bu bz]
  exact f.valid _ ha _ hb e

end Pool

theorem extend_two (p : Pool G S v R O z) (q : Pool G S v P Q b)
    (sep : Disjoint R P) (no : ¬ G.Adj z b) (cap : degIn G S v ≤ 5) (col : ColOn G S 4) :
    ColOn G (insert v S) 4 := by
  obtain ⟨c,bd,ok⟩ := col
  have f : FourOn G S c := ⟨bd,ok⟩
  obtain ⟨u,hu,vu,left⟩ := p.trade f
  obtain ⟨a,ha,va,right⟩ := q.trade f
  have ua := ne_of_mem_of_not_mem (p.sub hu) (disjoint_right.mp sep (q.sub ha))
  have un : u ∈ anchors G S v := mem_anchors.mpr ⟨p.here hu,vu⟩
  have an : a ∈ (anchors G S v).erase u :=
    mem_erase.mpr ⟨ua.symm,mem_anchors.mpr ⟨q.here ha,va⟩⟩
  have few : ((((anchors G S v).erase u).erase a).image c).card < (range 4).card := by
    apply lt_of_le_of_lt card_image_le
    rw [card_erase_of_mem an,card_erase_of_mem un,card_range]
    unfold degIn at cap
    omega
  obtain ⟨i,hi,unused⟩ := exists_mem_notMem_of_card_lt_card few
  obtain ⟨d,fd,di,sd⟩ := left i
  obtain ⟨e,fe,ei,se⟩ := right i
  let t := ({u,z} : Finset V)
  have sub : t ⊆ R := insert_subset (p.sub hu) (singleton_subset_iff.mpr p.row)
  let g := fun w => if w ∈ t then d w else e w
  have cross (x) (hx : x ∈ t) (y) (hy : y ∈ S) (out : y ∉ t) (adj : G.Adj x y) :
      d x ≠ e y := by
    have xs : x ∈ S := by
      rcases (show x = u ∨ x = z by simpa [t] using hx) with rfl|rfl
      · exact p.here hu
      · exact p.present
    have ya : y ≠ a := by
      rintro rfl
      exact disjoint_left.mp sep (sub hx) (q.inside ha xs adj.symm)
    have yb : y ≠ b := by
      rintro rfl
      rcases (show x = u ∨ x = z by simpa [t] using hx) with rfl|rfl
      · exact disjoint_left.mp sep (p.inside hu hy adj) q.row
      · exact no adj
    have yy : y ≠ u ∧ y ≠ z := by simpa [t] using out
    rw [se _ ya yb,← sd _ yy.1 yy.2]
    exact fd.valid _ xs _ hy adj
  have good : FourOn G S g := by
    constructor
    · intro w hw
      unfold g; split
      · exact fd.bound _ hw
      · exact fe.bound _ hw
    intro x hx y hy adj
    by_cases xx : x ∈ t <;> by_cases yy : y ∈ t <;> simp only [g,xx,yy,↓reduceIte]
    · exact fd.valid _ hx _ hy adj
    · exact cross _ xx _ hy yy adj
    · exact (cross _ yy _ hx xx adj.symm).symm
    · exact fe.valid _ hx _ hy adj
  have avoids (y) (hy : y ∈ S) (adj : G.Adj v y) : g y ≠ i := by
    have yz : y ≠ z := fun h => p.miss (h ▸ adj)
    have yb : y ≠ b := fun h => q.miss (h ▸ adj)
    by_cases yu : y = u
    · simpa [g,t,yu] using di
    by_cases ya : y = a
    · have at' : a ∉ t := fun h => disjoint_left.mp sep (sub h) (q.sub ha)
      rw [ya]; simpa [g,at'] using ei
    have out : y ∉ t := by simp [t,yu,yz]
    rw [show g y = e y by simp [g,out],se _ ya yb]
    exact fun bad => unused (mem_image.mpr ⟨y,mem_erase.mpr ⟨ya,mem_erase.mpr
      ⟨yu,mem_anchors.mpr ⟨hy,adj⟩⟩⟩,bad⟩)
  refine ⟨fun x => if x = v then i else g x,?_,?_⟩
  · intro x hx
    dsimp only
    split
    · exact mem_range.mp hi
    · exact good.bound _ ((mem_insert.mp hx).resolve_left (by assumption))
  intro x hx y hy adj
  by_cases xv : x = v
  · subst x
    simp only [ite_true,ite_eq_right adj.ne.symm]
    exact (avoids _ ((mem_insert.mp hy).resolve_left adj.ne.symm) adj).symm
  have xs := (mem_insert.mp hx).resolve_left xv
  by_cases yv : y = v
  · subst y; simp only [ite_eq_right xv,ite_true]; exact avoids _ xs adj.symm
  simp only [ite_eq_right xv,ite_eq_right yv]
  exact good.valid _ xs _ ((mem_insert.mp hy).resolve_left yv) adj

end BK9.V3.Histories
